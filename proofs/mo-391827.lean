import OMAStatements.S_mo_391827

open OMA.S_mo_391827
open MvPolynomial

namespace OMA.P_mo_391827

lemma chain {k K : Type} [Field k] [Field K] [Algebra k K]
    {d : ℕ} (x : Fin d → K) (f : MvPolynomial (Fin d) k) :
    KaehlerDifferential.D k K (aeval x f) =
      ∑ i, aeval x (pderiv i f) • KaehlerDifferential.D k K (x i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [pderiv_C, Derivation.map_algebraMap]
  | add f g hf hg => simp [hf, hg, add_smul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    simp only [map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul,
      pderiv_X, hf, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    simp [Pi.single_apply, apply_ite, mul_comm, add_comm]

lemma exponent_cast {k : Type} [Field k] {d : ℕ}
    (f : MvPolynomial (Fin d) k) (hf : ∀ i, pderiv i f = 0)
    (m : Fin d →₀ ℕ) (hm : m ∈ f.support) (i : Fin d) : (m i : k) = 0 := by
  by_cases h : m i = 0
  · simp [h]
  have he : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    Finsupp.sub_add_single_one_cancel h
  have hc := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [hf i, coeff_zero, he] at hc
  have hmi : (m - Finsupp.single i 1 : Fin d →₀ ℕ) i + 1 = m i := by
    simp
    omega
  have hh : (f.coeff m) * (m i : k) = 0 := by
    rw [← hmi, Nat.cast_add, Nat.cast_one, ← hc]
  exact (mul_eq_zero.mp hh).resolve_left (mem_support_iff.mp hm)

lemma deriv_deg {k : Type} [Field k] {d : ℕ}
    (f : MvPolynomial (Fin d) k) (i : Fin d)
    (hf : 0 < f.totalDegree) : (pderiv i f).totalDegree < f.totalDegree := by
  classical
  have hle : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
    unfold totalDegree
    apply Finset.sup_le
    intro m hm
    have hc : coeff (m + Finsupp.single i 1) f ≠ 0 := by
      intro hh
      exact (mem_support_iff.mp hm) (by rw [coeff_pderiv, hh, zero_mul])
    have hl := le_totalDegree (mem_support_iff.mpr hc)
    change m.sum (fun _ e => e) ≤ f.totalDegree - 1
    rw [Finsupp.sum_fintype _ _ (by simp)] at hl ⊢
    simp only [Finsupp.add_apply, Finset.sum_add_distrib] at hl
    have hs : ∑ j : Fin d, (Finsupp.single i 1 : Fin d →₀ ℕ) j = 1 := by simp
    rw [hs] at hl
    omega
  omega

lemma pow_deg {k : Type} [Field k] {d : ℕ} {g : MvPolynomial (Fin d) k}
    (hg : g ≠ 0) (p : ℕ) : (g ^ p).totalDegree = p * g.totalDegree := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hg) hg, ih, Nat.succ_mul]

lemma root_of_zero_deriv {k : Type} [Field k] [PerfectField k] {d : ℕ}
    (f : MvPolynomial (Fin d) k) (hf : ∀ i, pderiv i f = 0)
    {p : ℕ} [CharP k p] [ExpChar k p] (hp : Nat.Prime p) :
    ∃ g : MvPolynomial (Fin d) k, g ^ p = f := by
  classical
  let t : (Fin d →₀ ℕ) → Fin d →₀ ℕ :=
    fun m => Finsupp.equivFunOnFinite.symm (fun i => m i / p)
  have ht : ∀ m ∈ f.support, p • t m = m := by
    intro m hm
    ext i
    have hd := (CharP.cast_eq_zero_iff k p (m i)).mp (exponent_cast f hf m hm i)
    simpa [t, Nat.mul_comm] using Nat.div_mul_cancel hd
  have hr : ∀ a : k, ∃ b : k, b ^ p = a := fun a =>
    surjective_frobenius k p a
  choose b hb using hr
  refine ⟨∑ m ∈ f.support, monomial (t m) (b (f.coeff m)), ?_⟩
  rw [sum_pow_char]
  simp only [monomial_pow, hb]
  exact (Finset.sum_congr rfl (fun m hm => by rw [ht m hm])).trans f.as_sum.symm

lemma ai {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    {d : ℕ} (x : Fin d → K)
    (h : LinearIndependent K (fun i => KaehlerDifferential.D k K (x i))) :
    AlgebraicIndependent k x := by
  classical
  rw [algebraicIndependent_iff]
  intro f hf
  by_contra hne
  let P : ℕ → Prop := fun n => ∃ g : MvPolynomial (Fin d) k,
    g ≠ 0 ∧ aeval x g = 0 ∧ g.totalDegree = n
  have hex : ∃ n, P n := ⟨f.totalDegree, f, hne, hf, rfl⟩
  obtain ⟨g, hg, hgz, hdeg⟩ := Nat.find_spec hex
  have hpos : 0 < g.totalDegree := by
    by_contra! hn
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
    rw [he, aeval_C] at hgz
    have hz : g.coeff 0 = 0 := (algebraMap k K).injective (by simpa using hgz)
    exact hg (by rw [he, hz, map_zero])
  have hz : ∀ i, aeval x (pderiv i g) = 0 := by
    apply Fintype.linearIndependent_iff.mp h
    rw [← chain, hgz, map_zero]
  have hpz : ∀ i, pderiv i g = 0 := by
    intro i
    by_contra hni
    have hh := Nat.find_min' hex (show P (pderiv i g).totalDegree from
      ⟨pderiv i g, hni, hz i, rfl⟩)
    have := deriv_deg g i hpos
    omega
  obtain ⟨p, hp⟩ := ExpChar.exists k
  letI := hp
  rcases expChar_is_prime_or_one k p with hprime | rfl
  · letI : CharP k p := by
      cases hp with
      | zero => exact (Nat.not_prime_one hprime).elim
      | prime => assumption
    haveI : Fact p.Prime := ⟨hprime⟩
    obtain ⟨q, hq⟩ := root_of_zero_deriv g hpz hprime
    have hqn : q ≠ 0 := by
      intro he
      apply hg
      rw [← hq, he, zero_pow hprime.ne_zero]
    have hqz : aeval x q = 0 := eq_zero_of_pow_eq_zero (by rw [← map_pow, hq, hgz])
    have hm := Nat.find_min' hex (show P q.totalDegree from ⟨q, hqn, hqz, rfl⟩)
    have hd := pow_deg hqn p
    rw [hq] at hd
    have := hprime.one_lt
    nlinarith
  · letI : CharZero k := charZero_of_expChar_one' k
    have he : g = C (g.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with hm
      · simp [hm]
      · by_contra hc
        apply hm
        ext i
        have hh := exponent_cast g hpz m (mem_support_iff.mpr hc) i
        have hzero : m i = 0 := by exact_mod_cast hh
        simp [hzero]
    rw [he, totalDegree_C] at hpos
    omega

end OMA.P_mo_391827

theorem OMA.solution : type_of% @OMA.S_mo_391827.main := by
  intro k A K _ _ _ _ _ _ _ _ _ _ d x h
  let y : Fin d → K := fun i => algebraMap A K (x i)
  have hy : AlgebraicIndependent k y := OMA.P_mo_391827.ai y h
  let g : MvPolynomial (Fin d) k →ₐ[k] K := (IsScalarTower.toAlgHom k A K).comp (aeval x)
  have hg : g = aeval y := by
    ext i
    simp [g, y]
  have hi : Function.Injective g := hg.symm ▸ hy
  refine ⟨?_, IsFractionRing.liftAlgHom hi, ?_, ?_⟩
  · exact fun a b hab => hi (congrArg (algebraMap A K) hab)
  · intro f
    simp [g]
  · intro e he
    apply AlgHom.coe_ringHom_injective
    apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin d) k)
    intro f
    simpa [g] using he f
