import OMAStatements.S_mo_19982
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Int.NatAbs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

open OMA.S_mo_19982
open scoped BigOperators

namespace OMA.P_mo_19982
open MvPolynomial

abbrev Exponent := Fin 3 →₀ ℕ

def degree (m : Exponent) : ℕ := m 0 + m 1 + m 2

abbrev Row (D : ℕ) := {m : Exponent // degree m = D}

noncomputable instance (D : ℕ) : Fintype (Row D) :=
  Fintype.ofEquiv _ ((Sym.equivNatSum (Fin 3) D).trans
    (Equiv.subtypeEquivRight (fun m => by simp [degree, Finsupp.sum_fintype, Fin.sum_univ_three])))

lemma row_card (D : ℕ) : Fintype.card (Row D) = (D + 2).choose 2 := by
  have e : Sym (Fin 3) D ≃ Row D := (Sym.equivNatSum (Fin 3) D).trans
    (Equiv.subtypeEquivRight (fun m => by simp [degree, Finsupp.sum_fintype, Fin.sum_univ_three]))
  rw [← Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin, show 3 + D - 1 = D + 2 by omega]
  simpa using (Nat.choose_symm (show D ≤ D + 2 by omega)).symm

@[simp] lemma degree_add (a b : Exponent) : degree (a + b) = degree a + degree b := by
  simp only [degree, Finsupp.add_apply]
  omega

@[simp] lemma degree_single (i : Fin 3) (k : ℕ) : degree (Finsupp.single i k) = k := by
  fin_cases i <;> simp [degree, Finsupp.single_apply]

abbrev Shift := Fin 3 × Exponent

noncomputable def column (F : MvPolynomial (Fin 3) ℤ) (j : Shift) : MvPolynomial (Fin 3) ℤ :=
  monomial j.2 1 * pderiv j.1 F

lemma column_data (F : MvPolynomial (Fin 3) ℤ) (j : Shift) (m : Exponent)
    (h : (column F j).coeff m ≠ 0) :
    j.2 ≤ m ∧ m - j.2 + Finsupp.single j.1 1 ∈ F.support ∧
      ((column F j).coeff m).natAbs =
        ((m - j.2 + Finsupp.single j.1 1 : Exponent) j.1) *
          (F.coeff (m - j.2 + Finsupp.single j.1 1)).natAbs := by
  have hm : j.2 ≤ m := by
    by_contra hn
    exact h (by simp [column, coeff_monomial_mul', hn])
  have hc := coeff_pderiv (i := j.1) F (m - j.2)
  have he : (column F j).coeff m =
      F.coeff (m - j.2 + Finsupp.single j.1 1) * (↑((m - j.2) j.1) + 1) := by
    simpa only [column, coeff_monomial_mul', if_pos hm, one_mul] using hc
  refine ⟨hm, mem_support_iff.mpr (fun hz => h (by simp [he, hz])), ?_⟩
  rw [he, Int.natAbs_mul, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, Int.natAbs_natCast]
  simp [mul_comm]

lemma exponent_le_degree (m : Exponent) (v : Fin 3) : m v ≤ degree m := by
  rw [degree, ← Fin.sum_univ_three]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

lemma column_bound {D d : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, degree m = d) (j : Shift) :
    (∑ m : Row D, ((column F j).coeff m.1).natAbs) ≤
      d * ∑ m ∈ F.support, (F.coeff m).natAbs := by
  classical
  let s := (Finset.univ : Finset (Row D)).filter (fun m => (column F j).coeff m.1 ≠ 0)
  let f := fun (m : Row D) => m.1 - j.2 + Finsupp.single j.1 1
  have hs (m : Row D) (hm : m ∈ s) := column_data F j m.1 (Finset.mem_filter.mp hm).2
  have hi : Set.InjOn f ↑s := by
    intro a ha b hb hab
    apply Subtype.ext
    have e : a.1 - j.2 = b.1 - j.2 := add_right_cancel hab
    rw [← tsub_add_cancel_of_le (hs a ha).1, e, tsub_add_cancel_of_le (hs b hb).1]
  calc
    _ = ∑ m ∈ s, ((column F j).coeff m.1).natAbs := by
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs with hm
      · rfl
      · simp [not_ne_iff.mp hm]
    _ ≤ ∑ m ∈ s, d * (F.coeff (f m)).natAbs :=
      Finset.sum_le_sum fun m hm => by
        rw [(hs m hm).2.2]
        exact Nat.mul_le_mul_right _ ((exponent_le_degree (f m) j.1).trans_eq (hF _ (hs m hm).2.1))
    _ = ∑ m ∈ s.image f, d * (F.coeff m).natAbs := (Finset.sum_image (f := fun m => d * (F.coeff m).natAbs) hi).symm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset (by
        intro m hm
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
        exact (hs a ha).2.1)

lemma det_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    M.det.natAbs ≤ ∑ σ : Equiv.Perm ι, ∏ i, (M (σ i) i).natAbs ∧
      (∑ σ : Equiv.Perm ι, ∏ i, (M (σ i) i).natAbs) ≤ ∏ i, ∑ j, (M j i).natAbs := by
  classical
  constructor
  · rw [Matrix.det_apply']
    refine (Int.natAbs_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro σ _
    change (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M (σ i) i).natAbs ≤ _
    rw [Int.natAbs_mul, Int.units_natAbs, one_mul]
    exact (map_prod Int.natAbsHom (fun i => M (σ i) i) Finset.univ).le
  · rw [Fintype.prod_sum]
    let f : Equiv.Perm ι → (ι → ι) := fun σ => σ
    have hi : Function.Injective f := DFunLike.coe_injective
    calc
      _ = ∑ a ∈ Finset.univ.image f, ∏ i, (M (a i) i).natAbs := (Finset.sum_image hi.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma le_of_int_dvd {p : ℕ} {a : ℤ} (ha : a ≠ 0) (h : (p : ℤ) ∣ a) :
    p ≤ a.natAbs := by
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr ha)
  simpa using Int.natAbs_dvd_natAbs.mpr h

lemma row_sum {D : ℕ} (P : MvPolynomial (Fin 3) ℤ)
    (hP : ∀ m ∈ P.support, degree m = D) :
    P = ∑ m : Row D, monomial m.1 (P.coeff m.1) := by
  classical
  ext m
  rw [coeff_sum]
  by_cases hm : degree m = D
  · rw [Finset.sum_eq_single (⟨m, hm⟩ : Row D)]
    · simp
    · intro b _ hb
      exact by simp [coeff_monomial, show b.1 ≠ m from fun h => hb (Subtype.ext h)]
    · simp
  · rw [notMem_support_iff.mp (fun h => hm (hP m h))]
    symm
    apply Finset.sum_eq_zero
    intro b _
    simp [coeff_monomial, show b.1 ≠ m from fun h => hm (h ▸ b.2)]

lemma eval_column {D d : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, degree m = d) {K : Type} [Field K]
    (x : Fin 3 → K) (hx : ∀ v, eval x ((pderiv v F).map (Int.castRingHom K)) = 0)
    (j : Shift) :
    (∑ m : Row D, m.1.prod (fun i k => x i ^ k) * (((column F j).coeff m.1 : ℤ) : K)) = 0 := by
  have hd (m : Exponent) (hm : (column F j).coeff m ≠ 0) : degree m + 1 = d + degree j.2 := by
    obtain ⟨hle, hmem, _⟩ := column_data F j m hm
    have h₁ := hF _ hmem
    have h₂ := congrArg degree (tsub_add_cancel_of_le hle)
    simp only [degree_add, degree_single] at h₁ h₂
    omega
  by_cases h : D + 1 = d + degree j.2
  · have he : eval₂ (Int.castRingHom K) x (column F j) = 0 := by
      rw [eval₂_eq_eval_map]
      simp [column, hx]
    have hdeg (m : Exponent) (hm : m ∈ (column F j).support) : degree m = D := by
      have := hd m (mem_support_iff.mp hm)
      omega
    rw [row_sum (column F j) hdeg, eval₂_sum] at he
    simpa [eval₂_monomial, mul_comm] using he
  · apply Finset.sum_eq_zero
    intro m _
    have hm : (column F j).coeff m.1 = 0 := by
      by_contra hn
      exact h (m.2 ▸ hd m.1 hn)
    simp [hm]

lemma span_columns {D : ℕ} (F : MvPolynomial (Fin 3) ℤ)
    (h : ∀ g : MvPolynomial (Fin 3) ℚ, (∀ m ∈ g.support, degree m = D) →
      ∃ A B C : MvPolynomial (Fin 3) ℚ,
        g = A * (pderiv 0 F).map (Int.castRingHom ℚ) +
            B * (pderiv 1 F).map (Int.castRingHom ℚ) +
            C * (pderiv 2 F).map (Int.castRingHom ℚ)) :
    Submodule.span ℚ (Set.range (fun (j : Shift) (m : Row D) => (((column F j).coeff m.1 : ℤ) : ℚ))) = ⊤ := by
  classical
  let v := fun (j : Shift) (m : Row D) => (((column F j).coeff m.1 : ℤ) : ℚ)
  let S := Submodule.span ℚ (Set.range v)
  let c := fun (P : MvPolynomial (Fin 3) ℚ) (m : Row D) => P.coeff m.1
  have hadd (P Q : MvPolynomial (Fin 3) ℚ) : c (P + Q) = c P + c Q := by
    ext m
    simp [c]
  have hmul (A : MvPolynomial (Fin 3) ℚ) (i : Fin 3) :
      c (A * (pderiv i F).map (Int.castRingHom ℚ)) ∈ S := by
    have he :
        c (A * (pderiv i F).map (Int.castRingHom ℚ)) =
          ∑ a ∈ A.support, A.coeff a • v (i, a) := by
      funext m
      conv_lhs => rw [show A * (pderiv i F).map (Int.castRingHom ℚ) =
          (∑ a ∈ A.support, monomial a (A.coeff a)) * (pderiv i F).map (Int.castRingHom ℚ)
        from congrArg (· * (pderiv i F).map (Int.castRingHom ℚ)) A.as_sum]
      simp only [Finset.sum_mul, c, coeff_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro a _
      change _ = A.coeff a * _
      rw [show monomial a (A.coeff a) = C (A.coeff a) * monomial a 1 by simp [C_mul_monomial],
        mul_assoc, coeff_C_mul]
      have hm := coeff_map (Int.castRingHom ℚ) (column F (i, a)) m.1
      rw [column, map_mul, map_monomial, map_one] at hm
      exact congrArg (fun q => A.coeff a * q) hm
    rw [he]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, a), rfl⟩)
  change S = ⊤
  apply top_unique
  rw [← (Pi.basisFun ℚ (Row D)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨m, rfl⟩
  obtain ⟨A, B, C, he⟩ := h (monomial m.1 1) (fun n hn => by
    have hn' := Finset.mem_singleton.mp (support_monomial_subset hn)
    exact hn' ▸ m.2)
  have hc : (Pi.basisFun ℚ (Row D)) m = c (monomial m.1 1) := by
    ext n
    simp [c, Pi.single_apply, coeff_monomial, Subtype.ext_iff, eq_comm]
  rw [hc, he, hadd, hadd]
  exact S.add_mem (S.add_mem (hmul A 0) (hmul B 1)) (hmul C 2)

lemma first_part (d D : ℕ) (F : MvPolynomial (Fin 3) ℤ)
    (hF : ∀ m ∈ F.support, degree m = d)
    (h : ∀ g : MvPolynomial (Fin 3) ℚ, (∀ m ∈ g.support, degree m = D) →
      ∃ A B C : MvPolynomial (Fin 3) ℚ,
        g = A * (pderiv 0 F).map (Int.castRingHom ℚ) +
            B * (pderiv 1 F).map (Int.castRingHom ℚ) +
            C * (pderiv 2 F).map (Int.castRingHom ℚ)) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧
      Δ.natAbs ≤ (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ ((D + 2).choose 2) ∧
      ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [CharP K p] (x : Fin 3 → K),
        x ≠ 0 → (∀ v, eval x ((pderiv v F).map (Int.castRingHom K)) = 0) →
        (p : ℤ) ∣ Δ ∧ p ≤ (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ ((D + 2).choose 2) := by
  classical
  let v := fun (j : Shift) (m : Row D) => (((column F j).coeff m.1 : ℤ) : ℚ)
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range v) := (span_columns F h).ge
  let b := Module.Basis.ofSpan hs
  let std := Pi.basisFun ℚ (Row D)
  let e := std.indexEquiv b
  have hj (i : Row D) : ∃ j : Shift, v j = b (e i) :=
    Module.Basis.ofSpan_subset hs ⟨e i, rfl⟩
  choose j hj using hj
  let M : Matrix (Row D) (Row D) ℤ := fun m i => (column F (j i)).coeff m.1
  have hM : M.det ≠ 0 := by
    have hu := std.isUnit_det (b.reindex e.symm)
    rw [Module.Basis.det_apply] at hu
    have he : std.toMatrix (b.reindex e.symm) = M.map (Int.castRingHom ℚ) := by
      ext m i
      change std.toMatrix (b.reindex e.symm) m i = (↑(M m i) : ℚ)
      simpa [std, M, v, Module.Basis.toMatrix_apply] using
        (congrFun (hj i) m).symm
    rw [he] at hu
    change IsUnit (((Int.castRingHom ℚ).mapMatrix M).det) at hu
    rw [← RingHom.map_det] at hu
    intro hz
    exact hu.ne_zero (by simp [hz])
  have hbound : M.det.natAbs ≤ (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ ((D + 2).choose 2) := by
    refine (det_bounds M).1.trans ((det_bounds M).2.trans ?_)
    simpa only [Finset.prod_const, Finset.card_univ, row_card] using
      (Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Row D => d * ∑ m ∈ F.support, (F.coeff m).natAbs)
        (fun _ _ => Nat.zero_le _) (fun i _ => column_bound (D := D) hF (j i)))
  refine ⟨M.det, hM, hbound, ?_⟩
  intro p _ K _ _ x hx hz
  let w : Row D → K := fun m => m.1.prod (fun i k => x i ^ k)
  have hw : w ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hn
      exact hx (funext hn)
    intro h0
    have he := congrFun h0 (⟨Finsupp.single i D, degree_single i D⟩ : Row D)
    change (Finsupp.single i D).prod (fun k n => x k ^ n) = 0 at he
    rw [Finsupp.prod_single_index (h := fun k n => x k ^ n) (pow_zero _)] at he
    exact pow_ne_zero D hi he
  have hkernel : Matrix.vecMul w (M.map (Int.castRingHom K)) = 0 := by
    funext i
    exact eval_column hF x hz (j i)
  have hc : (M.det : K) = 0 := by
    rw [show (M.det : K) = Int.castRingHom K M.det from rfl, RingHom.map_det]
    by_contra hn
    exact hw (Matrix.eq_zero_of_vecMul_eq_zero hn hkernel)
  have hp := (CharP.intCast_eq_zero_iff K p M.det).mp hc
  exact ⟨hp, (le_of_int_dvd hM hp).trans hbound⟩

end OMA.P_mo_19982

open OMA.P_mo_19982 in
theorem OMA.solution : type_of% @OMA.S_mo_19982.main := by
  constructor
  · intro d D F hF _ h
    exact first_part d D F hF h
  · intro n M p hM h
    exact ⟨le_of_int_dvd hM h, det_bounds M⟩
