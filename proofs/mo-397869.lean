import OMAStatements.S_mo_397869
import Mathlib

open OMA.S_mo_397869

namespace OMA.P_mo_397869

abbrev F := ZMod 2
abbrev B := TrivSqZeroExt F (F × F)
abbrev A := ℚ × B
abbrev V (n : ℕ) := GaloisField 2 (n + 1)
abbrev W (n : ℕ) := V n × V n

instance : Finite B :=
  Finite.of_injective (fun b : B ↦ (b.fst, b.snd)) (fun _ _ h ↦
    TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

instance : Algebra A ℚ := (RingHom.fst ℚ B).toAlgebra
instance : Algebra A B := (RingHom.snd ℚ B).toAlgebra

theorem fstSurj : Function.Surjective (algebraMap A ℚ) := fun x ↦ ⟨(x, 0), rfl⟩
theorem sndSurj : Function.Surjective (algebraMap A B) := fun x ↦ ⟨(0, x), rfl⟩

theorem artinian : IsArtinianRing A := by
  have : IsArtinian A ℚ := isArtinian_of_surjective_algebraMap fstSurj
  have : IsArtinian A B := isArtinian_of_finite
  change IsArtinian A (ℚ × B)
  exact isArtinian_prod (R := A) (M := ℚ) (P := B)

noncomputable def gen (n : ℕ) : (V n)ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (V n)ˣ))

theorem gen_pow (n : ℕ) (x : (V n)ˣ) : ∃ k : ℕ, gen n ^ k = x := by
  exact (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite (gen n)).mem_powers_iff_mem_zpowers.mpr
      (Classical.choose_spec (IsCyclic.exists_generator (α := (V n)ˣ)) x))

noncomputable def act (n : ℕ) (a : A) (x : W n) : W n :=
  let f := algebraMap F (V n)
  (f a.2.fst * x.1,
    f a.2.fst * x.2 + (f a.2.snd.1 + f a.2.snd.2 * gen n) * x.1)

noncomputable instance (n : ℕ) : Module A (W n) where
  smul := act n
  one_smul x := by
    change act n 1 x = x
    simp [act]
  mul_smul a b x := by
    change act n (a * b) x = act n a (act n b x)
    apply Prod.ext <;> simp [act, Prod.mul_def, smul_eq_mul] <;> ring
  smul_zero a := by
    change act n a 0 = 0
    simp [act]
  smul_add a x y := by
    change act n a (x + y) = act n a x + act n a y
    apply Prod.ext <;> simp [act] <;> ring
  add_smul a b x := by
    change act n (a + b) x = act n a x + act n b x
    apply Prod.ext <;> simp [act] <;> ring
  zero_smul x := by
    change act n 0 x = 0
    simp [act]

def e₁ : A := (0, TrivSqZeroExt.inr (1, 0))
def e₂ : A := (0, TrivSqZeroExt.inr (0, 1))

theorem firstAct (n : ℕ) (x : W n) : e₁ • x = (0, x.1) := by
  change act n e₁ x = _
  simp [act, e₁]

theorem secondAct (n : ℕ) (x : W n) : e₂ • x = (0, (gen n : V n) * x.1) := by
  change act n e₂ x = _
  simp [act, e₂]

theorem hits (n : ℕ) (P Q : Submodule A (W n)) (h : IsCompl P Q) (hp : P ≠ ⊥) :
    ((0, 1) : W n) ∈ P := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have step (y : V n) (hy : (0, y) ∈ P) : (0, (gen n : V n) * y) ∈ P := by
    obtain ⟨p, hP, q, hQ, hpq⟩ := Submodule.mem_sup.mp
      (show ((y, 0) : W n) ∈ P ⊔ Q by rw [h.sup_eq_top]; trivial)
    have hq : q.1 = 0 := by
      have hqP : ((0, q.1) : W n) ∈ P := by
        have hf : p.1 + q.1 = y := congrArg Prod.fst hpq
        have he : ((0, q.1) : W n) = (0, y) - (0, p.1) := by
          apply Prod.ext
          · simp
          · change q.1 = y - p.1
            rw [← hf, add_sub_cancel_left]
        rw [he]
        exact P.sub_mem hy (firstAct n p ▸ P.smul_mem e₁ hP)
      have hz := (Submodule.disjoint_def.mp h.disjoint) _ hqP
        (firstAct n q ▸ Q.smul_mem e₁ hQ)
      exact congrArg Prod.snd hz
    have hf : p.1 = y := by simpa [hq] using congrArg Prod.fst hpq
    simpa [secondAct, hf] using P.smul_mem e₂ hP
  obtain ⟨y, hy, hy0⟩ : ∃ y : V n, (0, y) ∈ P ∧ y ≠ 0 := by
    by_cases hf : x.1 = 0
    · refine ⟨x.2, ?_, fun hs ↦ hx0 (Prod.ext hf hs)⟩
      simpa [← hf] using hx
    · exact ⟨x.1, firstAct n x ▸ P.smul_mem e₁ hx, hf⟩
  obtain ⟨k, hk⟩ := gen_pow n (Units.mk0 y hy0)⁻¹
  have hv (j : ℕ) : ((0, (gen n : V n) ^ j * y) : W n) ∈ P := by
    induction j with
    | zero => simpa using hy
    | succ j ih => simpa [pow_succ', mul_assoc] using step _ ih
  have he : (gen n : V n) ^ k = y⁻¹ := by
    simpa using congrArg (fun u : (V n)ˣ ↦ (u : V n)) hk
  simpa [he, hy0] using hv k

theorem family : HasInfinitelyManyIndecomposables A := by
  refine ⟨W, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ?_, ?_⟩
  · intro n
    refine ⟨inferInstance, fun P Q h ↦ ?_⟩
    by_contra! hn
    have hz := (Submodule.disjoint_def.mp h.disjoint) _ (hits n P Q h hn.1)
      (hits n Q P h.symm hn.2)
    exact one_ne_zero (congrArg Prod.snd hz)
  · intro i j hij
    refine ⟨fun e ↦ hij (Nat.succ.inj (Nat.pow_right_injective (a := 2) (by decide) ?_))⟩
    have hc := Nat.card_congr e.toEquiv
    simp only [W, Nat.card_prod, V, GaloisField.card 2 _ (Nat.succ_ne_zero _)] at hc
    exact Nat.pow_left_injective (n := 2) (by decide) (by simpa [pow_two] using hc)

theorem generated (S : Type) [Ring S] (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module S M], Module.length S M ≤ n →
      ∃ v : Fin n → M, Submodule.span S (Set.range v) = ⊤ := by
  induction n with
  | zero =>
    intro M _ _ hl
    have := Module.length_eq_zero_iff.mp (le_zero_iff.mp (by simpa using hl))
    exact ⟨fun i ↦ i.elim0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro M _ _ hl
    rcases subsingleton_or_nontrivial M with h | h
    · exact ⟨fun _ ↦ 0, Subsingleton.elim _ _⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    let p := Submodule.span S {x}
    have hp : p ≠ ⊥ := fun h ↦ hx ((Submodule.mem_bot S).mp (h ▸ Submodule.mem_span_singleton_self x))
    have ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
      (Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (by simp) hl))
    obtain ⟨v, hv⟩ := ih (M ⧸ p)
      ((ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mp (by
        simpa only [Nat.cast_succ] using (Submodule.length_quotient_lt p hp).trans_le hl))
    choose w hw using fun i ↦ p.mkQ_surjective (v i)
    refine ⟨Fin.cons x w, ?_⟩
    let q := Submodule.span S (Set.range (Fin.cons x w))
    have hq : p ≤ q := Submodule.span_le.mpr (by
      rintro _ rfl
      exact Submodule.subset_span ⟨0, Fin.cons_zero _ _⟩)
    have hmap : q.map p.mkQ = ⊤ := by
      rw [eq_top_iff, ← hv, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨w i, ⟨i.succ, Fin.cons_succ _ _ _⟩, hw i⟩
    have htop := (LinearMap.map_eq_top_iff (LinearMap.range_eq_top.mpr p.mkQ_surjective)).mp hmap
    rwa [Submodule.ker_mkQ, sup_of_le_left hq] at htop

theorem cover (n : ℕ) (hn : 1 < n) (M : Type) [AddCommGroup M] [Module A M]
    (hm : IsIndecomposable A M) (hl : Module.length A M = n) :
    ∃ f : (Fin n → B) →ₗ[A] M, Function.Surjective f := by
  classical
  let e : A := (1, 0)
  let p := Algebra.lsmul A A M e
  have hp : IsIdempotentElem p := by
    show p * p = p
    rw [← map_mul]
    congr 1
    simp [e, Prod.mul_def]
  have he : ∀ x : M, e • x = 0 := by
    rcases hm.2 _ _ (LinearMap.IsIdempotentElem.isCompl hp) with hr | hk
    · exact fun x ↦ (Submodule.mem_bot A).mp (hr ▸ LinearMap.mem_range_self p x)
    have hid (x : M) : e • x = x := by
      have hz : p x - x ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact DFunLike.congr_fun hp.eq x
      exact sub_eq_zero.mp ((Submodule.mem_bot A).mp (hk ▸ hz))
    have compat (a : A) (x : M) : (a.1, (0 : B)) • x = a • x := by
      calc
        (a.1, (0 : B)) • x = (a * e) • x := by congr 1; simp [e, Prod.mul_def]
        _ = a • x := by rw [mul_smul, hid]
    letI : SMul ℚ M := ⟨fun r x ↦ (r, (0 : B)) • x⟩
    letI : Module ℚ M := fstSurj.moduleLeft (algebraMap A ℚ) compat
    letI : IsScalarTower A ℚ M := IsScalarTower.of_algebraMap_smul compat
    have hs : IsSimpleModule ℚ M := by
      letI := hm.1
      rw [isSimpleModule_iff]
      refine ⟨fun U ↦ ?_⟩
      obtain ⟨T, hT⟩ := U.exists_isCompl
      rcases hm.2 (U.restrictScalars A) (T.restrictScalars A)
        ((Submodule.isCompl_restrictScalars_iff A).mpr hT) with h | h
      · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff A ℚ M).mp h)
      · exact Or.inr (by
          simpa [(Submodule.restrictScalars_eq_bot_iff A ℚ M).mp h] using hT.sup_eq_top)
    have hlen : Module.length ℚ M = 1 := Module.length_eq_one_iff.mpr hs
    have hcompare : Module.length A M = Module.length ℚ M :=
      Module.length_eq_of_surjective fstSurj
    have hEq : (n : ℕ∞) = 1 := hl.symm.trans (hcompare.trans hlen)
    exact False.elim ((Nat.ne_of_gt hn) (by exact_mod_cast hEq))
  have compat (a : A) (x : M) : ((0 : ℚ), a.2) • x = a • x := by
    have hz : (a.1, (0 : B)) • x = 0 := by
      rw [show (a.1, (0 : B)) = a * e by simp [e, Prod.mul_def], mul_smul, he, smul_zero]
    have ha : (a.1, (0 : B)) + ((0 : ℚ), a.2) = a := by simp
    calc
      ((0 : ℚ), a.2) • x = ((a.1, (0 : B)) + ((0 : ℚ), a.2)) • x := by
        rw [add_smul, hz, zero_add]
      _ = a • x := by rw [ha]
  letI : SMul B M := ⟨fun r x ↦ ((0 : ℚ), r) • x⟩
  letI : Module B M := sndSurj.moduleLeft (algebraMap A B) compat
  letI : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul compat
  obtain ⟨v, hv⟩ := generated B n M (by rw [← Module.length_eq_of_surjective (M := M) sndSurj, hl])
  have hf : Function.Surjective (Fintype.linearCombination B v) :=
    LinearMap.range_eq_top.mp (by rw [Fintype.range_linearCombination, hv])
  exact ⟨(Fintype.linearCombination B v).restrictScalars A, hf⟩

end OMA.P_mo_397869

open OMA.P_mo_397869

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397869.main) := by
  classical
  intro h
  letI := artinian
  have hs := h A A family
  apply hs.not_finite
  apply (Set.finite_le_nat 1).subset
  intro n hn
  by_contra! hn'
  have hnlt : 1 < n := Nat.lt_of_not_ge hn'
  obtain ⟨M, _, _, hl, hm, hne⟩ := hn
  choose f hf using fun i ↦ cover n hnlt (M i) (hm i) (hl i)
  let K (i : ℕ) := LinearMap.ker (f i)
  letI : Finite (Submodule A (Fin n → B)) := Finite.of_injective
    (fun p ↦ (p : Set (Fin n → B))) SetLike.coe_injective
  apply not_injective_infinite_finite K
  intro i j hij
  by_contra hneq
  exact (hne i j hneq).false
    (((f i).quotKerEquivOfSurjective (hf i)).symm.trans
      ((Submodule.quotEquivOfEq _ _ hij).trans ((f j).quotKerEquivOfSurjective (hf j))))
