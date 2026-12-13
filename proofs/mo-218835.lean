import OMAStatements.S_mo_218835
import Mathlib.Algebra.Polynomial.Div

open OMA.S_mo_218835

namespace OMA.P_mo_218835

open MvPolynomial IsLocalization

instance smoothPolynomial (A J : Type) [CommRing A] [Finite J] :
    Algebra.Smooth A (MvPolynomial J A) := ⟨inferInstance, inferInstance⟩

noncomputable def chart {A J : Type} [CommRing A] (i : J) (s : Set J) :
    let P := MvPolynomial J A
    let L := Localization.Away (X i : P)
    let d := fun j => algebraMap P L (X j) * Away.invSelf (X i : P)
    Algebra.adjoin P (d '' s) ≃ₐ[A] P := by
  classical
  intro P L d
  let U := Algebra.adjoin P (d '' s)
  let m := IsScalarTower.toAlgHom A P L
  let p := fun j => j ∈ s ∧ j ≠ i
  let f : P →ₐ[A] L := aeval fun j => if p j then d j else m (X j)
  let g : P →ₐ[A] P := aeval fun j => if p j then X j * X i else X j
  have fX (j : J) : f (X j) = if p j then d j else m (X j) := aeval_X _ j
  have gX (j : J) : g (X j) = if p j then X j * X i else X j := aeval_X _ j
  have hi : ¬ p i := fun h => h.2 rfl
  have di : d i = 1 := Away.mul_invSelf _
  have unit : IsUnit (m (X i)) := Away.algebraMap_isUnit (S := L) (X i : P)
  have hd (j) : d j * m (X i) = m (X j) := by
    change (m (X j) * Away.invSelf (X i : P)) * m (X i) = m (X j)
    rw [mul_assoc, mul_comm (Away.invSelf _)]
    change m (X j) * (algebraMap P L (X i) * Away.invSelf (X i : P)) = m (X j)
    rw [Away.mul_invSelf, mul_one]
  have fg : f.comp g = m := by
    apply MvPolynomial.algHom_ext
    intro j
    change f (g (X j)) = m (X j)
    by_cases hj : p j
    · rw [gX, if_pos hj, map_mul, fX, if_pos hj, fX, if_neg hi, hd]
    · rw [gX, if_neg hj, fX, if_neg hj]
  have hgi : IsUnit ((m.comp g) (X i)) := by
    change IsUnit (m (g (X i)))
    rw [gX, if_neg hi]
    exact unit
  let l : L →ₐ[A] L := Away.liftAlgHom (X i : P) hgi
  have hl (a : P) : l (m a) = m (g a) := Away.lift_eq _ hgi a
  have li : l (m (X i)) = m (X i) := by rw [hl, gX, if_neg hi]
  have lf : l.comp f = m := by
    apply MvPolynomial.algHom_ext
    intro j
    change l (f (X j)) = m (X j)
    by_cases hj : p j
    · rw [fX, if_pos hj]
      apply unit.mul_right_cancel
      have h := congrArg l (hd j)
      rw [map_mul, li, hl, gX, if_pos hj] at h
      exact h.trans (m.map_mul _ _)
    · rw [fX, if_neg hj, hl, gX, if_neg hj]
  have hm : Function.Injective m := by
    change Function.Injective (algebraMap P L)
    exact IsLocalization.injective (M := Submonoid.powers (X i : P)) L
      (Submonoid.powers_le.mpr (isRegular_X (R := A) (n := i)).mem_nonZeroDivisors)
  have hf : Function.Injective f := by
    intro a b hab
    apply hm
    exact (AlgHom.congr_fun lf a).symm.trans ((congrArg l hab).trans (AlgHom.congr_fun lf b))
  have hr : f.range = U.restrictScalars A := by
    apply le_antisymm
    · rw [aeval_range, Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      by_cases hj : p j
      · change (if p j then d j else m (X j)) ∈ U
        rw [if_pos hj]
        exact Algebra.subset_adjoin ⟨j, hj.1, rfl⟩
      · change (if p j then d j else m (X j)) ∈ U
        rw [if_neg hj]
        exact U.algebraMap_mem (X j)
    · intro a ha
      change a ∈ U at ha
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨j, hj, rfl⟩ := ha
        by_cases hji : j = i
        · subst j
          rw [di]
          exact f.range.one_mem
        · exact ⟨X j, (aeval_X _ j).trans (if_pos (show p j from ⟨hj, hji⟩))⟩
      | algebraMap a => exact ⟨g a, AlgHom.congr_fun fg a⟩
      | add _ _ _ _ ha hb => exact f.range.add_mem ha hb
      | mul _ _ _ _ ha hb => exact f.range.mul_mem ha hb
  exact ((AlgEquiv.ofInjective f hf).trans (Subalgebra.equivOfEq _ _ hr)).symm

end OMA.P_mo_218835

open OMA.P_mo_218835 MvPolynomial IsLocalization

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_218835.main := by
  classical
  constructor
  · intro R _ _ B S π σ L U πt
    have e : U ≃ₐ[R] S := by
      have h := chart (A := R) (1 : Fin 3) {2}
      dsimp only at h
      rw [Set.image_singleton] at h
      exact h
    letI : Algebra.Smooth R B := smoothPolynomial R (Fin 1)
    letI : Algebra.Smooth R S := smoothPolynomial R (Fin 3)
    have hp (j : Fin 1) : π (X j) = X (0 : Fin 3) * (1 - X (1 : Fin 3)) + X (2 : Fin 3) ^ 2 :=
      aeval_X _ j
    refine ⟨inferInstance, inferInstance, ?_, Algebra.Smooth.of_equiv e.symm, ?_⟩
    · apply MvPolynomial.algHom_ext
      intro j
      have hσ (k : Fin 3) : σ (X k) = if k = 0 then (X (0 : Fin 1) : B) else 0 :=
        aeval_X _ k
      change σ (π (X j)) = X j
      have h1 : (1 : Fin 3) ≠ 0 := by decide
      have h2 : (2 : Fin 3) ≠ 0 := by decide
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hp, hj]
      simp only [map_add, map_mul, map_sub, map_one, map_pow, hσ, if_pos rfl,
        if_neg h1, if_neg h2, if_true, sub_zero, mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    · let I : Ideal (Polynomial R) := Ideal.span {Polynomial.X ^ 3}
      let T := Polynomial R ⧸ I
      let t : T := Ideal.Quotient.mk I Polynomial.X
      have h3 : t ^ 3 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      have h2 : t ^ 2 ≠ 0 := by
        intro hz
        rw [← map_pow] at hz
        have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
        change Polynomial.X ^ 2 ∈ Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial R)) at hm
        have h := Polynomial.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hm)
        exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using h 2 (by decide))
      let K : Ideal T := Ideal.span {t ^ 2}
      let Q := T ⧸ K
      let q : T →+* Q := Ideal.Quotient.mk K
      have hq : q t ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      have hK : IsNilpotent K := ⟨2, by
        dsimp [K]
        rw [Ideal.span_singleton_pow, ← pow_mul]
        norm_num
        rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, h3, zero_mul]⟩
      let a : S →ₐ[R] Q := aeval ![q t, 1 - q t, 0]
      have ha (j : Fin 3) : a (X j) = (![q t, 1 - q t, 0] : Fin 3 → Q) j :=
        aeval_X _ j
      have hu : IsUnit (a (X (1 : Fin 3))) := by
        rw [ha]
        exact IsNilpotent.isUnit_one_sub (⟨2, hq⟩ : IsNilpotent (q t))
      let l : L →ₐ[R] Q :=
        Away.liftAlgHom (A := R) (R := S) (S := L) (P := Q) (f := a) (X (1 : Fin 3) : S) hu
      let v : U →ₐ[R] Q := l.comp ((Subalgebra.val U).restrictScalars R)
      have hv (c : S) : v (algebraMap S U c) = a c := by
        change l (algebraMap S L c) = a c
        simp only [l, Away.liftAlgHom_apply, Away.lift_eq]
        rfl
      let b : B →ₐ[R] T := aeval fun _ => 0
      have hb0 (j : Fin 1) : b (X j) = 0 := aeval_X _ j
      letI : Algebra B T := b.toRingHom.toAlgebra
      letI : Algebra B U := πt.toRingHom.toAlgebra
      have hb : v.comp πt = (Ideal.Quotient.mkₐ R K).comp b := by
        apply MvPolynomial.algHom_ext
        intro j
        change v (algebraMap S U (π (X j))) = q (b (X j))
        rw [hv, hp, hb0, map_zero, map_add, map_mul, map_sub, map_one, map_pow, ha, ha, ha]
        change q t * (1 - (1 - q t)) + (0 : Q) ^ 2 = 0
        calc
          _ = q t ^ 2 := by ring
          _ = 0 := hq
      let w : U →ₐ[B] Q := { v.toRingHom with commutes' := fun j => AlgHom.congr_fun hb j }
      intro hs
      letI : Algebra.Smooth B U := hs
      obtain ⟨F, hF⟩ := Algebra.FormallySmooth.exists_lift K hK w
      let x := algebraMap S U (X (0 : Fin 3))
      let y := 1 - algebraMap S U (X (1 : Fin 3))
      let z := algebraMap S U (X (2 : Fin 3))
      have hx : q (F x) = q t := by
        change (Ideal.Quotient.mkₐ B K).comp F x = _
        rw [hF]
        change v (algebraMap S U (X (0 : Fin 3))) = _
        rw [hv, ha]
        rfl
      have hy : q (F y) = q t := by
        change (Ideal.Quotient.mkₐ B K).comp F y = _
        rw [hF]
        change v (1 - algebraMap S U (X (1 : Fin 3))) = _
        rw [map_sub, map_one, hv, ha]
        change 1 - (1 - q t) = q t
        ring
      have hz : q (F z) = 0 := by
        change (Ideal.Quotient.mkₐ B K).comp F z = _
        rw [hF]
        change v (algebraMap S U (X (2 : Fin 3))) = _
        rw [hv, ha]
        rfl
      have hrel : F x * F y + F z ^ 2 = 0 := by
        have h := F.commutes (X (0 : Fin 1))
        change F (algebraMap S U (π (X (0 : Fin 1)))) = b (X (0 : Fin 1)) at h
        rw [hp, hb0] at h
        simpa only [map_add, map_mul, map_sub, map_one, map_pow, x, y, z] using h
      have err (u v : T) (h : q u = q v) : ∃ c, u = v + t ^ 2 * c := by
        have h' : q (u - v) = 0 := by simp [h]
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h')
        exact ⟨c, by linear_combination hc⟩
      obtain ⟨c, hc⟩ := err _ _ hx
      obtain ⟨d, hd⟩ := err _ _ hy
      obtain ⟨k, hk⟩ := err (F z) 0 (by simpa using hz)
      rw [hc, hd, hk] at hrel
      exact h2 (by linear_combination hrel - (c + d + t * (c * d + k ^ 2)) * h3)
  · intro R A _ _ _ _ r i P L U
    have e : U ≃ₐ[A] P := by
      have h := chart (A := A) i Set.univ
      dsimp only at h
      rw [Set.image_univ] at h
      exact h
    letI : Algebra.Smooth A P := smoothPolynomial A (Fin r)
    letI : Algebra.Smooth A U := Algebra.Smooth.of_equiv e.symm
    letI : Algebra.Smooth R U := Algebra.Smooth.comp R A U
    refine ⟨⟨e⟩, inferInstance, inferInstance, ?_⟩
    intro D _ _ _
    letI : Algebra.Smooth U (TensorProduct P U D) := Algebra.Smooth.baseChange P D U
    exact ⟨Algebra.Smooth.comp A U _, Algebra.Smooth.comp R U _⟩
