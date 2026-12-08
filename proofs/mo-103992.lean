import OMAStatements.S_mo_103992

open OMA.S_mo_103992
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

private theorem badSquare {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (x : A) (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    ¬ ChartSequence (Ideal.span {x*x}) (fun _ : Fin 1 => x*x) := by
  classical
  let I : Ideal A := Ideal.span {x*x}
  let B := A ⧸ I
  let q : A →+* B := Ideal.Quotient.mk I
  have hq : q x ≠ 0 := by
    intro h
    have hm : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hm
    apply hu
    apply isUnit_iff_dvd_one.mpr
    refine ⟨a, mul_left_cancel₀ hx ?_⟩
    calc
      x * 1 = x := mul_one _
      _ = (x*x)*a := ha
      _ = x*(x*a) := mul_assoc _ _ _
  have hxx : q (x*x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let L : (Fin 1 → B) →ₗ[B] B ⊗[A] KaehlerDifferential ℂ A :=
    (Pi.basisFun B (Fin 1)).constr B (fun _ => 1 ⊗ₜ[A] KaehlerDifferential.D ℂ A (x*x))
  intro h
  have hi : Function.Injective L := h.1
  let v := q x • (Pi.basisFun B (Fin 1)) 0
  have hv : L v = 0 := by
    change L (q x • (Pi.basisFun B (Fin 1)) 0) = 0
    rw [map_smul, show L ((Pi.basisFun B (Fin 1)) 0) =
      (1 : B) ⊗ₜ[A] KaehlerDifferential.D ℂ A (x*x) from
        (Pi.basisFun B (Fin 1)).constr_basis B _ 0]
    rw [Derivation.leibniz, TensorProduct.tmul_add, smul_add]
    have hh : q x • ((1 : B) ⊗ₜ[A] (x • KaehlerDifferential.D ℂ A x)) = 0 := by
      rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      change (x • (q x * 1)) ⊗ₜ[A] KaehlerDifferential.D ℂ A x = 0
      rw [mul_one]
      change (q x * q x) ⊗ₜ[A] KaehlerDifferential.D ℂ A x = 0
      rw [← map_mul, hxx, TensorProduct.zero_tmul]
    rw [hh, add_zero]
  have hz : v = 0 := hi (hv.trans (map_zero L).symm)
  apply hq
  have hz' := congrFun hz (0 : Fin 1)
  simpa [v, Pi.basisFun_apply] using hz'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103992.main) := by
  classical
  intro h
  let R := CommRingCat.of (Polynomial ℂ)
  let P := Spec R
  let p : P ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
  letI : IsIntegral P := inferInstanceAs (IsIntegral (Spec R))
  letI : IsSeparated p := by dsimp [p]; infer_instance
  letI : QuasiCompact p := by dsimp [p]; infer_instance
  letI : LocallyOfFiniteType p := by
    dsimp [p]
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let U : P.affineOpens := ⟨⊤, isAffineOpen_top P⟩
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let x : Γ(P, ⊤) := e Polynomial.X
  have hx : x ≠ 0 := by
    intro hh
    exact Polynomial.X_ne_zero (e.injective (hh.trans (map_zero e).symm))
  have hu : ¬ IsUnit x := by
    intro hh
    exact Polynomial.not_isUnit_X (by simpa [x] using hh.map e.symm)
  let D : Fin 1 → P.IdealSheafData := fun _ =>
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {x*x})
  let f : Fin 1 → Γ(P, U) := fun _ => x*x
  have hf : LocalEquations D U f := by
    intro j
    constructor
    · simp [D, U, f]
    · exact IsSMulRegular.of_ne_zero (mul_ne_zero hx hx)
  have hc : AreEffectiveCartier D := by
    intro y
    exact ⟨U, f, by simp [U], hf⟩
  have hr : IsCompleteIntersection D := by
    intro y hy
    refine ⟨U, f, by simp [U], hf, ?_⟩
    have he : List.ofFn f = [x*x] := by simp [f, List.ofFn_succ]
    rw [he]
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr
      (IsSMulRegular.of_ne_zero (mul_ne_zero hx hx)), ?_⟩
    rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top]
    exact Ne.symm (fun hh => hu ((IsUnit.mul_iff.mp (Ideal.span_singleton_eq_top.mp hh)).1))
  have hi : (⨆ j, D j).ideal U = Ideal.span {x*x} := by
    rw [iSup_unique]
    exact (hf default).1
  have hh := h P p 1 D hc hr U f hf
  letI : Algebra ℂ Γ(P, U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appLE ⊤ U.1
      (by simp)).hom.toAlgebra
  change ChartSequence ((⨆ j, D j).ideal U) f at hh
  rw [hi] at hh
  exact badSquare x hx hu hh
