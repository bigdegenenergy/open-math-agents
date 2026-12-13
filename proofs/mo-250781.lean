import OMAStatements.S_mo_250781
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_250781

theorem OMA.solution : type_of% @OMA.S_mo_250781.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ Obj Hom idHom compHom revHom tens unitObj revObj cylEval
    intro ZObj _ _ ZUnit ZTens ZHom hFunctor hInvariant
    have bij : ∀ {X Y}, ∀ f : Hom X Y, Function.Bijective (ZHom f) := by
      intro X Y f
      have left : Function.LeftInverse (ZHom (revHom f)) (ZHom f) := by
        have h := hInvariant.1 f
        rw [hFunctor.2, hFunctor.1] at h
        intro x
        exact LinearMap.congr_fun h x
      have right : Function.RightInverse (ZHom (revHom f)) (ZHom f) := by
        have h := hInvariant.2 f
        rw [hFunctor.2, hFunctor.1] at h
        intro y
        exact LinearMap.congr_fun h y
      exact ⟨left.injective, right.surjective⟩
    refine ⟨@bij, ?_, ?_, ?_⟩
    · intro X
      let e := (ZTens X (revObj X)).symm.trans
        ((LinearEquiv.ofBijective (ZHom (cylEval X)) (bij (cylEval X))).trans ZUnit)
      have h := e.finrank_eq
      rw [Module.finrank_tensorProduct, Module.finrank_self] at h
      exact Nat.dvd_one.mp ⟨_, h.symm⟩
    · intro X ⟨f⟩
      exact ⟨(LinearEquiv.ofBijective (ZHom f) (bij f)).symm.trans ZUnit⟩
    · let p := partitionScalar k Hom unitObj ZObj ZUnit ZHom
      have hId : p (idHom unitObj) = 1 := by
        simp [p, partitionScalar, hFunctor.1]
      have hMul (u v : Hom unitObj unitObj) : p (compHom u v) = p u * p v := by
        have hu : ZHom u (ZUnit.symm 1) = p u • ZUnit.symm 1 := by
          apply ZUnit.injective
          simp [p, partitionScalar, smul_eq_mul]
        change ZUnit (ZHom (compHom u v) (ZUnit.symm 1)) = p u * p v
        have hComp : ZHom (compHom u v) = (ZHom v).comp (ZHom u) := hFunctor.2 u v
        rw [hComp, LinearMap.comp_apply, hu, map_smul, map_smul] <;> rfl
      refine ⟨hId, hMul, ?_⟩
      intro w
      have hRev : p (revHom w) * p w = 1 := by
        rw [← hMul]
        change ZUnit (ZHom (compHom (revHom w) w) (ZUnit.symm 1)) = 1
        have hComp : ZHom (compHom (revHom w) w) = ZHom (idHom unitObj) :=
          hInvariant.2 w
        rw [hComp]
        exact hId
      refine ⟨isUnit_iff_ne_zero.mpr ?_, hRev⟩
      intro hz
      change p w = 0 at hz
      rw [hz, mul_zero] at hRev
      exact zero_ne_one hRev
  · intro k A _ _ _ ε h
    have hA (a : A) : algebraMap k A (ε a) = a := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact h.1 a
    have hk (c : k) : ε (algebraMap k A c) = c := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h.2, smul_eq_mul, mul_one]
    refine ⟨?_, ?_, hA, hk⟩
    · intro a ha
      have hz : ε a = 0 := by simpa using ha 1
      simpa [hz] using (hA a).symm
    · exact ⟨AlgEquiv.ofBijective (Algebra.ofId k A)
        ⟨(show Function.LeftInverse ε (algebraMap k A) from hk).injective,
          (show Function.RightInverse ε (algebraMap k A) from hA).surjective⟩⟩
  · intro k _ _
    constructor
    · rintro ⟨x, y⟩ h
      have hx := h (1, 0)
      have hy := h (0, 1)
      change x * 1 + y * 0 = 0 at hx
      change x * 0 + y * 1 = 0 at hy
      simp at hx hy
      simp [hx, hy]
    · rintro ⟨ε, h⟩
      have hx := congrArg Prod.fst (h.1 (1, 0))
      have hy := congrArg Prod.snd (h.1 (1, 0))
      change ε (1, 0) * 1 = 1 at hx
      change ε (1, 0) * 1 = 0 at hy
      exact one_ne_zero (hx.symm.trans hy)
  · intro k _
    constructor
    · intro a h
      simpa using h 1
    · exact ⟨fun a => mul_one a, rfl⟩
