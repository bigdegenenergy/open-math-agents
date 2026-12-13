import OMAStatements.S_mo_425177
import Mathlib

open OMA.S_mo_425177 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_425177.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ C D _ _ _ _ _ _ F G adj SC SD sC sD hC₁ hC₂ hD₁ hD₂ addD smulD addA smulA
    let L := SC.functor ⋙ G ⋙ SD.inverse
    let e (A : C) : SD.functor.obj (L.obj A) ≅ G.obj (SC.functor.obj A) :=
      SD.counitIso.app _
    let T (A : C) (Y : D) :
        (Y ⟶ SD.functor.obj (L.obj A)) ≃ₗ[k] (F.obj Y ⟶ SC.functor.obj A) :=
      { (e A).homToEquiv.trans (adj.homEquiv Y (SC.functor.obj A)).symm with
        map_add' := fun u v => by
          change (adj.homEquiv Y _).symm ((u + v) ≫ (e A).hom) = _
          rw [addD, addA]
          rfl
        map_smul' := fun c u => by
          change (adj.homEquiv Y _).symm ((c • u) ≫ (e A).hom) = _
          rw [smulD, smulA]
          rfl }
    let E (A : C) (Y : D) : (A ⟶ F.obj Y) ≃ (L.obj A ⟶ Y) :=
      ((sC A (F.obj Y)).trans ((T A Y).dualMap.trans (sD (L.obj A) Y).symm)).toEquiv
    have pair (A : C) (Y : D) (g : A ⟶ F.obj Y) (t : Y ⟶ SD.functor.obj (L.obj A)) :
        sD (L.obj A) Y (E A Y g) t =
          sC A (F.obj Y) g ((adj.homEquiv Y _).symm (t ≫ (e A).hom)) := by
      change sD (L.obj A) Y ((sD (L.obj A) Y).symm
        ((T A Y).dualMap (sC A (F.obj Y) g))) t = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have left {A' A : C} {Y : D} (a : A' ⟶ A) (g : A ⟶ F.obj Y) :
        E A' Y (a ≫ g) = L.map a ≫ E A Y g := by
      apply (sD (L.obj A') Y).injective
      apply LinearMap.ext
      intro t
      rw [pair, hD₁, pair, hC₁]
      have he : SD.functor.map (L.map a) ≫ (e A).hom =
          (e A').hom ≫ G.map (SC.functor.map a) :=
        SD.counitIso.hom.naturality (G.map (SC.functor.map a))
      rw [Category.assoc, he, ← Category.assoc, adj.homEquiv_naturality_right_symm]
    have right {A : C} {Y Y' : D} (b : Y ⟶ Y') (g : A ⟶ F.obj Y) :
        E A Y' (g ≫ F.map b) = E A Y g ≫ b := by
      apply (sD (L.obj A) Y').injective
      apply LinearMap.ext
      intro t
      rw [pair, hD₂, pair, hC₂, Category.assoc,
        adj.homEquiv_naturality_left_symm b (t ≫ (e A).hom)]
    exact ⟨Adjunction.mkOfHomEquiv
      { homEquiv := fun A Y => (E A Y).symm
        homEquiv_naturality_left_symm := left
        homEquiv_naturality_right := by
          intro A Y Y' u b
          apply (E A Y').injective
          exact (E A Y').apply_symm_apply _ |>.trans <| by
            rw [right, Equiv.apply_symm_apply] }⟩
  · intro R _ f hf
    refine ⟨?_, ?_, ?_⟩
    · intro r s h
      exact sub_eq_zero.mp (hf (r - s) (by rw [mul_sub, h, sub_self]))
    · intro M _ _ d dd
      let Φ (n : ℤ) : (M n × M (n + 1)) ≃ₗ[R] (M n × M (n + 1)) :=
        (LinearEquiv.refl R (M n)).prodCongr
          (if n % 2 = 0 then LinearEquiv.neg R else LinearEquiv.refl R _)
      refine ⟨Φ, ?_⟩
      intro n x
      dsimp only
      have parity : (n + 1) % 2 = 0 ↔ n % 2 ≠ 0 := by omega
      by_cases hn : n % 2 = 0
      · have hn' : (n + 1) % 2 ≠ 0 := by omega
        have ha : 2 ∣ n := Int.dvd_iff_emod_eq_zero.mpr hn
        have hb : ¬ 2 ∣ n + 1 := fun h => hn' (Int.dvd_iff_emod_eq_zero.mp h)
        refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
          simp [Φ, hn, hn', ha, hb, dd, sub_eq_add_neg] <;> abel
      · have hn' : (n + 1) % 2 = 0 := parity.mpr hn
        have ha : ¬ 2 ∣ n := fun h => hn (Int.dvd_iff_emod_eq_zero.mp h)
        have hb : 2 ∣ n + 1 := Int.dvd_iff_emod_eq_zero.mpr hn'
        refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
          simp [Φ, hn, hn', ha, hb, dd, sub_eq_add_neg] <;> abel
    · intro M N _ _ _ _ h
      let K := LinearMap.ker (f • (LinearMap.id : M →ₗ[R] M))
      have hk (u : N →ₗ[R] M) (x : N) : u x ∈ K := by
        change f • u x = 0
        rw [← u.map_smul, h, map_zero]
      exact ⟨{
        toFun := fun u => u.codRestrict K (hk u)
        invFun := fun u => K.subtype.comp u
        left_inv := fun u => LinearMap.ext fun x => rfl
        right_inv := fun u => LinearMap.ext fun x => Subtype.ext rfl
        map_add' := fun u v => LinearMap.ext fun x => Subtype.ext rfl
        map_smul' := fun c u => LinearMap.ext fun x => Subtype.ext rfl }⟩
  · intro k _ _
    let p := TrivSqZeroExt.fstHom k k k
    have hp : p DualNumber.eps = 0 := rfl
    have him (x : DualNumber k) :
        p x = 0 ↔ ∃ y : DualNumber k, DualNumber.eps * y = x := by
      constructor
      · intro hx
        refine ⟨TrivSqZeroExt.inl x.snd, TrivSqZeroExt.ext ?_ ?_⟩
        · simpa using (show x.fst = 0 from hx).symm
        · rw [DualNumber.snd_mul]
          simp
      · rintro ⟨y, rfl⟩
        rw [map_mul, hp, zero_mul]
    refine ⟨⟨?_, DualNumber.eps_mul_eps⟩, ?_, ⟨him, ?_⟩, ?_, ?_⟩
    · intro h
      have hs := congrArg (TrivSqZeroExt.snd (R := k) (M := k)) h
      simpa using hs
    · intro x
      rw [← him]
      constructor
      · intro h
        have hs := congrArg (TrivSqZeroExt.snd (R := k) (M := k)) h
        rwa [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
          zero_mul, one_mul, zero_add, TrivSqZeroExt.snd_zero] at hs
      · intro h
        apply TrivSqZeroExt.ext
        · simp
        · change x.fst = 0 at h
          rw [DualNumber.snd_mul]
          simp [h]
    · intro t
      exact ⟨TrivSqZeroExt.inl t, rfl⟩
    · exact ⟨1, by simp [p], by simp [p]⟩
    · exact ⟨fun φ h x => by rw [h, hp, zero_mul], p,
        fun r x => map_mul p r x, by rw [map_one]; exact one_ne_zero⟩
