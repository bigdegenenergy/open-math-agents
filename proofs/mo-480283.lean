import OMAStatements.S_mo_480283

open OMA.S_mo_480283
open CategoryTheory CategoryTheory.Limits ZeroObject

namespace OMA.P_mo_480283

def shear (t : ℝ) : Plane ≃ₗ[ℝ] Plane :=
  (LinearEquiv.refl ℝ ℝ).skewProd (LinearEquiv.refl ℝ ℝ)
    (t • LinearMap.id)

theorem obstruction : Obstruction := by
  refine ⟨shear, ?_, ?_, ?_⟩
  · let d : Plane →ₗ[ℝ] Plane :=
      (0 : Plane →ₗ[ℝ] ℝ).prod (LinearMap.fst ℝ ℝ ℝ)
    have h (t : ℝ) : (shear t).toLinearMap = LinearMap.id + t • d := by
      ext v <;> simp [shear, d, add_comm]
    simp only [h, map_add, map_smul]
    exact continuous_const.add (continuous_id.smul continuous_const)
  · ext v <;> simp [shear]
  · intro W Z _ p q e he hr
    obtain ⟨r, hr⟩ := hr
    obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨h₁, h₂⟩ := hr (1, 0) w
    have h := congrArg (fun x : Plane × W => x.1.2) (he (h₁.trans h₂.symm))
    norm_num [grade, shear] at h

variable {C A : Type*} [Category C] [HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroObject C]
  [HasBinaryBiproducts C] [AddCommGroup A]

noncomputable def leftZero (X : C) : X ≅ (0 : C) ⊞ X :=
  isoZeroBiprod (isZero_zero C)

noncomputable def rightZero (X : C) : X ≅ X ⊞ (0 : C) :=
  isoBiprodZero (isZero_zero C)

noncomputable def switch (X : C) : X ⊞ (0 : C) ≅ (0 : C) ⊞ X :=
  (rightZero X).symm ≪≫ leftZero X

theorem characterization (w : Values C A) :
    TripleLaws w ↔ ∃! k : C → A, SplitAdditive k ∧
      ∀ (P N Q M : C) (f : P ⊞ N ≅ Q ⊞ M), w P N Q M f = k P - k Q := by
  constructor
  · rintro ⟨hi, ha, hc⟩
    have reflZero (P N : C) : w P N P N (Iso.refl _) = 0 := by
      have h := hc P N P N P N (Iso.refl _) (Iso.refl _)
      simp at h
      exact h
    have negZero (X Y : C) (f : (0 : C) ⊞ X ≅ (0 : C) ⊞ Y) :
        w 0 X 0 Y f = 0 := by
      let b := leftZero X ≪≫ f ≪≫ (leftZero Y).symm
      have hb : biprod.mapIso (Iso.refl (0 : C)) b = f := by
        apply Iso.ext
        apply biprod.hom_ext'
        · exact (isZero_zero C).eq_of_src _ _
        · have hy : (biprod.snd : (0 : C) ⊞ Y ⟶ Y) ≫ biprod.inr = 𝟙 _ :=
            (leftZero Y).inv_hom_id
          simp [b, leftZero, hy]
      have hId : biprod.mapIso (Iso.refl (0 : C)) (Iso.refl Y) = Iso.refl _ := by
        apply Iso.ext
        apply biprod.hom_ext' <;>
          simp only [biprod.mapIso_hom, Iso.refl_hom, biprod.inl_map, biprod.inr_map,
            Category.id_comp, Category.comp_id]
      rw [← hb]
      rw [hi 0 X 0 Y 0 Y 0 Y _ (Iso.refl _) (Iso.refl _) b
        (Iso.refl _) (Iso.refl _) (by simp only [hId])]
      exact reflZero _ _
    let k (X : C) := w X 0 0 X (switch X)
    let n (P N : C) := leftZero (P ⊞ N)
    have diff (P N Q M : C) (f : P ⊞ N ≅ Q ⊞ M) :
        w P N Q M f = w P N 0 (P ⊞ N) (n P N) - w Q M 0 (Q ⊞ M) (n Q M) := by
      let g := (n P N).symm ≪≫ f ≪≫ n Q M
      have h₁ := hc P N Q M 0 (Q ⊞ M) f (n Q M)
      have h₂ := hc P N 0 (P ⊞ N) 0 (Q ⊞ M) (n P N) g
      rw [negZero _ _ _, add_zero] at h₂
      have hg : n P N ≪≫ g = f ≪≫ n Q M := by simp [g]
      rw [hg] at h₂
      rw [← h₂] at h₁
      exact eq_sub_of_add_eq h₁
    have transport (P N Q M P' N' Q' M' : C) (f : P ⊞ N ≅ Q ⊞ M)
        (f' : P' ⊞ N' ≅ Q' ⊞ M') (a : P ≅ P') (b : N ≅ N')
        (c : Q ≅ Q') (d : M ≅ M') : w P N Q M f = w P' N' Q' M' f' := by
      let g := (biprod.mapIso a b).symm ≪≫ f ≪≫ biprod.mapIso c d
      rw [hi P N Q M P' N' Q' M' f g a b c d (by
        simp only [g, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc])]
      rw [diff _ _ _ _ g, diff _ _ _ _ f']
    let zz : (0 : C) ⊞ (0 : C) ≅ 0 :=
      (biprod_isZero_iff _ _ |>.2 ⟨isZero_zero C, isZero_zero C⟩).isoZero
    have normalize (P N : C) : w P N 0 (P ⊞ N) (n P N) = k P := by
      have h := ha P 0 0 P 0 N 0 N (switch P) (Iso.refl _)
      rw [reflZero, add_zero] at h
      dsimp only [k]
      rw [← h]
      exact (transport _ _ _ _ _ _ _ _ _ _ (rightZero P).symm
        (leftZero N).symm zz (Iso.refl _)).symm
    have form (P N Q M : C) (f : P ⊞ N ≅ Q ⊞ M) :
        w P N Q M f = k P - k Q := by rw [diff, normalize, normalize]
    refine ⟨k, ⟨⟨?_, ?_⟩, form⟩, ?_⟩
    · intro X Y e
      exact transport _ _ _ _ _ _ _ _ (switch X) (switch Y)
        e (Iso.refl _) (Iso.refl _) e
    · intro X Y
      have h := ha X 0 0 X Y 0 0 Y (switch X) (switch Y)
      dsimp only [k]
      rw [← h]
      exact (transport _ _ _ _ _ _ _ _ _ _ (Iso.refl _) zz zz (Iso.refl _)).symm
    · rintro j ⟨hj, h⟩
      have hjz : j 0 = 0 := by
        have h₁ := hj.1 _ _ zz
        rw [hj.2] at h₁
        exact add_right_cancel (h₁.trans (zero_add _).symm)
      funext X
      have hX := h X 0 0 X (switch X)
      rw [hjz, sub_zero] at hX
      exact hX.symm
  · rintro ⟨k, ⟨⟨hi, ha⟩, h⟩, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro P N Q M P' N' Q' M' f f' a b c d _
      rw [h, h, hi P P' a, hi Q Q' c]
    · intro P N Q M R S T U f g
      simp only [h, ha]
      abel
    · intro P N Q M R S f g
      simp only [h]
      abel

end OMA.P_mo_480283

theorem OMA.solution : type_of% @OMA.S_mo_480283.main := by
  refine ⟨OMA.P_mo_480283.obstruction, ?_⟩
  intros
  exact OMA.P_mo_480283.characterization _
