import OMAStatements.S_mo_135107

open OMA.S_mo_135107

theorem OMA.solution : type_of% @OMA.S_mo_135107.main := by
  classical
  intro A E Γ _ _ _ i π hi hexact _ s hs
  have hkernel (a : A) : π (i a) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← hexact]
    exact MonoidHom.mem_range.mpr ⟨a, rfl⟩
  have hpreimage (x : E) (hx : π x = 1) : ∃ a, i a = x := by
    apply MonoidHom.mem_range.mp
    rw [hexact]
    exact MonoidHom.mem_ker.mpr hx
  have hconj (γ : Γ) (a : A) : ∃ b, i b = s γ * i a * (s γ)⁻¹ := by
    apply hpreimage
    simp [hs, hkernel]
  choose f hf using hconj
  have f_one (a : A) : f 1 a = a := by
    apply hi
    rw [hf]
    simp
  have f_comp (γ δ : Γ) (a : A) : f (γ * δ) a = f γ (f δ a) := by
    apply hi
    simp only [hf, map_mul]
    group
  let φ : Γ →* MulAut A :=
    { toFun := fun γ =>
        { toFun := f γ
          invFun := f γ⁻¹
          left_inv := fun a => by rw [← f_comp, inv_mul_cancel, f_one]
          right_inv := fun a => by rw [← f_comp, mul_inv_cancel, f_one]
          map_mul' := fun a b => by
            apply hi
            simp only [hf, map_mul]
            group }
      map_one' := by
        ext a
        exact f_one a
      map_mul' := fun γ δ => by
        ext a
        exact f_comp γ δ a }
  have hφ (γ : Γ) (a : A) : i (φ γ a) = s γ * i a * (s γ)⁻¹ := hf γ a
  let F : A ⋊[φ] Γ →* E := SemidirectProduct.lift i s (fun γ => by
    ext a
    exact hφ γ a)
  have hF (x : A ⋊[φ] Γ) : F x = i x.left * s x.right := rfl
  have hright (x : A ⋊[φ] Γ) : π (F x) = x.right := by
    simp [hF, hkernel, hs]
  have hbij : Function.Bijective F := by
    constructor
    · intro x y h
      have hr : x.right = y.right := by rw [← hright x, ← hright y, h]
      have hl : x.left = y.left := by
        apply hi
        rw [hF, hF, hr] at h
        exact mul_right_cancel h
      cases x
      cases y
      cases hr
      cases hl
      rfl
    · intro x
      obtain ⟨a, ha⟩ := hpreimage (x * (s (π x))⁻¹) (by simp [hs])
      refine ⟨⟨a, π x⟩, ?_⟩
      change i a * s (π x) = x
      rw [ha, mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨φ, hφ, MulEquiv.ofBijective F hbij, fun _ _ => rfl⟩
