import OMAStatements.S_mo_216030

open OMA.S_mo_216030

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N hα
  classical
  let G := (ZMod α)ˣ
  let S := smallResidueUnits α N
  have cancel₁ (a c : G) : (a * (a⁻¹ * c⁻¹))⁻¹ = c :=
    (congrArg Inv.inv (mul_inv_cancel_left a c⁻¹)).trans (inv_inv c)
  let e₁ : {ab : G × G // (ab.1 * ab.2)⁻¹ ∈ S} ≃ G × ↥S :=
    { toFun := fun ab => (ab.val.1, ⟨(ab.val.1 * ab.val.2)⁻¹, ab.property⟩)
      invFun := fun ac => ⟨(ac.1, ac.1⁻¹ * ac.2.val⁻¹), by
        change (ac.1 * (ac.1⁻¹ * ac.2.val⁻¹))⁻¹ ∈ S
        exact Eq.mpr (congrArg (· ∈ S) (cancel₁ ac.1 ac.2.val)) ac.2.property⟩
      left_inv := by
        intro ab
        apply Subtype.ext
        change (ab.val.1, ab.val.1⁻¹ * ((ab.val.1 * ab.val.2)⁻¹)⁻¹) = ab.val
        rw [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
      right_inv := by
        intro ac
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (ac.1 * (ac.1⁻¹ * ac.2.val⁻¹))⁻¹ = ac.2.val
          exact cancel₁ ac.1 ac.2.val }
  let e₂ : {ab : G × G // ab.1⁻¹ * ab.2 ∈ S} ≃ G × ↥S :=
    { toFun := fun ab => (ab.val.1, ⟨ab.val.1⁻¹ * ab.val.2, ab.property⟩)
      invFun := fun ac => ⟨(ac.1, ac.1 * ac.2.val), by
        change ac.1⁻¹ * (ac.1 * ac.2.val) ∈ S
        exact Eq.mpr (congrArg (· ∈ S) (inv_mul_cancel_left ac.1 ac.2.val)) ac.2.property⟩
      left_inv := by
        intro ab
        apply Subtype.ext
        exact Prod.ext rfl (mul_inv_cancel_left ab.val.1 ab.val.2)
      right_inv := by
        intro ac
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change ac.1⁻¹ * (ac.1 * ac.2.val) = ac.2.val
          exact inv_mul_cancel_left ac.1 ac.2.val }
  have hcard : Fintype.card (G × ↥S) = Fintype.card G * S.card := by
    rw [Fintype.card_prod, Fintype.card_coe]
  exact ⟨(Fintype.card_congr e₁).trans hcard, (Fintype.card_congr e₂).trans hcard⟩
