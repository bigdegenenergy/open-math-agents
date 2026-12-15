import OMAStatements.S_mo_283443

open OMA.S_mo_283443
open Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_283443.main := by
  have hPower (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
      κ < ((2 : Cardinal.{0}) ^ κ).ord.cof :=
    Cardinal.lt_cof_ord_power hκ (by simp)
  have hOmega : (ℵ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ := by
    rw [ord_aleph, Ordinal.cof_omega isSuccLimit_omega0, Ordinal.cof_omega0]
  refine ⟨hPower, ⟨hOmega, ?_⟩, ?_⟩
  · intro h
    have hlt := hPower ℵ₀ le_rfl
    rw [h, hOmega] at hlt
    exact (lt_irrefl _ hlt)
  · intro κ hκ
    have hRegular := Cardinal.isRegular_succ hκ
    have hCof : (ℵ_ (succ κ).ord).ord.cof = succ κ := by
      rw [ord_aleph, Ordinal.cof_omega (isSuccLimit_ord hRegular.1), hRegular.cof_ord]
    exact ⟨hCof, hCof.symm ▸ lt_succ κ⟩
