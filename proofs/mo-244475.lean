import OMAStatements.S_mo_244475

open OMA.S_mo_244475

namespace OMA.P_mo_244475

private theorem lie_symmetric (v w : LieCoordinates) : lieForm v w = lieForm w v := by
  simp only [lieForm, LinearMap.mk₂_apply]
  ring

private theorem lie_nondegenerate : lieForm.Nondegenerate := by
  have left : lieForm.SeparatingLeft := by
    rintro ⟨a, x, y, r, q⟩ h
    have ha := h (0, 0, 0, 0, 1)
    have hx := h (0, 1, 0, 0, 0)
    have hy := h (0, 0, 1, 0, 0)
    have hr := h (0, 0, 0, 1, 0)
    have hq := h (1, 0, 0, 0, 0)
    norm_num [lieForm, LinearMap.mk₂_apply] at ha hx hy hr hq
    have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    have hr' : r = 0 := by linarith
    subst_vars
    rfl
  exact ⟨left, fun v h => left v fun w => (lie_symmetric v w).trans (h w)⟩

private theorem mem_polar (c : Fin 3 → Cycle) (v : LieCoordinates) :
    v ∈ polarSpace c ↔ ∀ i, lieForm (lift (c i)) v = 0 := by
  rw [polarSpace, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h i
    exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h w hw
    have hs : Submodule.span ℝ (Set.range (lift ∘ c)) ≤ LinearMap.ker (lieForm.flip v) :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
    exact hs hw

private theorem contact_iff (c d : Cycle) : contact c d ↔ lieForm (lift c) (lift d) = 0 := by
  simp only [contact, lieForm, LinearMap.mk₂_apply, lift]
  constructor <;> intro h <;> nlinarith only [h]

end OMA.P_mo_244475

open OMA.P_mo_244475

theorem OMA.solution : type_of% @OMA.S_mo_244475.main := by
  intro c
  constructor
  · intro h
    rw [polarSpace, LinearMap.BilinForm.finrank_orthogonal lie_nondegenerate,
      finrank_span_eq_card h]
    simp [LieCoordinates, Module.finrank_prod, Module.finrank_self]
  · ext v
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine ⟨rfl, (contact_iff d d).mp ?_, (mem_polar c (lift d)).mpr ?_⟩
      · simp [contact]
      · exact fun i => (contact_iff (c i) d).mp (hd i)
    · rintro ⟨ha, hq, hp⟩
      rcases v with ⟨a, x, y, r, q⟩
      change a = 1 at ha
      subst a
      have hq' : q = x^2 + y^2 - r^2 := by
        simp only [lieForm, LinearMap.mk₂_apply] at hq
        nlinarith only [hq]
      subst q
      refine ⟨(x, y, r), ?_, rfl⟩
      exact fun i => (contact_iff (c i) (x, y, r)).mpr ((mem_polar c _).mp hp i)
