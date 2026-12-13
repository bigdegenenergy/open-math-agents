import OMAStatements.S_mo_278118
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Basis

open OMA.S_mo_278118

theorem OMA.solution : type_of% @OMA.S_mo_278118.main := by
  intro K _ n m hm hmn
  classical
  let z : Fin n := ⟨0, by omega⟩
  let e : Fin n → K := Pi.single z 1
  have he : e z = 1 := by simp [e]
  have contains (W : Submodule K (Fin n → K))
      (hW : ∀ (g : Matrix (Fin n) (Fin n) K), isBorel g →
        ∀ w ∈ W, g.mulVec w ∈ W) (hne : W ≠ ⊥) : e ∈ W := by
    have hw : ∃ w ∈ W, w ≠ (0 : Fin n → K) := by
      by_contra! h
      exact hne (le_antisymm (fun w hw => (Submodule.mem_bot K).mpr (h w hw)) bot_le)
    obtain ⟨w, hw, hwne⟩ := hw
    by_cases h : ∃ j : Fin n, j ≠ z ∧ w j ≠ 0
    · obtain ⟨j, hj, hwj⟩ := h
      have hzj : z < j := by
        apply lt_of_le_of_ne
        · exact Nat.zero_le j.val
        · exact hj.symm
      let g : Matrix (Fin n) (Fin n) K := 1 + Matrix.single z j (w j)⁻¹
      have htri : g.IsUpperTriangular := by
        intro a b hab
        change b < a at hab
        have hs : ¬ (z = a ∧ j = b) := by
          rintro ⟨rfl, rfl⟩
          exact (not_lt_of_ge hzj.le) hab
        simp [g, Matrix.one_apply_ne (ne_of_gt hab), Matrix.single_apply_of_ne _ _ _ _ _ hs]
      have hg : isBorel g := by
        refine ⟨?_, fun a b hab => htri hab⟩
        rw [Matrix.det_of_isUpperTriangular htri]
        have hd (i : Fin n) : g i i = 1 := by
          have hs : ¬ (z = i ∧ j = i) := fun hi => hj (hi.2.trans hi.1.symm)
          simp [g, Matrix.single_apply_of_ne _ _ _ _ _ hs]
        simp [hd]
      have hmul : g.mulVec w = w + e := by
        simp [g, Matrix.add_mulVec, Matrix.single_mulVec_eq, hwj, e]
      have hmem := W.sub_mem (hW g hg w hw) hw
      simpa [hmul, add_comm w e] using hmem
    · push_neg at h
      have hwz : w z ≠ 0 := by
        intro hz
        apply hwne
        funext i
        by_cases hi : i = z
        · simpa [hi] using hz
        · exact h i hi
      have hscale : (w z)⁻¹ • w = e := by
        funext i
        by_cases hi : i = z
        · subst i
          simp [e, hwz]
        · simp [e, Pi.single_apply, hi, Ne.symm hi, h i hi]
      rw [← hscale]
      exact W.smul_mem _ hw
  refine ⟨?_, ?_, ?_⟩
  · intro g hg v hv i hi
    change ∀ j : Fin n, m ≤ j.val → v j = 0 at hv
    change g.mulVec v i = 0
    rw [Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j < i
    · simp [hg.2 i j hj]
    · exact mul_eq_zero_of_right _ (hv j (hi.trans (le_of_not_gt hj)))
  · intro W _ hW hne
    exact contains W hW hne
  · intro W₁ W₂ _ _ hW₁ hW₂ _ hinf
    by_cases h₁ : W₁ = ⊥
    · exact Or.inl h₁
    right
    by_contra h₂
    have hmem : e ∈ W₁ ⊓ W₂ := ⟨contains W₁ hW₁ h₁, contains W₂ hW₂ h₂⟩
    rw [hinf, Submodule.mem_bot] at hmem
    have hz := congrFun hmem z
    rw [he] at hz
    exact one_ne_zero hz
