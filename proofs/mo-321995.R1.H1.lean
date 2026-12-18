import OMAReductions.R_mo_321995_R1

-- Credit: @bigdegenenergy

open CategoryTheory
open scoped NNReal ENNReal
open OMA.S_mo_321995 (CoresBound cx)

private lemma injective_cx_zero (B : Type) [Ring B] (M : ModuleCat.{0} B)
    (hM : Module.Injective B M) : cx B M = 0 := by
  let Z := ModuleCat.of B PUnit
  let I : ℕ → ModuleCat.{0} B
    | 0 => M
    | _ + 1 => Z
  let hZS : Subsingleton Z := inferInstanceAs (Subsingleton PUnit)
  have hZ : Module.Injective B Z := by
    constructor
    intro X Y _ _ _ _ f hf g
    exact ⟨0, fun _ => Subsingleton.elim _ _⟩
  have hBound : CoresBound B M 0 := by
    refine ⟨I, fun _ => 0, 𝟙 M, ?_, ?_, ?_, ?_, 0, 1, le_rfl, ?_⟩
    · change Function.Injective (LinearMap.id : M →ₗ[B] M)
      exact fun _ _ h => h
    · change LinearMap.range (LinearMap.id : M →ₗ[B] M) =
        LinearMap.ker (0 : M →ₗ[B] Z)
      simp
    · intro i
      change LinearMap.range (0 : I i →ₗ[B] Z) = LinearMap.ker (0 : Z →ₗ[B] Z)
      ext z
      rw [show z = 0 from Subsingleton.elim _ _]
      simp
    · intro i
      cases i with
      | zero => exact hM
      | succ i => exact hZ
    · intro i hi
      cases i with
      | zero => omega
      | succ i =>
        have hz : Module.length B (I (i + 1)) = 0 :=
          (Module.length_eq_zero : Module.length B Z = 0)
        simp [hz]
  apply le_antisymm _ bot_le
  unfold cx
  calc
    (⨅ (t : ℝ≥0) (_ : CoresBound B M t), (t : ℝ≥0∞)) ≤
        ⨅ (_ : CoresBound B M 0), ((0 : ℝ≥0) : ℝ≥0∞) := iInf_le _ 0
    _ ≤ 0 := by simpa using (iInf_le (fun _ : CoresBound B M 0 => (0 : ℝ≥0∞)) hBound)

theorem OMA.solution : OMA.R_mo_321995_R1.H1 := by
  intro K A _ _ _ _ h
  exact ⟨injective_cx_zero A (ModuleCat.of A A) h.1,
    injective_cx_zero Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) h.2⟩
