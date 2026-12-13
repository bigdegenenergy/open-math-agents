import OMAStatements.S_mo_252945
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open OMA.S_mo_252945 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_252945.main := by
  intro H _ _ _ _ P _ h
  let m : H := ∫ x, x ∂P
  dsimp only
  change (∀ p : H, (∫ x, ‖p - x‖ ^ 2 ∂P) =
      (∫ x, ‖x - m‖ ^ 2 ∂P) + ‖p - m‖ ^ 2) ∧
    (∀ p : H, (∀ q : H, (∫ x, ‖p - x‖ ^ 2 ∂P) ≤
      ∫ x, ‖q - x‖ ^ 2 ∂P) ↔ p = m)
  have hLp : MemLp (fun x : H => x - m) 2 P := h.sub (memLp_const m)
  have hId : Integrable (fun x : H => x) P := h.integrable (by norm_num)
  have hCenter : Integrable (fun x : H => x - m) P :=
    hId.sub (integrable_const m)
  have hMean : (∫ x, x - m ∂P) = 0 := by
    rw [integral_sub hId (integrable_const m)]
    simp [integral_const, ← show m = (∫ x, x ∂P) from rfl]
  have hSq : Integrable (fun x : H => ‖x - m‖ ^ 2) P := hLp.norm.integrable_sq
  have hBias (p : H) : (∫ x, ‖p - x‖ ^ 2 ∂P) =
      (∫ x, ‖x - m‖ ^ 2 ∂P) + ‖p - m‖ ^ 2 := by
    let L := innerSL ℝ (p - m)
    have hL : Integrable (fun x : H => L (x - m)) P :=
      L.integrable_comp hCenter
    have hZero : (∫ x, L (x - m) ∂P) = 0 := by
      rw [L.integral_comp_comm hCenter, hMean, map_zero]
    calc
      (∫ x, ‖p - x‖ ^ 2 ∂P) =
          ∫ x : H, (‖p - m‖ ^ 2 - 2 * L (x - m)) + ‖x - m‖ ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [show p - x = (p - m) - (x - m) by abel, norm_sub_sq_real]
        rfl
      _ = (∫ _ : H, ‖p - m‖ ^ 2 ∂P) -
          2 * (∫ x, L (x - m) ∂P) + (∫ x, ‖x - m‖ ^ 2 ∂P) := by
        have hDiff : Integrable (fun x : H => ‖p - m‖ ^ 2 - 2 * L (x - m)) P :=
          (integrable_const (‖p - m‖ ^ 2)).sub (hL.const_mul 2)
        rw [integral_add hDiff hSq,
          integral_sub (integrable_const (‖p - m‖ ^ 2)) (hL.const_mul 2),
          integral_const_mul]
      _ = (∫ x, ‖x - m‖ ^ 2 ∂P) + ‖p - m‖ ^ 2 := by
        rw [hZero]
        simp [integral_const, add_comm]
  refine ⟨hBias, fun p => ⟨?_, ?_⟩⟩
  · intro hp
    have hle := hp m
    rw [hBias p, hBias m, sub_self, norm_zero, zero_pow (by decide), add_zero] at hle
    have hz : ‖p - m‖ = 0 := by nlinarith [sq_nonneg ‖p - m‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · rintro rfl q
    rw [hBias m, hBias q, sub_self, norm_zero, zero_pow (by decide), add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
