import OMAStatements.S_mo_179257
import Mathlib.Tactic.Linarith

open OMA.S_mo_179257
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_179257.main := by
  intro A _ U
  dsimp only
  have mem_iff (f : BoundedContinuousFunction ℕ A) :
      f ∈ nullSeqIdeal A U ↔
        ∀ ε > 0, ∀ᶠ n in (U : Filter ℕ), ‖f n‖ < ε := by
    change Tendsto (fun n : ℕ => ‖f n‖) (U : Filter ℕ) (nhds (0 : ℝ)) ↔ _
    simp only [Metric.tendsto_nhds, Real.dist_eq, sub_zero,
      abs_of_nonneg (norm_nonneg _)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (mem_iff _).mpr
    intro ε hε
    exact Filter.Eventually.of_forall (fun n => by simpa using hε)
  · intro f hf g hg
    apply (mem_iff _).mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    filter_upwards [(mem_iff f).mp hf (ε / 2) hhalf,
      (mem_iff g).mp hg (ε / 2) hhalf] with n hn hm
    change ‖f n + g n‖ < ε
    exact (norm_add_le _ _).trans_lt (by linarith)
  · intro f hf
    apply (mem_iff _).mpr
    intro ε hε
    filter_upwards [(mem_iff f).mp hf ε hε] with n hn
    change ‖-(f n)‖ < ε
    simpa only [norm_neg] using hn
  · intro g f hf
    have hpos : 0 < ‖g‖ + 1 := by linarith [norm_nonneg g]
    have bound (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in (U : Filter ℕ), ‖g n‖ * ‖f n‖ < ε := by
      filter_upwards [(mem_iff f).mp hf (ε / (‖g‖ + 1)) (div_pos hε hpos)] with n hn
      have hg : ‖g n‖ ≤ ‖g‖ + 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm g n).trans (by linarith)
      calc
        ‖g n‖ * ‖f n‖ ≤ (‖g‖ + 1) * ‖f n‖ :=
          mul_le_mul_of_nonneg_right hg (norm_nonneg _)
        _ = ‖f n‖ * (‖g‖ + 1) := mul_comm _ _
        _ < ε := (lt_div_iff₀ hpos).mp hn
    constructor
    · apply (mem_iff _).mpr
      intro ε hε
      filter_upwards [bound ε hε] with n hn
      change ‖g n * f n‖ < ε
      exact (norm_mul_le _ _).trans_lt hn
    · apply (mem_iff _).mpr
      intro ε hε
      filter_upwards [bound ε hε] with n hn
      change ‖f n * g n‖ < ε
      exact (norm_mul_le _ _).trans_lt (by simpa only [mul_comm] using hn)
  · apply closure_subset_iff_isClosed.mp
    intro f hf
    apply (mem_iff _).mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) hhalf
    filter_upwards [(mem_iff g).mp hg (ε / 2) hhalf] with n hn
    have hdist : dist (f n) (g n) ≤ ε / 2 :=
      (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) n).trans hfg.le
    exact (norm_le_norm_add_const_of_dist_le hdist).trans_lt (by linarith)
