import OMAStatements.S_mo_136963

open MeasureTheory Filter
open OMA.S_mo_136963

namespace OMA.P_mo_136963

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}

theorem separatedTest_ae (φ : TimeTest T) (v : V) :
    (fun t => separatedTest φ v t) =ᵐ[timeMeasure T] (fun t => φ.toFun t • v) := by
  let hφ : MemLp φ.toFun 2 (timeMeasure T) :=
    φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact
  let scale : ℝ →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ |>.flip v
  change (fun t => scale.compLp (hφ.toLp φ.toFun) t) =ᵐ[timeMeasure T] _
  filter_upwards [scale.coeFn_compLp (hφ.toLp φ.toFun), hφ.coeFn_toLp] with t ht hφt
  rw [ht, hφt]
  rfl

theorem spatial_pairing (A : SpatialOperator V T) (u : TimeSpace V T)
    (φ : TimeTest T) (v : V) :
    A.onTime u (separatedTest φ v) =
      ∫ t, φ.toFun t * A.atTime t (u t) v ∂timeMeasure T := by
  rw [A.pairing]
  apply integral_congr_ae
  filter_upwards [separatedTest_ae φ v] with t ht
  rw [ht, map_smul, smul_eq_mul]

theorem inner_integral (i : V →L[ℝ] H) (u : TimeSpace V T)
    (φ : TimeTest T) (v : V) :
    inner ℝ (∫ t, deriv φ.toFun t • i (u t) ∂timeMeasure T) (i v) =
      ∫ t, deriv φ.toFun t * inner ℝ (i (u t)) (i v) ∂timeMeasure T := by
  have hu : Integrable (fun t => i (u t)) (timeMeasure T) :=
    i.integrable_comp ((Lp.memLp u).integrable (by norm_num))
  have hφ : MemLp (deriv φ.toFun) ⊤ (timeMeasure T) :=
    (φ.smooth.continuous_deriv (by simp)).memLp_top_of_hasCompactSupport
      φ.compact.deriv (timeMeasure T)
  have hsmul : Integrable (fun t => deriv φ.toFun t • i (u t)) (timeMeasure T) :=
    hu.smul_of_top_right hφ
  have hcomm := (innerSLFlip ℝ (i v)).integral_comp_comm hsmul
  change (∫ t, inner ℝ (deriv φ.toFun t • i (u t)) (i v) ∂timeMeasure T) =
    inner ℝ (∫ t, deriv φ.toFun t • i (u t) ∂timeMeasure T) (i v) at hcomm
  simpa only [real_inner_smul_left] using hcomm.symm

end OMA.P_mo_136963

theorem OMA.solution : type_of% @OMA.S_mo_136963.main := by
  intro V H _ _ _ _ _ _ T hT i hi hd A u f u₀ hc
  obtain ⟨heq, htrace⟩ := hc
  refine ⟨⟨f - A.onTime u, ?_, sub_add_cancel _ _⟩, htrace⟩
  intro φ
  apply ContinuousLinearMap.ext
  intro v
  change - inner ℝ (∫ t, deriv φ.toFun t • i (u t) ∂timeMeasure T) (i v) =
    f (separatedTest φ v) - A.onTime u (separatedTest φ v)
  rw [OMA.P_mo_136963.inner_integral, OMA.P_mo_136963.spatial_pairing]
  exact eq_sub_of_add_eq (heq v φ)
