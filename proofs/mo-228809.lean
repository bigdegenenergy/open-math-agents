import OMAStatements.S_mo_228809
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

open OMA.S_mo_228809
open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_228809.main := by
  intro F E _ _ _ _ fk φk lam C₁ C₂ h₁ h₂ hlam
  let a (f : F) (φ : E) (k : ℕ) : ℝ := lam k * fk k f * φk k φ
  let D (f : F) (φ : E) : ℝ := C₁ * C₂ * (‖f‖ * ‖φ‖)
  have hnorm (f : F) (φ : E) (k : ℕ) : ‖a f φ k‖ ≤ |lam k| * D f φ := by
    have hf : ‖fk k f‖ ≤ C₁ * ‖f‖ :=
      (ContinuousLinearMap.le_opNorm (fk k) f).trans
        (mul_le_mul_of_nonneg_right (h₁ k) (norm_nonneg f))
    have hφ : ‖φk k φ‖ ≤ C₂ * ‖φ‖ :=
      (ContinuousLinearMap.le_opNorm (φk k) φ).trans
        (mul_le_mul_of_nonneg_right (h₂ k) (norm_nonneg φ))
    calc
      ‖a f φ k‖ = |lam k| * (‖fk k f‖ * ‖φk k φ‖) := by
        dsimp [a]
        rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ |lam k| * ((C₁ * ‖f‖) * (C₂ * ‖φ‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hf hφ (norm_nonneg _) ((norm_nonneg _).trans hf)) (abs_nonneg _)
      _ = |lam k| * D f φ := by dsimp [D]; ring
  have hs (f : F) (φ : E) : Summable (a f φ) :=
    Summable.of_norm_bounded (hlam.mul_right (D f φ)) (hnorm f φ)
  let B : F →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun f =>
        { toFun := fun φ => ∑' k, a f φ k
          map_add' := by
            intro u v
            change (∑' k, a f (u + v) k) = (∑' k, a f u k) + (∑' k, a f v k)
            rw [← (hs f u).tsum_add (hs f v)]
            apply tsum_congr
            intro k
            simp only [a, map_add, mul_add]
          map_smul' := by
            intro c φ
            change (∑' k, a f (c • φ) k) = c * (∑' k, a f φ k)
            rw [← tsum_mul_left]
            apply tsum_congr
            intro k
            simp only [a, map_smul, smul_eq_mul]
            ring }
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro φ
        change (∑' k, a (u + v) φ k) = (∑' k, a u φ k) + (∑' k, a v φ k)
        rw [← (hs u φ).tsum_add (hs v φ)]
        apply tsum_congr
        intro k
        simp only [a, map_add, mul_add, add_mul]
      map_smul' := by
        intro c f
        apply LinearMap.ext
        intro φ
        change (∑' k, a (c • f) φ k) = c * (∑' k, a f φ k)
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        simp only [a, map_smul, smul_eq_mul]
        ring }
  let K := TensorProduct.lift B
  have hK (f : F) (φ : E) : K (f ⊗ₜ φ) = ∑' k, a f φ k :=
    TensorProduct.lift.tmul _ _
  have hbound (f : F) (φ : E) :
      |K (f ⊗ₜ φ)| ≤ ((∑' k, |lam k|) * C₁ * C₂) * (‖f‖ * ‖φ‖) := by
    rw [hK, ← Real.norm_eq_abs]
    calc
      ‖∑' k, a f φ k‖ ≤ ∑' k, |lam k| * D f φ :=
        tsum_of_norm_bounded (hlam.mul_right (D f φ)).hasSum (hnorm f φ)
      _ = _ := by rw [tsum_mul_right]; dsimp [D]; ring
  refine ⟨K, fun f φ => ⟨hs f φ, hK f φ⟩, ?_⟩
  intro n f φ
  rw [map_sum]
  calc
    |∑ i, K (f i ⊗ₜ φ i)| ≤ ∑ i, |K (f i ⊗ₜ φ i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((∑' k, |lam k|) * C₁ * C₂) * (‖f i‖ * ‖φ i‖) :=
      Finset.sum_le_sum fun i _ => hbound (f i) (φ i)
    _ = _ := by rw [Finset.mul_sum]
