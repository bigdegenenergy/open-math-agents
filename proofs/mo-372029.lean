import OMAStatements.S_mo_372029
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

open OMA.S_mo_372029

namespace OMA.P_mo_372029

noncomputable def weighted {N : ℕ} (w : Fin N → ℝ) (s : ℝ) (c : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun k => w k ^ s * c k)

lemma weighted_square {x : ℝ} (hx : 0 < x) (s y : ℝ) :
    (x ^ s * y) ^ 2 = x ^ (2 * s) * y ^ 2 := by
  rw [two_mul, Real.rpow_add hx, mul_pow, pow_two (x ^ s)]

lemma norm_weighted {N : ℕ} (w : Fin N → ℝ) (hw : ∀ k, 0 < w k)
    (s : ℝ) (c : Fin N → ℝ) : homSobolevNorm w s c = ‖weighted w s c‖ := by
  calc
    homSobolevNorm w s c = Real.sqrt (‖weighted w s c‖ ^ 2) := by
      rw [homSobolevNorm, EuclideanSpace.real_norm_sq_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      exact (weighted_square (hw k) s (c k)).symm
    _ = _ := Real.sqrt_sq (norm_nonneg _)

end OMA.P_mo_372029

open OMA.P_mo_372029

theorem OMA.solution : type_of% @OMA.S_mo_372029.main := by
  intro N w hw s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    rw [norm_weighted w hw, norm_eq_zero]
    constructor
    · intro h
      funext k
      have hk : w k ^ s * c k = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin N) => v k) h
      exact (mul_eq_zero.mp hk).resolve_left (Real.rpow_pos_of_pos (hw k) s).ne'
    · rintro rfl
      rw [weighted, WithLp.toLp_eq_zero]
      funext k
      exact mul_zero _
  · intro a c
    have h : weighted w s (a • c) = a • weighted w s c := by
      unfold weighted
      rw [← WithLp.toLp_smul]
      congr 1
      funext k
      change w k ^ s * (a * c k) = a * (w k ^ s * c k)
      ring
    simp only [norm_weighted w hw, h, norm_smul, Real.norm_eq_abs]
  · intro c d
    have h : weighted w s (c + d) = weighted w s c + weighted w s d := by
      unfold weighted
      rw [← WithLp.toLp_add]
      congr 1
      funext k
      exact mul_add _ _ _
    simpa only [norm_weighted w hw, h] using norm_add_le (weighted w s c) (weighted w s d)
  · intro s₁ s₂ c
    unfold homSobolevNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun k _ =>
      mul_nonneg (Real.rpow_nonneg (hw k).le _) (sq_nonneg _)))]
    have hmid : 2 * ((s₁ + s₂) / 2) = s₁ + s₂ := by ring
    have hprod (k : Fin N) :
        w k ^ (2 * ((s₁ + s₂) / 2)) * (c k) ^ 2 =
          (w k ^ s₁ * c k) * (w k ^ s₂ * c k) := by
      rw [hmid, Real.rpow_add (hw k)]
      ring
    simpa only [hprod, ← weighted_square (hw _)] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun k => w k ^ s₁ * c k) (fun k => w k ^ s₂ * c k)
