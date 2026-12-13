import OMAStatements.S_mo_316034
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

open OMA.S_mo_316034

namespace OMA.P_mo_316034

lemma lambda_scale (u v : Fin 3 → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    lambdaLen (a • u) (b • v) = (Real.sqrt a * Real.sqrt b) * lambdaLen u v := by
  have h : lorentz (a • u) (b • v) = (a * b) * lorentz u v := by
    change a * u 0 * (b * v 0) - a * u 1 * (b * v 1) - a * u 2 * (b * v 2) = _
    unfold lorentz
    ring
  rw [lambdaLen, h, Real.sqrt_mul (mul_nonneg ha.le hb.le), Real.sqrt_mul ha.le]
  rfl

lemma gram_det (v : Fin 4 → Fin 3 → ℝ) :
    (Matrix.of fun i j => lorentz (v i) (v j)).det = 0 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i => ![v i 0, -v i 1, -v i 2, 0]
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![fun j => v j 0, fun j => v j 1, fun j => v j 2, fun _ => 0]
  have hB : B.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 3 (fun _ => rfl)
  have hAB : A * B = Matrix.of fun i j => lorentz (v i) (v j) := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change v i 0 * v j 0 + (-v i 1 * v j 1 + (-v i 2 * v j 2 + (0 * 0 + 0))) =
      lorentz (v i) (v j)
    unfold lorentz
    ring
  rw [← hAB, Matrix.det_mul, hB, mul_zero]

set_option maxHeartbeats 2000000 in
lemma det_formula (a b c d e f : ℝ) :
    (!![0, a, b, c; a, 0, d, e; b, d, 0, f; c, e, f, 0] :
      Matrix (Fin 4) (Fin 4) ℝ).det =
    (a * f + c * d - b * e) ^ 2 - 4 * a * f * c * d := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (-1 : ℝ) ^ (0 : ℕ) * 0 * (!![0, d, e; d, 0, f; e, f, 0]).det +
    ((-1 : ℝ) ^ (1 : ℕ) * a * (!![a, d, e; b, 0, f; c, f, 0]).det +
    ((-1 : ℝ) ^ (2 : ℕ) * b * (!![a, 0, e; b, d, f; c, e, 0]).det +
      (-1 : ℝ) ^ (3 : ℕ) * c * (!![a, 0, d; b, d, 0; c, e, f]).det)) = _
  simp [Matrix.det_fin_three]
  <;> ring

lemma lorentz_symm (u v : Fin 3 → ℝ) : lorentz u v = lorentz v u := by
  unfold lorentz
  ring

lemma squared (u v w z : Fin 3 → ℝ)
    (hu : isLightlike u) (hv : isLightlike v) (hw : isLightlike w) (hz : isLightlike z) :
    (lorentz u v * lorentz w z + lorentz u z * lorentz v w - lorentz u w * lorentz v z) ^ 2 =
      4 * lorentz u v * lorentz w z * lorentz u z * lorentz v w := by
  have h := gram_det ![u, v, w, z]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, lorentz u v, lorentz u w, lorentz u z;
       lorentz u v, 0, lorentz v w, lorentz v z;
       lorentz u w, lorentz v w, 0, lorentz w z;
       lorentz u z, lorentz v z, lorentz w z, 0]
  have hM : (Matrix.of fun i j => lorentz (![u, v, w, z] i) (![u, v, w, z] j)) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact hu | exact hv | exact hw | exact hz | apply lorentz_symm
  rw [hM] at h
  unfold M at h
  rw [det_formula] at h
  exact sub_eq_zero.mp h

lemma signed (x y z : ℝ)
    (h : (x ^ 2 + y ^ 2 - z ^ 2) ^ 2 = 4 * x ^ 2 * y ^ 2) :
    (x + y - z) * (x - y + z) * (-x + y + z) * (x + y + z) = 0 := by
  linear_combination -h

end OMA.P_mo_316034

open OMA.P_mo_316034

theorem OMA.solution : type_of% @OMA.S_mo_316034.main := by
  refine ⟨?_, squared, ?_⟩
  · intro u v w z a b c d ha hb hc hd
    unfold crossRatio
    rw [lambda_scale u v a b ha hb, lambda_scale w z c d hc hd,
      lambda_scale u z a d ha hd, lambda_scale v w b c hb hc]
    let s := Real.sqrt a * Real.sqrt b * Real.sqrt c * Real.sqrt d
    have hs : s ≠ 0 := by dsimp [s]; positivity
    calc
      _ = (s * (lambdaLen u v * lambdaLen w z)) / (s * (lambdaLen u z * lambdaLen v w)) := by
        congr 1 <;> dsimp [s] <;> ring
      _ = _ := mul_div_mul_left _ _ hs
  · intro u v w z hu hv hw hz huv hwz huz hvw huw hvz
    rw [neg_mul]
    apply signed
    simp only [mul_pow, lambdaLen, Real.sq_sqrt huv, Real.sq_sqrt hwz, Real.sq_sqrt huz,
      Real.sq_sqrt hvw, Real.sq_sqrt huw, Real.sq_sqrt hvz]
    calc
      _ = 4 * lorentz u v * lorentz w z * lorentz u z * lorentz v w :=
        squared u v w z hu hv hw hz
      _ = _ := by ring
