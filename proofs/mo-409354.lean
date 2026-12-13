import OMAStatements.S_mo_409354
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

open OMA.S_mo_409354

namespace OMA.P_mo_409354

lemma determinant (k r σ : ℝ) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r σ) =
      (z + 1) * (z ^ 3 + (σ + 1 : ℂ) * z ^ 2 +
        (σ * (1 + k - r) : ℂ) * z + (σ * k : ℂ)) := by
  have hm : z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jacobianAtZero k r σ =
      !![z, -1, 0, 0;
         (σ * k : ℂ), z + σ, -(σ : ℂ), 0;
         0, -(r : ℂ), z + 1, 0;
         0, 0, 0, z + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobianAtZero, sub_eq_add_neg]
  rw [hm]
  let B : Matrix (Fin 4) (Fin 4) ℂ :=
    !![z, -1, 0, 0; (σ * k : ℂ), z + σ, -(σ : ℂ), 0;
       0, -(r : ℂ), z + 1, 0; 0, 0, 0, z + 1]
  change B.det = _
  have h0 : B.submatrix Fin.succ (Fin.succAbove 0) =
      !![z + σ, -(σ : ℂ), 0; -(r : ℂ), z + 1, 0; 0, 0, z + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 : B.submatrix Fin.succ (Fin.succAbove 1) =
      !![(σ * k : ℂ), -(σ : ℂ), 0; 0, z + 1, 0; 0, 0, z + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have b0 : B 0 0 = z := rfl
  have b1 : B 0 1 = -1 := rfl
  have b2 : B 0 2 = 0 := rfl
  have b3 : B 0 3 = 0 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, h0, h1, b0, b1, b2, b3]
  simp only [mul_zero, zero_mul, add_zero, Matrix.det_fin_three]
  change (-1 : ℂ) ^ 0 * z *
    ((z + σ) * (z + 1) * (z + 1) - (z + σ) * 0 * 0 -
      (-(σ : ℂ)) * (-(r : ℂ)) * (z + 1) + (-(σ : ℂ)) * 0 * 0 +
      0 * (-(r : ℂ)) * 0 - 0 * (z + 1) * 0) +
    (-1 : ℂ) ^ 1 * (-1) *
    ((σ * k : ℂ) * (z + 1) * (z + 1) - (σ * k : ℂ) * 0 * 0 -
      (-(σ : ℂ)) * 0 * (z + 1) + (-(σ : ℂ)) * 0 * 0 + 0 * 0 * 0 -
      0 * (z + 1) * 0) = _
  ring

lemma cubic (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (hab : a * b < c) :
    ∃ z : ℂ, z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 ∧
      0 < z.re := by
  let p (x : ℝ) := x ^ 3 + a * x ^ 2 + b * x + c
  let m := a + |b| + c + 1
  have hm : 1 ≤ m := by dsimp [m]; linarith [abs_nonneg b]
  have hm2 : m ≤ m ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hm)]
  have hneg : p (-m) ≤ 0 := by
    have h1 := mul_nonneg (abs_nonneg b) (sub_nonneg.mpr hm2)
    have h2 := mul_nonneg hc.le (show 0 ≤ m ^ 2 - 1 by linarith)
    have h3 := mul_nonneg (show 0 ≤ |b| + b by linarith [neg_le_abs b]) (show 0 ≤ m by linarith)
    have he : m - a = |b| + c + 1 := by dsimp [m]; ring
    dsimp [p]
    calc
      (-m) ^ 3 + a * (-m) ^ 2 + b * (-m) + c =
          -(m - a) * m ^ 2 - b * m + c := by ring
      _ ≤ 0 := by rw [he]; nlinarith [sq_nonneg m]
  have hpos : 0 < p (-a) := by dsimp [p]; nlinarith
  have hcont : Continuous p := by unfold p; fun_prop
  obtain ⟨x, hx, hroot⟩ := intermediate_value_Icc
    (show -m ≤ -a by dsimp [m]; linarith [abs_nonneg b]) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p (-m)) (p (-a)) from ⟨hneg, hpos.le⟩)
  have hxa : x < -a := lt_of_le_of_ne hx.2 (by
    intro he
    rw [he] at hroot
    exact hpos.ne' hroot)
  let u := a + x
  let v := b + x * u
  have hu : u < 0 := by dsimp [u]; linarith
  have hv : -x * v = c := by dsimp [v, u]; dsimp [p] at hroot; linear_combination -hroot
  have hvC : -(x : ℂ) * (v : ℂ) = (c : ℂ) := by exact_mod_cast hv
  have huC : (u : ℂ) = (a : ℂ) + (x : ℂ) := by push_cast [u]; rfl
  have hvC' : (v : ℂ) = (b : ℂ) + (x : ℂ) * (u : ℂ) := by push_cast [v]; rfl
  have hfactor (z : ℂ) :
      z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) =
        (z - (x : ℂ)) * (z ^ 2 + (u : ℂ) * z + (v : ℂ)) := by
    linear_combination -hvC - z ^ 2 * huC - z * hvC'
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq
    ((u : ℂ) ^ 2 - 4 * (v : ℂ)) (n := 2) (by decide)
  let z₁ : ℂ := (-(u : ℂ) + d) / 2
  let z₂ : ℂ := (-(u : ℂ) - d) / 2
  have hz₁ : z₁ ^ 2 + (u : ℂ) * z₁ + (v : ℂ) = 0 := by
    dsimp [z₁]
    linear_combination hd / 4
  have hz₂ : z₂ ^ 2 + (u : ℂ) * z₂ + (v : ℂ) = 0 := by
    dsimp [z₂]
    linear_combination hd / 4
  have hs : z₁ + z₂ = -(u : ℂ) := by dsimp [z₁, z₂]; ring
  have hsre : z₁.re + z₂.re = -u := by
    simpa only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] using
      congrArg Complex.re hs
  by_cases h : 0 < z₁.re
  · exact ⟨z₁, by rw [hfactor, hz₁, mul_zero], h⟩
  · exact ⟨z₂, by rw [hfactor, hz₂, mul_zero], by linarith⟩

end OMA.P_mo_409354

open OMA.P_mo_409354

theorem OMA.solution : type_of% @OMA.S_mo_409354.main := by
  intro k r σ hk hr hσ
  refine ⟨?_, determinant k r σ, ?_⟩
  · intro x X Y Z
    constructor
    · rintro ⟨rfl, hX, hY, hZ⟩
      have hY' : Y = 0 := by simpa using hY
      have hZ' : Z = 0 := by simpa using hZ
      have hx : x = 0 := by
        have h := (mul_eq_zero.mp hX).resolve_left hσ.ne'
        have h' : k * x = 0 := by simpa [hY'] using h
        exact (mul_eq_zero.mp h').resolve_left hk.ne'
      exact ⟨hx, rfl, hY', hZ'⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp
  · intro h
    have ha : 0 < σ + 1 := by positivity
    have hb : 1 + k - r < k / (σ + 1) := by linarith
    have hc := (lt_div_iff₀ ha).mp hb
    have hd : (σ + 1) * (σ * (1 + k - r)) < σ * k := by
      nlinarith [mul_pos hσ (sub_pos.mpr hc)]
    obtain ⟨z, hz, hzre⟩ := cubic (σ + 1) (σ * (1 + k - r)) (σ * k)
      ha (mul_pos hσ hk) hd
    push_cast at hz
    exact ⟨z, by rw [determinant, hz, mul_zero], hzre⟩
