import OMAReductions.R_wp_zauner_s_conjecture_R1_H2_R1

/-!
# The Hesse fiducial vector in dimension 3

The vector `φ = (0, 1, -1) / √2` is a Weyl–Heisenberg SIC fiducial vector for `d = 3`:
for every displacement `(j, k) ≠ (0, 0)` the overlap `⟪φ, D_{j,k} φ⟫` is `-u / 2` for a
third root of unity `u`, so its squared norm is `1 / 4`.
-/

namespace OMA.Zauner3

open Complex OMA.S_wp_zauner_s_conjecture

/-- The primitive third root of unity `exp (2πi/3)`. -/
noncomputable def ω : ℂ := exp (2 * Real.pi * I / 3)

/-- The real number `1 / √2`. -/
noncomputable def r : ℝ := (Real.sqrt 2)⁻¹

/-- The Hesse fiducial vector `(0, 1, -1) / √2`. -/
noncomputable def φ : ZMod 3 → ℂ :=
  fun n => if n = 0 then 0 else if n = 1 then (r : ℂ) else -(r : ℂ)

theorem hr : r * r = 1 / 2 := by
  unfold r
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem hrc : (r : ℂ) * (r : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, hr]
  simp

theorem omega_cube : ω ^ 3 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * I / 3) = 2 * Real.pi * I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem omega_ne_one : ω ≠ 1 := by
  unfold ω
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 : (2 * (Real.pi : ℂ) * I) * (1 - 3 * (n : ℂ)) = 0 := by
    linear_combination 3 * hn
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Complex.two_pi_I_ne_zero h2
  · have h3 : ((1 : ℤ) : ℂ) = ((3 * n : ℤ) : ℂ) := by
      push_cast
      linear_combination h2
    have h4 : (1 : ℤ) = 3 * n := by exact_mod_cast h3
    omega

theorem omega_sum : ω ^ 2 + ω + 1 = 0 := by
  have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    linear_combination omega_cube
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) omega_ne_one
  · exact h1

theorem norm_omega : ‖ω‖ = 1 := by
  have h : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, omega_cube, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h

theorem exp_eq (m : ℕ) : exp (2 * Real.pi * I * (m : ℂ) / ((3 : ℕ) : ℂ)) = ω ^ m := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem sum3 (f : ZMod 3 → ℂ) : ∑ n, f n = f 0 + f 1 + f 2 := by
  have h : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [h, Finset.sum_insert (show (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) by decide),
    Finset.sum_insert (show (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) by decide),
    Finset.sum_singleton]
  ring

theorem φ0 : φ 0 = 0 := by
  unfold φ
  rw [if_pos rfl]

theorem φ1 : φ 1 = (r : ℂ) := by
  unfold φ
  rw [if_neg (by decide), if_pos rfl]

theorem φ2 : φ 2 = -(r : ℂ) := by
  unfold φ
  rw [if_neg (by decide), if_neg (by decide)]

theorem herm_self : herm 3 φ φ = 1 := by
  simp only [herm]
  rw [sum3]
  simp only [φ0, φ1, φ2, map_zero, map_neg, Complex.conj_ofReal]
  linear_combination 2 * hrc

/-- The overlap of `φ` with a displaced copy, with the zero coordinate of `φ` removed. -/
theorem herm_displace (j k : ZMod 3) :
    herm 3 φ (displace 3 j k φ) =
      (r : ℂ) * (ω ^ (j * (1 - k)).val * φ (1 - k)) -
        (r : ℂ) * (ω ^ (j * (2 - k)).val * φ (2 - k)) := by
  simp only [herm, displace]
  rw [sum3]
  simp only [φ0, φ1, φ2, exp_eq, map_zero, map_neg, Complex.conj_ofReal]
  ring

theorem s10 : (1 : ZMod 3) - 0 = 1 := by decide
theorem s20 : (2 : ZMod 3) - 0 = 2 := by decide
theorem s11 : (1 : ZMod 3) - 1 = 0 := by decide
theorem s21 : (2 : ZMod 3) - 1 = 1 := by decide
theorem s12 : (1 : ZMod 3) - 2 = 2 := by decide
theorem s22 : (2 : ZMod 3) - 2 = 0 := by decide
theorem v00 : ((0 : ZMod 3) * 0).val = 0 := by decide
theorem v01 : ((0 : ZMod 3) * 1).val = 0 := by decide
theorem v02 : ((0 : ZMod 3) * 2).val = 0 := by decide
theorem v10 : ((1 : ZMod 3) * 0).val = 0 := by decide
theorem v11 : ((1 : ZMod 3) * 1).val = 1 := by decide
theorem v12 : ((1 : ZMod 3) * 2).val = 2 := by decide
theorem v20 : ((2 : ZMod 3) * 0).val = 0 := by decide
theorem v21 : ((2 : ZMod 3) * 1).val = 2 := by decide
theorem v22 : ((2 : ZMod 3) * 2).val = 1 := by decide

/-- A complex number `-u / 2` with `‖u‖ = 1` has squared norm `1 / (3 + 1)`. -/
theorem close (z u : ℂ) (hu : ‖u‖ = 1) (hz : z = ((-(1 / 2) : ℝ) : ℂ) * u) :
    ‖z‖ ^ 2 = 1 / ((3 : ℝ) + 1) := by
  rw [hz, norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, mul_one, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

theorem c01 : ‖herm 3 φ (displace 3 0 1 φ)‖ ^ 2 = 1 / ((3 : ℝ) + 1) := by
  refine close _ 1 norm_one ?_
  rw [herm_displace]
  simp only [s11, s21, v00, v01, φ0, φ1]
  push_cast
  linear_combination (-1 : ℂ) * hrc

theorem c02 : ‖herm 3 φ (displace 3 0 2 φ)‖ ^ 2 = 1 / ((3 : ℝ) + 1) := by
  refine close _ 1 norm_one ?_
  rw [herm_displace]
  simp only [s12, s22, v00, v02, φ0, φ2]
  push_cast
  linear_combination (-1 : ℂ) * hrc

theorem c10 : ‖herm 3 φ (displace 3 1 0 φ)‖ ^ 2 = 1 / ((3 : ℝ) + 1) := by
  refine close _ 1 norm_one ?_
  rw [herm_displace]
  simp only [s10, s20, v11, v12, φ1, φ2]
  push_cast
  linear_combination (ω + ω ^ 2) * hrc + (1 / 2 : ℂ) * omega_sum

theorem c11 : ‖herm 3 φ (displace 3 1 1 φ)‖ ^ 2 = 1 / ((3 : ℝ) + 1) := by
  refine close _ ω norm_omega ?_
  rw [herm_displace]
  simp only [s11, s21, v10, v11, φ0, φ1]
  push_cast
  linear_combination (-ω) * hrc

theorem c12 : ‖herm 3 φ (displace 3 1 2 φ)‖ ^ 2 = 1 / ((3 : ℝ) + 1) := by
  refine close _ (ω ^ 2) (by rw [norm_pow, norm_omega, one_pow]) ?_
  rw [herm_displace]
  simp only [s12, s22, v10, v12, φ0, φ2]
  push_cast
  linear_combination (-ω ^ 2) * hrc

theorem c20 : ‖herm 3 φ (displace 3 2 0 φ)‖ ^ 2 = 1 / ((3 : ℝ) + 1) := by
  refine close _ 1 norm_one ?_
  rw [herm_displace]
  simp only [s10, s20, v21, v22, φ1, φ2]
  push_cast
  linear_combination (ω + ω ^ 2) * hrc + (1 / 2 : ℂ) * omega_sum

theorem c21 : ‖herm 3 φ (displace 3 2 1 φ)‖ ^ 2 = 1 / ((3 : ℝ) + 1) := by
  refine close _ (ω ^ 2) (by rw [norm_pow, norm_omega, one_pow]) ?_
  rw [herm_displace]
  simp only [s11, s21, v20, v21, φ0, φ1]
  push_cast
  linear_combination (-ω ^ 2) * hrc

theorem c22 : ‖herm 3 φ (displace 3 2 2 φ)‖ ^ 2 = 1 / ((3 : ℝ) + 1) := by
  refine close _ ω norm_omega ?_
  rw [herm_displace]
  simp only [s12, s22, v20, v22, φ0, φ2]
  push_cast
  linear_combination (-ω) * hrc

theorem cases : ∀ c : ZMod 3 × ZMod 3, c ≠ (0, 0) →
    c = (0, 1) ∨ c = (0, 2) ∨ c = (1, 0) ∨ c = (1, 1) ∨ c = (1, 2) ∨
      c = (2, 0) ∨ c = (2, 1) ∨ c = (2, 2) := by decide

end OMA.Zauner3

theorem OMA.solution : OMA.R_wp_zauner_s_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_wp_zauner_s_conjecture_R1_H2_R1.H1
  refine ⟨OMA.Zauner3.φ, OMA.Zauner3.herm_self, ?_⟩
  intro c hc
  rcases OMA.Zauner3.cases c hc with h | h | h | h | h | h | h | h <;> subst h
  · exact OMA.Zauner3.c01
  · exact OMA.Zauner3.c02
  · exact OMA.Zauner3.c10
  · exact OMA.Zauner3.c11
  · exact OMA.Zauner3.c12
  · exact OMA.Zauner3.c20
  · exact OMA.Zauner3.c21
  · exact OMA.Zauner3.c22
