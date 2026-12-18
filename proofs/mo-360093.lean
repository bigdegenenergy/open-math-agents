import OMAStatements.S_mo_360093

namespace OMA.P_mo_360093

open OMA.S_mo_360093

noncomputable def parabola (a : ℝ) (t : ℝ) : ℝ × ℝ :=
  (a * t, t ^ 2)

def field (t : ℝ) : ℝ × ℝ := (t, 0)

lemma parabola_smooth (a : ℝ) : ContDiff ℝ ⊤ (parabola a) :=
  (contDiff_const.mul contDiff_id).prodMk (contDiff_id.pow 2)

lemma field_smooth : ContDiff ℝ ⊤ field :=
  contDiff_id.prodMk contDiff_const

lemma parabola_velocity (a t : ℝ) : deriv (parabola a) t = (a, 2 * t) := by
  have hx : HasDerivAt (fun x : ℝ => a * x) a t := hasDerivAt_const_mul a
  have hy : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  exact (hx.prodMk hy).deriv

lemma parabola_acceleration (a t : ℝ) :
    deriv (deriv (parabola a)) t = (0, 2) := by
  rw [show deriv (parabola a) = fun x => (a, 2 * x) from funext (parabola_velocity a)]
  have hx : HasDerivAt (fun _ : ℝ => a) 0 t := hasDerivAt_const t a
  have hy : HasDerivAt (fun x : ℝ => 2 * x) 2 t := hasDerivAt_const_mul 2
  exact (hx.prodMk hy).deriv

lemma field_jacobi (t : ℝ) : deriv (deriv field) t = 0 := by
  have hv : deriv field = fun _ => ((1 : ℝ), (0 : ℝ)) := by
    funext x
    have hy : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    exact ((hasDerivAt_id' x).prodMk hy).deriv
  rw [hv, deriv_const]

lemma variation_eq (s : ℝ) : variation (parabola 1) field s = parabola (1 + s) := by
  funext t
  change (1 * t + s * t, t ^ 2 + s * 0) = ((1 + s) * t, t ^ 2)
  simp [add_mul]

lemma parabola_regular {a : ℝ} (ha : a ≠ 0) : Regular (parabola a) := by
  intro t h
  rw [parabola_velocity] at h
  exact ha (congrArg Prod.fst h)

lemma parabola_curvature {a : ℝ} (ha : a ≠ 0) :
    curvatureSq (parabola a) 0 = 4 / a ^ 4 := by
  unfold curvatureSq
  rw [parabola_velocity, parabola_acceleration]
  norm_num
  field_simp
  <;> ring

lemma curvature_decreases (s : ℝ) (hs : 0 < s) :
    curvatureSq (parabola (1 + s)) 0 < curvatureSq (parabola 1) 0 := by
  have ha : (1 : ℝ) < 1 + s := by linarith
  have hden : (1 : ℝ) ^ 4 < (1 + s) ^ 4 :=
    pow_lt_pow_left₀ ha zero_le_one (by norm_num)
  rw [parabola_curvature (by positivity), parabola_curvature one_ne_zero]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) hden

end OMA.P_mo_360093

open OMA.S_mo_360093 OMA.P_mo_360093 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360093.main) := by
  intro h
  have hnongeodesic : ∃ t, deriv (deriv (parabola 1)) t ≠ 0 := by
    refine ⟨0, ?_⟩
    rw [parabola_acceleration]
    intro he
    have hf := congrArg Prod.snd he
    norm_num at hf
  obtain ⟨ε, hε, heq⟩ :=
    h (parabola 1) field (parabola_smooth 1) field_smooth
      (parabola_regular one_ne_zero) hnongeodesic field_jacobi
  let s : ℝ := ε / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsε : |s| < ε := by rw [abs_of_pos hs]; dsimp [s]; linarith
  have hr : Regular (variation (parabola 1) field s) := by
    rw [variation_eq]
    exact parabola_regular (by positivity)
  have hcurv := heq s hsε hr 0
  rw [variation_eq] at hcurv
  exact (ne_of_lt (curvature_decreases s hs)) hcurv
