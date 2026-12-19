import OMAReductions.R_mse_1264972_R3

-- Credit: @bigdegenenergy

open Filter
open scoped BigOperators Topology

private theorem finite_block_telescope (f : ℕ → ℝ) (m N : ℕ) :
    (∑ i ∈ Finset.range N, (f i - f (i + m))) =
      (∑ i ∈ Finset.range m, f i) - ∑ i ∈ Finset.range m, f (N + i) := by
  rw [Finset.sum_sub_distrib]
  have h₁ := Finset.sum_range_add_sub_sum_range f N m
  have h₂ := Finset.sum_range_add_sub_sum_range f m N
  rw [Nat.add_comm m N] at h₂
  simp only [Nat.add_comm m] at h₂
  linarith

private theorem finite_block_vanishes {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range m, f (N + i)) atTop (𝓝 0) := by
  have h (i : ℕ) : Tendsto (fun N : ℕ => f (N + i)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_add_atTop_iff_nat i).2 hf
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (a := fun _ => (0 : ℝ)) (Finset.range m) (fun i _ => h i))

theorem OMA.solution : OMA.R_mse_1264972_R3.H1 := by
  intro a b k ha hb hk h
  have hd : (a : ℝ) ^ 2 - (b : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast h
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hka : (k : ℝ) < (a : ℝ) := by
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hkR.le haR.le)]
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + a - k)
  let c : ℝ := 1 / (2 * (k : ℝ))
  have hf : Tendsto f atTop (𝓝 0) := by
    convert (tendsto_mul_add_inv_atTop_nhds_zero 1 ((a : ℝ) - k) one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)) using 1
    ext n
    dsimp [f, Function.comp_def]
    rw [one_div, one_mul, add_sub_assoc]
  have hp (n : ℕ) :
      (1 : ℝ) / ((n : ℝ) ^ 2 + 2 * (a : ℝ) * n + b) =
        c * (f n - f (n + 2 * k)) := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have h₁ : 0 < (n : ℝ) + a - k := by linarith
    have h₂ : 0 < (n : ℝ) + a + k := by positivity
    have hfac : (n : ℝ) ^ 2 + 2 * (a : ℝ) * n + b =
        ((n : ℝ) + a - k) * ((n : ℝ) + a + k) := by nlinarith
    have hshift : ((n + 2 * k : ℕ) : ℝ) + a - k = (n : ℝ) + a + k := by
      push_cast
      ring
    dsimp only [f, c]
    rw [hfac, hshift]
    field_simp [h₁.ne', h₂.ne', hkR.ne']
    <;> ring
  have ht : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (f i - f (i + 2 * k)))
      atTop (𝓝 (∑ i ∈ Finset.range (2 * k), f i)) := by
    simp only [finite_block_telescope]
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub (finite_block_vanishes hf (2 * k)) :
        Tendsto (fun N : ℕ => (∑ i ∈ Finset.range (2 * k), f i) -
          ∑ i ∈ Finset.range (2 * k), f (N + i)) atTop
          (𝓝 ((∑ i ∈ Finset.range (2 * k), f i) - 0)))
  have hs : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2 + 2 * (a : ℝ) * n + b))
      (c * ∑ i ∈ Finset.range (2 * k), f i) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).2
    simp only [hp, ← Finset.mul_sum]
    exact tendsto_const_nhds.mul ht
  simpa only [c, f, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_sum, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast] using hs
