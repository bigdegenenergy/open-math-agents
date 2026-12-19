import OMAReductions.R_Green59_green_59_variants_balog_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Sqrt

/-!
# The elementary range of Balog's theorem

Divide `N - 1` by `Nat.sqrt N` so that adding one to the remainder
always yields a positive second summand.
-/

-- Credit: @bigdegenenergy

open Filter

private theorem smooth_of_le {y : ℝ} {m : ℕ} (hm : 0 < m) (hmy : (m : ℝ) ≤ y) :
    Green59.IsSmooth y m := by
  intro p hp
  exact (Nat.cast_le.mpr (Nat.le_of_dvd hm (Nat.mem_primeFactors.mp hp).2.1)).trans hmy

private theorem smooth_product {y : ℝ} {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huy : (u : ℝ) ≤ y) (hvy : (v : ℝ) ≤ y) : Green59.IsSmooth y (u * v) := by
  intro p hp
  rw [Nat.primeFactors_mul hu.ne' hv.ne', Finset.mem_union] at hp
  exact hp.elim (smooth_of_le hu huy p) (smooth_of_le hv hvy p)

private theorem sqrt_bound_eventually {x : ℝ} (hx : 1 / 2 < x) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ (N.sqrt : ℝ) + 2 ≤ (N : ℝ) ^ x := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (x - 1 / 2)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hx)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4 : ℕ), hlim.eventually (eventually_ge_atTop (2 : ℝ))]
    with N hN hg
  change (2 : ℝ) ≤ (N : ℝ) ^ (x - 1 / 2) at hg
  have hN' : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hs : (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) := by
    apply (Real.le_sqrt (by positivity) hpos.le).2
    exact_mod_cast Nat.sqrt_le' N
  have htwo : (2 : ℝ) ≤ Real.sqrt (N : ℝ) :=
    (Real.le_sqrt (by norm_num) hpos.le).2 (by linarith)
  refine ⟨hN, ?_⟩
  calc
    (N.sqrt : ℝ) + 2 ≤ Real.sqrt (N : ℝ) * 2 := by linarith
    _ ≤ Real.sqrt (N : ℝ) * (N : ℝ) ^ (x - 1 / 2) :=
      mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)
    _ = (N : ℝ) ^ x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
      congr 1
      ring

theorem OMA.solution : OMA.R_Green59_green_59_variants_balog_R2.H1 := by
  intro ε hε
  have hx : 1 / 2 < 4 / (9 * Real.sqrt (Real.exp 1)) + ε := by linarith
  filter_upwards [sqrt_bound_eventually hx] with N hN
  obtain ⟨hfour, hy⟩ := hN
  let s := N.sqrt
  let q := (N - 1) / s
  let r := (N - 1) % s
  have hs : 2 ≤ s := Nat.le_sqrt.2 (by simpa using hfour)
  have hspos : 0 < s := by omega
  have hl : s * s ≤ N := Nat.sqrt_le N
  have hu : N ≤ s * s + s + s := Nat.sqrt_le_add N
  have hqpos : 0 < q := by
    apply Nat.div_pos _ hspos
    have h := Nat.mul_le_mul_right s hs
    omega
  have hq : q ≤ s + 2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hspos).2
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.one_mul]
    omega
  have hr : r < s := Nat.mod_lt _ hspos
  have hqr : r + s * q = N - 1 := Nat.mod_add_div _ _
  refine ⟨s * q, r + 1, Nat.mul_pos hspos hqpos, by omega, by omega, ?_, ?_⟩
  · apply smooth_product hspos hqpos
    · exact le_trans (by change (N.sqrt : ℝ) ≤ _; linarith) hy
    · exact le_trans (by exact_mod_cast hq) hy
  · apply smooth_of_le (by omega)
    exact le_trans (by exact_mod_cast (show r + 1 ≤ N.sqrt + 2 by omega)) hy
