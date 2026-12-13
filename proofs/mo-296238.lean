import OMAStatements.S_mo_296238
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt

open OMA.S_mo_296238

namespace OMA.P_mo_296238

theorem sum_lower (L : List ℕ) (h : ∀ n ∈ L, 2 ≤ n) :
    (L.length : ℚ) / 2 ≤ (L.map fun n : ℕ => (1 : ℚ) - (n : ℚ)⁻¹).sum := by
  induction L with
  | nil => simp
  | cons n L ih =>
    have hn : (2 : ℚ) ≤ n := by exact_mod_cast h n (by simp)
    have hi : (n : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hn
    have ht := ih (fun m hm => h m (by simp [hm]))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    norm_num at hi
    linarith

end OMA.P_mo_296238

open OMA.P_mo_296238

theorem OMA.solution : type_of% @OMA.S_mo_296238.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    dsimp
    have hn₂ : (2 : ℚ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0 : ℚ) < n := by linarith
    have hi := inv_pos.mpr hn₀
    have hb : (n : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hn₂
    refine ⟨by linarith, ?_⟩
    rintro ⟨N, hN, he⟩
    rcases eq_or_ne N 1 with rfl | hne
    · norm_num at he hb
      linarith
    · have hN₂ : (2 : ℚ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      have hNi : (N : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hN₂
      rw [div_eq_mul_inv] at he
      norm_num at hNi
      linarith
  · intro p q hp hq
    dsimp
    have hp₀ : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hq₀ : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
    have hpi := inv_pos.mpr hp₀
    have hqi := inv_pos.mpr hq₀
    refine ⟨by linarith, ?_⟩
    constructor
    · rintro ⟨N, hN, ⟨a, ha⟩, ⟨b, hb⟩, he⟩
      have hN₀ : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
      have ha₀ : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at ha; omega)
      have hb₀ : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hb; omega)
      have hap : (p : ℚ)⁻¹ * N = a := by
        rw [show (N : ℚ) = (p : ℚ) * a by exact_mod_cast ha]
        rw [← mul_assoc, inv_mul_cancel₀ hp₀.ne', one_mul]
      have hbq : (q : ℚ)⁻¹ * N = b := by
        rw [show (N : ℚ) = (q : ℚ) * b by exact_mod_cast hb]
        rw [← mul_assoc, inv_mul_cancel₀ hq₀.ne', one_mul]
      have hs : ((p : ℚ)⁻¹ + (q : ℚ)⁻¹) = 2 / (N : ℚ) := by linarith
      rw [eq_div_iff hN₀.ne', add_mul, hap, hbq] at hs
      have hsum : a + b = 2 := by exact_mod_cast hs
      have : a = 1 ∧ b = 1 := by omega
      simpa [this.1, this.2] using ha.symm.trans hb
    · rintro rfl
      exact ⟨p, by omega, dvd_rfl, dvd_rfl, by rw [div_eq_mul_inv]; ring⟩
  · intro g L h hchi
    have hs := sum_lower L h
    have hlen : (0 : ℚ) ≤ L.length := by positivity
    have hg : (0 : ℚ) ≤ g := by positivity
    have hglt : (g : ℚ) < 1 := by linarith
    have hLlt : (L.length : ℚ) < 4 := by linarith
    have hg' : g < 1 := by exact_mod_cast hglt
    have hL' : L.length < 4 := by exact_mod_cast hLlt
    omega
  · intro L K p q f f' f'' hL hp hq hd hzero hend hpos hp' hq'
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hpi := inv_pos.mpr hp₀
    have hqi := inv_pos.mpr hq₀
    refine ⟨?_, ?_⟩
    · obtain ⟨r, hr, hs⟩ := exists_hasDerivAt_eq_slope f' f'' hL
        (fun r hr => (hd r hr).2.1.continuousAt.continuousWithinAt)
        (fun r hr => (hd r ⟨hr.1.le, hr.2.le⟩).2.1)
      rw [sub_zero, hp', hq'] at hs
      have hn : f'' r < 0 := hs ▸ div_neg_of_neg_of_pos (by linarith) hL
      have he := (hd r ⟨hr.1.le, hr.2.le⟩).2.2
      by_contra! hk
      have hm := mul_nonpos_of_nonpos_of_nonneg hk (hpos r hr).le
      linarith
    · let E := fun r => (f' r)^2 + K * (f r)^2
      have he (r) (hr : r ∈ Set.Icc 0 L) : HasDerivAt E 0 r := by
        obtain ⟨hf, hf', hode⟩ := hd r hr
        have hh := (hf'.pow 2).add ((hf.pow 2).const_mul K)
        have hz : f'' r = -(K * f r) := by linarith
        refine hh.congr_deriv ?_
        rw [hz]
        ring
      obtain ⟨r, hr, hs⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hL
        (fun r hr => (he r hr).continuousAt.continuousWithinAt)
        (fun r hr => he r ⟨hr.1.le, hr.2.le⟩)
      have hEq : E L = E 0 := by
        have hz := (div_eq_zero_iff.mp hs.symm).resolve_right (by linarith)
        linarith
      dsimp [E] at hEq
      rw [hzero, hend, hp', hq'] at hEq
      have hsq : ((q : ℝ)⁻¹)^2 = ((p : ℝ)⁻¹)^2 := by nlinarith
      have hi := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
      rw [abs_of_pos hqi, abs_of_pos hpi] at hi
      exact_mod_cast (inv_injective hi).symm
  · intro K p hK hp
    let a := Real.sqrt K
    let b := (p : ℝ)⁻¹
    let c := b / a
    have ha : 0 < a := Real.sqrt_pos.mpr hK
    have hsq : a^2 = K := Real.sq_sqrt hK.le
    have hb : 0 < b := inv_pos.mpr (by exact_mod_cast (show 0 < p by omega))
    have hc : c * a = b := div_mul_cancel₀ b ha.ne'
    have hpi : a * (Real.pi / a) = Real.pi := by rw [mul_comm, div_mul_cancel₀ _ ha.ne']
    refine ⟨Real.pi / a, fun r => c * Real.sin (a * r), fun r => b * Real.cos (a * r),
      fun r => -(b * a) * Real.sin (a * r), div_pos Real.pi_pos ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hd : HasDerivAt (fun x : ℝ => a * x) a r := by
        simpa using (hasDerivAt_id' (x := r)).const_mul a
      refine ⟨?_, ?_, ?_⟩
      · refine (((Real.hasDerivAt_sin (a * r)).comp r hd).const_mul c).congr_deriv ?_
        rw [← hc]
        ring
      · refine (((Real.hasDerivAt_cos (a * r)).comp r hd).const_mul b).congr_deriv ?_
        ring
      · rw [← hsq, ← hc]
        ring
    · simp
    · simp [hpi]
    · intro r hr
      exact mul_pos (div_pos hb ha) (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hr.1)
        (by simpa [hpi] using mul_lt_mul_of_pos_left hr.2 ha))
    · simp [b]
    · simp [hpi, b]
