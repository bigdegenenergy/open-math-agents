import OMAStatements.S_mo_368095

open OMA.S_mo_368095
open Finset Filter Topology

namespace OMA.P_mo_368095

lemma geomFilter {B : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z B) (n : ℕ) :
    (∑ j : Fin B, (z ^ (j : ℕ)) ^ n) = if B ∣ n then (B : ℂ) else 0 := by
  classical
  simp_rw [← pow_mul, mul_comm (_ : ℕ) n, pow_mul]
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h : B ∣ n
  · simp [h, (hz.pow_eq_one_iff_dvd n).2 h]
  · rw [if_neg h]
    have hh : z ^ n - 1 ≠ 0 := sub_ne_zero.mpr (fun e => h ((hz.pow_eq_one_iff_dvd n).1 e))
    have e := geom_sum_mul (z ^ n) B
    rw [← pow_mul, mul_comm n B, pow_mul, hz.pow_eq_one, one_pow, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right hh

lemma closed {K B : ℕ} (hB : 0 < B) (p : Fin K → ℝ) (m : ℕ)
    {z : ℂ} (hz : IsPrimitiveRoot z B) :
    (S K B m p : ℂ) = ((B : ℂ)^K)⁻¹ *
      ∑ j : Fin K → Fin B, (∑ i, (p i : ℂ) * z ^ (j i : ℕ)) ^ (B*m) := by
  classical
  let A := piAntidiag (univ : Finset (Fin K)) (B*m)
  let C := fun n : Fin K → ℕ => (Nat.multinomial univ n : ℂ) * ∏ i, (p i : ℂ)^n i
  have hexp (j : Fin K → Fin B) :
      (∑ i, (p i : ℂ) * z ^ (j i : ℕ)) ^ (B*m) =
      ∑ n ∈ A, C n * ∏ i, (z ^ (j i : ℕ)) ^ n i := by
    rw [sum_pow_eq_sum_piAntidiag]
    apply sum_congr rfl
    intro n hn
    simp only [C, mul_pow, prod_mul_distrib, mul_assoc]
  simp_rw [hexp]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hf (n : Fin K → ℕ) :
      (∑ j : Fin K → Fin B, ∏ i, (z ^ (j i : ℕ)) ^ n i) =
      if ∀ i, B ∣ n i then (B : ℂ)^K else 0 := by
    rw [← show Fintype.piFinset (fun _ : Fin K => (univ : Finset (Fin B))) = univ by simp]
    rw [sum_prod_piFinset (univ : Finset (Fin B)) (fun (i : Fin K) (j : Fin B) => (z ^ (j : ℕ)) ^ n i)]
    simp_rw [geomFilter hz]
    by_cases h : ∀ i, B ∣ n i
    · simp [h]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [hf, mul_ite, mul_zero]
  rw [← sum_filter]
  have hm : (piAntidiag (univ : Finset (Fin K)) m).map ⟨(B • ·), nsmul_right_injective hB.ne'⟩ = A.filter (fun n => ∀ i, B ∣ n i) := by
    simpa [A] using map_nsmul_piAntidiag (univ : Finset (Fin K)) m hB.ne'
  rw [← hm]
  simp only [sum_map, Function.Embedding.coeFn_mk, Pi.smul_apply, nsmul_eq_mul]
  unfold S
  rw [← piAntidiag_univ_fin_eq_antidiagonalTuple]
  push_cast
  rw [← sum_mul, mul_comm (∑ x ∈ piAntidiag (univ : Finset (Fin K)) m, C ((B : Fin K → ℕ) * x)), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero K (Nat.cast_ne_zero.mpr hB.ne')), one_mul]
  rfl

end OMA.P_mo_368095

open OMA.P_mo_368095

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_368095.main := by
  classical
  intro K B p hB hp hs
  let z := Complex.exp (2 * Real.pi * Complex.I / B)
  have hz : IsPrimitiveRoot z B := Complex.isPrimitiveRoot_exp B hB.ne'
  have he (j : Fin B) :
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) / B) = z ^ (j : ℕ) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  refine ⟨fun m => closed hB p m hz, ?_⟩
  intro hp'
  have hK : 0 < K := by
    by_contra! h
    have : K = 0 := by omega
    subst K
    simp at hs
  let i0 : Fin K := ⟨0, hK⟩
  let q := fun j : Fin K → Fin B => ∑ i, (p i : ℂ) * z ^ (j i : ℕ)
  let a := fun j : Fin K → Fin B => if ∀ i, j i = j i0 then (1 : ℂ) else 0
  have hlim (j : Fin K → Fin B) : Tendsto (fun m : ℕ => q j ^ (B*m)) atTop (𝓝 (a j)) := by
    by_cases h : ∀ i, j i = j i0
    · have hq : q j = z ^ (j i0 : ℕ) := by
        simp only [q, h, ← sum_mul]
        norm_cast
        simp [hs]
      have hzj : (z ^ (j i0 : ℕ)) ^ B = 1 := by
        rw [← pow_mul, mul_comm (j i0 : ℕ) B, pow_mul, hz.pow_eq_one, one_pow]
      simpa [a, h, hq, pow_mul, hzj] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      have hn : ‖q j‖ < 1 := by
        have hh : z ^ (j i : ℕ) ≠ z ^ (j i0 : ℕ) := by
          intro e
          exact hi (Fin.ext (hz.pow_inj (j i).isLt (j i0).isLt e))
        exact norm_sum_lt_of_strictConvexSpace (t := univ) (w := p)
          (z := fun k => z ^ (j k : ℕ)) (fun k _ => hp k) hs
          (mem_univ i) (mem_univ i0) hh (hp' i).ne' (hp' i0).ne'
          (fun k _ => by rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hB.ne', one_pow])
      rw [show a j = 0 by exact if_neg (fun h => hi (h i))]
      simp_rw [pow_mul]
      apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hn hB.ne'
  have ha : (∑ j, a j) = (B : ℂ) := by
    simp only [a, ← sum_filter]
    rw [sum_const, nsmul_eq_mul, mul_one]
    congr 1
    calc
      _ = (univ : Finset (Fin B)).card := by
        apply card_bij (fun j _ => j i0)
        · simp
        · intro j hj k hk e
          have hj' := (mem_filter.mp hj).2
          have hk' := (mem_filter.mp hk).2
          funext i
          rw [hj', hk', e]
        · intro b hb
          exact ⟨fun _ => b, by simp, rfl⟩
      _ = B := by simp
  have hl := tendsto_finsetSum univ (fun j _ => hlim j)
  rw [ha] at hl
  have hscaled := hl.const_mul ((B : ℂ)⁻¹)
  have hb : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [inv_mul_cancel₀ hb] at hscaled
  have heq (m : ℕ) : ((B : ℝ)^(K-1) * S K B m p : ℝ) =
      (((B : ℂ)⁻¹) * ∑ j, q j ^ (B*m)).re := by
    rw [← Complex.ofReal_re (((B : ℝ)^(K-1) * S K B m p))]
    congr 1
    push_cast
    rw [closed hB p m hz]
    change (B : ℂ)^(K-1) * (((B : ℂ)^K)⁻¹ * ∑ j, q j ^ (B*m)) = _
    have hpow : (B : ℂ)^K = (B : ℂ)^(K-1) * (B : ℂ) := by
      nth_rw 1 [show K = (K-1)+1 by omega]
      rw [pow_succ]
    rw [← mul_assoc, hpow]
    field_simp
  simp_rw [heq]
  simpa only [Function.comp_def, Complex.one_re] using Complex.continuous_re.continuousAt.tendsto.comp hscaled
