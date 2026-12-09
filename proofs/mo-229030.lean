import OMAStatements.S_mo_229030

open OMA.S_mo_229030
open scoped BigOperators ContDiff
open Finset FormalMultilinearSeries

namespace OMA.P_mo_229030

lemma finite_series (a : ℕ → ℝ) (n : ℕ) (ha : ∀ k, n < k → a k = 0) :
    HasFPowerSeriesAt (ofScalars ℝ a).sum (ofScalars ℝ a) 0 := by
  refine ((ofScalars ℝ a).hasFPowerSeriesOnBall ?_).hasFPowerSeriesAt
  rw [(ofScalars ℝ a).radius_eq_top_of_forall_image_add_eq_zero (n+1)]
  · simp
  · intro m
    exact ofScalars_eq_zero_of_scalar_zero ℝ (ha _ (by omega))

lemma series_coeff {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ}
    (h : HasFPowerSeriesAt f p x) (k : ℕ) :
    iteratedDeriv k f x / (k.factorial : ℝ) = p k (fun _ => 1) := by
  obtain ⟨r, hr⟩ := h
  have hh := hr.factorial_smul 1 k
  rw [iteratedDeriv_eq_iteratedFDeriv, div_eq_iff (by positivity)]
  simpa [nsmul_eq_mul, mul_comm] using hh.symm

lemma tupleSum (n : ℕ) (hn : 0 < n) (a b : ℕ → ℝ) :
    (∑ c : Composition n, b c.length * ∏ j, a (c.blocksFun j)) =
      ∑ r ∈ Icc 1 n, b r *
        ∑ c ∈ (Nat.antidiagonalTuple r n).filter (fun c => ∀ j, 0 < c j),
          ∏ j, a (c j) := by
  classical
  simp_rw [mul_sum]
  rw [sum_sigma']
  have hcomp : ∀ (c : Composition n),
      (⟨c.length, c.blocksFun⟩ : Σ r, Fin r → ℕ) ∈
        (Icc 1 n).sigma (fun r => (Nat.antidiagonalTuple r n).filter
          (fun c => ∀ j, 0 < c j)) := by
    intro c
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_antidiagonalTuple]
    exact ⟨⟨c.length_pos_of_pos hn, c.length_le⟩, c.sum_blocksFun, c.one_le_blocksFun⟩
  refine sum_bij (fun c _ => ⟨c.length, c.blocksFun⟩) (fun c _ => hcomp c) ?_ ?_ ?_
  · intro c _ d _ h
    apply Composition.ext
    have hh := congrArg (fun q : Σ r, Fin r → ℕ => List.ofFn q.2) h
    simpa only [Composition.ofFn_blocksFun] using hh
  · rintro ⟨r,c⟩ hc
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_antidiagonalTuple] at hc
    let d : Composition n :=
      ⟨List.ofFn c, (by
        intro i hi
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
        exact hc.2.2 j), by simpa [List.sum_ofFn] using hc.2.1⟩
    refine ⟨d, mem_univ _, ?_⟩
    have hh : List.ofFn d.blocksFun = List.ofFn c := d.ofFn_blocksFun
    exact List.ofFn_inj'.mp hh
  · intro c _
    rfl

end OMA.P_mo_229030

open OMA.P_mo_229030

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_229030.main := by
  intro f g hf hg n hn x
  let a : ℕ → ℝ := fun k => if 0 < k ∧ k ≤ n then iteratedDeriv k f x / k.factorial else 0
  let b : ℕ → ℝ := fun k => if 0 < k ∧ k ≤ n then iteratedDeriv k g (f x) / k.factorial else 0
  let p := ofScalars ℝ a
  let q := ofScalars ℝ b
  have hp : HasFPowerSeriesAt p.sum p 0 :=
    finite_series a n (fun k hk => by simp [a, Nat.not_le_of_lt hk])
  have hq : HasFPowerSeriesAt q.sum q 0 :=
    finite_series b n (fun k hk => by simp [b, Nat.not_le_of_lt hk])
  have hz : p.sum 0 = 0 := by
    change ofScalarsSum a 0 = 0
    simp [a]
  have hq' : HasFPowerSeriesAt q.sum q (p.sum 0) := by rw [hz]; exact hq
  have ha (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
      iteratedDeriv k p.sum 0 = iteratedDeriv k f x := by
    have h := series_coeff hp k
    simp [p, ofScalars_apply_eq, a, hk, hkn] at h
    exact (div_left_inj' (by positivity : (k.factorial : ℝ) ≠ 0)).mp h
  have hb (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
      iteratedDeriv k q.sum (p.sum 0) = iteratedDeriv k g (f x) := by
    have h := series_coeff hq' k
    simp [q, ofScalars_apply_eq, b, hk, hkn] at h
    exact (div_left_inj' (by positivity : (k.factorial : ℝ) ≠ 0)).mp h
  have hi : (n : ℕ∞ω) ≤ (⊤ : ℕ∞) := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have hcomp : iteratedDeriv n (g ∘ f) x = iteratedDeriv n (q.sum ∘ p.sum) 0 := by
    rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hg.contDiffAt hf.contDiffAt hi,
      iteratedDeriv_comp_eq_sum_orderedFinpartition hq'.analyticAt.contDiffAt
        hp.analyticAt.contDiffAt hi]
    apply sum_congr rfl
    intro c _
    rw [hb _ (c.length_pos hn) c.length_le]
    congr 1
    exact prod_congr rfl (fun j _ => (ha _ (c.partSize_pos j) (c.partSize_le j)).symm)
  rw [hcomp, series_coeff (hq'.comp hp) n]
  have heval (c : Composition n) :
      (q.compAlongComposition p c) (fun _ => 1) =
        b c.length * ∏ j, a (c.blocksFun j) := by
    rw [compAlongComposition_apply]
    simp only [p, q, apply_eq_prod_smul_coeff, coeff_ofScalars, smul_eq_mul]
    simp only [applyComposition, Function.comp_def, apply_eq_prod_smul_coeff,
      coeff_ofScalars, Finset.prod_const_one, smul_eq_mul, one_mul]
    ring
  simp only [FormalMultilinearSeries.comp, ContinuousMultilinearMap.sum_apply, heval]
  rw [tupleSum n hn a b]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_Icc.mp hr
  rw [show b r = _ from if_pos ⟨hr'.1, hr'.2⟩]
  congr 1
  apply sum_congr rfl
  intro c hc
  have hc' := mem_filter.mp hc
  have hs := Nat.mem_antidiagonalTuple.mp hc'.1
  apply prod_congr rfl
  intro j _
  exact if_pos ⟨hc'.2 j, by
    rw [← hs]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)⟩
