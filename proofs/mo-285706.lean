import OMAStatements.S_mo_285706
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Logic.Equiv.Fin.Basic

open Filter Set BigOperators
open OMA.S_mo_285706

namespace OMA.P_mo_285706

-- Part 1: Basic properties of IsOrliczFunction

lemma orlicz_continuous {M : ℝ → ℝ} (hM : IsOrliczFunction M) : Continuous M := by
  have h := hM.convex.continuousOn_interior
  rw [interior_univ] at h
  exact continuousOn_univ.mp h

lemma orlicz_mul_le {M : ℝ → ℝ} (hM : IsOrliczFunction M) {c t : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : M (c * t) ≤ c * M t := by
  have h := hM.convex.2 (mem_univ t) (mem_univ (0 : ℝ)) hc0 (sub_nonneg.mpr hc1) (add_sub_cancel c 1)
  simp only [smul_eq_mul, mul_zero, add_zero, hM.zero] at h
  exact h

lemma orlicz_strictMono {M : ℝ → ℝ} (hM : IsOrliczFunction M) :
    StrictMonoOn M (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
  · rw [hM.zero]
    exact hM.pos y hxy
  · have hypos : 0 < y := lt_trans hxpos hxy
    have h1 : x = (x / y) * y := by field_simp
    have h2 : M x ≤ (x / y) * M y := by
      calc M x = M ((x / y) * y) := congrArg M h1
        _ ≤ (x / y) * M y :=
          orlicz_mul_le hM (div_nonneg hx (le_of_lt hypos)) ((div_le_one hypos).mpr (le_of_lt hxy))
    have h3 : (x / y) * M y < 1 * M y := by
      apply mul_lt_mul_of_pos_right ((div_lt_one hypos).mpr hxy) (hM.pos y hypos)
    linarith

lemma orlicz_mono {M : ℝ → ℝ} (hM : IsOrliczFunction M) :
    MonotoneOn M (Ici (0 : ℝ)) :=
  (orlicz_strictMono hM).monotoneOn

lemma orlicz_exists_eq_one {M : ℝ → ℝ} (hM : IsOrliczFunction M) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ M t₀ = 1 := by
  have htop := hM.tendsto_atTop
  rw [Filter.tendsto_atTop_atTop] at htop
  obtain ⟨b, hb⟩ := htop 1
  set b' := max b 0
  have hb'0 : 0 ≤ b' := le_max_right b 0
  have hb'1 : 1 ≤ M b' := hb b' (le_max_left b 0)
  have hmem : (1 : ℝ) ∈ Icc (M 0) (M b') := by
    rw [hM.zero]
    exact ⟨by norm_num, hb'1⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hb'0 (orlicz_continuous hM).continuousOn hmem
  refine ⟨t₀, ?_, ht₀_eq⟩
  rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hpos
  · exfalso
    rw [← h0, hM.zero] at ht₀_eq
    norm_num at ht₀_eq
  · exact hpos

lemma orlicz_exists_le_pos {M : ℝ → ℝ} (hM : IsOrliczFunction M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0 : ℝ) δ, M t ≤ ε := by
  have hcont := (orlicz_continuous hM).continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨d, hd, hball⟩ := hcont ε hε
  refine ⟨d / 2, half_pos hd, fun t ht => ?_⟩
  have hdist : dist t 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hMdist := hball hdist
  rw [Real.dist_eq, hM.zero, sub_zero, abs_of_nonneg (hM.nonneg t)] at hMdist
  exact le_of_lt hMdist

-- Part 2: Basic properties of luxemburgNorm

lemma luxSet_bddBelow {M : ℝ → ℝ} {n : ℕ} (x : Fin n → ℝ) :
    BddBelow { ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|x k| / ρ) ≤ 1 } :=
  ⟨0, fun _ h => le_of_lt h.1⟩

lemma luxSet_nonempty {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) :
    { ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|x k| / ρ) ≤ 1 }.Nonempty := by
  by_cases hn : n = 0
  · refine ⟨1, one_pos, ?_⟩
    subst hn
    simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    obtain ⟨δ, hδ, hδM⟩ := orlicz_exists_le_pos hM (div_pos one_pos hn_pos)
    set B : ℝ := ∑ k : Fin n, |x k| + 1
    have hB : 0 < B := by
      have : 0 ≤ ∑ k : Fin n, |x k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
      linarith
    refine ⟨B / δ, div_pos hB hδ, ?_⟩
    have hle : ∀ k : Fin n, M (|x k| / (B / δ)) ≤ 1 / (n : ℝ) := by
      intro k
      apply hδM
      refine ⟨div_nonneg (abs_nonneg _) (le_of_lt (div_pos hB hδ)), ?_⟩
      have hxk : |x k| ≤ B := by
        have h1 : |x k| ≤ ∑ j : Fin n, |x j| :=
          Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
        linarith
      rw [div_div_eq_mul_div, div_le_iff₀ hB]
      nlinarith
    calc ∑ k : Fin n, M (|x k| / (B / δ))
        ≤ ∑ _k : Fin n, (1 / (n : ℝ)) := Finset.sum_le_sum (fun k _ => hle k)
      _ = (n : ℝ) * (1 / (n : ℝ)) := by simp
      _ = 1 := by field_simp

lemma luxemburgNorm_nonneg {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ luxemburgNorm M x :=
  le_csInf (luxSet_nonempty hM x) (fun _ h => le_of_lt h.1)

lemma luxemburgNorm_le_of_sum_le {M : ℝ → ℝ} {n : ℕ} (x : Fin n → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hsum : ∑ k : Fin n, M (|x k| / ρ) ≤ 1) :
    luxemburgNorm M x ≤ ρ :=
  csInf_le (luxSet_bddBelow x) ⟨hρ, hsum⟩

lemma le_luxemburgNorm_of_ge_one {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hsum : 1 ≤ ∑ k : Fin n, M (|x k| / ρ)) :
    ρ ≤ luxemburgNorm M x := by
  apply le_csInf (luxSet_nonempty hM x)
  intro r hr
  by_contra hlt
  push_neg at hlt
  have hex : ∃ k : Fin n, 0 < M (|x k| / ρ) := by
    by_contra hall
    push_neg at hall
    have h0 : ∑ k : Fin n, M (|x k| / ρ) ≤ 0 :=
      Finset.sum_nonpos (fun k _ => hall k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  have hxk₀ : 0 < |x k₀| := by
    by_contra h0
    have h1 : |x k₀| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    rw [h1, zero_div, hM.zero] at hk₀
    exact lt_irrefl 0 hk₀
  have hstrict : M (|x k₀| / ρ) < M (|x k₀| / r) := by
    apply orlicz_strictMono hM (div_nonneg (abs_nonneg _) (le_of_lt hρ))
      (div_nonneg (abs_nonneg _) (le_of_lt hr.1))
    exact div_lt_div_of_pos_left hxk₀ hr.1 hlt
  have hle : ∀ k : Fin n, M (|x k| / ρ) ≤ M (|x k| / r) := by
    intro k
    apply orlicz_mono hM (div_nonneg (abs_nonneg _) (le_of_lt hρ))
      (div_nonneg (abs_nonneg _) (le_of_lt hr.1))
    exact div_le_div_of_nonneg_left (abs_nonneg _) hr.1 (le_of_lt hlt)
  have hsum_lt : ∑ k : Fin n, M (|x k| / ρ) < ∑ k : Fin n, M (|x k| / r) :=
    Finset.sum_lt_sum (fun k _ => hle k) ⟨k₀, Finset.mem_univ k₀, hstrict⟩
  linarith [hr.2]

lemma luxemburgNorm_zero_iff {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) :
    luxemburgNorm M x = 0 ↔ ∀ k, x k = 0 := by
  constructor
  · intro h0 k
    by_contra hxk
    obtain ⟨t₀, ht₀, hMt₀⟩ := orlicz_exists_eq_one hM
    have habs : 0 < |x k| := abs_pos.mpr hxk
    have hρ : 0 < |x k| / t₀ := div_pos habs ht₀
    have hsum : 1 ≤ ∑ j : Fin n, M (|x j| / (|x k| / t₀)) := by
      calc (1 : ℝ) = M t₀ := hMt₀.symm
        _ = M (|x k| / (|x k| / t₀)) := by congr 1; field_simp
        _ ≤ ∑ j : Fin n, M (|x j| / (|x k| / t₀)) :=
            Finset.single_le_sum (f := fun j => M (|x j| / (|x k| / t₀)))
              (fun j _ => hM.nonneg _) (Finset.mem_univ k)
    have hle := le_luxemburgNorm_of_ge_one hM x hρ hsum
    linarith
  · intro hx
    apply le_antisymm _ (luxemburgNorm_nonneg hM x)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    apply luxemburgNorm_le_of_sum_le x hε
    simp [hx, hM.zero]

lemma luxemburgNorm_sum_eq_one {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ)
    (hpos : 0 < luxemburgNorm M x) :
    ∑ k : Fin n, M (|x k| / luxemburgNorm M x) = 1 := by
  set lam := luxemburgNorm M x
  have hcont : ContinuousAt (fun r : ℝ => ∑ k : Fin n, M (|x k| / r)) lam := by
    change Tendsto (fun r : ℝ => ∑ k : Fin n, M (|x k| / r)) (nhds lam) (nhds (∑ k : Fin n, M (|x k| / lam)))
    exact tendsto_finset_sum Finset.univ fun k _ =>
      (orlicz_continuous hM).continuousAt.comp
        (continuousAt_const.div continuousAt_id (ne_of_gt hpos))
  apply le_antisymm
  · by_contra hgt
    push_neg at hgt
    have hε : 0 < (∑ k : Fin n, M (|x k| / lam)) - 1 := by linarith
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont _ hε
    have hex : ∃ r ∈ { ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|x k| / ρ) ≤ 1 }, r < lam + δ :=
      exists_lt_of_csInf_lt (luxSet_nonempty hM x) (by change lam < lam + δ; linarith)
    obtain ⟨r, hr, hrlt⟩ := hex
    have hrge : lam ≤ r := csInf_le (luxSet_bddBelow x) hr
    have hdist : dist r lam < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hMdist := hball hdist
    rw [Real.dist_eq] at hMdist
    have h1 := (abs_lt.mp hMdist).1
    linarith [hr.2]
  · by_contra hlt
    push_neg at hlt
    have hε : 0 < 1 - (∑ k : Fin n, M (|x k| / lam)) := by linarith
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont _ hε
    set r := max (lam / 2) (lam - δ / 2)
    have hrpos : 0 < r := lt_of_lt_of_le (half_pos hpos) (le_max_left _ _)
    have hrlt : r < lam := max_lt (by linarith) (by linarith)
    have hdist : dist r lam < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      have : lam - δ / 2 ≤ r := le_max_right _ _
      linarith
    have hMdist := hball hdist
    rw [Real.dist_eq] at hMdist
    have h1 := (abs_lt.mp hMdist).2
    have hle : lam ≤ r := csInf_le (luxSet_bddBelow x) ⟨hrpos, by linarith⟩
    linarith

lemma luxemburgNorm_smul {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} {c : ℝ} (hc : 0 < c)
    (x : Fin n → ℝ) :
    luxemburgNorm M (fun k => c * x k) = c * luxemburgNorm M x := by
  have hle : ∀ {a : ℝ} (_ : 0 < a) (y : Fin n → ℝ),
      luxemburgNorm M (fun k => a * y k) ≤ a * luxemburgNorm M y := by
    intro a ha y
    rw [← div_le_iff₀' ha]
    apply le_csInf (luxSet_nonempty hM y)
    intro r hr
    rw [div_le_iff₀' ha]
    apply luxemburgNorm_le_of_sum_le _ (mul_pos ha hr.1)
    have hEq : ∀ k : Fin n, |a * y k| / (a * r) = |y k| / r := by
      intro k
      rw [abs_mul, abs_of_pos ha, mul_div_mul_left _ _ (ne_of_gt ha)]
    simp_rw [hEq]
    exact hr.2
  apply le_antisymm (hle hc x)
  have h2 := hle (inv_pos.mpr hc) (fun k => c * x k)
  have hsimp : (fun k => c⁻¹ * (c * x k)) = x := by
    funext k
    field_simp
  rw [hsimp] at h2
  calc c * luxemburgNorm M x
      ≤ c * (c⁻¹ * luxemburgNorm M (fun k => c * x k)) := mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
    _ = luxemburgNorm M (fun k => c * x k) := by field_simp

-- Part 3: Direction (⇐)

lemma isPConvex_of_equiv_convex {M : ℝ → ℝ} {p : ℝ} (hM : IsOrliczFunction M) (hp : 1 ≤ p)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ (Ici (0 : ℝ)) φ) (hφ_eq : EquivNearZero (fun u => M (u ^ (1 / p))) φ) :
    IsPConvex M p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A, u₀, hA1, hu₀, hAeq⟩ := hφ_eq
  have hApos : 0 < A := by linarith
  obtain ⟨t₀, ht₀, hMt₀⟩ := orlicz_exists_eq_one hM
  set C : ℝ := max (A ^ 2) (max (t₀ / u₀ ^ (1 / p)) 1)
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCpos : 0 < C := by linarith
  have hCA2 : A ^ 2 ≤ C := le_max_left _ _
  have hCt0 : t₀ / u₀ ^ (1 / p) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht0C : (t₀ / C) ^ p ≤ u₀ := by
    have h1 : t₀ / C ≤ u₀ ^ (1 / p) := by
      rw [div_le_iff₀ hCpos]
      have h2 := (div_le_iff₀ (Real.rpow_pos_of_pos hu₀ _)).mp hCt0
      linarith
    calc (t₀ / C) ^ p
        ≤ (u₀ ^ (1 / p)) ^ p := Real.rpow_le_rpow (div_nonneg (le_of_lt ht₀) (le_of_lt hCpos)) h1 (le_of_lt hp0)
      _ = u₀ := by rw [← Real.rpow_mul (le_of_lt hu₀), one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one]
  refine ⟨C, hCpos, fun m n x => ?_⟩
  set S : ℝ := (∑ j : Fin m, (luxemburgNorm M (x j)) ^ p) ^ (1 / p)
  have hS_nonneg : 0 ≤ S := Real.rpow_nonneg
    (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (luxemburgNorm_nonneg hM (x j)) _)) _
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hsum0 : ∑ j : Fin m, (luxemburgNorm M (x j)) ^ p = 0 := by
      by_contra hne
      have hpos : 0 < ∑ j : Fin m, (luxemburgNorm M (x j)) ^ p :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (luxemburgNorm_nonneg hM (x j)) _)) (Ne.symm hne)
      have := Real.rpow_pos_of_pos hpos (1 / p)
      linarith
    have hx0 : ∀ j k, x j k = 0 := by
      intro j k
      have hj0 : (luxemburgNorm M (x j)) ^ p = 0 := by
        have h := Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Real.rpow_nonneg (luxemburgNorm_nonneg hM (x i)) p) |>.mp hsum0 j (Finset.mem_univ j)
        exact h
      have hnorm0 : luxemburgNorm M (x j) = 0 := by
        by_contra hne
        have hpos : 0 < luxemburgNorm M (x j) := lt_of_le_of_ne (luxemburgNorm_nonneg hM (x j)) (Ne.symm hne)
        exact ne_of_gt (Real.rpow_pos_of_pos hpos p) hj0
      exact (luxemburgNorm_zero_iff hM (x j)).mp hnorm0 k
    have hz0 : (fun k : Fin n => (∑ j : Fin m, |x j k| ^ p) ^ (1 / p)) = fun _ => 0 := by
      funext k
      simp [hx0, Real.zero_rpow (ne_of_gt hp0), Real.zero_rpow (inv_ne_zero (ne_of_gt hp0))]
    rw [hz0, (luxemburgNorm_zero_iff hM _).mpr (fun _ => rfl), ← hS0, mul_zero]
  · set x' : Fin m → Fin n → ℝ := fun j k => S⁻¹ * x j k
    have hnorm_x' : ∀ j, luxemburgNorm M (x' j) = S⁻¹ * luxemburgNorm M (x j) :=
      fun j => luxemburgNorm_smul hM (inv_pos.mpr hSpos) (x j)
    have hsum_w : ∑ j : Fin m, (luxemburgNorm M (x' j)) ^ p = 1 := by
      have h1 : ∀ j : Fin m, (luxemburgNorm M (x' j)) ^ p = (S ^ p)⁻¹ * (luxemburgNorm M (x j)) ^ p := by
        intro j
        rw [hnorm_x' j, Real.mul_rpow (le_of_lt (inv_pos.mpr hSpos)) (luxemburgNorm_nonneg hM (x j)),
          Real.inv_rpow (le_of_lt hSpos)]
      simp_rw [h1, ← Finset.mul_sum]
      have hSp : S ^ p = ∑ j : Fin m, (luxemburgNorm M (x j)) ^ p := by
        dsimp [S]
        rw [← Real.rpow_mul (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (luxemburgNorm_nonneg hM (x j)) _)),
          one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one]
      rw [← hSp]
      exact inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hSpos p))
    set z' : Fin n → ℝ := fun k => (∑ j : Fin m, |x' j k| ^ p) ^ (1 / p)
    have hz_eq : (fun k => (∑ j : Fin m, |x j k| ^ p) ^ (1 / p)) = fun k => S * z' k := by
      funext k
      dsimp [z', x']
      have h1 : ∀ j : Fin m, |S⁻¹ * x j k| ^ p = (S⁻¹) ^ p * |x j k| ^ p := by
        intro j
        rw [abs_mul, abs_of_pos (inv_pos.mpr hSpos),
          Real.mul_rpow (le_of_lt (inv_pos.mpr hSpos)) (abs_nonneg _)]
      simp_rw [h1, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt (inv_pos.mpr hSpos)) _)
        (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _))]
      rw [← Real.rpow_mul (le_of_lt (inv_pos.mpr hSpos)), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hSpos), one_mul]
    rw [hz_eq, luxemburgNorm_smul hM hSpos z', mul_comm C S]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hSpos)
    apply luxemburgNorm_le_of_sum_le z' hCpos
    set w : Fin m → ℝ := fun j => (luxemburgNorm M (x' j)) ^ p
    have hw_nonneg : ∀ j, 0 ≤ w j := fun j => Real.rpow_nonneg (luxemburgNorm_nonneg hM (x' j)) _
    set a : Fin m → Fin n → ℝ := fun j k => (|x' j k| / (C * luxemburgNorm M (x' j))) ^ p
    have ha_mem : ∀ j k, a j k ∈ Icc (0 : ℝ) u₀ := by
      intro j k
      refine ⟨Real.rpow_nonneg (div_nonneg (abs_nonneg _) (mul_nonneg (le_of_lt hCpos) (luxemburgNorm_nonneg hM (x' j)))) _, ?_⟩
      rcases eq_or_lt_of_le (luxemburgNorm_nonneg hM (x' j)) with hj0 | hjpos
      · dsimp [a]
        rw [← hj0, mul_zero, div_zero, Real.zero_rpow (ne_of_gt hp0)]
        exact le_of_lt hu₀
      · have hMle : M (|x' j k| / luxemburgNorm M (x' j)) ≤ M t₀ := by
          rw [hMt₀, ← luxemburgNorm_sum_eq_one hM (x' j) hjpos]
          exact Finset.single_le_sum (f := fun l => M (|x' j l| / luxemburgNorm M (x' j)))
            (fun l _ => hM.nonneg _) (Finset.mem_univ k)
        have hle_t0 : |x' j k| / luxemburgNorm M (x' j) ≤ t₀ := by
          by_contra hgt
          push_neg at hgt
          have := orlicz_strictMono hM (le_of_lt ht₀) (div_nonneg (abs_nonneg _) (le_of_lt hjpos)) hgt
          linarith
        have hle_t0C : |x' j k| / (C * luxemburgNorm M (x' j)) ≤ t₀ / C := by
          rw [mul_comm C, ← div_div]
          exact div_le_div_of_nonneg_right hle_t0 (le_of_lt hCpos)
        calc a j k ≤ (t₀ / C) ^ p := Real.rpow_le_rpow
              (div_nonneg (abs_nonneg _) (mul_nonneg (le_of_lt hCpos) (le_of_lt hjpos))) hle_t0C (le_of_lt hp0)
          _ ≤ u₀ := ht0C
    have hz'_pow : ∀ k : Fin n, (|z' k| / C) ^ p = ∑ j : Fin m, w j * a j k := by
      intro k
      have hz'0 : 0 ≤ z' k := Real.rpow_nonneg (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)) _
      rw [abs_of_nonneg hz'0, Real.div_rpow hz'0 (le_of_lt hCpos)]
      have hzp : (z' k) ^ p = ∑ j : Fin m, |x' j k| ^ p := by
        dsimp [z']
        rw [← Real.rpow_mul (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)),
          one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one]
      rw [hzp, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [← div_eq_mul_inv]
      dsimp [w, a]
      rcases eq_or_lt_of_le (luxemburgNorm_nonneg hM (x' j)) with hj0 | hjpos
      · have hxj0 : x' j k = 0 := (luxemburgNorm_zero_iff hM (x' j)).mp hj0.symm k
        rw [hxj0, abs_zero, Real.zero_rpow (ne_of_gt hp0), zero_div, ← hj0, Real.zero_rpow (ne_of_gt hp0), zero_mul]
      · rw [Real.div_rpow (abs_nonneg _) (mul_nonneg (le_of_lt hCpos) (le_of_lt hjpos)),
          Real.mul_rpow (le_of_lt hCpos) (le_of_lt hjpos)]
        have hlp : (luxemburgNorm M (x' j)) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hjpos p)
        field_simp
    have hstep : ∀ k : Fin n, M (|z' k| / C) ≤ (A ^ 2 / C) * ∑ j : Fin m, w j * M (|x' j k| / luxemburgNorm M (x' j)) := by
      intro k
      have hzk_mem : (|z' k| / C) ^ p ∈ Icc (0 : ℝ) u₀ := by
        rw [hz'_pow k]
        refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hw_nonneg j) (ha_mem j k).1), ?_⟩
        calc ∑ j : Fin m, w j * a j k
            ≤ ∑ j : Fin m, w j * u₀ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ha_mem j k).2 (hw_nonneg j))
          _ = (∑ j : Fin m, w j) * u₀ := (Finset.sum_mul _ _ _).symm
          _ = u₀ := by rw [hsum_w, one_mul]
      have h1 : M (|z' k| / C) ≤ A * φ ((|z' k| / C) ^ p) := by
        have hpow : ((|z' k| / C) ^ p) ^ (1 / p) = |z' k| / C := by
          rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) (le_of_lt hCpos)),
            mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
        have h := (hAeq _ hzk_mem).2
        dsimp only at h
        rwa [hpow] at h
      have h2 : φ ((|z' k| / C) ^ p) ≤ ∑ j : Fin m, w j * φ (a j k) := by
        rw [hz'_pow k]
        simpa [smul_eq_mul] using hφ_conv.map_sum_le (fun j _ => hw_nonneg j) hsum_w (fun j _ => (ha_mem j k).1)
      have h3 : ∀ j : Fin m, φ (a j k) ≤ A * M (|x' j k| / (C * luxemburgNorm M (x' j))) := by
        intro j
        have h := (hAeq (a j k) (ha_mem j k)).1
        dsimp only at h
        have hpow : (a j k) ^ (1 / p) = |x' j k| / (C * luxemburgNorm M (x' j)) := by
          dsimp [a]
          rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) (mul_nonneg (le_of_lt hCpos) (luxemburgNorm_nonneg hM (x' j)))),
            mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
        rw [hpow] at h
        calc φ (a j k) = A * (A⁻¹ * φ (a j k)) := by field_simp
          _ ≤ A * M (|x' j k| / (C * luxemburgNorm M (x' j))) := mul_le_mul_of_nonneg_left h (le_of_lt hApos)
      have h4 : ∀ j : Fin m, M (|x' j k| / (C * luxemburgNorm M (x' j))) ≤ C⁻¹ * M (|x' j k| / luxemburgNorm M (x' j)) := by
        intro j
        have hEq : |x' j k| / (C * luxemburgNorm M (x' j)) = C⁻¹ * (|x' j k| / luxemburgNorm M (x' j)) := by ring
        rw [hEq]
        exact orlicz_mul_le hM (le_of_lt (inv_pos.mpr hCpos)) ((inv_le_one₀ hCpos).mpr hC1)
      calc M (|z' k| / C)
          ≤ A * φ ((|z' k| / C) ^ p) := h1
        _ ≤ A * ∑ j : Fin m, w j * φ (a j k) := mul_le_mul_of_nonneg_left h2 (le_of_lt hApos)
        _ ≤ A * ∑ j : Fin m, w j * (A * (C⁻¹ * M (|x' j k| / luxemburgNorm M (x' j)))) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hApos)
            apply Finset.sum_le_sum
            intro j _
            apply mul_le_mul_of_nonneg_left _ (hw_nonneg j)
            exact le_trans (h3 j) (mul_le_mul_of_nonneg_left (h4 j) (le_of_lt hApos))
        _ = (A ^ 2 / C) * ∑ j : Fin m, w j * M (|x' j k| / luxemburgNorm M (x' j)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
    calc ∑ k : Fin n, M (|z' k| / C)
        ≤ ∑ k : Fin n, (A ^ 2 / C) * ∑ j : Fin m, w j * M (|x' j k| / luxemburgNorm M (x' j)) :=
          Finset.sum_le_sum (fun k _ => hstep k)
      _ = (A ^ 2 / C) * ∑ k : Fin n, ∑ j : Fin m, w j * M (|x' j k| / luxemburgNorm M (x' j)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (A ^ 2 / C) * ∑ j : Fin m, w j * ∑ k : Fin n, M (|x' j k| / luxemburgNorm M (x' j)) := by
          rw [Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
      _ ≤ (A ^ 2 / C) * ∑ j : Fin m, w j * 1 := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg A) (le_of_lt hCpos))
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_left _ (hw_nonneg j)
          rcases eq_or_lt_of_le (luxemburgNorm_nonneg hM (x' j)) with hj0 | hjpos
          · simp [← hj0, hM.zero]
          · exact le_of_eq (luxemburgNorm_sum_eq_one hM (x' j) hjpos)
      _ = A ^ 2 / C := by simp [hsum_w]
      _ ≤ 1 := (div_le_one hCpos).mpr hCA2

lemma isQConcave_of_equiv_concave {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {ψ : ℝ → ℝ} (hψ_conc : ConcaveOn ℝ (Ici (0 : ℝ)) ψ) (hψ0 : ψ 0 = 0)
    (hψ_eq : EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) ψ) :
    IsQConcave M 2 := by
  obtain ⟨A, u₀, hA1, hu₀, hAeq⟩ := hψ_eq
  have hApos : 0 < A := by linarith
  obtain ⟨t₀, ht₀, hMt₀⟩ := orlicz_exists_eq_one hM
  set s₀ : ℝ := u₀ ^ (1 / 2 : ℝ)
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos hu₀ _
  have hs₀_sq : s₀ ^ 2 = u₀ := by
    rw [← Real.rpow_natCast s₀ 2]
    dsimp [s₀]
    rw [← Real.rpow_mul (le_of_lt hu₀)]
    norm_num
  set c : ℝ := min 1 (s₀ / t₀)
  have hcpos : 0 < c := lt_min one_pos (div_pos hs₀ ht₀)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hct0 : c * t₀ ≤ s₀ := by
    calc c * t₀ ≤ (s₀ / t₀) * t₀ := mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt ht₀)
      _ = s₀ := div_mul_cancel₀ s₀ (ne_of_gt ht₀)
  set δ : ℝ := min (M (c * s₀)) (A⁻¹ * A⁻¹ * c ^ 2)
  have hδpos : 0 < δ := lt_min (hM.pos _ (mul_pos hcpos hs₀)) (by positivity)
  have hδ_bound : ∀ t ∈ Icc (0 : ℝ) t₀, δ * M t ≤ M (c * t) := by
    intro t ht
    by_cases hts : t ≤ s₀
    · have ht2 : t ^ 2 ∈ Icc (0 : ℝ) u₀ := by
        refine ⟨sq_nonneg t, ?_⟩
        rw [← hs₀_sq]
        exact sq_le_sq' (by linarith [ht.1]) hts
      have hct2 : (c * t) ^ 2 ∈ Icc (0 : ℝ) u₀ := by
        refine ⟨sq_nonneg _, ?_⟩
        rw [← hs₀_sq]
        exact sq_le_sq' (by nlinarith [ht.1]) (by nlinarith [ht.1])
      have hψ_scale : c ^ 2 * ψ (t ^ 2) ≤ ψ ((c * t) ^ 2) := by
        have hc2_1 : c ^ 2 ≤ 1 := by nlinarith
        have h := hψ_conc.2 ht2.1 (le_refl (0 : ℝ)) (sq_nonneg c) (sub_nonneg.mpr hc2_1) (add_sub_cancel _ _)
        simp only [smul_eq_mul, mul_zero, add_zero, hψ0] at h
        have hmul : c ^ 2 * t ^ 2 = (c * t) ^ 2 := by ring
        rwa [hmul] at h
      have h1 : A⁻¹ * ψ ((c * t) ^ 2) ≤ M (c * t) := by
        have h := (hAeq _ hct2).1
        dsimp only at h
        have hpow : ((c * t) ^ 2) ^ (1 / 2 : ℝ) = c * t := by
          rw [← Real.rpow_natCast (c * t) 2, ← Real.rpow_mul (mul_nonneg (le_of_lt hcpos) ht.1)]
          norm_num
        rwa [hpow] at h
      have h2 : M t ≤ A * ψ (t ^ 2) := by
        have h := (hAeq _ ht2).2
        dsimp only at h
        have hpow : (t ^ 2) ^ (1 / 2 : ℝ) = t := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1]
          norm_num
        rwa [hpow] at h
      have h3 : A⁻¹ * M t ≤ ψ (t ^ 2) := by
        calc A⁻¹ * M t ≤ A⁻¹ * (A * ψ (t ^ 2)) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hApos))
          _ = ψ (t ^ 2) := by field_simp
      calc δ * M t ≤ (A⁻¹ * A⁻¹ * c ^ 2) * M t := mul_le_mul_of_nonneg_right (min_le_right _ _) (hM.nonneg t)
        _ = A⁻¹ * (c ^ 2 * (A⁻¹ * M t)) := by ring
        _ ≤ A⁻¹ * (c ^ 2 * ψ (t ^ 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg c)) (inv_nonneg.mpr (le_of_lt hApos))
        _ ≤ A⁻¹ * ψ ((c * t) ^ 2) := mul_le_mul_of_nonneg_left hψ_scale (inv_nonneg.mpr (le_of_lt hApos))
        _ ≤ M (c * t) := h1
    · push_neg at hts
      have hMt : M t ≤ 1 := by
        rw [← hMt₀]
        exact orlicz_mono hM ht.1 (le_of_lt ht₀) ht.2
      calc δ * M t ≤ δ * 1 := mul_le_mul_of_nonneg_left hMt (le_of_lt hδpos)
        _ = δ := mul_one δ
        _ ≤ M (c * s₀) := min_le_left _ _
        _ ≤ M (c * t) := orlicz_mono hM (mul_nonneg (le_of_lt hcpos) (le_of_lt hs₀))
            (mul_nonneg (le_of_lt hcpos) ht.1) (mul_le_mul_of_nonneg_left (le_of_lt hts) (le_of_lt hcpos))
  set C : ℝ := max 1 (c * A ^ 2 / δ)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, fun m n x => ?_⟩
  set z : Fin n → ℝ := fun k => (∑ j : Fin m, |x j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  rcases eq_or_lt_of_le (luxemburgNorm_nonneg hM z) with hz0 | hzpos
  · have hzk0 : ∀ k, z k = 0 := (luxemburgNorm_zero_iff hM z).mp hz0.symm
    have hx0 : ∀ j k, x j k = 0 := by
      intro j k
      have h1 : (∑ i : Fin m, |x i k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = 0 := hzk0 k
      have hsum0 : ∑ i : Fin m, |x i k| ^ (2 : ℝ) = 0 := by
        by_contra hne
        have hpos : 0 < ∑ i : Fin m, |x i k| ^ (2 : ℝ) :=
          lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)) (Ne.symm hne)
        exact ne_of_gt (Real.rpow_pos_of_pos hpos _) h1
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Real.rpow_nonneg (abs_nonneg _) (2 : ℝ))).mp hsum0 j (Finset.mem_univ j)
      by_contra hne
      exact ne_of_gt (Real.rpow_pos_of_pos (abs_pos.mpr hne) (2 : ℝ)) hj0
    have hnorm0 : ∀ j, luxemburgNorm M (x j) = 0 :=
      fun j => (luxemburgNorm_zero_iff hM (x j)).mpr (hx0 j)
    simp [hnorm0, ← hz0]
  · set nz := luxemburgNorm M z
    set x' : Fin m → Fin n → ℝ := fun j k => nz⁻¹ * x j k
    set z' : Fin n → ℝ := fun k => (∑ j : Fin m, |x' j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    have hnorm_x' : ∀ j, luxemburgNorm M (x' j) = nz⁻¹ * luxemburgNorm M (x j) :=
      fun j => luxemburgNorm_smul hM (inv_pos.mpr hzpos) (x j)
    have hz'_eq : z = fun k => nz * z' k := by
      funext k
      dsimp [z, z', x']
      have h1 : ∀ j : Fin m, |nz⁻¹ * x j k| ^ (2 : ℝ) = (nz⁻¹) ^ (2 : ℝ) * |x j k| ^ (2 : ℝ) := by
        intro j
        rw [abs_mul, abs_of_pos (inv_pos.mpr hzpos),
          Real.mul_rpow (le_of_lt (inv_pos.mpr hzpos)) (abs_nonneg _)]
      simp_rw [h1, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt (inv_pos.mpr hzpos)) _)
        (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _))]
      rw [← Real.rpow_mul (le_of_lt (inv_pos.mpr hzpos))]
      norm_num
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hzpos), one_mul]
    have hnorm_z' : luxemburgNorm M z' = 1 := by
      have h := luxemburgNorm_smul hM hzpos z'
      rw [← hz'_eq] at h
      have h1 : nz * 1 = nz * luxemburgNorm M z' := by linarith
      exact (mul_left_cancel₀ (ne_of_gt hzpos) h1).symm
    set S : ℝ := (∑ j : Fin m, (luxemburgNorm M (x' j)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    have hLHS : (∑ j : Fin m, (luxemburgNorm M (x j)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = nz * S := by
      dsimp [S]
      have h1 : ∀ j : Fin m, (luxemburgNorm M (x' j)) ^ (2 : ℝ) = (nz⁻¹) ^ (2 : ℝ) * (luxemburgNorm M (x j)) ^ (2 : ℝ) := by
        intro j
        rw [hnorm_x' j, Real.mul_rpow (le_of_lt (inv_pos.mpr hzpos)) (luxemburgNorm_nonneg hM (x j))]
      simp_rw [h1, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt (inv_pos.mpr hzpos)) _)
        (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (luxemburgNorm_nonneg hM (x j)) _))]
      rw [← Real.rpow_mul (le_of_lt (inv_pos.mpr hzpos))]
      norm_num
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hzpos), one_mul]
    rw [hLHS, mul_comm C nz]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hzpos)
    by_cases hSc : S ≤ c
    · linarith
    · push_neg at hSc
      have hSpos : 0 < S := lt_trans hcpos hSc
      have hS2 : S ^ 2 = ∑ j : Fin m, (luxemburgNorm M (x' j)) ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast S 2]
        dsimp [S]
        rw [← Real.rpow_mul (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (luxemburgNorm_nonneg hM (x' j)) _))]
        norm_num
      set w : Fin m → ℝ := fun j => (luxemburgNorm M (x' j)) ^ (2 : ℝ) / S ^ 2
      have hw_nonneg : ∀ j, 0 ≤ w j := fun j =>
        div_nonneg (Real.rpow_nonneg (luxemburgNorm_nonneg hM (x' j)) _) (sq_nonneg S)
      have hsum_w : ∑ j : Fin m, w j = 1 := by
        dsimp [w]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← hS2, mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hSpos))]
      set a : Fin m → Fin n → ℝ := fun j k => (c * |x' j k| / luxemburgNorm M (x' j)) ^ 2
      have ha_mem : ∀ j k, a j k ∈ Icc (0 : ℝ) u₀ := by
        intro j k
        refine ⟨sq_nonneg _, ?_⟩
        rcases eq_or_lt_of_le (luxemburgNorm_nonneg hM (x' j)) with hj0 | hjpos
        · dsimp [a]
          rw [← hj0, div_zero, zero_pow (by norm_num)]
          exact le_of_lt hu₀
        · have hMle : M (|x' j k| / luxemburgNorm M (x' j)) ≤ M t₀ := by
            rw [hMt₀, ← luxemburgNorm_sum_eq_one hM (x' j) hjpos]
            exact Finset.single_le_sum (f := fun l => M (|x' j l| / luxemburgNorm M (x' j)))
              (fun l _ => hM.nonneg _) (Finset.mem_univ k)
          have hle_t0 : |x' j k| / luxemburgNorm M (x' j) ≤ t₀ := by
            by_contra hgt
            push_neg at hgt
            have := orlicz_strictMono hM (le_of_lt ht₀) (div_nonneg (abs_nonneg _) (le_of_lt hjpos)) hgt
            linarith
          have hle_s0 : c * |x' j k| / luxemburgNorm M (x' j) ≤ s₀ := by
            rw [mul_div_assoc]
            exact le_trans (mul_le_mul_of_nonneg_left hle_t0 (le_of_lt hcpos)) hct0
          rw [← hs₀_sq]
          exact sq_le_sq' (by linarith [div_nonneg (mul_nonneg (le_of_lt hcpos) (abs_nonneg (x' j k))) (le_of_lt hjpos)]) hle_s0
      have hz'_sq : ∀ k : Fin n, (c * z' k / S) ^ 2 = ∑ j : Fin m, w j * a j k := by
        intro k
        have hz'0 : 0 ≤ z' k := Real.rpow_nonneg (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)) _
        have hz2 : (z' k) ^ 2 = ∑ j : Fin m, |x' j k| ^ (2 : ℝ) := by
          rw [← Real.rpow_natCast (z' k) 2]
          dsimp [z']
          rw [← Real.rpow_mul (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _))]
          norm_num
        have h1 : (c * z' k / S) ^ 2 = (c ^ 2 / S ^ 2) * (z' k) ^ 2 := by ring
        rw [h1, hz2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [w, a]
        rcases eq_or_lt_of_le (luxemburgNorm_nonneg hM (x' j)) with hj0 | hjpos
        · have hxj0 : x' j k = 0 := (luxemburgNorm_zero_iff hM (x' j)).mp hj0.symm k
          rw [hxj0, abs_zero, Real.zero_rpow (by norm_num), mul_zero, mul_zero, zero_div, zero_pow (by norm_num), mul_zero]
        · have h2 : (luxemburgNorm M (x' j)) ^ (2 : ℝ) = (luxemburgNorm M (x' j)) ^ 2 := by
            rw [← Real.rpow_natCast]; norm_num
          have h3 : |x' j k| ^ (2 : ℝ) = |x' j k| ^ 2 := by
            rw [← Real.rpow_natCast]; norm_num
          rw [h2, h3]
          have hlp : luxemburgNorm M (x' j) ≠ 0 := ne_of_gt hjpos
          field_simp
      have hlower : ∀ k : Fin n, A⁻¹ * A⁻¹ * δ * ∑ j : Fin m, w j * M (|x' j k| / luxemburgNorm M (x' j)) ≤ M (c * z' k / S) := by
        intro k
        have hz'0 : 0 ≤ z' k := Real.rpow_nonneg (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)) _
        have hzk_mem : (c * z' k / S) ^ 2 ∈ Icc (0 : ℝ) u₀ := by
          rw [hz'_sq k]
          refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hw_nonneg j) (ha_mem j k).1), ?_⟩
          calc ∑ j : Fin m, w j * a j k
              ≤ ∑ j : Fin m, w j * u₀ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ha_mem j k).2 (hw_nonneg j))
            _ = (∑ j : Fin m, w j) * u₀ := (Finset.sum_mul _ _ _).symm
            _ = u₀ := by rw [hsum_w, one_mul]
        have h1 : A⁻¹ * ψ ((c * z' k / S) ^ 2) ≤ M (c * z' k / S) := by
          have h := (hAeq _ hzk_mem).1
          dsimp only at h
          have hpow : ((c * z' k / S) ^ 2) ^ (1 / 2 : ℝ) = c * z' k / S := by
            rw [← Real.rpow_natCast (c * z' k / S) 2,
              ← Real.rpow_mul (div_nonneg (mul_nonneg (le_of_lt hcpos) hz'0) (le_of_lt hSpos))]
            norm_num
          rwa [hpow] at h
        have h2 : ∑ j : Fin m, w j * ψ (a j k) ≤ ψ ((c * z' k / S) ^ 2) := by
          rw [hz'_sq k]
          simpa [smul_eq_mul] using hψ_conc.le_map_sum (fun j _ => hw_nonneg j) hsum_w (fun j _ => (ha_mem j k).1)
        have h3 : ∀ j : Fin m, A⁻¹ * M (c * |x' j k| / luxemburgNorm M (x' j)) ≤ ψ (a j k) := by
          intro j
          have h := (hAeq (a j k) (ha_mem j k)).2
          have hpow : (a j k) ^ (1 / 2 : ℝ) = c * |x' j k| / luxemburgNorm M (x' j) := by
            dsimp [a]
            rw [← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (div_nonneg (mul_nonneg (le_of_lt hcpos) (abs_nonneg _)) (luxemburgNorm_nonneg hM (x' j)))]
            norm_num
          dsimp only at h
          rw [hpow] at h
          calc A⁻¹ * M (c * |x' j k| / luxemburgNorm M (x' j))
              ≤ A⁻¹ * (A * ψ (a j k)) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt hApos))
            _ = ψ (a j k) := by field_simp
        have h4 : ∀ j : Fin m, δ * M (|x' j k| / luxemburgNorm M (x' j)) ≤ M (c * |x' j k| / luxemburgNorm M (x' j)) := by
          intro j
          rw [mul_div_assoc]
          rcases eq_or_lt_of_le (luxemburgNorm_nonneg hM (x' j)) with hj0 | hjpos
          · rw [← hj0, div_zero, mul_zero, hM.zero, mul_zero]
          · apply hδ_bound
            refine ⟨div_nonneg (abs_nonneg _) (le_of_lt hjpos), ?_⟩
            have hMle : M (|x' j k| / luxemburgNorm M (x' j)) ≤ M t₀ := by
              rw [hMt₀, ← luxemburgNorm_sum_eq_one hM (x' j) hjpos]
              exact Finset.single_le_sum (f := fun l => M (|x' j l| / luxemburgNorm M (x' j)))
                (fun l _ => hM.nonneg _) (Finset.mem_univ k)
            by_contra hgt
            push_neg at hgt
            have := orlicz_strictMono hM (le_of_lt ht₀) (div_nonneg (abs_nonneg _) (le_of_lt hjpos)) hgt
            linarith
        calc A⁻¹ * A⁻¹ * δ * ∑ j : Fin m, w j * M (|x' j k| / luxemburgNorm M (x' j))
            = A⁻¹ * ∑ j : Fin m, w j * (A⁻¹ * (δ * M (|x' j k| / luxemburgNorm M (x' j)))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
          _ ≤ A⁻¹ * ∑ j : Fin m, w j * ψ (a j k) := by
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hApos))
              apply Finset.sum_le_sum
              intro j _
              apply mul_le_mul_of_nonneg_left _ (hw_nonneg j)
              exact le_trans (mul_le_mul_of_nonneg_left (h4 j) (inv_nonneg.mpr (le_of_lt hApos))) (h3 j)
          _ ≤ A⁻¹ * ψ ((c * z' k / S) ^ 2) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hApos))
          _ ≤ M (c * z' k / S) := h1
      have hsum_lower : A⁻¹ * A⁻¹ * δ ≤ ∑ k : Fin n, M (c * z' k / S) := by
        calc A⁻¹ * A⁻¹ * δ
            = A⁻¹ * A⁻¹ * δ * ∑ j : Fin m, w j := by rw [hsum_w, mul_one]
          _ = A⁻¹ * A⁻¹ * δ * ∑ j : Fin m, w j * ∑ k : Fin n, M (|x' j k| / luxemburgNorm M (x' j)) := by
              congr 1
              apply Finset.sum_congr rfl
              intro j _
              rcases eq_or_lt_of_le (luxemburgNorm_nonneg hM (x' j)) with hj0 | hjpos
              · dsimp [w]
                rw [← hj0, Real.zero_rpow (by norm_num), zero_div, zero_mul]
              · rw [luxemburgNorm_sum_eq_one hM (x' j) hjpos, mul_one]
          _ = ∑ k : Fin n, A⁻¹ * A⁻¹ * δ * ∑ j : Fin m, w j * M (|x' j k| / luxemburgNorm M (x' j)) := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
          _ ≤ ∑ k : Fin n, M (c * z' k / S) := Finset.sum_le_sum (fun k _ => hlower k)
      have hsum_upper : ∑ k : Fin n, M (c * z' k / S) ≤ c / S := by
        have h1 : ∀ k : Fin n, M (c * z' k / S) ≤ (c / S) * M (|z' k| / 1) := by
          intro k
          have hz'0 : 0 ≤ z' k := Real.rpow_nonneg (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)) _
          rw [abs_of_nonneg hz'0, div_one]
          have hEq : c * z' k / S = (c / S) * z' k := by ring
          rw [hEq]
          exact orlicz_mul_le hM (div_nonneg (le_of_lt hcpos) (le_of_lt hSpos)) ((div_le_one hSpos).mpr (le_of_lt hSc))
        calc ∑ k : Fin n, M (c * z' k / S)
            ≤ ∑ k : Fin n, (c / S) * M (|z' k| / 1) := Finset.sum_le_sum (fun k _ => h1 k)
          _ = (c / S) * ∑ k : Fin n, M (|z' k| / luxemburgNorm M z') := by
              rw [← Finset.mul_sum, hnorm_z']
          _ = c / S := by
              rw [luxemburgNorm_sum_eq_one hM z' (by linarith), mul_one]
      have hS_bound : S ≤ c * A ^ 2 / δ := by
        have h := le_trans hsum_lower hsum_upper
        rw [le_div_iff₀ hSpos] at h
        rw [le_div_iff₀ hδpos]
        have hA2 : 0 < A ^ 2 := sq_pos_of_pos hApos
        have h' : S * δ ≤ c * A ^ 2 := by
          calc S * δ = A ^ 2 * (A⁻¹ * A⁻¹ * δ * S) := by field_simp
            _ ≤ A ^ 2 * c := mul_le_mul_of_nonneg_left h (le_of_lt hA2)
            _ = c * A ^ 2 := mul_comm _ _
        exact h'
      exact le_trans hS_bound (le_max_right _ _)

-- Part 4: Disjoint block vectors and Direction (⇒)

def blockVec (m L : ℕ) (t : ℝ) : Fin m → Fin (m * L) → ℝ :=
  fun j k => if (finProdFinEquiv.symm k).1 = j then t else 0

lemma blockVec_sum {M : ℝ → ℝ} (hM : IsOrliczFunction M) {m L : ℕ} {t ρ : ℝ}
    (ht : 0 ≤ t) (j : Fin m) :
    ∑ k : Fin (m * L), M (|blockVec m L t j k| / ρ) = (L : ℝ) * M (t / ρ) := by
  have h1 := Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin m × Fin L => M (|blockVec m L t j (finProdFinEquiv p)| / ρ))
    (fun k : Fin (m * L) => M (|blockVec m L t j k| / ρ))
    (fun _ => rfl)
  rw [← h1, Fintype.sum_prod_type]
  have h2 : ∀ i : Fin m, ∑ l : Fin L, M (|blockVec m L t j (finProdFinEquiv (i, l))| / ρ) =
      if i = j then (L : ℝ) * M (t / ρ) else 0 := by
    intro i
    dsimp [blockVec]
    simp only [Equiv.symm_apply_apply]
    split_ifs with h
    · simp [abs_of_nonneg ht]
    · simp [hM.zero]
  simp_rw [h2]
  simp

lemma blockVec_agg {m L : ℕ} {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (k : Fin (m * L)) :
    (∑ j : Fin m, |blockVec m L t j k| ^ q) ^ (1 / q) = t := by
  set j₀ := (finProdFinEquiv.symm k).1
  have h1 : ∀ j : Fin m, |blockVec m L t j k| ^ q = if j = j₀ then t ^ q else 0 := by
    intro j
    by_cases h : j = j₀
    · simp [blockVec, j₀, h, abs_of_nonneg ht]
    · have h' : (finProdFinEquiv.symm k).1 ≠ j := fun heq => h heq.symm
      dsimp [blockVec]
      rw [if_neg h', if_neg h, abs_zero, Real.zero_rpow (ne_of_gt hq)]
  simp_rw [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Real.rpow_mul ht, mul_one_div_cancel (ne_of_gt hq), Real.rpow_one]

lemma quasi_decreasing_of_isQConcave {M : ℝ → ℝ} (hM : IsOrliczFunction M) (hQ : IsQConcave M 2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s t : ℝ, 0 < s → s ≤ t → M t ≤ 1 → M t / t ^ 2 ≤ K * (M s / s ^ 2) := by
  obtain ⟨C, hC, hC_ineq⟩ := hQ
  refine ⟨max 2 (4 * C ^ 2), le_trans (by norm_num) (le_max_left _ _), fun s t hs hst hMt1 => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hMs : 0 < M s := hM.pos s hs
  have hMt : 0 < M t := hM.pos t ht
  by_cases hcase : M t < 2 * M s
  · have h1 : M t / t ^ 2 ≤ (2 * M s) / s ^ 2 := by
      calc M t / t ^ 2 ≤ (2 * M s) / t ^ 2 := div_le_div_of_nonneg_right (le_of_lt hcase) (sq_nonneg t)
        _ ≤ (2 * M s) / s ^ 2 := div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hs)
            (sq_le_sq' (by linarith) hst)
    calc M t / t ^ 2 ≤ 2 * (M s / s ^ 2) := by linarith [mul_div_assoc (2 : ℝ) (M s) (s ^ 2)]
      _ ≤ max 2 (4 * C ^ 2) * (M s / s ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (le_of_lt hMs) (sq_nonneg s))
  · push_neg at hcase
    set L : ℕ := Nat.ceil (1 / M t)
    have hL_ge : 1 / M t ≤ (L : ℝ) := Nat.le_ceil _
    have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le (div_pos one_pos hMt) hL_ge
    have hL_le : (L : ℝ) ≤ 2 / M t := by
      have h1 : (L : ℝ) < 1 / M t + 1 := Nat.ceil_lt_add_one (div_nonneg zero_le_one (le_of_lt hMt))
      have h2 : (1 : ℝ) ≤ 1 / M t := (one_le_div hMt).mpr hMt1
      have h3 : 1 / M t + 1 / M t = 2 / M t := by ring
      linarith
    have hLMt : 1 ≤ (L : ℝ) * M t := by
      rwa [div_le_iff₀ hMt] at hL_ge
    have hLMs_le : (L : ℝ) * M s ≤ 1 := by
      calc (L : ℝ) * M s ≤ (2 / M t) * M s := mul_le_mul_of_nonneg_right hL_le (le_of_lt hMs)
        _ = (2 * M s) / M t := by ring
        _ ≤ 1 := (div_le_one hMt).mpr hcase
    set m : ℕ := Nat.floor (1 / ((L : ℝ) * M s))
    have hLMs_pos : 0 < (L : ℝ) * M s := mul_pos hL_pos hMs
    have hm_ge1 : (1 : ℝ) ≤ m := by
      have h1 : (1 : ℕ) ≤ 1 / ((L : ℝ) * M s) := by
        simpa using (one_le_div hLMs_pos).mpr hLMs_le
      exact_mod_cast Nat.le_floor h1
    have hm_le : (m : ℝ) ≤ 1 / ((L : ℝ) * M s) := Nat.floor_le (div_nonneg zero_le_one (le_of_lt hLMs_pos))
    have hm_gt : 1 / ((L : ℝ) * M s) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmLMs : (m : ℝ) * (L : ℝ) * M s ≤ 1 := by
      calc (m : ℝ) * (L : ℝ) * M s = (m : ℝ) * ((L : ℝ) * M s) := by ring
        _ ≤ (1 / ((L : ℝ) * M s)) * ((L : ℝ) * M s) := mul_le_mul_of_nonneg_right hm_le (le_of_lt hLMs_pos)
        _ = 1 := div_mul_cancel₀ 1 (ne_of_gt hLMs_pos)
    have hnorm_xj : ∀ j : Fin m, 1 ≤ luxemburgNorm M (blockVec m L t j) := by
      intro j
      apply le_luxemburgNorm_of_ge_one hM _ one_pos
      rw [blockVec_sum hM (le_of_lt ht) j, div_one]
      exact hLMt
    have hnorm_z : luxemburgNorm M (fun k => (∑ j : Fin m, |blockVec m L t j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤ t / s := by
      apply luxemburgNorm_le_of_sum_le _ (div_pos ht hs)
      have hEq : ∀ k : Fin (m * L), |(∑ j : Fin m, |blockVec m L t j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)| / (t / s) = s := by
        intro k
        rw [blockVec_agg (le_of_lt ht) (by norm_num), abs_of_pos ht]
        field_simp
      simp_rw [hEq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      exact hmLMs
    have hineq := hC_ineq m (m * L) (blockVec m L t)
    have hLHS : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (∑ j : Fin m, (luxemburgNorm M (blockVec m L t j)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : (m : ℝ) ≤ ∑ j : Fin m, (luxemburgNorm M (blockVec m L t j)) ^ (2 : ℝ) := by
        calc (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) := by simp
          _ ≤ ∑ j : Fin m, (luxemburgNorm M (blockVec m L t j)) ^ (2 : ℝ) := by
              apply Finset.sum_le_sum
              intro j _
              simpa using Real.rpow_le_rpow zero_le_one (hnorm_xj j) (by norm_num : (0 : ℝ) ≤ 2)
      exact Real.rpow_le_rpow (Nat.cast_nonneg m) h1 (by norm_num)
    have hm_sqrt : (m : ℝ) ^ (1 / 2 : ℝ) ≤ C * (t / s) :=
      le_trans hLHS (le_trans hineq (mul_le_mul_of_nonneg_left hnorm_z (le_of_lt hC)))
    have hm_sq : (m : ℝ) ≤ C ^ 2 * (t / s) ^ 2 := by
      have h1 := sq_le_sq' (by linarith [Real.rpow_nonneg (Nat.cast_nonneg m) (1 / 2 : ℝ), mul_nonneg (le_of_lt hC) (div_nonneg (le_of_lt ht) (le_of_lt hs))]) hm_sqrt
      have h2 : ((m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (m : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg m)]
        norm_num
      rw [h2, mul_pow] at h1
      exact h1
    have hbound : M t / (2 * M s) ≤ 2 * C ^ 2 * (t / s) ^ 2 := by
      have h1 : M t / (2 * M s) ≤ 1 / ((L : ℝ) * M s) := by
        rw [div_le_div_iff₀ (mul_pos two_pos hMs) hLMs_pos]
        have h2 : (L : ℝ) * M t ≤ 2 := by rwa [le_div_iff₀ hMt] at hL_le
        nlinarith
      linarith
    have hfinal : M t / t ^ 2 ≤ (4 * C ^ 2) * (M s / s ^ 2) := by
      rw [div_le_iff₀ (sq_pos_of_pos ht)]
      have h1 : M t ≤ 4 * C ^ 2 * (t / s) ^ 2 * M s := by
        have := (div_le_iff₀ (mul_pos two_pos hMs)).mp hbound
        linarith
      calc M t ≤ 4 * C ^ 2 * (t / s) ^ 2 * M s := h1
        _ = 4 * C ^ 2 * (M s / s ^ 2) * t ^ 2 := by field_simp
    exact le_trans hfinal (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (le_of_lt hMs) (sq_nonneg s)))

lemma quasi_increasing_of_isPConvex {M : ℝ → ℝ} {p : ℝ} (hM : IsOrliczFunction M) (hp : 1 ≤ p)
    (hP : IsPConvex M p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s t : ℝ, 0 < s → s ≤ t → M t ≤ 1 / 2 → M s / s ^ p ≤ K * (M t / t ^ p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, hC_ineq⟩ := hP
  refine ⟨max 1 (4 * C ^ p), le_max_left _ _, fun s t hs hst hMt_half => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hMs : 0 < M s := hM.pos s hs
  have hMt : 0 < M t := hM.pos t ht
  set L : ℕ := Nat.floor (1 / M t)
  have h1Mt : 2 ≤ 1 / M t := by
    rw [le_div_iff₀ hMt]
    linarith
  have hL_le : (L : ℝ) ≤ 1 / M t := Nat.floor_le (div_nonneg zero_le_one (le_of_lt hMt))
  have hL_gt : 1 / M t < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL_ge1 : (1 : ℝ) ≤ L := by
    have h1 : ((1 : ℕ) : ℝ) ≤ 1 / M t := by push_cast; linarith
    exact_mod_cast Nat.le_floor h1
  have hL_ge_half : 1 / (2 * M t) ≤ (L : ℝ) := by
    have : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith
    have h2 : 1 / M t ≤ 2 * (L : ℝ) := by linarith
    rw [div_le_iff₀ (mul_pos two_pos hMt)]
    have h3 := (div_le_iff₀ hMt).mp h2
    linarith
  have hLMt : (L : ℝ) * M t ≤ 1 := by rwa [le_div_iff₀ hMt] at hL_le
  have hLMs_pos : 0 < (L : ℝ) * M s := mul_pos (by linarith) hMs
  have hLMs_le1 : (L : ℝ) * M s ≤ 1 := by
    have hMst : M s ≤ M t := orlicz_mono hM (le_of_lt hs) (le_of_lt ht) hst
    exact le_trans (mul_le_mul_of_nonneg_left hMst (by linarith)) hLMt
  set m : ℕ := Nat.ceil (1 / ((L : ℝ) * M s))
  have hm_ge : 1 / ((L : ℝ) * M s) ≤ (m : ℝ) := Nat.le_ceil _
  have hmLMs : 1 ≤ (m : ℝ) * (L : ℝ) * M s := by
    have h := (div_le_iff₀ hLMs_pos).mp hm_ge
    linarith
  have hm_le : (m : ℝ) ≤ 4 * M t / M s := by
    have h1 : (m : ℝ) < 1 / ((L : ℝ) * M s) + 1 := Nat.ceil_lt_add_one (div_nonneg zero_le_one (le_of_lt hLMs_pos))
    have h2 : (1 : ℝ) ≤ 1 / ((L : ℝ) * M s) := (one_le_div hLMs_pos).mpr hLMs_le1
    have h3 : (m : ℝ) ≤ 2 / ((L : ℝ) * M s) := by
      have h4 : 1 / ((L : ℝ) * M s) + 1 / ((L : ℝ) * M s) = 2 / ((L : ℝ) * M s) := by ring
      linarith
    calc (m : ℝ) ≤ 2 / ((L : ℝ) * M s) := h3
      _ ≤ 2 / ((1 / (2 * M t)) * M s) := div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (div_pos one_pos (mul_pos two_pos hMt)) hMs)
          (mul_le_mul_of_nonneg_right hL_ge_half (le_of_lt hMs))
      _ = 4 * M t / M s := by field_simp; ring
  have hnorm_xj : ∀ j : Fin m, luxemburgNorm M (blockVec m L t j) ≤ 1 := by
    intro j
    apply luxemburgNorm_le_of_sum_le _ one_pos
    rw [blockVec_sum hM (le_of_lt ht) j, div_one]
    exact hLMt
  have hnorm_z : t / s ≤ luxemburgNorm M (fun k => (∑ j : Fin m, |blockVec m L t j k| ^ p) ^ (1 / p)) := by
    apply le_luxemburgNorm_of_ge_one hM _ (div_pos ht hs)
    have hEq : ∀ k : Fin (m * L), |(∑ j : Fin m, |blockVec m L t j k| ^ p) ^ (1 / p)| / (t / s) = s := by
      intro k
      rw [blockVec_agg (le_of_lt ht) hp0, abs_of_pos ht]
      field_simp
    simp_rw [hEq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    exact hmLMs
  have hineq := hC_ineq m (m * L) (blockVec m L t)
  have hRHS : (∑ j : Fin m, (luxemburgNorm M (blockVec m L t j)) ^ p) ^ (1 / p) ≤ (m : ℝ) ^ (1 / p) := by
    have h1 : ∑ j : Fin m, (luxemburgNorm M (blockVec m L t j)) ^ p ≤ (m : ℝ) := by
      calc ∑ j : Fin m, (luxemburgNorm M (blockVec m L t j)) ^ p
          ≤ ∑ _j : Fin m, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j _
            simpa using Real.rpow_le_rpow (luxemburgNorm_nonneg hM _) (hnorm_xj j) (le_of_lt hp0)
        _ = (m : ℝ) := by simp
    exact Real.rpow_le_rpow (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (luxemburgNorm_nonneg hM _) _))
      h1 (le_of_lt (one_div_pos.mpr hp0))
  have hts_le : t / s ≤ C * (m : ℝ) ^ (1 / p) :=
    le_trans hnorm_z (le_trans hineq (mul_le_mul_of_nonneg_left hRHS (le_of_lt hC)))
  have hts_p : (t / s) ^ p ≤ C ^ p * (m : ℝ) := by
    have h1 := Real.rpow_le_rpow (div_nonneg (le_of_lt ht) (le_of_lt hs)) hts_le (le_of_lt hp0)
    rw [Real.mul_rpow (le_of_lt hC) (Real.rpow_nonneg (Nat.cast_nonneg m) _),
      ← Real.rpow_mul (Nat.cast_nonneg m), one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one] at h1
    exact h1
  have hfinal : M s / s ^ p ≤ (4 * C ^ p) * (M t / t ^ p) := by
    have h1 : (t / s) ^ p ≤ C ^ p * (4 * M t / M s) :=
      le_trans hts_p (mul_le_mul_of_nonneg_left hm_le (le_of_lt (Real.rpow_pos_of_pos hC p)))
    rw [Real.div_rpow (le_of_lt ht) (le_of_lt hs)] at h1
    have hsp : 0 < s ^ p := Real.rpow_pos_of_pos hs p
    have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
    rw [div_le_iff₀ hsp]
    have h2 : t ^ p * M s ≤ 4 * C ^ p * M t * s ^ p := by
      have h3 := (div_le_iff₀ hsp).mp h1
      have h4 : t ^ p ≤ (4 * C ^ p * M t * s ^ p) / M s := by
        calc t ^ p ≤ C ^ p * (4 * M t / M s) * s ^ p := h3
          _ = (4 * C ^ p * M t * s ^ p) / M s := by ring
      exact (le_div_iff₀ hMs).mp h4
    calc M s ≤ (4 * C ^ p * M t * s ^ p) / t ^ p := (le_div_iff₀ htp).mpr (by linarith)
      _ = 4 * C ^ p * (M t / t ^ p) * s ^ p := by ring
  exact le_trans hfinal (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (le_of_lt hMt) (Real.rpow_nonneg (le_of_lt ht) p)))

-- Construction of equivalent convex function φ

lemma exists_convex_equiv {M : ℝ → ℝ} {p : ℝ} (hM : IsOrliczFunction M) (hp : 1 ≤ p)
    (hP : IsPConvex M p) (hQ : IsQConcave M 2) :
    ∃ φ : ℝ → ℝ, ConvexOn ℝ (Ici (0 : ℝ)) φ ∧ φ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ φ u) ∧
      EquivNearZero (fun u => M (u ^ (1 / p))) φ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K₁, hK₁1, hK₁⟩ := quasi_increasing_of_isPConvex hM hp hP
  obtain ⟨K₂, hK₂1, hK₂⟩ := quasi_decreasing_of_isQConcave hM hQ
  obtain ⟨δ, hδ, hδM⟩ := orlicz_exists_le_pos hM (by norm_num : (0 : ℝ) < 1 / 2)
  set u₀ : ℝ := δ ^ p
  have hu₀ : 0 < u₀ := Real.rpow_pos_of_pos hδ p
  set f : ℝ → ℝ := fun u => M (u ^ (1 / p))
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u => hM.nonneg _
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [Real.zero_rpow (ne_of_gt (one_div_pos.mpr hp0)), hM.zero]
  have hf_qi : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ → f u / u ≤ K₁ * (f v / v) := by
    intro u v hu huv hvu₀
    have hv : 0 < v := lt_of_lt_of_le hu huv
    set s := u ^ (1 / p)
    set t := v ^ (1 / p)
    have hs : 0 < s := Real.rpow_pos_of_pos hu _
    have hst : s ≤ t := Real.rpow_le_rpow (le_of_lt hu) huv (le_of_lt (one_div_pos.mpr hp0))
    have htδ : t ≤ δ := by
      calc t ≤ u₀ ^ (1 / p) := Real.rpow_le_rpow (le_of_lt hv) hvu₀ (le_of_lt (one_div_pos.mpr hp0))
        _ = δ := by dsimp [u₀]; rw [← Real.rpow_mul (le_of_lt hδ), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
    have hMt : M t ≤ 1 / 2 := hδM t ⟨le_of_lt (lt_of_lt_of_le hs hst), htδ⟩
    have h := hK₁ s t hs hst hMt
    have hsp : s ^ p = u := by
      dsimp [s]; rw [← Real.rpow_mul (le_of_lt hu), one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one]
    have htp : t ^ p = v := by
      dsimp [t]; rw [← Real.rpow_mul (le_of_lt hv), one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one]
    rwa [hsp, htp] at h
  have hf_half : ∀ u : ℝ, 0 < u → u ≤ u₀ → f u ≤ (K₂ * (2 : ℝ) ^ (2 / p)) * f (u / 2) := by
    intro u hu huu₀
    set t := u ^ (1 / p)
    set s := (u / 2) ^ (1 / p)
    have hs : 0 < s := Real.rpow_pos_of_pos (half_pos hu) _
    have ht : 0 < t := Real.rpow_pos_of_pos hu _
    have hst : s ≤ t := Real.rpow_le_rpow (le_of_lt (half_pos hu)) (by linarith) (le_of_lt (one_div_pos.mpr hp0))
    have htδ : t ≤ δ := by
      calc t ≤ u₀ ^ (1 / p) := Real.rpow_le_rpow (le_of_lt hu) huu₀ (le_of_lt (one_div_pos.mpr hp0))
        _ = δ := by dsimp [u₀]; rw [← Real.rpow_mul (le_of_lt hδ), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
    have hMt1 : M t ≤ 1 := le_trans (hδM t ⟨le_of_lt ht, htδ⟩) (by norm_num)
    have h := hK₂ s t hs hst hMt1
    have hts : t / s = (2 : ℝ) ^ (1 / p) := by
      dsimp [t, s]
      rw [← Real.div_rpow (le_of_lt hu) (le_of_lt (half_pos hu))]
      congr 1
      field_simp
    have hts2 : (t / s) ^ 2 = (2 : ℝ) ^ (2 / p) := by
      rw [hts, ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
      congr 1
      ring
    have h1 : M t ≤ K₂ * (t / s) ^ 2 * M s := by
      have h2 := (div_le_iff₀ (sq_pos_of_pos ht)).mp h
      calc M t ≤ K₂ * (M s / s ^ 2) * t ^ 2 := h2
        _ = K₂ * (t / s) ^ 2 * M s := by field_simp
    rwa [hts2] at h1
  set h : ℝ → ℝ := fun t => sSup ((fun s => f s / s) '' Ioc 0 t)
  have hh_bdd : ∀ t ∈ Ioc (0 : ℝ) u₀, BddAbove ((fun s => f s / s) '' Ioc 0 t) := by
    intro t ht
    refine ⟨K₁ * (f t / t), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hf_qi s t hs.1 hs.2 ht.2
  have hh_nonempty : ∀ t : ℝ, 0 < t → ((fun s => f s / s) '' Ioc 0 t).Nonempty :=
    fun t ht => ⟨f t / t, t, ⟨ht, le_refl t⟩, rfl⟩
  have hh_ge : ∀ t ∈ Ioc (0 : ℝ) u₀, f t / t ≤ h t :=
    fun t ht => le_csSup (hh_bdd t ht) ⟨t, ⟨ht.1, le_refl t⟩, rfl⟩
  have hh_le : ∀ t ∈ Ioc (0 : ℝ) u₀, h t ≤ K₁ * (f t / t) := by
    intro t ht
    apply csSup_le (hh_nonempty t ht.1)
    rintro _ ⟨s, hs, rfl⟩
    exact hf_qi s t hs.1 hs.2 ht.2
  have hh_mono : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ u₀ → h t₁ ≤ h t₂ := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂u₀
    apply csSup_le (hh_nonempty t₁ ht₁)
    rintro _ ⟨s, hs, rfl⟩
    exact le_csSup (hh_bdd t₂ ⟨lt_of_lt_of_le ht₁ ht₁₂, ht₂u₀⟩) ⟨s, ⟨hs.1, le_trans hs.2 ht₁₂⟩, rfl⟩
  have hh_nonneg : ∀ t ∈ Ioc (0 : ℝ) u₀, 0 ≤ h t :=
    fun t ht => le_trans (div_nonneg (hf_nonneg t) (le_of_lt ht.1)) (hh_ge t ht)
  set φ : ℝ → ℝ := fun u => sSup ((fun t => max 0 (h t * (u - t))) '' Ioc 0 u₀)
  have hφ_nonempty : ∀ u : ℝ, ((fun t => max 0 (h t * (u - t))) '' Ioc 0 u₀).Nonempty :=
    fun u => ⟨max 0 (h u₀ * (u - u₀)), u₀, ⟨hu₀, le_refl u₀⟩, rfl⟩
  have hφ_bdd : ∀ u : ℝ, 0 ≤ u → BddAbove ((fun t => max 0 (h t * (u - t))) '' Ioc 0 u₀) := by
    intro u hu
    refine ⟨h u₀ * u, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    apply max_le (mul_nonneg (hh_nonneg u₀ ⟨hu₀, le_refl u₀⟩) hu)
    calc h t * (u - t) ≤ h t * u := mul_le_mul_of_nonneg_left (by linarith [ht.1]) (hh_nonneg t ht)
      _ ≤ h u₀ * u := mul_le_mul_of_nonneg_right (hh_mono t u₀ ht.1 ht.2 (le_refl u₀)) hu
  have hφ_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ φ u := by
    intro u hu
    exact le_trans (le_max_left 0 _) (le_csSup (hφ_bdd u hu) ⟨u₀, ⟨hu₀, le_refl u₀⟩, rfl⟩)
  have hφ0 : φ 0 = 0 := by
    apply le_antisymm _ (hφ_nonneg 0 (le_refl 0))
    apply csSup_le (hφ_nonempty 0)
    rintro _ ⟨t, ht, rfl⟩
    apply max_le (le_refl 0)
    have : h t * (0 - t) = -(h t * t) := by ring
    rw [this]
    linarith [mul_nonneg (hh_nonneg t ht) (le_of_lt ht.1)]
  have hφ_conv : ConvexOn ℝ (Ici (0 : ℝ)) φ := by
    refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab => ?_⟩
    have huv : 0 ≤ a * u + b * v := add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
    apply csSup_le (hφ_nonempty (a * u + b * v))
    rintro _ ⟨t, ht, rfl⟩
    have hle_u : max 0 (h t * (u - t)) ≤ φ u := le_csSup (hφ_bdd u hu) ⟨t, ht, rfl⟩
    have hle_v : max 0 (h t * (v - t)) ≤ φ v := le_csSup (hφ_bdd v hv) ⟨t, ht, rfl⟩
    simp only [smul_eq_mul]
    apply max_le
    · exact add_nonneg (mul_nonneg ha (hφ_nonneg u hu)) (mul_nonneg hb (hφ_nonneg v hv))
    · have hlin : h t * (a * u + b * v - t) = a * (h t * (u - t)) + b * (h t * (v - t)) := by
        have h1 : a * u + b * v - t = a * (u - t) + b * (v - t) := by
          calc a * u + b * v - t = a * u + b * v - (a + b) * t := by rw [hab, one_mul]
            _ = a * (u - t) + b * (v - t) := by ring
        rw [h1]; ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hle_u) ha)
        (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hle_v) hb)
  set A : ℝ := max K₁ (K₂ * (2 : ℝ) ^ (2 / p))
  have hA1 : 1 ≤ A := le_trans hK₁1 (le_max_left _ _)
  have hApos : 0 < A := by linarith
  refine ⟨φ, hφ_conv, hφ0, hφ_nonneg, A, u₀, hA1, hu₀, fun u hu => ?_⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hupos
  · simp [hf0, hφ0]
  · constructor
    · have hφ_le : φ u ≤ K₁ * f u := by
        apply csSup_le (hφ_nonempty u)
        rintro _ ⟨t, ht, rfl⟩
        apply max_le (mul_nonneg (by linarith) (hf_nonneg u))
        by_cases htu : t ≤ u
        · calc h t * (u - t) ≤ h t * u := mul_le_mul_of_nonneg_left (by linarith [ht.1]) (hh_nonneg t ht)
            _ ≤ h u * u := mul_le_mul_of_nonneg_right (hh_mono t u ht.1 htu hu.2) (le_of_lt hupos)
            _ ≤ (K₁ * (f u / u)) * u := mul_le_mul_of_nonneg_right (hh_le u ⟨hupos, hu.2⟩) (le_of_lt hupos)
            _ = K₁ * f u := by field_simp
        · push_neg at htu
          have hneg : h t * (u - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hh_nonneg t ht) (by linarith)
          exact le_trans hneg (mul_nonneg (by linarith) (hf_nonneg u))
      calc A⁻¹ * φ u ≤ A⁻¹ * (A * f u) := mul_le_mul_of_nonneg_left
            (le_trans hφ_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (hf_nonneg u)))
            (inv_nonneg.mpr (le_of_lt hApos))
        _ = f u := by field_simp
    · have hφ_ge : f (u / 2) ≤ φ u := by
        have hmem : u / 2 ∈ Ioc (0 : ℝ) u₀ := ⟨half_pos hupos, by linarith [hu.2]⟩
        calc f (u / 2) = (f (u / 2) / (u / 2)) * (u / 2) := by field_simp
          _ ≤ h (u / 2) * (u / 2) := mul_le_mul_of_nonneg_right (hh_ge (u / 2) hmem) (le_of_lt (half_pos hupos))
          _ = h (u / 2) * (u - u / 2) := by ring
          _ ≤ max 0 (h (u / 2) * (u - u / 2)) := le_max_right _ _
          _ ≤ φ u := le_csSup (hφ_bdd u hu.1) ⟨u / 2, hmem, rfl⟩
      calc f u ≤ (K₂ * (2 : ℝ) ^ (2 / p)) * f (u / 2) := hf_half u hupos hu.2
        _ ≤ A * f (u / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (hf_nonneg _)
        _ ≤ A * φ u := mul_le_mul_of_nonneg_left hφ_ge (le_of_lt hApos)

-- Construction of equivalent concave function ψ

lemma exists_concave_equiv {M : ℝ → ℝ} (hM : IsOrliczFunction M) (hQ : IsQConcave M 2) :
    ∃ ψ : ℝ → ℝ, ConcaveOn ℝ (Ici (0 : ℝ)) ψ ∧ ψ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ ψ u) ∧
      EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) ψ := by
  obtain ⟨K, hK1, hK⟩ := quasi_decreasing_of_isQConcave hM hQ
  obtain ⟨δ, hδ, hδM⟩ := orlicz_exists_le_pos hM one_pos
  set u₀ : ℝ := δ ^ 2
  have hu₀ : 0 < u₀ := sq_pos_of_pos hδ
  set g : ℝ → ℝ := fun u => M (u ^ (1 / 2 : ℝ))
  have hg_nonneg : ∀ u, 0 ≤ g u := fun u => hM.nonneg _
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [Real.zero_rpow (by norm_num), hM.zero]
  have hg_mono : MonotoneOn g (Ici (0 : ℝ)) := by
    intro u hu v hv huv
    exact orlicz_mono hM (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _)
      (Real.rpow_le_rpow hu huv (by norm_num))
  have hg_qd : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ → g v / v ≤ K * (g u / u) := by
    intro u v hu huv hvu₀
    have hv : 0 < v := lt_of_lt_of_le hu huv
    set s := u ^ (1 / 2 : ℝ)
    set t := v ^ (1 / 2 : ℝ)
    have hs : 0 < s := Real.rpow_pos_of_pos hu _
    have hst : s ≤ t := Real.rpow_le_rpow (le_of_lt hu) huv (by norm_num)
    have htδ : t ≤ δ := by
      calc t ≤ u₀ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (le_of_lt hv) hvu₀ (by norm_num)
        _ = δ := by dsimp [u₀]; rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul (le_of_lt hδ)]; norm_num
    have hMt : M t ≤ 1 := hδM t ⟨le_of_lt (lt_of_lt_of_le hs hst), htδ⟩
    have h := hK s t hs hst hMt
    have hs2 : s ^ 2 = u := by
      dsimp [s]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hu)]; norm_num
    have ht2 : t ^ 2 = v := by
      dsimp [t]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hv)]; norm_num
    rwa [hs2, ht2] at h
  set k : ℝ → ℝ := fun t => sSup ((fun s => g s / s) '' Icc t u₀)
  have hk_bdd : ∀ t ∈ Ioc (0 : ℝ) u₀, BddAbove ((fun s => g s / s) '' Icc t u₀) := by
    intro t ht
    refine ⟨K * (g t / t), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hg_qd t s ht.1 hs.1 hs.2
  have hk_nonempty : ∀ t ∈ Ioc (0 : ℝ) u₀, ((fun s => g s / s) '' Icc t u₀).Nonempty :=
    fun t ht => ⟨g t / t, t, ⟨le_refl t, ht.2⟩, rfl⟩
  have hk_ge : ∀ t ∈ Ioc (0 : ℝ) u₀, g t / t ≤ k t :=
    fun t ht => le_csSup (hk_bdd t ht) ⟨t, ⟨le_refl t, ht.2⟩, rfl⟩
  have hk_le : ∀ t ∈ Ioc (0 : ℝ) u₀, k t ≤ K * (g t / t) := by
    intro t ht
    apply csSup_le (hk_nonempty t ht)
    rintro _ ⟨s, hs, rfl⟩
    exact hg_qd t s ht.1 hs.1 hs.2
  have hk_anti : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ u₀ → k t₂ ≤ k t₁ := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂u₀
    apply csSup_le (hk_nonempty t₂ ⟨lt_of_lt_of_le ht₁ ht₁₂, ht₂u₀⟩)
    rintro _ ⟨s, hs, rfl⟩
    exact le_csSup (hk_bdd t₁ ⟨ht₁, le_trans ht₁₂ ht₂u₀⟩) ⟨s, ⟨le_trans ht₁₂ hs.1, hs.2⟩, rfl⟩
  have hk_nonneg : ∀ t ∈ Ioc (0 : ℝ) u₀, 0 ≤ k t :=
    fun t ht => le_trans (div_nonneg (hg_nonneg t) (le_of_lt ht.1)) (hk_ge t ht)
  set ψ : ℝ → ℝ := fun u => sInf ((fun t => k t * (u + t)) '' Ioc 0 u₀)
  have hψ_nonempty : ∀ u : ℝ, ((fun t => k t * (u + t)) '' Ioc 0 u₀).Nonempty :=
    fun u => ⟨k u₀ * (u + u₀), u₀, ⟨hu₀, le_refl u₀⟩, rfl⟩
  have hψ_bdd : ∀ u : ℝ, 0 ≤ u → BddBelow ((fun t => k t * (u + t)) '' Ioc 0 u₀) := by
    intro u hu
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact mul_nonneg (hk_nonneg t ht) (by linarith [ht.1])
  have hψ_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ ψ u := by
    intro u hu
    apply le_csInf (hψ_nonempty u)
    rintro _ ⟨t, ht, rfl⟩
    exact mul_nonneg (hk_nonneg t ht) (by linarith [ht.1])
  have hψ0 : ψ 0 = 0 := by
    apply le_antisymm _ (hψ_nonneg 0 (le_refl 0))
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    obtain ⟨d, hd, hdM⟩ := orlicz_exists_le_pos hM (div_pos hε (by linarith : (0 : ℝ) < K))
    set t := min (d ^ 2) u₀
    have ht_mem : t ∈ Ioc (0 : ℝ) u₀ := ⟨lt_min (sq_pos_of_pos hd) hu₀, min_le_right _ _⟩
    have ht_sqrt : t ^ (1 / 2 : ℝ) ≤ d := by
      calc t ^ (1 / 2 : ℝ) ≤ (d ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (le_of_lt ht_mem.1) (min_le_left _ _) (by norm_num)
        _ = d := by rw [← Real.rpow_natCast d 2, ← Real.rpow_mul (le_of_lt hd)]; norm_num
    have hgt : g t ≤ ε / K := hdM (t ^ (1 / 2 : ℝ)) ⟨Real.rpow_nonneg (le_of_lt ht_mem.1) _, ht_sqrt⟩
    calc ψ 0 ≤ k t * (0 + t) := csInf_le (hψ_bdd 0 (le_refl 0)) ⟨t, ht_mem, rfl⟩
      _ = k t * t := by ring
      _ ≤ (K * (g t / t)) * t := mul_le_mul_of_nonneg_right (hk_le t ht_mem) (le_of_lt ht_mem.1)
      _ = K * g t := by rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt ht_mem.1)]
      _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hgt (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hψ_conc : ConcaveOn ℝ (Ici (0 : ℝ)) ψ := by
    refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    apply le_csInf (hψ_nonempty (a * u + b * v))
    rintro _ ⟨t, ht, rfl⟩
    have hle_u : ψ u ≤ k t * (u + t) := csInf_le (hψ_bdd u hu) ⟨t, ht, rfl⟩
    have hle_v : ψ v ≤ k t * (v + t) := csInf_le (hψ_bdd v hv) ⟨t, ht, rfl⟩
    calc a * ψ u + b * ψ v
        ≤ a * (k t * (u + t)) + b * (k t * (v + t)) :=
          add_le_add (mul_le_mul_of_nonneg_left hle_u ha) (mul_le_mul_of_nonneg_left hle_v hb)
      _ = k t * (a * u + b * v + (a + b) * t) := by ring
      _ = k t * (a * u + b * v + t) := by rw [hab, one_mul]
  set A : ℝ := 2 * K
  have hA1 : 1 ≤ A := by linarith
  have hApos : 0 < A := by linarith
  refine ⟨ψ, hψ_conc, hψ0, hψ_nonneg, A, u₀, hA1, hu₀, fun u hu => ?_⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hupos
  · simp [hg0, hψ0]
  · constructor
    · have hψ_le : ψ u ≤ 2 * K * g u := by
        have hmem : u ∈ Ioc (0 : ℝ) u₀ := ⟨hupos, hu.2⟩
        calc ψ u ≤ k u * (u + u) := csInf_le (hψ_bdd u hu.1) ⟨u, hmem, rfl⟩
          _ = k u * (2 * u) := by ring
          _ ≤ (K * (g u / u)) * (2 * u) := mul_le_mul_of_nonneg_right (hk_le u hmem) (by linarith)
          _ = 2 * K * g u := by field_simp
      calc A⁻¹ * ψ u ≤ A⁻¹ * (A * g u) := mul_le_mul_of_nonneg_left hψ_le (inv_nonneg.mpr (le_of_lt hApos))
        _ = g u := by field_simp
    · have hψ_ge : g u ≤ ψ u := by
        apply le_csInf (hψ_nonempty u)
        rintro _ ⟨t, ht, rfl⟩
        by_cases htu : t ≤ u
        · calc g u = (g u / u) * u := by field_simp
            _ ≤ k u * u := mul_le_mul_of_nonneg_right (hk_ge u ⟨hupos, hu.2⟩) (le_of_lt hupos)
            _ ≤ k t * u := mul_le_mul_of_nonneg_right (hk_anti t u ht.1 htu hu.2) (le_of_lt hupos)
            _ ≤ k t * (u + t) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) (hk_nonneg t ht)
        · push_neg at htu
          calc g u ≤ g t := hg_mono hu.1 (le_of_lt ht.1) (le_of_lt htu)
            _ = (g t / t) * t := (div_mul_cancel₀ (g t) (ne_of_gt ht.1)).symm
            _ ≤ k t * t := mul_le_mul_of_nonneg_right (hk_ge t ht) (le_of_lt ht.1)
            _ ≤ k t * (u + t) := mul_le_mul_of_nonneg_left (by linarith [hu.1]) (hk_nonneg t ht)
      calc g u = 1 * g u := (one_mul _).symm
        _ ≤ A * ψ u := mul_le_mul hA1 hψ_ge (hg_nonneg u) (le_of_lt hApos)

end OMA.P_mo_285706

theorem OMA.solution : type_of% @OMA.S_mo_285706.main := by
  intro M p hM hp
  constructor
  · rintro ⟨hP, hQ⟩
    exact ⟨OMA.P_mo_285706.exists_convex_equiv hM hp hP hQ,
      OMA.P_mo_285706.exists_concave_equiv hM hQ⟩
  · rintro ⟨⟨φ, hφ_conv, _, _, hφ_eq⟩, ⟨ψ, hψ_conc, hψ0, _, hψ_eq⟩⟩
    exact ⟨OMA.P_mo_285706.isPConvex_of_equiv_convex hM hp hφ_conv hφ_eq,
      OMA.P_mo_285706.isQConcave_of_equiv_concave hM hψ_conc hψ0 hψ_eq⟩
