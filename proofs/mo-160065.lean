import OMAStatements.S_mo_160065
import Mathlib

open OMA.S_mo_160065

namespace OMA.P_mo_160065

open Polynomial Filter Topology

lemma hasAll_of (p : Polynomial ℚ) (n : ℕ) (hn : p.natDegree = n) (roots : Fin n → ℝ)
    (hm : StrictMono roots) (h : ∀ i, (p.map (algebraMap ℚ ℝ)).eval (roots i) = 0) :
    HasAllRealRoots p := by
  subst hn
  exact ⟨roots, hm, h⟩

lemma evalq (p : Polynomial ℚ) (r : ℚ) :
    (p.map (algebraMap ℚ ℝ)).eval (r : ℝ) = ((p.eval r : ℚ) : ℝ) := by
  have := Polynomial.eval₂_at_apply (p := p) (algebraMap ℚ ℝ) r
  rw [eq_ratCast, eq_ratCast] at this
  rw [Polynomial.eval_map, this]

lemma part1a : ∀ x y z : ℤ, x ^ 4 + y ^ 4 = 3 * z ^ 4 → x = 0 ∧ y = 0 ∧ z = 0 := by
  have hm : ∀ a b c : ZMod 5, a ^ 4 + b ^ 4 = 3 * c ^ 4 → a = 0 ∧ b = 0 ∧ c = 0 := by decide
  have hz : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → x ^ 4 + y ^ 4 = 3 * z ^ 4 → z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y z hn h
      have hc := congrArg (Int.cast : ℤ → ZMod 5) h
      push_cast at hc
      have h5 := hm _ _ _ hc
      have dx : (5:ℤ) ∣ x := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp h5.1
      have dy : (5:ℤ) ∣ y := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp h5.2.1
      have dz : (5:ℤ) ∣ z := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mp h5.2.2
      obtain ⟨a, rfl⟩ := dx
      obtain ⟨b, rfl⟩ := dy
      obtain ⟨c, rfl⟩ := dz
      have h' : a ^ 4 + b ^ 4 = 3 * c ^ 4 := by
        ring_nf at h
        linarith
      by_cases hc0 : c = 0
      · simp [hc0]
      · have hlt : c.natAbs < n := by
          rw [← hn, Int.natAbs_mul]
          have := Int.natAbs_pos.mpr hc0
          simp
          omega
        have := ih c.natAbs hlt a b c rfl h'
        exact absurd this hc0
  intro x y z h
  have z0 := hz _ x y z rfl h
  subst z0
  have hx : 0 ≤ x ^ 4 := by positivity
  have hy : 0 ≤ y ^ 4 := by positivity
  have hx4 : x ^ 4 = 0 := by linarith
  have hy4 : y ^ 4 = 0 := by linarith
  exact ⟨(pow_eq_zero_iff (by norm_num)).mp hx4, (pow_eq_zero_iff (by norm_num)).mp hy4, rfl⟩

lemma evalP (α : ℝ) :
    ((Polynomial.C (2:ℚ) * Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 2 + 1).map
      (algebraMap ℚ ℝ)).eval α = 2 * α ^ 4 - 4 * α ^ 2 + 1 := by
  simp [Polynomial.eval_map] <;> norm_num

lemma rootP (α u : ℝ) (hu : 0 ≤ u) (hα : α = Real.sqrt u ∨ α = - Real.sqrt u)
    (h : 2 * u ^ 2 - 4 * u + 1 = 0) : 2 * α ^ 4 - 4 * α ^ 2 + 1 = 0 := by
  have h2 : α ^ 2 = u := by
    rcases hα with rfl | rfl
    · exact Real.sq_sqrt hu
    · rw [neg_sq]; exact Real.sq_sqrt hu
  have : α ^ 4 = (α ^ 2) ^ 2 := by ring
  rw [this, h2]; exact h

lemma part1b : (let P : Polynomial ℚ :=
        Polynomial.C 2 * Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 2 + 1
       P.natDegree = 4 ∧ HasAllRealRoots P ∧
        ∀ α : ℝ, (P.map (algebraMap ℚ ℝ)).eval α = 0 →
          α ^ 4 + (2 * α ^ 3 - 3 * α) ^ 4 = 3) := by
  intro P
  have hdeg : P.natDegree = 4 := by
    show (Polynomial.C (2:ℚ) * Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 2 + 1).natDegree = 4
    compute_degree!
  refine ⟨hdeg, ?_, ?_⟩
  · have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have s2p : 0 < Real.sqrt 2 := by positivity
    have s2l : Real.sqrt 2 < 2 := by nlinarith
    set u := 1 - Real.sqrt 2 / 2 with hu
    set v := 1 + Real.sqrt 2 / 2 with hv
    have hu0 : 0 < u := by rw [hu]; linarith
    have huv : u < v := by rw [hu, hv]; linarith
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hsuv : Real.sqrt u < Real.sqrt v := Real.sqrt_lt_sqrt hu0.le huv
    have eu : 2 * u ^ 2 - 4 * u + 1 = 0 := by rw [hu]; nlinarith
    have ev : 2 * v ^ 2 - 4 * v + 1 = 0 := by rw [hv]; nlinarith
    refine hasAll_of P 4 hdeg ![-Real.sqrt v, -Real.sqrt u, Real.sqrt u, Real.sqrt v] ?_ ?_
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i <;> simp <;> linarith
    · intro i
      show (Polynomial.map (algebraMap ℚ ℝ)
        (Polynomial.C (2:ℚ) * Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 2 + 1)).eval _ = 0
      rw [evalP]
      fin_cases i
      · exact rootP _ v (by linarith) (Or.inr rfl) ev
      · exact rootP _ u hu0.le (Or.inr rfl) eu
      · exact rootP _ u hu0.le (Or.inl rfl) eu
      · exact rootP _ v (by linarith) (Or.inl rfl) ev
  · intro α hα
    have h : 2 * α ^ 4 - 4 * α ^ 2 + 1 = 0 := by rw [← evalP]; exact hα
    linear_combination (8 * α ^ 8 - 32 * α ^ 6 + 40 * α ^ 4 - 12 * α ^ 2 - 3) * h

lemma part2 : ∀ f : Polynomial ℚ, ∀ x₀ : ℝ, 0 < (f.map (algebraMap ℚ ℝ)).eval x₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℚ, |(r : ℝ) - x₀| < δ →
        HasAllRealRoots (Polynomial.X ^ 2 - Polynomial.C (f.eval r)) := by
  intro f x₀ hpos
  have hev : ∀ᶠ x in 𝓝 x₀, 0 < (f.map (algebraMap ℚ ℝ)).eval x :=
    ((f.map (algebraMap ℚ ℝ)).continuous.tendsto x₀).eventually (lt_mem_nhds hpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun r hr => ?_⟩
  have hc := hball (y := (r : ℝ)) (by rw [Real.dist_eq]; exact hr)
  rw [evalq] at hc
  set c : ℚ := f.eval r
  refine hasAll_of _ 2 (Polynomial.natDegree_X_pow_sub_C) ![-Real.sqrt c, Real.sqrt c] ?_ ?_
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    have := Real.sqrt_pos.mpr hc
    have hcq : (0:ℚ) < c := by exact_mod_cast hc
    simp
    linarith
  · intro i
    fin_cases i <;> simp [Real.sq_sqrt hc.le]

lemma ivt_root (p : Polynomial ℝ) (a b : ℝ) (hab : a < b) (h : p.eval a * p.eval b < 0) :
    ∃ c, a < c ∧ c < b ∧ p.eval c = 0 := by
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hab.le hcont ⟨h2, h1⟩
    exact ⟨c, hc.1, hc.2, hc0⟩
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hab.le hcont ⟨h1, h2⟩
    exact ⟨c, hc.1, hc.2, hc0⟩

lemma realSlice_eval (F : Polynomial (Polynomial ℚ)) (x y : ℝ) :
    (realSlice F x).eval y =
      ∑ i ∈ Finset.range (F.natDegree + 1), ((F.coeff i).map (algebraMap ℚ ℝ)).eval x * y ^ i := by
  unfold realSlice
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rfl

lemma realSlice_cont (F : Polynomial (Polynomial ℚ)) (y : ℝ) :
    Continuous fun x : ℝ => (realSlice F x).eval y := by
  simp_rw [realSlice_eval]
  exact continuous_finset_sum _ fun i _ => (Polynomial.continuous _).mul continuous_const

lemma ratSlice_map (F : Polynomial (Polynomial ℚ)) (r : ℚ) :
    (ratSlice F r).map (algebraMap ℚ ℝ) = realSlice F (r : ℝ) := by
  unfold ratSlice realSlice
  rw [Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom]
  rw [evalq, eq_ratCast]

lemma prod_form (p : Polynomial ℝ) (hp : p.Monic) (n : ℕ) (hn : p.natDegree = n)
    (roots : Fin n → ℝ) (hm : StrictMono roots) (h : ∀ i, p.eval (roots i) = 0) (y : ℝ) :
    p.eval y = ∏ i, (y - roots i) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  set s : Multiset ℝ := Finset.univ.val.map roots with hs
  have hnd : s.Nodup := Multiset.Nodup.map hm.injective Finset.univ.nodup
  have hsub : s ≤ p.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro a ha
    rw [hs, Multiset.mem_map] at ha
    obtain ⟨i, _, rfl⟩ := ha
    exact (Polynomial.mem_roots hp0).mpr (h i)
  have hcs : Multiset.card s = n := by simp [hs]
  have heq : s = p.roots :=
    Multiset.eq_of_le_of_card_le hsub (by rw [hcs, ← hn]; exact Polynomial.card_roots' p)
  have hcard : Multiset.card p.roots = p.natDegree := by rw [← heq, hcs, hn]
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard
  rw [← hprod, Polynomial.eval_multiset_prod, ← heq, hs, Multiset.map_map, Multiset.map_map]
  rw [Finset.prod_eq_multiset_prod]
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  simp

lemma part3 : ∀ F : Polynomial (Polynomial ℚ), F.Monic → 1 ≤ F.natDegree → ∀ x₀ : ℝ,
      (∃ roots : Fin F.natDegree → ℝ,
        StrictMono roots ∧ ∀ i : Fin F.natDegree, (realSlice F x₀).eval (roots i) = 0) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℚ, |(r : ℝ) - x₀| < δ →
        (ratSlice F r).natDegree = F.natDegree ∧ HasAllRealRoots (ratSlice F r) := by
  intro F hF _ x₀ hex
  set d := F.natDegree with hd
  obtain ⟨ρ, hρm, hρ⟩ := hex
  have hmon : (realSlice F x₀).Monic := hF.map _
  have hdeg0 : (realSlice F x₀).natDegree = d := hF.natDegree_map _
  have hform := prod_form _ hmon d hdeg0 ρ hρm hρ
  -- choose ε
  have hε : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ∀ i j : Fin d, i ≠ j → 3 * ε < |ρ i - ρ j| := by
    refine (eventually_mem_nhdsWithin).and ?_
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · have hpos : 0 < |ρ i - ρ j| := abs_pos.mpr (sub_ne_zero.mpr (hρm.injective.ne hij))
      have ht : Tendsto (fun ε : ℝ => 3 * ε) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => 3 * ε) (𝓝 0) (𝓝 (3 * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (ht.eventually (gt_mem_nhds hpos)).mono fun _ h _ => h
  obtain ⟨ε, hε0, hεs⟩ := hε.exists
  -- sign condition at x₀
  have hsign : ∀ i : Fin d,
      (realSlice F x₀).eval (ρ i - ε) * (realSlice F x₀).eval (ρ i + ε) < 0 := by
    intro i
    rw [hform, hform, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    apply mul_neg_of_neg_of_pos
    · nlinarith
    · apply Finset.prod_pos
      intro k hk
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      have := hεs i k (Ne.symm hki)
      have hab : ε < |ρ i - ρ k| := by linarith
      have : ε ^ 2 < (ρ i - ρ k) ^ 2 := by
        rw [← sq_abs (ρ i - ρ k)]
        exact pow_lt_pow_left₀ hab hε0.le (by norm_num)
      nlinarith
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ i : Fin d,
      (realSlice F x).eval (ρ i - ε) * (realSlice F x).eval (ρ i + ε) < 0 := by
    rw [eventually_all]
    intro i
    have hc : Continuous fun x : ℝ =>
        (realSlice F x).eval (ρ i - ε) * (realSlice F x).eval (ρ i + ε) :=
      (realSlice_cont F _).mul (realSlice_cont F _)
    exact (hc.tendsto x₀).eventually (gt_mem_nhds (hsign i))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun r hr => ?_⟩
  have hs := hball (y := (r : ℝ)) (by rw [Real.dist_eq]; exact hr)
  have hdr : (ratSlice F r).natDegree = d := hF.natDegree_map _
  refine ⟨hdr, ?_⟩
  have hroot : ∀ i : Fin d, ∃ c, ρ i - ε < c ∧ c < ρ i + ε ∧ (realSlice F (r : ℝ)).eval c = 0 :=
    fun i => ivt_root _ _ _ (by linarith) (hs i)
  choose σ hσ1 hσ2 hσ3 using hroot
  refine hasAll_of _ d hdr σ ?_ ?_
  · intro i j hij
    have hlt : ρ i < ρ j := hρm hij
    have := hεs j i (ne_of_gt hij)
    rw [abs_of_pos (by linarith)] at this
    linarith [hσ2 i, hσ1 j]
  · intro i
    rw [ratSlice_map]
    exact hσ3 i

end OMA.P_mo_160065

theorem OMA.solution : type_of% @OMA.S_mo_160065.main := by
  exact ⟨⟨OMA.P_mo_160065.part1a, OMA.P_mo_160065.part1b⟩, OMA.P_mo_160065.part2,
    OMA.P_mo_160065.part3⟩
