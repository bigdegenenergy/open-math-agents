import OMAReductions.R_Erdos951_erdos_951_variants_beurling_R2

/- Credit: @bigdegenenergy. -/

open Filter
open scoped Asymptotics Finsupp

/-- Ordinary prime factorization recovers the exponent vector. If `p` is absent,
none of the values can be among the first `m` positive multiples of `p`. -/
private lemma missing_prime_deficit {a : ℕ → ℝ} {b : ℕ → ℕ}
    (hb : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    (hcast : ∀ i, a i = (b i : ℝ)) {p : ℕ} (hp : p.Prime)
    (hmissing : ∀ i, b i ≠ p) (m : ℕ) :
    {k : ℕ →₀ ℕ | beurlingInteger a k ≤ ((p * m : ℕ) : ℝ)}.ncard + m ≤ p * m := by
  classical
  let e : ℕ ↪ ℕ := ⟨b, hb⟩
  let value : (ℕ →₀ ℕ) → ℕ := fun k => k.prod fun i j => b i ^ j
  have hvalue (k : ℕ →₀ ℕ) : (value k : ℝ) = beurlingInteger a k := by
    simp [value, beurlingInteger, Finsupp.prod, hcast, Nat.cast_prod]
  have hpos (k : ℕ →₀ ℕ) : 0 < value k :=
    Finset.prod_pos fun i _ => pow_pos (hprime i).pos _
  have hfactor (k : ℕ →₀ ℕ) : (value k).factorization = k.embDomain e := by
    have hs : ∀ q ∈ (k.embDomain e).support, Nat.Prime q := by
      intro q hq
      rw [Finsupp.support_embDomain, Finset.mem_map] at hq
      obtain ⟨i, _, rfl⟩ := hq
      exact hprime i
    change (k.prod fun i j => e i ^ j).factorization = k.embDomain e
    simpa only [Finsupp.prod_embDomain] using Nat.prod_pow_factorization_eq_self hs
  have hinj : Function.Injective value := by
    intro k l hkl
    apply (Finsupp.embDomain_inj (f := e)).mp
    rw [← hfactor k, ← hfactor l, hkl]
  have hnodvd (k : ℕ →₀ ℕ) : ¬ p ∣ value k := by
    intro hdvd
    have hf := hp.factorization_pos_of_dvd (ne_of_gt (hpos k)) hdvd
    rw [hfactor] at hf
    have hs : p ∈ (k.embDomain e).support := Finsupp.mem_support_iff.mpr (ne_of_gt hf)
    rw [Finsupp.support_embDomain, Finset.mem_map] at hs
    obtain ⟨i, _, hi⟩ := hs
    exact hmissing i hi
  let U := Set.Icc 1 (p * m)
  let D := (fun j : ℕ => p * j) '' Set.Icc 1 m
  have hU : U.Finite := Set.finite_Icc _ _
  have hDU : D ⊆ U := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨Nat.succ_le_of_lt (Nat.mul_pos hp.pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hj.1)),
      Nat.mul_le_mul_left p hj.2⟩
  have hDcard : D.ncard = m := by
    have hmulinj : Function.Injective (fun j : ℕ => p * j) :=
      fun _ _ h => (mul_left_cancel_iff_of_pos hp.pos).mp h
    rw [show D = (fun j : ℕ => p * j) '' Set.Icc 1 m from rfl,
      hmulinj.injOn.ncard_image, Set.ncard_Icc_nat, Nat.add_sub_cancel]
  have hbound : {k : ℕ →₀ ℕ | beurlingInteger a k ≤ ((p * m : ℕ) : ℝ)}.ncard ≤
      (U \ D).ncard := by
    apply Set.ncard_le_ncard_of_injOn value _ hinj.injOn hU.sdiff
    intro k hk
    change beurlingInteger a k ≤ ((p * m : ℕ) : ℝ) at hk
    rw [← hvalue] at hk
    refine ⟨⟨Nat.succ_le_of_lt (hpos k), by exact_mod_cast hk⟩, ?_⟩
    rintro ⟨j, _, hj⟩
    exact hnodvd k ⟨j, hj.symm⟩
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hDU hU
  rw [hDcard, show U.ncard = p * m by simp [U, Set.ncard_Icc_nat]] at hcard
  exact (Nat.add_le_add_right hbound m).trans_eq hcard

/-- A missing prime forces a linear deficit, contrary to the sublinear error. -/
theorem OMA.solution : OMA.R_Erdos951_erdos_951_variants_beurling_R2.H1 := by
  classical
  intro a hmono hall hsmall p hp
  by_contra hmissing
  choose b hbprime hbcast using hall
  have hbinj : Function.Injective b := by
    intro i j hij
    apply hmono.injective
    rw [hbcast i, hbcast j, hij]
  have hmiss : ∀ i, b i ≠ p := by
    intro i hi
    exact hmissing ⟨i, by rw [hbcast i, hi]⟩
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hc : 0 < (2 * (p : ℝ))⁻¹ := inv_pos.mpr (mul_pos (by norm_num) hpR)
  have hseq : Tendsto (fun m : ℕ => (p : ℝ) * (m : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hpR).mpr tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hseq.eventually (hsmall.bound hc))
  let m := N + 1
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hcount := missing_prime_deficit hbinj hbprime hbcast hp hmiss m
  let C : ℝ := ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ (p : ℝ) * (m : ℝ)}.ncard : ℝ)
  have hdeficit : C + (m : ℝ) ≤ (p : ℝ) * (m : ℝ) := by
    dsimp [C]
    exact_mod_cast hcount
  have herror := hN m (Nat.le_succ N)
  change ‖C - (p : ℝ) * (m : ℝ)‖ ≤ (2 * (p : ℝ))⁻¹ * ‖(p : ℝ) * (m : ℝ)‖ at herror
  have hhalf : (2 * (p : ℝ))⁻¹ * ((p : ℝ) * (m : ℝ)) = (m : ℝ) / 2 := by
    field_simp [ne_of_gt hpR]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hpR.le hm.le), hhalf,
    abs_of_nonpos (by linarith : C - (p : ℝ) * (m : ℝ) ≤ 0)] at herror
  linarith
