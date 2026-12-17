import OMAStatements.S_mo_295013

open OMA.S_mo_295013

namespace OMA.P_mo_295013

open Set Topology Filter Complex

def NZ (K : Set ℂ) : Type := { f : C(K, ℂ) // ∀ z, f z ≠ 0 }

lemma NZ.ext {K : Set ℂ} {f g : NZ K} (h : ∀ z, f.1 z = g.1 z) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

noncomputable instance instCommGroupNZ (K : Set ℂ) : CommGroup (NZ K) where
  mul f g := ⟨f.1 * g.1, fun z => mul_ne_zero (f.2 z) (g.2 z)⟩
  one := ⟨ContinuousMap.const _ 1, fun _ => one_ne_zero⟩
  inv f := ⟨⟨fun z => (f.1 z)⁻¹, f.1.continuous.inv₀ f.2⟩, fun z => inv_ne_zero (f.2 z)⟩
  mul_assoc f g h := NZ.ext fun z => mul_assoc (f.1 z) (g.1 z) (h.1 z)
  one_mul f := NZ.ext fun z => one_mul (f.1 z)
  mul_one f := NZ.ext fun z => mul_one (f.1 z)
  inv_mul_cancel f := NZ.ext fun z => inv_mul_cancel₀ (f.2 z)
  mul_comm f g := NZ.ext fun z => mul_comm (f.1 z) (g.1 z)

@[simp] lemma NZ.coe_one {K : Set ℂ} (z : K) : ((1 : NZ K).1 z) = 1 := rfl
@[simp] lemma NZ.coe_mul {K : Set ℂ} (f g : NZ K) (z : K) : ((f * g).1 z) = f.1 z * g.1 z := rfl
@[simp] lemma NZ.coe_inv {K : Set ℂ} (f : NZ K) (z : K) : ((f⁻¹).1 z) = (f.1 z)⁻¹ := rfl

lemma NZ.coe_pow {K : Set ℂ} (f : NZ K) (k : ℕ) (z : K) : ((f ^ k).1 z) = (f.1 z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

lemma NZ.coe_zpow {K : Set ℂ} (f : NZ K) (n : ℤ) (z : K) : ((f ^ n).1 z) = (f.1 z) ^ n := by
  cases n with
  | ofNat k => simp [NZ.coe_pow]
  | negSucc k => simp [zpow_negSucc, NZ.coe_pow]

lemma NZ.coe_prod {ι : Type*} {K : Set ℂ} (s : Finset ι) (f : ι → NZ K) (z : K) :
    ((∏ i ∈ s, f i).1 z) = ∏ i ∈ s, (f i).1 z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

def ExpSubgroup (K : Set ℂ) : Subgroup (NZ K) where
  carrier := { f | ∃ u : C(K, ℂ), ∀ z, f.1 z = Complex.exp (u z) }
  mul_mem' := by
    rintro f g ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, fun z => ?_⟩
    simp [hu z, hv z, Complex.exp_add]
  one_mem' := ⟨0, fun _ => by simp⟩
  inv_mem' := by
    rintro f ⟨u, hu⟩
    refine ⟨-u, fun z => ?_⟩
    simp [hu z, Complex.exp_neg]

abbrev CohomG (K : Set ℂ) : Type := NZ K ⧸ ExpSubgroup K

lemma mem_slitPlane_of_norm_sub_one_lt_one {z : ℂ} (h : ‖z - 1‖ < 1) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm (1 - z)
  rw [norm_sub_rev] at hre
  have h1 : 1 - z.re ≤ ‖z - 1‖ := by simpa using hre
  linarith

lemma continuousOn_complex_ext {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) {f : X → ℂ}
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) : ContinuousOn f (s ∪ t) :=
  hfs.union_of_isClosed hft hs ht

lemma exists_lift_Icc {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) :
    ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (u t) = f t := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hne_set : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hnorm_cont : ContinuousOn (fun t => ‖f t‖) (Icc 0 1) := continuous_norm.comp_continuousOn hf
  obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn hne_set hnorm_cont
  have hc : 0 < ‖f t₀‖ := norm_pos_iff.mpr (hne t₀ ht₀)
  have huc : UniformContinuousOn f (Icc 0 1) := hcomp.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (‖f t₀‖) hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hinv_lt : (1 : ℝ) / N < δ := (div_lt_iff₀ hNreal).mpr ((div_lt_iff₀ hδ).mp hN |>.trans_eq (mul_comm _ _))
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| ≤ 1 / (N : ℝ) →
      f t / f s ∈ Complex.slitPlane := by
    intro s hs t ht hst
    apply mem_slitPlane_of_norm_sub_one_lt_one
    have hfs : f s ≠ 0 := hne s hs
    have hdist : dist (f t) (f s) < ‖f t₀‖ := hδ_prop t ht s hs (by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hst hinv_lt)
    rw [dist_eq_norm] at hdist
    have hnorm_fs : ‖f t₀‖ ≤ ‖f s‖ := hmin hs
    have heq : f t / f s - 1 = (f t - f s) / f s := by field_simp [hfs]
    rw [heq, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hfs)).mpr (lt_of_lt_of_le hdist hnorm_fs)
  suffices ∀ k : ℕ, k ≤ N → ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 ((k : ℝ) / N)) ∧
      ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) / N), Complex.exp (u t) = f t by
    obtain ⟨u, hu, hexp⟩ := this N le_rfl
    rw [div_self hNreal.ne'] at hu hexp
    exact ⟨u, hu, hexp⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ => Complex.log (f 0), continuousOn_const, fun t ht => ?_⟩
    simp only [Nat.cast_zero, zero_div, Icc_self, mem_singleton_iff] at ht
    subst ht
    exact Complex.exp_log (hne 0 (by norm_num))
  | succ k ih =>
    obtain ⟨uk, huk, hexpk⟩ := ih (Nat.le_of_succ_le hk)
    set a : ℝ := (k : ℝ) / N
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hNreal.le
    have hab : a ≤ b := div_le_div_of_nonneg_right (by norm_cast; omega) hNreal.le
    have hb1 : b ≤ 1 := (div_le_one hNreal).mpr (by exact_mod_cast hk)
    have ha1 : a ≤ 1 := le_trans hab hb1
    have hba : b - a = 1 / (N : ℝ) := by
      simp only [a, b, Nat.cast_add, Nat.cast_one]
      ring
    let u : ℝ → ℂ := fun t => if t ≤ a then uk t else uk a + Complex.log (f t / f a)
    have hu_left : ContinuousOn u (Icc 0 a) := huk.congr (fun t ht => by simp [u, ht.2])
    have hu_right : ContinuousOn u (Icc a b) := by
      have hagree : EqOn u (fun t => uk a + Complex.log (f t / f a)) (Icc a b) := by
        intro t ht
        by_cases hta : t ≤ a
        · have heq : t = a := le_antisymm hta ht.1
          subst heq
          simp [u, div_self (hne a ⟨ha0, ha1⟩)]
        · simp [u, hta]
      refine ContinuousOn.congr ?_ hagree
      refine continuousOn_const.add (ContinuousOn.clog ?_ ?_)
      · exact (hf.mono (Icc_subset_Icc ha0 hb1)).div continuousOn_const (fun _ _ => hne a ⟨ha0, ha1⟩)
      · intro t ht
        apply hstep a ⟨ha0, ha1⟩ t ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), ← hba]
        linarith [ht.2]
    have hunion : Icc (0 : ℝ) a ∪ Icc a b = Icc 0 b := Icc_union_Icc_eq_Icc ha0 hab
    refine ⟨u, ?_, ?_⟩
    · rw [← hunion]
      exact continuousOn_complex_ext isClosed_Icc isClosed_Icc hu_left hu_right
    · intro t ht
      by_cases hta : t ≤ a
      · simp only [u, if_pos hta]
        exact hexpk t ⟨ht.1, hta⟩
      · simp only [u, if_neg hta]
        rw [Complex.exp_add, hexpk a ⟨ha0, le_rfl⟩, Complex.exp_log]
        · exact mul_div_cancel₀ (f t) (hne a ⟨ha0, ha1⟩)
        · exact div_ne_zero (hne t ⟨ht.1, le_trans ht.2 hb1⟩) (hne a ⟨ha0, ha1⟩)

lemma exists_lift_rect {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F p ≠ 0) :
    ∃ u : ℝ × ℝ → ℂ, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Complex.exp (u p) = F p := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne_set : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(0, 0), by norm_num⟩
  have hnorm_cont : ContinuousOn (fun p => ‖F p‖) (Icc 0 1 ×ˢ Icc 0 1) :=
    continuous_norm.comp_continuousOn hF
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn hne_set hnorm_cont
  have hc : 0 < ‖F p₀‖ := norm_pos_iff.mpr (hne p₀ hp₀)
  have huc : UniformContinuousOn F (Icc 0 1 ×ˢ Icc 0 1) :=
    hcomp.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (‖F p₀‖) hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hinv_lt : (1 : ℝ) / N < δ := (div_lt_iff₀ hNreal).mpr ((div_lt_iff₀ hδ).mp hN |>.trans_eq (mul_comm _ _))
  have hstep : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |s₂ - s₁| ≤ 1 / (N : ℝ) → F (s₂, t) / F (s₁, t) ∈ Complex.slitPlane := by
    intro s₁ hs₁ s₂ hs₂ t ht hss
    apply mem_slitPlane_of_norm_sub_one_lt_one
    have hFs : F (s₁, t) ≠ 0 := hne (s₁, t) ⟨hs₁, ht⟩
    have hdist : dist (F (s₂, t)) (F (s₁, t)) < ‖F p₀‖ := by
      apply hδ_prop (s₂, t) ⟨hs₂, ht⟩ (s₁, t) ⟨hs₁, ht⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      exact lt_of_le_of_lt hss hinv_lt
    rw [dist_eq_norm] at hdist
    have hnorm_Fs : ‖F p₀‖ ≤ ‖F (s₁, t)‖ := hmin ⟨hs₁, ht⟩
    have heq : F (s₂, t) / F (s₁, t) - 1 = (F (s₂, t) - F (s₁, t)) / F (s₁, t) := by field_simp [hFs]
    rw [heq, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hFs)).mpr (lt_of_lt_of_le hdist hnorm_Fs)
  suffices ∀ k : ℕ, k ≤ N → ∃ u : ℝ × ℝ → ℂ,
      ContinuousOn u (Icc 0 ((k : ℝ) / N) ×ˢ Icc 0 1) ∧
      ∀ p ∈ Icc (0 : ℝ) ((k : ℝ) / N) ×ˢ Icc (0 : ℝ) 1, Complex.exp (u p) = F p by
    obtain ⟨u, hu, hexp⟩ := this N le_rfl
    rw [div_self hNreal.ne'] at hu hexp
    exact ⟨u, hu, hexp⟩
  intro k hk
  induction k with
  | zero =>
    have hf0 : ContinuousOn (fun t => F (0, t)) (Icc 0 1) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩)
    obtain ⟨ℓ, hℓ, hexpℓ⟩ := exists_lift_Icc hf0 (fun t ht => hne (0, t) ⟨by norm_num, ht⟩)
    refine ⟨fun p => ℓ p.2, hℓ.comp continuousOn_snd (fun p hp => hp.2), fun p hp => ?_⟩
    simp only [Nat.cast_zero, zero_div, Icc_self, mem_prod, mem_singleton_iff] at hp
    have : p = (0, p.2) := Prod.ext hp.1 rfl
    rw [this]
    exact hexpℓ p.2 hp.2
  | succ k ih =>
    obtain ⟨uk, huk, hexpk⟩ := ih (Nat.le_of_succ_le hk)
    set a : ℝ := (k : ℝ) / N
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hNreal.le
    have hab : a ≤ b := div_le_div_of_nonneg_right (by norm_cast; omega) hNreal.le
    have hb1 : b ≤ 1 := (div_le_one hNreal).mpr (by exact_mod_cast hk)
    have ha1 : a ≤ 1 := le_trans hab hb1
    have hba : b - a = 1 / (N : ℝ) := by
      simp only [a, b, Nat.cast_add, Nat.cast_one]
      ring
    let u : ℝ × ℝ → ℂ := fun p =>
      if p.1 ≤ a then uk p else uk (a, p.2) + Complex.log (F p / F (a, p.2))
    have hu_left : ContinuousOn u (Icc 0 a ×ˢ Icc 0 1) :=
      huk.congr (fun p hp => by simp [u, hp.1.2])
    have hu_right : ContinuousOn u (Icc a b ×ˢ Icc 0 1) := by
      have hagree : EqOn u (fun p => uk (a, p.2) + Complex.log (F p / F (a, p.2)))
          (Icc a b ×ˢ Icc 0 1) := by
        intro p hp
        by_cases hpa : p.1 ≤ a
        · have heq : p.1 = a := le_antisymm hpa hp.1.1
          have hp_eq : p = (a, p.2) := Prod.ext heq rfl
          rw [hp_eq]
          simp only [u, le_rfl, if_true, div_self (hne (a, p.2) ⟨⟨ha0, ha1⟩, hp.2⟩),
            Complex.log_one, add_zero]
        · simp [u, hpa]
      refine ContinuousOn.congr ?_ hagree
      have huk_a : ContinuousOn (fun p : ℝ × ℝ => uk (a, p.2)) (Icc a b ×ˢ Icc 0 1) :=
        huk.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨ha0, le_rfl⟩, hp.2⟩)
      have hF_ab : ContinuousOn F (Icc a b ×ˢ Icc 0 1) :=
        hF.mono (prod_mono (Icc_subset_Icc ha0 hb1) Subset.rfl)
      have hF_a : ContinuousOn (fun p : ℝ × ℝ => F (a, p.2)) (Icc a b ×ˢ Icc 0 1) :=
        hF.comp (continuousOn_const.prodMk continuousOn_snd) (fun p hp => ⟨⟨ha0, ha1⟩, hp.2⟩)
      refine huk_a.add (ContinuousOn.clog (hF_ab.div hF_a ?_) ?_)
      · intro p hp
        exact hne (a, p.2) ⟨⟨ha0, ha1⟩, hp.2⟩
      · intro p hp
        apply hstep a ⟨ha0, ha1⟩ p.1 ⟨le_trans ha0 hp.1.1, le_trans hp.1.2 hb1⟩ p.2 hp.2
        rw [abs_of_nonneg (sub_nonneg.mpr hp.1.1), ← hba]
        linarith [hp.1.2]
    have hunion : (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) 1) ∪ (Icc a b ×ˢ Icc 0 1) =
        Icc 0 b ×ˢ Icc 0 1 := by
      rw [← union_prod, Icc_union_Icc_eq_Icc ha0 hab]
    refine ⟨u, ?_, ?_⟩
    · rw [← hunion]
      exact continuousOn_complex_ext (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
        hu_left hu_right
    · intro p hp
      by_cases hpa : p.1 ≤ a
      · simp only [u, if_pos hpa]
        exact hexpk p ⟨⟨hp.1.1, hpa⟩, hp.2⟩
      · simp only [u, if_neg hpa]
        rw [Complex.exp_add, hexpk (a, p.2) ⟨⟨ha0, le_rfl⟩, hp.2⟩, Complex.exp_log]
        · exact mul_div_cancel₀ (F p) (hne (a, p.2) ⟨⟨ha0, ha1⟩, hp.2⟩)
        · exact div_ne_zero (hne p ⟨⟨hp.1.1, le_trans hp.1.2 hb1⟩, hp.2⟩)
            (hne (a, p.2) ⟨⟨ha0, ha1⟩, hp.2⟩)

lemma lift_sub_eq_const_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {u v : X → ℂ} (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (heq : ∀ x ∈ s, Complex.exp (u x) = Complex.exp (v x)) :
    ∀ x ∈ s, ∀ y ∈ s, u x - v x = u y - v y := by
  intro x hx y hy
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let d : X → ℂ := fun z => (u z - v z) / (2 * Real.pi * Complex.I)
  have hd_cont : ContinuousOn d s := (hu.sub hv).div_const _
  have hd_int : ∀ z ∈ s, ∃ n : ℤ, d z = (n : ℂ) := by
    intro z hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (heq z hz)
    refine ⟨n, ?_⟩
    simp only [d, hn, add_sub_cancel_left]
    field_simp [h2pi]
  let U : Set X := { z | ‖d z - d x‖ < 1 / 2 }
  let V : Set X := { z | 1 / 2 < ‖d z - d x‖ }
  have hU : IsOpen (Subtype.val ⁻¹' U : Set s) := by
    have h1 : Continuous (fun z : s => ‖d z - d x‖) :=
      continuous_norm.comp ((continuousOn_iff_continuous_restrict.mp hd_cont).sub continuous_const)
    exact isOpen_lt h1 continuous_const
  have hV : IsOpen (Subtype.val ⁻¹' V : Set s) := by
    have h1 : Continuous (fun z : s => ‖d z - d x‖) :=
      continuous_norm.comp ((continuousOn_iff_continuous_restrict.mp hd_cont).sub continuous_const)
    exact isOpen_lt continuous_const h1
  have hcover : ∀ z : s, z ∈ (Subtype.val ⁻¹' U : Set s) ∨ z ∈ (Subtype.val ⁻¹' V : Set s) := by
    intro z
    obtain ⟨n, hn⟩ := hd_int z z.2
    obtain ⟨m, hm⟩ := hd_int x hx
    by_cases hnm : n = m
    · left
      simp only [mem_preimage, U, mem_ofPred_eq, hn, hm, hnm, sub_self, norm_zero]
      norm_num
    · right
      simp only [mem_preimage, V, mem_ofPred_eq, hn, hm]
      have h1 : (1 : ℝ) ≤ ‖(n : ℂ) - (m : ℂ)‖ := by
        rw [← Int.cast_sub, Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hnm)
      linarith
  have hdisj : Disjoint (Subtype.val ⁻¹' U : Set s) (Subtype.val ⁻¹' V : Set s) := by
    rw [Set.disjoint_iff]
    rintro z ⟨hzU, hzV⟩
    simp only [mem_preimage, U, V, mem_ofPred_eq] at hzU hzV
    linarith
  have hs_conn : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have hxU : (⟨x, hx⟩ : s) ∈ (Subtype.val ⁻¹' U : Set s) := by
    simp [U]
  have hyU : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' U : Set s) := by
    by_contra hy_not
    have hyV : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' V : Set s) := (hcover ⟨y, hy⟩).resolve_left hy_not
    have hclopen : IsClopen (Subtype.val ⁻¹' U : Set s) := by
      refine ⟨?_, hU⟩
      rw [← isOpen_compl_iff]
      have : (Subtype.val ⁻¹' U : Set s)ᶜ = (Subtype.val ⁻¹' V : Set s) := by
        ext z
        constructor
        · intro hz; exact (hcover z).resolve_left hz
        · intro hz hzU; exact hdisj.le_bot ⟨hzU, hz⟩
      rw [this]
      exact hV
    have hfull : (Subtype.val ⁻¹' U : Set s) = univ :=
      hclopen.eq_univ ⟨⟨x, hx⟩, hxU⟩
    rw [hfull] at hy_not
    exact hy_not (mem_univ _)
  obtain ⟨n, hn⟩ := hd_int y hy
  obtain ⟨m, hm⟩ := hd_int x hx
  have hnm : n = m := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ‖(n : ℂ) - (m : ℂ)‖ := by
      rw [← Int.cast_sub, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    simp only [mem_preimage, U, mem_ofPred_eq, hn, hm] at hyU
    linarith
  have hd_eq : d x = d y := by rw [hm, hn, hnm]
  simp only [d] at hd_eq
  exact (div_left_inj' h2pi).mp hd_eq

noncomputable def pathInc (f : ℝ → ℂ) (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) : ℂ :=
  let u := (exists_lift_Icc hf hne).choose
  u 1 - u 0

lemma pathInc_eq_of_lift {f u : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0)
    (hu : ContinuousOn u (Icc 0 1)) (hexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (u t) = f t) :
    pathInc f hf hne = u 1 - u 0 := by
  unfold pathInc
  set v := (exists_lift_Icc hf hne).choose
  have hv := (exists_lift_Icc hf hne).choose_spec
  have hconst := lift_sub_eq_const_of_isPreconnected isPreconnected_Icc hv.1 hu
    (fun t ht => by rw [hv.2 t ht, hexp t ht]) 1 (by norm_num) 0 (by norm_num)
  linear_combination hconst

lemma pathInc_congr {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hnef : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0)
    (hg : ContinuousOn g (Icc 0 1)) (hneg : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0)
    (heq : EqOn f g (Icc 0 1)) :
    pathInc f hf hnef = pathInc g hg hneg := by
  obtain ⟨u, hu, hexp⟩ := exists_lift_Icc hg hneg
  rw [pathInc_eq_of_lift hf hnef hu (fun t ht => by rw [hexp t ht, heq ht]),
    pathInc_eq_of_lift hg hneg hu hexp]

lemma pathInc_mul {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hnef : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0)
    (hg : ContinuousOn g (Icc 0 1)) (hneg : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0) :
    pathInc (fun t => f t * g t) (hf.mul hg) (fun t ht => mul_ne_zero (hnef t ht) (hneg t ht)) =
      pathInc f hf hnef + pathInc g hg hneg := by
  obtain ⟨u, hu, hexpu⟩ := exists_lift_Icc hf hnef
  obtain ⟨v, hv, hexpv⟩ := exists_lift_Icc hg hneg
  rw [pathInc_eq_of_lift hf hnef hu hexpu, pathInc_eq_of_lift hg hneg hv hexpv,
    pathInc_eq_of_lift _ _ (u := fun t => u t + v t) (hu.add hv)
      (fun t ht => by simp [Complex.exp_add, hexpu t ht, hexpv t ht])]
  ring


lemma pathInc_zpow {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0)
    (n : ℤ) :
    pathInc (fun t => f t ^ n) (hf.zpow₀ n (fun t ht => Or.inl (hne t ht)))
      (fun t ht => zpow_ne_zero n (hne t ht)) = (n : ℂ) * pathInc f hf hne := by
  obtain ⟨u, hu, hexpu⟩ := exists_lift_Icc hf hne
  rw [pathInc_eq_of_lift hf hne hu hexpu,
    pathInc_eq_of_lift _ _ (u := fun t => (n : ℂ) * u t) (continuousOn_const.mul hu)
      (fun t ht => by rw [Complex.exp_int_mul, hexpu t ht])]
  ring

lemma pathInc_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc 0 1))
    (hne : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, f i t ≠ 0) :
    pathInc (fun t => ∏ i ∈ s, f i t)
      (continuousOn_finsetProd s hf)
      (fun t ht => Finset.prod_ne_zero_iff.mpr (fun i hi => hne i hi t ht)) =
      ∑ i ∈ s.attach, pathInc (f i.1) (hf i.1 i.2) (hne i.1 i.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.attach_empty, Finset.sum_empty]
    exact (pathInc_eq_of_lift _ _ (u := fun _ => 0) continuousOn_const
      (fun _ _ => Complex.exp_zero)).trans (by ring)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hnea := hne a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ContinuousOn (f i) (Icc 0 1) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hnes : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, f i t ≠ 0 :=
      fun i hi => hne i (Finset.mem_insert_of_mem hi)
    rw [pathInc_mul hfa hnea (continuousOn_finsetProd s hfs)
      (fun t ht => Finset.prod_ne_zero_iff.mpr (fun i hi => hnes i hi t ht))]
    rw [ih hfs hnes]
    have hsum : ∑ i ∈ (insert a s).attach, pathInc (f i.1) (hf i.1 i.2) (hne i.1 i.2) =
        pathInc (f a) hfa hnea + ∑ i ∈ s.attach, pathInc (f i.1) (hfs i.1 i.2) (hnes i.1 i.2) := by
      rw [Finset.attach_insert, Finset.sum_insert (by simp [ha])]
      congr 1
      exact (Finset.sum_nbij
        (fun x : {x // x ∈ s} => (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : {x // x ∈ insert a s}))
        (fun x hx => Finset.mem_image_of_mem _ hx)
        (fun x _ y _ h => Subtype.ext (congr_arg (fun t : {x // x ∈ insert a s} => t.1) h))
        (fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum]


lemma pathInc_homotopy {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F p ≠ 0)
    (hloop : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 0) = F (s, 1)) :
    pathInc (fun t => F (0, t))
      (hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩))
      (fun t ht => hne (0, t) ⟨by norm_num, ht⟩) =
    pathInc (fun t => F (1, t))
      (hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩))
      (fun t ht => hne (1, t) ⟨by norm_num, ht⟩) := by
  obtain ⟨u, hu, hexp⟩ := exists_lift_rect hF hne
  have hu0 : ContinuousOn (fun t => u (0, t)) (Icc 0 1) :=
    hu.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩)
  have hu1 : ContinuousOn (fun t => u (1, t)) (Icc 0 1) :=
    hu.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩)
  rw [pathInc_eq_of_lift _ _ hu0 (fun t ht => hexp (0, t) ⟨by norm_num, ht⟩),
    pathInc_eq_of_lift _ _ hu1 (fun t ht => hexp (1, t) ⟨by norm_num, ht⟩)]
  have h1 : ContinuousOn (fun s => u (s, 1)) (Icc 0 1) :=
    hu.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, by norm_num⟩)
  have h0 : ContinuousOn (fun s => u (s, 0)) (Icc 0 1) :=
    hu.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, by norm_num⟩)
  exact lift_sub_eq_const_of_isPreconnected isPreconnected_Icc h1 h0
    (fun s hs => by
      rw [hexp (s, 1) ⟨hs, by norm_num⟩, hexp (s, 0) ⟨hs, by norm_num⟩, hloop s hs])
    0 (by norm_num) 1 (by norm_num)

lemma eq_in_CohomG_of_homotopy {K : Set ℂ} (hK : IsCompact K) (H : ℝ × ℂ → ℂ)
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ K))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, H (s, z) ≠ 0) :
    (QuotientGroup.mk
      ⟨⟨fun z : K => H (0, z.1),
        (hH.comp (continuousOn_const.prodMk continuousOn_id)
          (fun z hz => mem_prod.mpr ⟨mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, hz⟩)).domRestrict⟩,
       fun z => hne 0 (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) z.1 z.2⟩ : CohomG K) =
    QuotientGroup.mk
      ⟨⟨fun z : K => H (1, z.1),
        (hH.comp (continuousOn_const.prodMk continuousOn_id)
          (fun z hz => mem_prod.mpr ⟨mem_Icc.mpr ⟨zero_le_one, le_rfl⟩, hz⟩)).domRestrict⟩,
       fun z => hne 1 (mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) z.1 z.2⟩ := by
  by_cases hKe : K = ∅
  · subst hKe
    congr 1
    exact NZ.ext fun z => False.elim z.2
  have hKne : K.Nonempty := nonempty_iff_ne_empty.mpr hKe
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have hne_set : (Icc (0 : ℝ) 1 ×ˢ K).Nonempty := ⟨(0, hKne.some), by norm_num, hKne.some_mem⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn hne_set (continuous_norm.comp_continuousOn hH)
  have hc : 0 < ‖H p₀‖ := norm_pos_iff.mpr (hne p₀.1 hp₀.1 p₀.2 hp₀.2)
  have huc : UniformContinuousOn H (Icc 0 1 ×ˢ K) := hcomp.uniformContinuousOn_of_continuous hH
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (‖H p₀‖) hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hinv_lt : (1 : ℝ) / N < δ := (div_lt_iff₀ hNreal).mpr ((div_lt_iff₀ hδ).mp hN |>.trans_eq (mul_comm _ _))
  apply QuotientGroup.eq.mpr
  change ∃ u : C(K, ℂ), ∀ z : K, (H (0, z.1))⁻¹ * H (1, z.1) = Complex.exp (u z)
  have hslit : ∀ k ∈ Finset.range N, ∀ z : K,
      H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1) ∈ Complex.slitPlane := by
    intro k hk z
    have hkN : k < N := Finset.mem_range.mp hk
    have ha : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hNreal.le, (div_le_one hNreal).mpr (by exact_mod_cast hkN.le)⟩
    have hb : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hNreal.le, (div_le_one hNreal).mpr (by exact_mod_cast hkN)⟩
    apply mem_slitPlane_of_norm_sub_one_lt_one
    have hHa : H ((k : ℝ) / N, z.1) ≠ 0 := hne _ ha z.1 z.2
    have hdist : dist (H (((k + 1 : ℕ) : ℝ) / N, z.1)) (H ((k : ℝ) / N, z.1)) < ‖H p₀‖ := by
      apply hδ_prop _ ⟨hb, z.2⟩ _ ⟨ha, z.2⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      have hdiff : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / (N : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_one]; ring
      rw [hdiff, abs_of_pos (one_div_pos.mpr hNreal)]
      exact hinv_lt
    rw [dist_eq_norm] at hdist
    have hnorm_Ha : ‖H p₀‖ ≤ ‖H ((k : ℝ) / N, z.1)‖ := hmin ⟨ha, z.2⟩
    have heq : H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1) - 1 =
        (H (((k + 1 : ℕ) : ℝ) / N, z.1) - H ((k : ℝ) / N, z.1)) / H ((k : ℝ) / N, z.1) := by
      field_simp [hHa]
    rw [heq, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hHa)).mpr (lt_of_lt_of_le hdist hnorm_Ha)
  let ufun : K → ℂ := fun z =>
    ∑ k ∈ Finset.range N, Complex.log (H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1))
  have hu_cont : Continuous ufun := by
    refine continuous_finset_sum _ fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have ha : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hNreal.le, (div_le_one hNreal).mpr (by exact_mod_cast hkN.le)⟩
    have hb : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hNreal.le, (div_le_one hNreal).mpr (by exact_mod_cast hkN)⟩
    have h1 : Continuous (fun z : K => H (((k + 1 : ℕ) : ℝ) / N, z.1)) :=
      (hH.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hb, hz⟩)).domRestrict
    have h2 : Continuous (fun z : K => H ((k : ℝ) / N, z.1)) :=
      (hH.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨ha, hz⟩)).domRestrict
    rw [continuous_iff_continuousAt]
    intro z
    exact (h1.div h2 (fun w => hne _ ha w.1 w.2)).continuousAt.clog (hslit k hk z)
  refine ⟨⟨ufun, hu_cont⟩, fun z => ?_⟩
  simp only [ContinuousMap.coe_mk, ufun, Complex.exp_sum]
  have hprod : ∏ k ∈ Finset.range N,
      Complex.exp (Complex.log (H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1))) =
      ∏ k ∈ Finset.range N, (H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1)) := by
    refine Finset.prod_congr rfl fun k hk => Complex.exp_log (Complex.slitPlane_ne_zero (hslit k hk z))
  rw [hprod]
  have htelesc : ∀ m ≤ N,
      ∏ k ∈ Finset.range m, (H (((k + 1 : ℕ) : ℝ) / N, z.1) / H ((k : ℝ) / N, z.1)) =
      H ((m : ℝ) / N, z.1) / H (0, z.1) := by
    intro m hm
    induction m with
    | zero =>
      simp [div_self (hne 0 (by norm_num) z.1 z.2)]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hm)]
      have hm_mem : (m : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg m) hNreal.le, (div_le_one hNreal).mpr (by exact_mod_cast Nat.le_of_succ_le hm)⟩
      have hHm : H ((m : ℝ) / N, z.1) ≠ 0 := hne _ hm_mem z.1 z.2
      field_simp [hHm]
  rw [htelesc N le_rfl, div_self hNreal.ne', div_eq_inv_mul]

/-! ### Section 3: Linear maps (z - p) and connected components of Kᶜ -/

def linNZ (K : Set ℂ) (p : ℂ) (hp : p ∉ K) : NZ K :=
  ⟨⟨fun z : K => z.1 - p, continuous_subtype_val.sub continuous_const⟩,
    fun z h => hp (sub_eq_zero.mp h ▸ z.2)⟩

noncomputable def linClass (K : Set ℂ) (p : ℂ) (hp : p ∉ K) : CohomG K :=
  QuotientGroup.mk (linNZ K p hp)

lemma linClass_eq_of_same_component {K : Set ℂ} (hK : IsCompact K) {p q : ℂ}
    (hp : p ∉ K) (hq : q ∉ K) (hcomp : q ∈ connectedComponentIn Kᶜ p) :
    linClass K p hp = linClass K q hq := by
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hUopen : IsOpen (connectedComponentIn Kᶜ p) :=
    hopen.connectedComponentIn
  have hUconn : IsConnected (connectedComponentIn Kᶜ p) :=
    ⟨⟨p, mem_connectedComponentIn hp⟩, isPreconnected_connectedComponentIn⟩
  have hUpath : IsPathConnected (connectedComponentIn Kᶜ p) :=
    (hUopen.isConnected_iff_isPathConnected).mp hUconn
  obtain ⟨γ, hγ⟩ := hUpath.joinedIn p (mem_connectedComponentIn hp) q hcomp
  let H : ℝ × ℂ → ℂ := fun x => x.2 - γ ⟨max 0 (min 1 x.1), by
    constructor
    · exact le_max_left 0 _
    · exact max_le (by norm_num) (min_le_left 1 _)⟩
  have hγ_cont : Continuous (fun s : ℝ => (γ ⟨max 0 (min 1 s),
      ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ : ℂ)) :=
    γ.continuous.comp (Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _)
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ K) :=
    (continuous_snd.sub (hγ_cont.comp continuous_fst)).continuousOn
  have hH_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, H (s, z) ≠ 0 := by
    intro s hs z hz heq
    have hmem : γ ⟨max 0 (min 1 s), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ ∈
        connectedComponentIn Kᶜ p := hγ _
    have hnotK : γ ⟨max 0 (min 1 s), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ ∉ K :=
      connectedComponentIn_subset Kᶜ p hmem
    exact hnotK (sub_eq_zero.mp heq ▸ hz)
  have heqG := eq_in_CohomG_of_homotopy hK H hH_cont hH_ne
  have hL : linClass K p hp = QuotientGroup.mk
      ⟨⟨fun z : K => H (0, z.1),
        (hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun z hz => mem_prod.mpr ⟨mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, hz⟩)).domRestrict⟩,
       fun z => hH_ne 0 (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) z.1 z.2⟩ := by
    unfold linClass
    congr 1
    exact NZ.ext fun z => by
      change z.1 - p = z.1 - γ ⟨max 0 (min 1 0), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩
      have h0 : (⟨max 0 (min 1 (0 : ℝ)), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ :
          unitInterval) = 0 := by ext; norm_num
      rw [h0, γ.source]
  have hR : linClass K q hq = QuotientGroup.mk
      ⟨⟨fun z : K => H (1, z.1),
        (hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun z hz => mem_prod.mpr ⟨mem_Icc.mpr ⟨zero_le_one, le_rfl⟩, hz⟩)).domRestrict⟩,
       fun z => hH_ne 1 (mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) z.1 z.2⟩ := by
    unfold linClass
    congr 1
    exact NZ.ext fun z => by
      change z.1 - q = z.1 - γ ⟨max 0 (min 1 1), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩
      have h1 : (⟨max 0 (min 1 (1 : ℝ)), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ :
          unitInterval) = 1 := by ext; norm_num
      rw [h1, γ.target]
  rw [hL, hR]
  exact heqG

lemma linClass_eq_one_of_norm_gt {K : Set ℂ} {p : ℂ} (hp : p ∉ K)
    (hgt : ∀ z ∈ K, ‖z‖ < ‖p‖) : linClass K p hp = 1 := by
  by_cases hKe : K = ∅
  · subst hKe
    rw [linClass, QuotientGroup.eq_one_iff]
    exact ⟨0, fun z => False.elim z.2⟩
  have hKne : K.Nonempty := nonempty_iff_ne_empty.mpr hKe
  have hp_pos : 0 < ‖p‖ := lt_of_le_of_lt (norm_nonneg hKne.some) (hgt hKne.some hKne.some_mem)
  have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
  rw [linClass, QuotientGroup.eq_one_iff]
  have hslit : ∀ z : K, 1 - z.1 / p ∈ Complex.slitPlane := by
    intro z
    apply mem_slitPlane_of_norm_sub_one_lt_one
    rw [sub_sub_cancel_left, norm_neg, norm_div]
    exact (div_lt_one hp_pos).mpr (hgt z.1 z.2)
  refine ⟨⟨fun z : K => Complex.log (-p) + Complex.log (1 - z.1 / p), ?_⟩, fun z => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    refine continuousAt_const.add ?_
    exact (continuous_const.sub (continuous_subtype_val.div_const p)).continuousAt.clog (hslit z)
  · simp only [ContinuousMap.coe_mk, linNZ, Complex.exp_add,
      Complex.exp_log (neg_ne_zero.mpr hp_ne),
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit z))]
    field_simp [hp_ne]
    ring

lemma isPathConnected_exterior (R : ℝ) (hR : 0 < R) :
    IsPathConnected { z : ℂ | R < ‖z‖ } := by
  refine ⟨((R + 1 : ℝ) : ℂ), ?_, fun z hz => ?_⟩
  · simp only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1)]
    linarith
  have hz_pos : 0 < ‖z‖ := lt_trans hR hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  -- First go from R+1 to max (R+1) ‖z‖ radially, then rotate to z, then go radially
  -- Even simpler: z = ‖z‖ * exp(I * arg z), so interpolate radius linearly and angle linearly!
  let r₀ : ℝ := R + 1
  let r₁ : ℝ := ‖z‖
  let θ : ℝ := z.arg
  let γfun : unitInterval → ℂ := fun t =>
    (((1 - (t : ℝ)) * r₀ + (t : ℝ) * r₁ : ℝ) : ℂ) * Complex.exp (Complex.I * ((t : ℝ) * θ))
  refine ⟨⟨⟨γfun, ?_⟩, ?_, ?_⟩, fun t => ?_⟩
  · fun_prop
  · simp [γfun, r₀]
  · simp only [γfun, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, Complex.ofReal_one, r₁, θ]
    rw [mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I z
  · change R < ‖γfun t‖
    simp only [γfun, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hrad : R < (1 - (t : ℝ)) * r₀ + (t : ℝ) * r₁ := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have : (1 - (t : ℝ)) * R + (t : ℝ) * R < (1 - (t : ℝ)) * r₀ + (t : ℝ) * r₁ := by
        by_cases h0 : (t : ℝ) = 0
        · simp [h0, r₀]
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
          have h1 : (1 - (t : ℝ)) * R ≤ (1 - (t : ℝ)) * r₀ :=
            mul_le_mul_of_nonneg_left (by linarith : R ≤ r₀) (by linarith)
          have h2 : (t : ℝ) * R < (t : ℝ) * r₁ := mul_lt_mul_of_pos_left hz ht_pos
          linarith
      linarith
    have hexp_norm : ‖Complex.exp (Complex.I * ((t : ℝ) * θ))‖ = 1 := by
      have : Complex.I * ((t : ℝ) * θ) = ((((t : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one, abs_of_pos (lt_trans hR hrad)]
    exact hrad

lemma exists_unbounded_component {K : Set ℂ} (hK : IsCompact K) :
    ∃ (R : ℝ) (_ : 0 < R) (uInf : ConnectedComponents ↥(Kᶜ)),
      (∀ z ∈ K, ‖z‖ < R) ∧
      (∀ p : ↥(Kᶜ), ConnectedComponents.mk p = uInf → linClass K p.1 p.2 = 1) ∧
      (∀ p : ↥(Kᶜ), ConnectedComponents.mk p ≠ uInf → ∀ z ∈ connectedComponentIn Kᶜ p.1, ‖z‖ ≤ R) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKsub : ∀ z ∈ K, ‖z‖ < R := fun z hz =>
    lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hz) (le_max_left _ _)
  let E : Set ℂ := { z : ℂ | R < ‖z‖ }
  have hEsub : E ⊆ Kᶜ := fun z hz hzK => not_lt.mpr (le_of_lt (hKsub z hzK)) hz
  have hEconn : IsConnected E := (isPathConnected_exterior R hR).isConnected
  let pInf : ℂ := ((R + 1 : ℝ) : ℂ)
  have hpInfE : pInf ∈ E := by
    simp only [E, mem_ofPred_eq, pInf, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < R + 1)]
    linarith
  have hpInf : pInf ∈ Kᶜ := hEsub hpInfE
  let uInf : ConnectedComponents ↥(Kᶜ) := ConnectedComponents.mk ⟨pInf, hpInf⟩
  have hE_in_comp : E ⊆ connectedComponentIn Kᶜ pInf :=
    hEconn.isPreconnected.subset_connectedComponentIn hpInfE hEsub
  refine ⟨R, hR, uInf, hKsub, ?_, ?_⟩
  · intro p hp
    have hsame : p.1 ∈ connectedComponentIn Kᶜ pInf := by
      have h1 : connectedComponent p = connectedComponent ⟨pInf, hpInf⟩ :=
        ConnectedComponents.coe_eq_coe.mp hp
      have hmem : p ∈ connectedComponent (⟨pInf, hpInf⟩ : ↥(Kᶜ)) := h1 ▸ mem_connectedComponent
      rw [connectedComponentIn_eq_image hpInf]
      exact ⟨p, hmem, rfl⟩
    rw [← linClass_eq_of_same_component hK hpInf p.2 hsame]
    exact linClass_eq_one_of_norm_gt hpInf (fun z hz => lt_trans (hKsub z hz) hpInfE)
  · intro p hp z hz
    by_contra hgt
    push Not at hgt
    have hzE : z ∈ E := hgt
    have hz_inf : z ∈ connectedComponentIn Kᶜ pInf := hE_in_comp hzE
    have hcomp_eq : connectedComponentIn Kᶜ p.1 = connectedComponentIn Kᶜ pInf :=
      (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz_inf).symm
    have hmem : p.1 ∈ connectedComponentIn Kᶜ pInf := hcomp_eq ▸ mem_connectedComponentIn p.2
    apply hp
    rw [ConnectedComponents.coe_eq_coe]
    rw [connectedComponent_eq_iff_mem]
    rw [connectedComponentIn_eq_image hpInf] at hmem
    rcases hmem with ⟨q, hq, hqp⟩
    have : p = q := Subtype.ext hqp.symm
    exact this ▸ hq

/-! ### Section 4: Claim A — Linear independence of bounded components -/

lemma continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

lemma tietze_complex {K : Set ℂ} (hK : IsClosed K) (g : C(K, ℂ)) :
    ∃ G : C(ℂ, ℂ), ∀ z : K, G z.1 = g z := by
  let gre : C(K, ℝ) := ⟨fun z => (g z).re, Complex.continuous_re.comp g.continuous⟩
  let gim : C(K, ℝ) := ⟨fun z => (g z).im, Complex.continuous_im.comp g.continuous⟩
  obtain ⟨Gre, hGre⟩ := ContinuousMap.exists_restrict_eq hK gre
  obtain ⟨Gim, hGim⟩ := ContinuousMap.exists_restrict_eq hK gim
  refine ⟨⟨fun z => ⟨Gre z, Gim z⟩, continuous_complex_mk Gre.continuous Gim.continuous⟩,
    fun z => ?_⟩
  apply Complex.ext
  · exact congr_arg (fun f : C(K, ℝ) => f z) hGre
  · exact congr_arg (fun f : C(K, ℝ) => f z) hGim

lemma linear_indep_bounded {K : Set ℂ} (hK : IsCompact K) (S : Finset ℂ)
    (hS_notK : ∀ p ∈ S, p ∉ K)
    (hS_bdd : ∀ p ∈ S, Bornology.IsBounded (connectedComponentIn Kᶜ p))
    (hS_disj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → connectedComponentIn Kᶜ p ≠ connectedComponentIn Kᶜ q)
    (n : ℂ → ℤ)
    (hprod : ∏ p ∈ S.attach, (linClass K p.1 (hS_notK p.1 p.2)) ^ (n p.1) = 1) :
    ∀ p ∈ S, n p = 0 := by
  classical
  -- Extract continuous log g on K for the product
  have hmem : (∏ p ∈ S.attach, (linNZ K p.1 (hS_notK p.1 p.2)) ^ (n p.1)) ∈ ExpSubgroup K := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (ExpSubgroup K) (∏ p ∈ S.attach, (linNZ K p.1 (hS_notK p.1 p.2)) ^ (n p.1)) = 1
    rw [map_prod]
    convert hprod using 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_zpow]
    rfl
  obtain ⟨g, hg⟩ := hmem
  obtain ⟨G, hG⟩ := tietze_complex hK.isClosed g
  have hprod_eq : ∀ z ∈ K, ∏ p ∈ S, (z - p) ^ (n p) = Complex.exp (G z) := by
    intro z hz
    have h1 := hg ⟨z, hz⟩
    rw [NZ.coe_prod] at h1
    have h2 : ∏ p ∈ S.attach, ((linNZ K p.1 (hS_notK p.1 p.2) ^ (n p.1)).1 ⟨z, hz⟩) =
        ∏ p ∈ S, (z - p) ^ (n p) := by
      rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [NZ.coe_zpow]
      rfl
    rw [h2, ← hG ⟨z, hz⟩] at h1
    exact h1
  intro p₀ hp₀
  set U := connectedComponentIn Kᶜ p₀
  have hopenK : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hUopen : IsOpen U := hopenK.connectedComponentIn
  have hp₀U : p₀ ∈ U := mem_connectedComponentIn (hS_notK p₀ hp₀)
  have hfrU : frontier U ⊆ K := by
    intro z hz
    rw [hUopen.frontier_eq] at hz
    by_contra hznotK
    have hzV : z ∈ connectedComponentIn Kᶜ z := mem_connectedComponentIn hznotK
    have hVopen : IsOpen (connectedComponentIn Kᶜ z) := hopenK.connectedComponentIn
    obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp hz.1 _ hVopen hzV
    have hEq : connectedComponentIn Kᶜ z = U :=
      (connectedComponentIn_eq hwV).trans (connectedComponentIn_eq hwU).symm
    exact hz.2 (hEq ▸ hzV)
  have hother_not_clU : ∀ p ∈ S, p ≠ p₀ → p ∉ closure U := by
    intro p hp hne hcl
    have hVopen : IsOpen (connectedComponentIn Kᶜ p) := hopenK.connectedComponentIn
    have hpV : p ∈ connectedComponentIn Kᶜ p := mem_connectedComponentIn (hS_notK p hp)
    obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp hcl _ hVopen hpV
    have hEq : connectedComponentIn Kᶜ p = U :=
      (connectedComponentIn_eq hwV).trans (connectedComponentIn_eq hwU).symm
    exact hS_disj p hp p₀ hp₀ hne hEq
  obtain ⟨R₀, hR₀⟩ := (hS_bdd p₀ hp₀).subset_ball p₀
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hUopen p₀ hp₀U
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hε_sub : Metric.closedBall p₀ ε ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε₀_pos)).trans hε₀_sub
  let R : ℝ := max R₀ (ε + 1)
  have hεR : ε < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hUsubR : ∀ z ∈ U, ‖z - p₀‖ < R := fun z hz =>
    lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hR₀ hz) (le_max_left _ _)
  -- Define H on ℂ \ {p₀}
  let H : ℂ → ℂ := fun z => if z ∈ U then ∏ p ∈ S, (z - p) ^ (n p) else Complex.exp (G z)
  have hH_on_clU : ∀ z ∈ closure U \ {p₀}, H z = ∏ p ∈ S, (z - p) ^ (n p) := by
    intro z hz
    by_cases hzU : z ∈ U
    · simp [H, hzU]
    · simp only [H, if_neg hzU]
      have hzK : z ∈ K := hfrU (by rw [hUopen.frontier_eq]; exact ⟨hz.1, hzU⟩)
      exact (hprod_eq z hzK).symm
  have hH_ne : ∀ z : ℂ, z ≠ p₀ → H z ≠ 0 := by
    intro z hz
    by_cases hzU : z ∈ U
    · simp only [H, if_pos hzU]
      refine Finset.prod_ne_zero_iff.mpr fun p hp => zpow_ne_zero (n p) ?_
      intro heq
      have hzp : z = p := sub_eq_zero.mp heq
      subst hzp
      by_cases hpp : z = p₀
      · exact hz hpp
      · exact hother_not_clU z hp hpp (subset_closure hzU)
    · simp [H, hzU, Complex.exp_ne_zero]
  have hH_cont : ContinuousOn H ({p₀}ᶜ) := by
    have hcl1 : ContinuousOn H (closure U \ {p₀}) := by
      refine ContinuousOn.congr ?_ hH_on_clU
      refine continuousOn_finsetProd S fun p hp => ?_
      refine (continuousOn_id.sub continuousOn_const).zpow₀ (n p) fun z hz => Or.inl ?_
      intro heq
      have hzp : z = p := sub_eq_zero.mp heq
      subst hzp
      by_cases hpp : z = p₀
      · exact hz.2 hpp
      · exact hother_not_clU z hp hpp hz.1
    have hcl2 : ContinuousOn H Uᶜ :=
      (Complex.continuous_exp.comp G.continuous).continuousOn.congr (fun z hz => by simp only [H, if_neg hz]; rfl)
    -- Paste on {p₀}ᶜ using relative closedness
    rw [continuousOn_iff_continuous_domRestrict]
    let f₁ : Set ↥({p₀}ᶜ : Set ℂ) := Subtype.val ⁻¹' (closure U)
    let f₂ : Set ↥({p₀}ᶜ : Set ℂ) := Subtype.val ⁻¹' (Uᶜ)
    have hf₁_cl : IsClosed f₁ := isClosed_closure.preimage continuous_subtype_val
    have hf₂_cl : IsClosed f₂ := hUopen.isClosed_compl.preimage continuous_subtype_val
    have hf_union : f₁ ∪ f₂ = univ := by
      ext ⟨z, hz⟩
      simp only [mem_union, mem_preimage, f₁, f₂, mem_univ, iff_true]
      by_cases hzU : z ∈ U
      · exact Or.inl (subset_closure hzU)
      · exact Or.inr hzU
    rw [← continuousOn_univ, ← hf_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hf₁_cl hf₂_cl
    · exact hcl1.comp continuous_subtype_val.continuousOn (fun z hz => ⟨hz, z.2⟩)
    · exact hcl2.comp continuous_subtype_val.continuousOn (fun z hz => hz)
  -- Homotopy between circle of radius ε and circle of radius R
  let A : ℝ × ℝ → ℂ := fun p =>
    H (p₀ + (((1 - p.1) * ε + p.1 * R : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p.2))
  have hrad_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 - s) * ε + s * R := fun s hs => by
    nlinarith [hs.1, hs.2, hε_pos, hεR]
  have hA_ne_p₀ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      p₀ + (((1 - p.1) * ε + p.1 * R : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p.2) ≠ p₀ := by
    intro p hp heq
    have hmul : (((1 - p.1) * ε + p.1 * R : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p.2) = 0 :=
      add_left_cancel (heq.trans (add_zero p₀).symm)
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact (hrad_pos p.1 hp.1).ne' (Complex.ofReal_eq_zero.mp h1)
    · exact Complex.exp_ne_zero _ h2
  have hA_cont : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine hH_cont.comp ?_ (fun p hp => hA_ne_p₀ p hp)
    fun_prop
  have hA_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, A p ≠ 0 :=
    fun p hp => hH_ne _ (hA_ne_p₀ p hp)
  have hA_loop : ∀ s ∈ Icc (0 : ℝ) 1, A (s, 0) = A (s, 1) := by
    intro s _
    simp only [A, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one,
      Complex.exp_two_pi_mul_I]
  have hhom := pathInc_homotopy hA_cont hA_ne hA_loop
  -- At s = 1: outside U, so A(1, t) = exp(G(...)), pathInc = 0
  have hinc1 : pathInc (fun t => A (1, t))
      (hA_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩))
      (fun t ht => hA_ne (1, t) ⟨by norm_num, ht⟩) = 0 := by
    have hagree : ∀ t ∈ Icc (0 : ℝ) 1,
        Complex.exp (G (p₀ + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t))) = A (1, t) := by
      intro t _
      have hnotU : p₀ + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ∉ U := by
        intro hmem
        have hlt := hUsubR _ hmem
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_trans hε_pos hεR)] at hlt
        have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
          have : (2 * Real.pi * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, mul_one] at hlt
        exact lt_irrefl R hlt
      simp only [A, sub_self, zero_mul, one_mul, zero_add, H, if_neg hnotU]
    have hu_cont : ContinuousOn (fun t : ℝ => G (p₀ + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)))
        (Icc 0 1) := by
      refine G.continuous.continuousOn.comp ?_ (mapsTo_univ _ _)
      fun_prop
    rw [pathInc_eq_of_lift _ _ hu_cont hagree]
    simp [Complex.exp_two_pi_mul_I]
  -- At s = 0: inside U, so A(0, t) = ∏ p ∈ S, (p₀ - p + ε * exp(2πit))^(n p)
  have hA0_eq : EqOn (fun t => A (0, t))
      (fun t => ∏ p ∈ S, (p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) ^ (n p))
      (Icc 0 1) := by
    intro t _
    have hinU : p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ∈ U := by
      apply hε_sub
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε_pos]
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
        have : (2 * Real.pi * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    simp only [A, sub_zero, one_mul, zero_mul, add_zero, H, if_pos hinU]
    refine Finset.prod_congr rfl fun p _ => by ring_nf
  have hfac_cont : ∀ p ∈ S,
      ContinuousOn (fun t : ℝ => (p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) ^ (n p))
        (Icc 0 1) := by
    intro p hp
    refine ContinuousOn.zpow₀ (by fun_prop) (n p) fun t _ => Or.inl ?_
    intro heq
    have : p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) = p := by linear_combination heq
    have hinU : p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ∈ U := by
      apply hε_sub
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε_pos]
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
        have : (2 * Real.pi * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    by_cases hpp : p = p₀
    · subst hpp
      have : (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hε_pos.ne' (Complex.ofReal_eq_zero.mp h1)
      · exact Complex.exp_ne_zero _ h2
    · exact hother_not_clU p hp hpp (subset_closure (this ▸ hinU))
  have hfac_ne : ∀ p ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      (p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) ^ (n p) ≠ 0 := by
    intro p hp t _
    refine zpow_ne_zero (n p) ?_
    intro heq
    have : p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) = p := by linear_combination heq
    have hinU : p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ∈ U := by
      apply hε_sub
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε_pos]
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
        have : (2 * Real.pi * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    by_cases hpp : p = p₀
    · subst hpp
      have : (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hε_pos.ne' (Complex.ofReal_eq_zero.mp h1)
      · exact Complex.exp_ne_zero _ h2
    · exact hother_not_clU p hp hpp (subset_closure (this ▸ hinU))
  have hinc0 : pathInc (fun t => A (0, t))
      (hA_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨by norm_num, ht⟩))
      (fun t ht => hA_ne (0, t) ⟨by norm_num, ht⟩) =
      (n p₀ : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [pathInc_congr _ _ (continuousOn_finsetProd S hfac_cont)
      (fun t ht => Finset.prod_ne_zero_iff.mpr (fun p hp => hfac_ne p hp t ht)) hA0_eq]
    rw [pathInc_prod S _ hfac_cont hfac_ne]
    rw [Finset.sum_eq_single ⟨p₀, hp₀⟩]
    · have hlin_ne : ∀ t ∈ Icc (0 : ℝ) 1, p₀ - p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ≠ 0 := by
        intro t _
        rw [sub_self, zero_add]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε_pos.ne') (Complex.exp_ne_zero _)
      rw [pathInc_zpow (by fun_prop) hlin_ne (n p₀)]
      congr 1
      have hlift : ∀ t ∈ Icc (0 : ℝ) 1,
          Complex.exp (Complex.log (ε : ℂ) + 2 * Real.pi * Complex.I * t) =
            p₀ - p₀ + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) := by
        intro t _
        rw [sub_self, zero_add, Complex.exp_add, Complex.exp_log (Complex.ofReal_ne_zero.mpr hε_pos.ne')]
      rw [pathInc_eq_of_lift _ _ (by fun_prop) hlift]
      simp
    · rintro ⟨p, hp⟩ _ hne_sub
      have hne_p : p ≠ p₀ := fun h => hne_sub (Subtype.ext h)
      have hdist_gt : ε < ‖p₀ - p‖ := by
        by_contra hle
        push Not at hle
        have hpU : p ∈ U := hε_sub (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hle)
        exact hother_not_clU p hp hne_p (subset_closure hpU)
      have hp0p_ne : p₀ - p ≠ 0 := norm_pos_iff.mp (lt_trans hε_pos hdist_gt)
      have hslit : ∀ t : ℝ, 1 + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) / (p₀ - p) ∈
          Complex.slitPlane := by
        intro t
        apply mem_slitPlane_of_norm_sub_one_lt_one
        rw [add_sub_cancel_left, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε_pos]
        have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
          have : (2 * Real.pi * Complex.I * (t : ℂ)) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, mul_one]
        exact (div_lt_one (lt_trans hε_pos hdist_gt)).mpr hdist_gt
      have hlin_ne : ∀ t ∈ Icc (0 : ℝ) 1, p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ≠ 0 := by
        intro t _
        have h1 := Complex.slitPlane_ne_zero (hslit t)
        intro heq
        apply h1
        have : 1 + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) / (p₀ - p) =
            (p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) / (p₀ - p) := by
          field_simp [hp0p_ne]
        rw [this, heq, zero_div]
      rw [pathInc_zpow (by fun_prop) hlin_ne (n p)]
      have hlift_cont : ContinuousOn
          (fun t : ℝ => Complex.log (p₀ - p) +
            Complex.log (1 + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) / (p₀ - p))) (Icc 0 1) := by
        refine continuousOn_const.add (ContinuousOn.clog (by fun_prop) (fun t _ => hslit t))
      have hlift : ∀ t ∈ Icc (0 : ℝ) 1,
          Complex.exp (Complex.log (p₀ - p) +
            Complex.log (1 + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) / (p₀ - p))) =
          p₀ - p + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) := by
        intro t _
        rw [Complex.exp_add, Complex.exp_log hp0p_ne, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t))]
        field_simp [hp0p_ne]
      rw [pathInc_eq_of_lift _ _ hlift_cont hlift]
      simp [Complex.exp_two_pi_mul_I]
    · intro hnot; exact False.elim (hnot (Finset.mem_attach S ⟨p₀, hp₀⟩))
  have hzero : (n p₀ : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    rw [← hinc0, hhom, hinc1]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right h2pi)


/-! ### Section 5: Unbounded component and Janiszewski lemma -/

def interiorRegionC (K : Set ℂ) : Set ℂ :=
  { z | z ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ z) }

def InUnboundedComp (K : Set ℂ) (z : ℂ) : Prop :=
  z ∉ K ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z)

lemma mem_interiorRegionC_iff {K : Set ℂ} {z : ℂ} :
    z ∈ interiorRegionC K ↔ z ∉ K ∧ ¬ InUnboundedComp K z := by
  simp only [interiorRegionC, InUnboundedComp, mem_ofPred_eq]
  tauto

lemma linClass_eq_one_of_inUnboundedComp {K : Set ℂ} (hK : IsCompact K) {z : ℂ}
    (hzK : z ∉ K) (hz : InUnboundedComp K z) : linClass K z hzK = 1 := by
  obtain ⟨R, _, uInf, _, huInf_one, hother_bdd⟩ := exists_unbounded_component hK
  have hmk : ConnectedComponents.mk (⟨z, hzK⟩ : ↥(Kᶜ)) = uInf := by
    by_contra hne
    apply hz.2
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨R, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hother_bdd ⟨z, hzK⟩ hne w hw
  exact huInf_one ⟨z, hzK⟩ hmk

lemma inUnboundedComp_of_linClass_eq_one {K : Set ℂ} (hK : IsCompact K) {z : ℂ}
    (hzK : z ∉ K) (hlin : linClass K z hzK = 1) : InUnboundedComp K z := by
  refine ⟨hzK, fun hbdd => ?_⟩
  have hprod1 : ∏ p ∈ ({z} : Finset ℂ).attach,
      (linClass K p.1 (by rw [Finset.mem_singleton.mp p.2]; exact hzK)) ^ (1 : ℤ) = 1 := by
    have h1 : ({z} : Finset ℂ).attach = {⟨z, Finset.mem_singleton_self _⟩} := by
      ext ⟨x, hx⟩
      simp [Finset.mem_singleton.mp hx]
    rw [h1, Finset.prod_singleton, zpow_one]
    exact hlin
  have hres := linear_indep_bounded hK {z}
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hzK)
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hbdd)
    (fun p hp q hq hne => False.elim (hne ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)))
    (fun _ => 1)
    hprod1
    z (Finset.mem_singleton_self z)
  omega

lemma inUnboundedComp_iff_connectedComponent {K : Set ℂ} (hK : IsCompact K) :
    ∃ p₀ : ℂ, InUnboundedComp K p₀ ∧ ∀ z, InUnboundedComp K z ↔ z ∈ connectedComponentIn Kᶜ p₀ := by
  obtain ⟨R, hR, uInf, hKsub, _, hother_bdd⟩ := exists_unbounded_component hK
  let p₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hp₀_norm : R < ‖p₀‖ := by
    simp only [p₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1)]
    linarith
  have hp₀_notK : p₀ ∉ K := fun h => not_lt.mpr (le_of_lt (hKsub p₀ h)) hp₀_norm
  have hE_sub : { w : ℂ | R < ‖w‖ } ⊆ Kᶜ := fun w hw hwK =>
    not_lt.mpr (le_of_lt (hKsub w hwK)) hw
  have hE_comp : { w : ℂ | R < ‖w‖ } ⊆ connectedComponentIn Kᶜ p₀ :=
    (isPathConnected_exterior R hR).isConnected.isPreconnected.subset_connectedComponentIn hp₀_norm hE_sub
  have hp₀_unb : InUnboundedComp K p₀ := by
    refine ⟨hp₀_notK, fun hbdd => ?_⟩
    obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hbdd
    let w : ℂ := ((max R (max M 0) + 1 : ℝ) : ℂ)
    have hw_norm : ‖w‖ = max R (max M 0) + 1 := by
      have hpos : 0 < max R (max M 0) + 1 := by positivity
      simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hwR : R < ‖w‖ := by rw [hw_norm]; linarith [le_max_left R (max M 0)]
    have hwM : M < ‖w‖ := by rw [hw_norm]; linarith [le_max_left M 0, le_max_right R (max M 0)]
    have hmem := hM (hE_comp hwR)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith
  have hmk_p₀ : ConnectedComponents.mk (⟨p₀, hp₀_notK⟩ : ↥(Kᶜ)) = uInf := by
    by_contra hne
    apply hp₀_unb.2
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    exact ⟨R, fun w hw => by rw [Metric.mem_closedBall, dist_zero_right]; exact hother_bdd ⟨p₀, hp₀_notK⟩ hne w hw⟩
  refine ⟨p₀, hp₀_unb, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have hmk_z : ConnectedComponents.mk (⟨z, hz.1⟩ : ↥(Kᶜ)) = uInf := by
      by_contra hne
      apply hz.2
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      exact ⟨R, fun w hw => by rw [Metric.mem_closedBall, dist_zero_right]; exact hother_bdd ⟨z, hz.1⟩ hne w hw⟩
    have h1 : connectedComponent (⟨z, hz.1⟩ : ↥(Kᶜ)) = connectedComponent ⟨p₀, hp₀_notK⟩ :=
      ConnectedComponents.coe_eq_coe.mp (hmk_z.trans hmk_p₀.symm)
    have hmem : (⟨z, hz.1⟩ : ↥(Kᶜ)) ∈ connectedComponent ⟨p₀, hp₀_notK⟩ := h1 ▸ mem_connectedComponent
    rw [connectedComponentIn_eq_image hp₀_notK]
    exact ⟨⟨z, hz.1⟩, hmem, rfl⟩
  · refine ⟨connectedComponentIn_subset Kᶜ p₀ hz, ?_⟩
    rw [← connectedComponentIn_eq hz]
    exact hp₀_unb.2

lemma inUnboundedComp_mono {K₁ K₂ : Set ℂ} (hsub : K₁ ⊆ K₂) {z : ℂ}
    (hz : InUnboundedComp K₂ z) : InUnboundedComp K₁ z := by
  refine ⟨fun h => hz.1 (hsub h), fun hbdd => hz.2 ?_⟩
  exact hbdd.subset (connectedComponentIn_mono z (compl_subset_compl.mpr hsub))

lemma isOpen_inUnboundedComp {K : Set ℂ} (hK : IsCompact K) : IsOpen { z | InUnboundedComp K z } := by
  obtain ⟨p₀, _, hiff⟩ := inUnboundedComp_iff_connectedComponent hK
  have heq : { z | InUnboundedComp K z } = connectedComponentIn Kᶜ p₀ := by
    ext z; exact hiff z
  rw [heq]
  exact hK.isClosed.isOpen_compl.connectedComponentIn

lemma inUnboundedComp_of_connected {K : Set ℂ} (hK : IsCompact K) {S : Set ℂ}
    (hS : IsPreconnected S) (hSK : S ⊆ Kᶜ) {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S)
    (hwinf : InUnboundedComp K w) : InUnboundedComp K z := by
  have hzK : z ∉ K := hSK hz
  refine ⟨hzK, fun hbdd => hwinf.2 ?_⟩
  have hsub : S ⊆ connectedComponentIn Kᶜ w := hS.subset_connectedComponentIn hw hSK
  have hmem : z ∈ connectedComponentIn Kᶜ w := hsub hz
  rw [connectedComponentIn_eq hmem]
  exact hbdd

lemma janiszewski_unbounded {X Y : Set ℂ} (hX : IsCompact X) (hY : IsCompact Y)
    (hXY_ne : (X ∩ Y).Nonempty) (hXY_conn : IsPreconnected (X ∩ Y)) {z : ℂ}
    (hzX : z ∉ X) (hzY : z ∉ Y) (hux : InUnboundedComp X z) (huy : InUnboundedComp Y z) :
    InUnboundedComp (X ∪ Y) z := by
  classical
  have hlinX := linClass_eq_one_of_inUnboundedComp hX hzX hux
  have hlinY := linClass_eq_one_of_inUnboundedComp hY hzY huy
  rw [linClass, QuotientGroup.eq_one_iff] at hlinX hlinY
  rcases hlinX with ⟨uX, huX⟩
  rcases hlinY with ⟨uY, huY⟩
  let fX : ℂ → ℂ := fun w => if hw : w ∈ X then uX ⟨w, hw⟩ else 0
  let fY : ℂ → ℂ := fun w => if hw : w ∈ Y then uY ⟨w, hw⟩ else 0
  have hfX_cont : ContinuousOn fX X := by
    rw [continuousOn_iff_continuous_restrict]
    convert uX.continuous using 1
    ext ⟨w, hw⟩
    simp [fX, hw]
  have hfY_cont : ContinuousOn fY Y := by
    rw [continuousOn_iff_continuous_restrict]
    convert uY.continuous using 1
    ext ⟨w, hw⟩
    simp [fY, hw]
  have hfX_exp : ∀ w ∈ X, Complex.exp (fX w) = w - z := fun w hw => by
    simp only [fX, dif_pos hw]
    exact (huX ⟨w, hw⟩).symm
  have hfY_exp : ∀ w ∈ Y, Complex.exp (fY w) = w - z := fun w hw => by
    simp only [fY, dif_pos hw]
    exact (huY ⟨w, hw⟩).symm
  obtain ⟨w₀, hw₀⟩ := hXY_ne
  have hconst : ∀ w ∈ X ∩ Y, fX w - fY w = fX w₀ - fY w₀ := fun w hw =>
    lift_sub_eq_const_of_isPreconnected hXY_conn
      (hfX_cont.mono inter_subset_left) (hfY_cont.mono inter_subset_right)
      (fun u hu => by rw [hfX_exp u hu.1, hfY_exp u hu.2])
      w hw w₀ hw₀
  let c : ℂ := fX w₀ - fY w₀
  have hc_exp : Complex.exp c = 1 := by
    have hne : w₀ - z ≠ 0 := sub_ne_zero.mpr (fun heq => hzX (heq ▸ hw₀.1))
    rw [Complex.exp_sub, hfX_exp w₀ hw₀.1, hfY_exp w₀ hw₀.2, div_self hne]
  let f : ℂ → ℂ := fun w => if w ∈ X then fX w else fY w + c
  have hf_X : ContinuousOn f X := hfX_cont.congr (fun w hw => by simp [f, hw])
  have hf_Y : ContinuousOn f Y := by
    refine (hfY_cont.add (continuousOn_const (c := c))).congr (fun w hw => ?_)
    by_cases hwX : w ∈ X
    · simp only [f, if_pos hwX, Pi.add_apply]
      have hc_eq := hconst w ⟨hwX, hw⟩
      linear_combination hc_eq
    · simp [f, hwX]
  have hf_cont : ContinuousOn f (X ∪ Y) :=
    continuousOn_complex_ext hX.isClosed hY.isClosed hf_X hf_Y
  have hf_exp : ∀ w ∈ X ∪ Y, Complex.exp (f w) = w - z := by
    intro w hw
    by_cases hwX : w ∈ X
    · simp only [f, if_pos hwX]
      exact hfX_exp w hwX
    · have hwY : w ∈ Y := hw.resolve_left hwX
      simp only [f, if_neg hwX, Complex.exp_add, hc_exp, mul_one]
      exact hfY_exp w hwY
  have hzXY : z ∉ X ∪ Y := fun h => h.elim hzX hzY
  have hlinXY : linClass (X ∪ Y) z hzXY = 1 := by
    rw [linClass, QuotientGroup.eq_one_iff]
    refine ⟨⟨fun w => f w.1, continuousOn_iff_continuous_restrict.mp hf_cont⟩, fun w => ?_⟩
    exact (hf_exp w.1 w.2).symm
  exact inUnboundedComp_of_linClass_eq_one (hX.union hY) hzXY hlinXY

/-! ### Section 6: Jordan arcs in ℂ and cycle boundary -/

def IsArcC (A : Set ℂ) (a b : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
    γ 0 = a ∧ γ 1 = b ∧ A = γ '' Icc 0 1

lemma IsArcC.isCompact {A : Set ℂ} {a b : ℂ} (hA : IsArcC A a b) : IsCompact A := by
  rcases hA with ⟨γ, hcont, _, _, _, rfl⟩
  exact isCompact_Icc.image_of_continuousOn hcont

lemma IsArcC.isConnected {A : Set ℂ} {a b : ℂ} (hA : IsArcC A a b) : IsConnected A := by
  rcases hA with ⟨γ, hcont, _, _, _, rfl⟩
  exact ⟨⟨γ 0, ⟨0, by norm_num, rfl⟩⟩, isPreconnected_Icc.image γ hcont⟩

lemma IsArcC.mem_left {A : Set ℂ} {a b : ℂ} (hA : IsArcC A a b) : a ∈ A := by
  rcases hA with ⟨γ, _, _, rfl, _, rfl⟩
  exact ⟨0, by norm_num, rfl⟩

lemma IsArcC.mem_right {A : Set ℂ} {a b : ℂ} (hA : IsArcC A a b) : b ∈ A := by
  rcases hA with ⟨γ, _, _, _, rfl, rfl⟩
  exact ⟨1, by norm_num, rfl⟩

lemma IsArcC.sdiff_left_isPreconnected {A : Set ℂ} {a b : ℂ} (hA : IsArcC A a b) :
    IsPreconnected (A \ {a}) := by
  rcases hA with ⟨γ, hcont, hinj, rfl, _, rfl⟩
  have heq : (γ '' Icc 0 1) \ {γ 0} = γ '' Ioc 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h0 => hne (by simp [← h0])), ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, fun h0 => ?_⟩
      have := hinj ⟨ht.1.le, ht.2⟩ (by norm_num) h0
      linarith [ht.1]
  rw [heq]
  exact isPreconnected_Ioc.image γ (hcont.mono Ioc_subset_Icc_self)

lemma IsArcC.sdiff_right_isPreconnected {A : Set ℂ} {a b : ℂ} (hA : IsArcC A a b) :
    IsPreconnected (A \ {b}) := by
  rcases hA with ⟨γ, hcont, hinj, _, rfl, rfl⟩
  have heq : (γ '' Icc 0 1) \ {γ 1} = γ '' Ico 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 (fun h1 => hne (by simp [h1]))⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, fun h1 => ?_⟩
      have := hinj ⟨ht.1, ht.2.le⟩ (by norm_num) h1
      linarith [ht.2]
  rw [heq]
  exact isPreconnected_Ico.image γ (hcont.mono Ico_subset_Icc_self)

lemma IsArcC.subarc_left {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) : IsArcC (γ '' Icc 0 b) (γ 0) (γ b) := by
  refine ⟨fun t => γ (b * t), ?_, ?_, by simp, by simp, ?_⟩
  · refine hcont.comp (continuousOn_const.mul continuousOn_id) (fun t ht => ?_)
    exact ⟨mul_nonneg hb0.le ht.1, le_trans (mul_le_of_le_one_right hb0.le ht.2) hb1⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 := hinj ⟨mul_nonneg hb0.le ht₁.1, le_trans (mul_le_of_le_one_right hb0.le ht₁.2) hb1⟩
      ⟨mul_nonneg hb0.le ht₂.1, le_trans (mul_le_of_le_one_right hb0.le ht₂.2) hb1⟩ heq
    exact mul_left_cancel₀ hb0.ne' h1
  · ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s / b, ⟨div_nonneg hs.1 hb0.le, (div_le_one hb0).mpr hs.2⟩, ?_⟩
      simp [mul_div_cancel₀ s hb0.ne']
    · rintro ⟨t, ht, rfl⟩
      exact ⟨b * t, ⟨mul_nonneg hb0.le ht.1, mul_le_of_le_one_right hb0.le ht.2⟩, rfl⟩

lemma IsArcC.subarc_right {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : IsArcC (γ '' Icc a 1) (γ a) (γ 1) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  refine ⟨fun t => γ (a + (1 - a) * t), ?_, ?_, by simp, by simp, ?_⟩
  · refine hcont.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) (fun t ht => ?_)
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 := hinj ⟨by nlinarith [ht₁.1], by nlinarith [ht₁.2]⟩
      ⟨by nlinarith [ht₂.1], by nlinarith [ht₂.2]⟩ heq
    have h2 : (1 - a) * t₁ = (1 - a) * t₂ := by linear_combination h1
    exact mul_left_cancel₀ h1a.ne' h2
  · ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(s - a) / (1 - a), ⟨div_nonneg (sub_nonneg.mpr hs.1) h1a.le, (div_le_one h1a).mpr (by linarith [hs.2])⟩, ?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ h1a.ne', add_sub_cancel]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨a + (1 - a) * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩

lemma IsArcC.trans {A B : Set ℂ} {a b c : ℂ} (hA : IsArcC A a b) (hB : IsArcC B b c)
    (hAB : A ∩ B = {b}) : IsArcC (A ∪ B) a c := by
  rcases hA with ⟨γ₁, hcont₁, hinj₁, rfl, hb1, rfl⟩
  rcases hB with ⟨γ₂, hcont₂, hinj₂, hb2, rfl, rfl⟩
  let γ : ℝ → ℂ := fun t => if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hγ_cont1 : ContinuousOn γ (Icc 0 (1 / 2)) := by
    refine (hcont₁.comp (f := fun t => 2 * t) (by fun_prop) (fun t ht => ?_)).congr (fun t ht => ?_)
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · dsimp only [γ, Function.comp_apply]
      rw [if_pos ht.2]
  have hγ_cont2 : ContinuousOn γ (Icc (1 / 2) 1) := by
    refine (hcont₂.comp (f := fun t => 2 * t - 1) (by fun_prop)
      (fun t ht => ?_)).congr (fun t ht => ?_)
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · dsimp only [γ, Function.comp_apply]
      by_cases ht' : t ≤ 1 / 2
      · have hteq : t = 1 / 2 := le_antisymm ht' ht.1
        subst hteq
        rw [if_pos le_rfl]
        norm_num [hb1, hb2]
      · rw [if_neg ht']
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact continuousOn_complex_ext isClosed_Icc isClosed_Icc hγ_cont1 hγ_cont2
  have hγ_inj : InjOn γ (Icc 0 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_cases h1 : t₁ ≤ 1 / 2 <;> by_cases h2 : t₂ ≤ 1 / 2
    · simp only [γ, if_pos h1, if_pos h2] at heq
      have := hinj₁ ⟨by linarith [ht₁.1], by linarith⟩ ⟨by linarith [ht₂.1], by linarith⟩ heq
      linarith
    · simp only [γ, if_pos h1, if_neg h2] at heq
      have hmem1 : γ₁ (2 * t₁) ∈ γ₁ '' Icc 0 1 := ⟨2 * t₁, ⟨by linarith [ht₁.1], by linarith⟩, rfl⟩
      have hmem2 : γ₂ (2 * t₂ - 1) ∈ γ₂ '' Icc 0 1 := ⟨2 * t₂ - 1, ⟨by linarith, by linarith [ht₂.2]⟩, rfl⟩
      have hinter : γ₂ (2 * t₂ - 1) ∈ ({b} : Set ℂ) := by
        rw [← hAB]
        exact ⟨heq ▸ hmem1, hmem2⟩
      rw [mem_singleton_iff, ← hb2] at hinter
      have := hinj₂ ⟨by linarith, by linarith [ht₂.2]⟩ (by norm_num) hinter
      linarith
    · simp only [γ, if_neg h1, if_pos h2] at heq
      have hmem1 : γ₁ (2 * t₂) ∈ γ₁ '' Icc 0 1 := ⟨2 * t₂, ⟨by linarith [ht₂.1], by linarith⟩, rfl⟩
      have hmem2 : γ₂ (2 * t₁ - 1) ∈ γ₂ '' Icc 0 1 := ⟨2 * t₁ - 1, ⟨by linarith, by linarith [ht₁.2]⟩, rfl⟩
      have hinter : γ₂ (2 * t₁ - 1) ∈ ({b} : Set ℂ) := by
        rw [← hAB]
        exact ⟨heq.symm ▸ hmem1, hmem2⟩
      rw [mem_singleton_iff, ← hb2] at hinter
      have := hinj₂ ⟨by linarith, by linarith [ht₁.2]⟩ (by norm_num) hinter
      linarith
    · simp only [γ, if_neg h1, if_neg h2] at heq
      have := hinj₂ ⟨by linarith, by linarith [ht₁.2]⟩ ⟨by linarith, by linarith [ht₂.2]⟩ heq
      linarith
  refine ⟨γ, hγ_cont, hγ_inj, by simp [γ], by norm_num [γ], ?_⟩
  ext x
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      dsimp only [γ]
      rw [if_pos (by linarith [hs.2])]
      ring_nf
    · by_cases hs0 : s = 0
      · subst hs0
        refine ⟨1 / 2, by norm_num, ?_⟩
        dsimp only [γ]
        rw [if_pos le_rfl]
        norm_num [hb1, hb2]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        refine ⟨(s + 1) / 2, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
        dsimp only [γ]
        rw [if_neg (by linarith)]
        ring_nf
  · rintro ⟨t, ht, rfl⟩
    by_cases ht1 : t ≤ 1 / 2
    · left; refine ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
      dsimp only [γ]; rw [if_pos ht1]
    · right; refine ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      dsimp only [γ]; rw [if_neg ht1]

lemma IsArcC.compl_inUnboundedComp {A : Set ℂ} {a b : ℂ} (hA : IsArcC A a b) {z : ℂ}
    (hz : z ∉ A) : InUnboundedComp A z := by
  have hcompA := hA.isCompact
  rcases hA with ⟨γ, hcont, hinj, _, _, rfl⟩
  let φ : ↥(Icc (0 : ℝ) 1) → ↥(γ '' Icc 0 1) := fun t => ⟨γ t.1, mem_image_of_mem γ t.2⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp hcont) _
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun t₁ t₂ h => Subtype.ext (hinj t₁.2 t₂.2 (congr_arg Subtype.val h)), ?_⟩
    rintro ⟨y, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  let eqv := Equiv.ofBijective φ hφ_bij
  have hinv_cont : Continuous eqv.symm := by
    rw [continuous_iff_isClosed]
    intro s hs
    have himg : eqv.symm ⁻¹' s = φ '' s := by
      ext y
      simp only [mem_preimage, mem_image]
      constructor
      · intro hy
        exact ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        simpa [eqv] using hx
    rw [himg]
    exact hφ_cont.isClosedMap s hs
  let e : ↥(Icc (0 : ℝ) 1) ≃ₜ ↥(γ '' Icc 0 1) :=
    { toEquiv := eqv
      continuous_toFun := hφ_cont
      continuous_invFun := hinv_cont }
  obtain ⟨u₀, hu₀_cont, hu₀_exp⟩ := exists_lift_Icc (f := fun t => γ t - z)
    (hcont.sub continuousOn_const)
    (fun t ht heq => hz (sub_eq_zero.mp heq ▸ mem_image_of_mem γ ht))
  let u : C(↥(γ '' Icc 0 1), ℂ) :=
    ⟨fun w => u₀ (e.symm w).1, (continuousOn_iff_continuous_restrict.mp hu₀_cont).comp e.symm.continuous⟩
  have hlin : linClass (γ '' Icc 0 1) z hz = 1 := by
    rw [linClass, QuotientGroup.eq_one_iff]
    refine ⟨u, fun w => ?_⟩
    have hw_eq : γ (e.symm w).1 = w.1 := congr_arg Subtype.val (e.apply_symm_apply w)
    have hu_eq := hu₀_exp (e.symm w).1 (e.symm w).2
    change w.1 - z = Complex.exp (u w)
    rw [← hw_eq]
    exact hu_eq.symm
  exact inUnboundedComp_of_linClass_eq_one hcompA hz hlin

lemma IsArcC.isPathConnected_compl {A : Set ℂ} {a b : ℂ} (hA : IsArcC A a b) :
    IsPathConnected Aᶜ := by
  have hcompA := hA.isCompact
  obtain ⟨p₀, hp₀, hcomp⟩ := inUnboundedComp_iff_connectedComponent hcompA
  have heq : Aᶜ = connectedComponentIn Aᶜ p₀ := by
    ext z
    constructor
    · intro hz
      exact (hcomp z).mp (hA.compl_inUnboundedComp hz)
    · exact fun h => connectedComponentIn_subset Aᶜ p₀ h
  rw [heq]
  have hopen : IsOpen (connectedComponentIn Aᶜ p₀) :=
    hcompA.isClosed.isOpen_compl.connectedComponentIn
  have hconn : IsConnected (connectedComponentIn Aᶜ p₀) :=
    ⟨⟨p₀, mem_connectedComponentIn hp₀.1⟩, isPreconnected_connectedComponentIn⟩
  exact hopen.isConnected_iff_isPathConnected.mp hconn

lemma mem_closure_unbounded_of_cycle
    {v₁ v₂ v₃ v₄ : ℂ} (hv₄₁ : v₄ ≠ v₁) (hv₄₃ : v₄ ≠ v₃)
    {A₁₂ A₂₃ A₃₄ A₄₁ : Set ℂ}
    (h₁₂ : IsArcC A₁₂ v₁ v₂) (h₂₃ : IsArcC A₂₃ v₂ v₃)
    (h₃₄ : IsArcC A₃₄ v₃ v₄) (h₄₁ : IsArcC A₄₁ v₄ v₁)
    (h₁₂₂₃ : A₁₂ ∩ A₂₃ = {v₂}) (h₂₃₃₄ : A₂₃ ∩ A₃₄ = {v₃})
    (h₃₄₄₁ : A₃₄ ∩ A₄₁ = {v₄}) (h₄₁₁₂ : A₄₁ ∩ A₁₂ = {v₁})
    (h₁₂₃₄ : A₁₂ ∩ A₃₄ = ∅) (h₂₃₄₁ : A₂₃ ∩ A₄₁ = ∅) :
    v₄ ∈ closure { z | InUnboundedComp (A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁) z } := by
  set C := A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁
  have hC_comp : IsCompact C :=
    ((h₁₂.isCompact.union h₂₃.isCompact).union h₃₄.isCompact).union h₄₁.isCompact
  obtain ⟨p₀, hp₀, _⟩ := inUnboundedComp_iff_connectedComponent hC_comp
  by_contra hnot
  rw [Metric.mem_closure_iff] at hnot
  push Not at hnot
  obtain ⟨r, hr_pos, hr_disj⟩ := hnot
  rcases h₃₄ with ⟨γ₃₄, hcont₃₄, hinj₃₄, hv₃_34, hv₄_34, rfl⟩
  rcases h₄₁ with ⟨γ₄₁, hcont₄₁, hinj₄₁, hv₄_41, hv₁_41, rfl⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hcont₃₄ 1 (by norm_num) (r / 2) (half_pos hr_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp hcont₄₁ 0 (by norm_num) (r / 2) (half_pos hr_pos)
  let a : ℝ := max (1 / 2) (1 - δ₁ / 2)
  let b : ℝ := min (1 / 2) (δ₂ / 2)
  have ha0_pos : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha0 : 0 ≤ a := ha0_pos.le
  have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
  have hb0 : 0 < b := lt_min (by norm_num) (by linarith)
  have hb1_lt : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hb1 : b ≤ 1 := hb1_lt.le
  let A₃₄' : Set ℂ := γ₃₄ '' Icc 0 a
  let A₄₁' : Set ℂ := γ₄₁ '' Icc b 1
  let J : Set ℂ := γ₃₄ '' Icc a 1 ∪ γ₄₁ '' Icc 0 b
  have hA₃₄'_arc : IsArcC A₃₄' v₃ (γ₃₄ a) := by
    rw [← hv₃_34]
    exact IsArcC.subarc_left hcont₃₄ hinj₃₄ ha0_pos ha1.le
  have hA₄₁'_arc : IsArcC A₄₁' (γ₄₁ b) v₁ := by
    rw [← hv₁_41]
    exact IsArcC.subarc_right hcont₄₁ hinj₄₁ hb0.le hb1_lt
  have hA₃₄'_sub : A₃₄' ⊆ γ₃₄ '' Icc 0 1 := image_mono (Icc_subset_Icc_right ha1.le)
  have hA₄₁'_sub : A₄₁' ⊆ γ₄₁ '' Icc 0 1 := image_mono (Icc_subset_Icc_left hb0.le)
  have hv₄_not_34' : v₄ ∉ A₃₄' := by
    rintro ⟨t, ht, hteq⟩
    have := hinj₃₄ ⟨ht.1, le_trans ht.2 ha1.le⟩ (by norm_num) (hteq.trans hv₄_34.symm)
    linarith [ht.2, ha1]
  have hv₄_not_41' : v₄ ∉ A₄₁' := by
    rintro ⟨t, ht, hteq⟩
    have := hinj₄₁ ⟨le_trans hb0.le ht.1, ht.2⟩ (by norm_num) (hteq.trans hv₄_41.symm)
    linarith [ht.1, hb0]
  have hv₄_not_12 : v₄ ∉ A₁₂ := by
    intro h
    have hmem : v₄ ∈ γ₄₁ '' Icc 0 1 ∩ A₁₂ := ⟨⟨0, by norm_num, hv₄_41⟩, h⟩
    rw [h₄₁₁₂, mem_singleton_iff] at hmem
    exact hv₄₁ hmem
  have hv₄_not_23 : v₄ ∉ A₂₃ := by
    intro h
    have hmem : v₄ ∈ A₂₃ ∩ γ₃₄ '' Icc 0 1 := ⟨h, ⟨1, by norm_num, hv₄_34⟩⟩
    rw [h₂₃₃₄, mem_singleton_iff] at hmem
    exact hv₄₃ hmem
  have hA₁₂₃ : IsArcC (A₁₂ ∪ A₂₃) v₁ v₃ := h₁₂.trans h₂₃ h₁₂₂₃
  have hinter1 : A₄₁' ∩ (A₁₂ ∪ A₂₃) = {v₁} := by
    ext x
    constructor
    · rintro ⟨hx41, hx12 | hx23⟩
      · exact h₄₁₁₂ ▸ ⟨hA₄₁'_sub hx41, hx12⟩
      · exact False.elim ((h₂₃₄₁ ▸ ⟨hx23, hA₄₁'_sub hx41⟩ : x ∈ (∅ : Set ℂ)))
    · rintro rfl
      exact ⟨⟨1, ⟨hb1, le_rfl⟩, hv₁_41⟩, Or.inl h₁₂.mem_left⟩
  have hA₄₁₂₃ : IsArcC (A₄₁' ∪ (A₁₂ ∪ A₂₃)) (γ₄₁ b) v₃ := hA₄₁'_arc.trans hA₁₂₃ hinter1
  have hinter2 : (A₄₁' ∪ (A₁₂ ∪ A₂₃)) ∩ A₃₄' = {v₃} := by
    ext x
    constructor
    · rintro ⟨hx41 | hx12 | hx23, hx34⟩
      · have hmem : x ∈ γ₃₄ '' Icc 0 1 ∩ γ₄₁ '' Icc 0 1 := ⟨hA₃₄'_sub hx34, hA₄₁'_sub hx41⟩
        rw [h₃₄₄₁, mem_singleton_iff] at hmem
        exact False.elim (hv₄_not_34' (hmem ▸ hx34))
      · exact False.elim ((h₁₂₃₄ ▸ ⟨hx12, hA₃₄'_sub hx34⟩ : x ∈ (∅ : Set ℂ)))
      · exact h₂₃₃₄ ▸ ⟨hx23, hA₃₄'_sub hx34⟩
    · rintro rfl
      exact ⟨Or.inr (Or.inr h₂₃.mem_right), ⟨0, ⟨le_rfl, by linarith⟩, hv₃_34⟩⟩
  set A := A₄₁' ∪ (A₁₂ ∪ A₂₃) ∪ A₃₄'
  have hA_arc : IsArcC A (γ₄₁ b) (γ₃₄ a) := hA₄₁₂₃.trans hA₃₄'_arc hinter2
  have hv₄_notA : v₄ ∉ A := by
    rintro ((h | h | h) | h)
    · exact hv₄_not_41' h
    · exact hv₄_not_12 h
    · exact hv₄_not_23 h
    · exact hv₄_not_34' h
  have hp₀_notA : p₀ ∉ A := by
    intro hA_mem
    apply hp₀.1
    rcases hA_mem with ((h | h | h) | h)
    · exact Or.inr (hA₄₁'_sub h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr (hA₃₄'_sub h))
  have hJ_ball : J ⊆ Metric.closedBall v₄ (r / 2) := by
    rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · rw [Metric.mem_closedBall, ← hv₄_34]
      refine (hδ₁ t ⟨le_trans ha0 ht.1, ht.2⟩ ?_).le
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      have ha_ge : 1 - δ₁ / 2 ≤ a := le_max_right _ _
      linarith [ht.1]
    · rw [Metric.mem_closedBall, ← hv₄_41]
      refine (hδ₂ t ⟨ht.1, le_trans ht.2 hb1⟩ ?_).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have hb_le : b ≤ δ₂ / 2 := min_le_right _ _
      linarith [ht.2]
  have hC_eq : C = A ∪ J := by
    have h34_eq : γ₃₄ '' Icc 0 1 = A₃₄' ∪ γ₃₄ '' Icc a 1 := by
      rw [← image_union, Icc_union_Icc_eq_Icc ha0 ha1.le]
    have h41_eq : γ₄₁ '' Icc 0 1 = γ₄₁ '' Icc 0 b ∪ A₄₁' := by
      rw [← image_union, Icc_union_Icc_eq_Icc hb0.le hb1]
    simp only [C, A, J]
    rw [h34_eq, h41_eq]
    ext x
    simp only [mem_union]
    tauto
  obtain ⟨η₀, hη₀⟩ := hA_arc.isPathConnected_compl.joinedIn v₄ hv₄_notA p₀ hp₀_notA
  let η : ℝ → ℂ := fun t => (η₀ ⟨max 0 (min 1 t), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ : ℂ)
  have hη_cont : Continuous η :=
    η₀.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
  have hη0 : η 0 = v₄ := by
    have : (⟨max 0 (min 1 (0 : ℝ)), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ : unitInterval) = 0 := by ext; norm_num
    simp [η, this]
  have hη1 : η 1 = p₀ := by
    have : (⟨max 0 (min 1 (1 : ℝ)), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩⟩ : unitInterval) = 1 := by ext; norm_num
    simp [η, this]
  have hη_notA : ∀ t, η t ∉ A := fun t => hη₀ _
  let S : Set ℝ := Icc 0 1 ∩ η ⁻¹' Metric.closedBall v₄ (r / 2)
  have hS_closed : IsClosed S := isClosed_Icc.inter (Metric.isClosed_closedBall.preimage hη_cont)
  have hS_ne : S.Nonempty := ⟨0, ⟨by norm_num, by rw [mem_preimage, hη0, Metric.mem_closedBall, dist_self]; positivity⟩⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
  let t₁ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₁_lt1 : t₁ < 1 := by
    refine lt_of_le_of_ne ht₁_mem.1.2 (fun h1 => ?_)
    have hp₀_ball : p₀ ∈ Metric.closedBall v₄ (r / 2) := hη1 ▸ h1 ▸ ht₁_mem.2
    have hp₀_r : dist v₄ p₀ < r := by
      rw [dist_comm]
      exact lt_of_le_of_lt hp₀_ball (half_lt_self hr_pos)
    exact absurd hp₀_r (not_lt.mpr (hr_disj p₀ hp₀))
  have hIoc_sub : η '' Ioc t₁ 1 ⊆ { z | InUnboundedComp C z } := by
    have hconn_Ioc : IsConnected (Ioc t₁ 1) := isConnected_Ioc ht₁_lt1
    have hnotC : ∀ t ∈ Ioc t₁ 1, η t ∉ C := by
      intro t ht htC
      rw [hC_eq] at htC
      rcases htC with htA | htJ
      · exact hη_notA t htA
      · have htS : t ∈ S := ⟨⟨le_trans ht₁_mem.1.1 ht.1.le, ht.2⟩, hJ_ball htJ⟩
        exact absurd (le_csSup hS_bdd htS) (not_le.mpr ht.1)
    rintro _ ⟨t, ht, rfl⟩
    exact inUnboundedComp_of_connected hC_comp (hconn_Ioc.isPreconnected.image η hη_cont.continuousOn)
      (fun _ ⟨s, hs, hse⟩ => hse ▸ hnotC s hs)
      ⟨t, ht, rfl⟩ ⟨1, ⟨ht₁_lt1, le_rfl⟩, hη1⟩ hp₀
  have ht₁_cl : η t₁ ∈ closure { z | InUnboundedComp C z } := by
    have ht₁_in : t₁ ∈ closure (Ioc t₁ 1) := by
      rw [closure_Ioc ht₁_lt1.ne]
      exact ⟨le_rfl, ht₁_lt1.le⟩
    exact closure_mono hIoc_sub (image_closure_subset_closure_image hη_cont ⟨t₁, ht₁_in, rfl⟩)
  have ht₁_ball : η t₁ ∈ Metric.ball v₄ r := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt ht₁_mem.2 (half_lt_self hr_pos)
  obtain ⟨w, hw_ball, hw_unb⟩ := mem_closure_iff.mp ht₁_cl (Metric.ball v₄ r) Metric.isOpen_ball ht₁_ball
  exact absurd (by simpa [Metric.mem_ball, dist_comm] using hw_ball) (not_lt.mpr (hr_disj w hw_unb))

/-! ### Section 7: Main theorem in ℂ and transfer from Plane -/

lemma main_complex
    (v₁ v₂ v₃ v₄ : ℂ) (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₁₄ : v₁ ≠ v₄)
    (hv₂₃ : v₂ ≠ v₃) (hv₂₄ : v₂ ≠ v₄) (hv₃₄ : v₃ ≠ v₄)
    (A₁₂ A₂₃ A₃₄ A₄₁ A₁₃ : Set ℂ)
    (h₁₂ : IsArcC A₁₂ v₁ v₂) (h₂₃ : IsArcC A₂₃ v₂ v₃)
    (h₃₄ : IsArcC A₃₄ v₃ v₄) (h₄₁ : IsArcC A₄₁ v₄ v₁)
    (h₁₃ : IsArcC A₁₃ v₁ v₃)
    (h₁₂₂₃ : A₁₂ ∩ A₂₃ = {v₂}) (h₂₃₃₄ : A₂₃ ∩ A₃₄ = {v₃})
    (h₃₄₄₁ : A₃₄ ∩ A₄₁ = {v₄}) (h₄₁₁₂ : A₄₁ ∩ A₁₂ = {v₁})
    (h₁₂₃₄ : A₁₂ ∩ A₃₄ = ∅) (h₂₃₄₁ : A₂₃ ∩ A₄₁ = ∅)
    (hI : A₁₃ \ {v₁, v₃} ⊆ interiorRegionC (A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁)) :
    interiorRegionC (A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁) =
      interiorRegionC (A₁₂ ∪ A₂₃ ∪ A₁₃) ∪ (A₁₃ \ {v₁, v₃}) ∪
        interiorRegionC (A₁₃ ∪ A₃₄ ∪ A₄₁) := by
  set C := A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁
  set C₁ := A₁₂ ∪ A₂₃ ∪ A₁₃
  set C₂ := A₁₃ ∪ A₃₄ ∪ A₄₁
  set I := A₁₃ \ {v₁, v₃}
  have hC_comp : IsCompact C :=
    ((h₁₂.isCompact.union h₂₃.isCompact).union h₃₄.isCompact).union h₄₁.isCompact
  have hC₁_comp : IsCompact C₁ := (h₁₂.isCompact.union h₂₃.isCompact).union h₁₃.isCompact
  have hC₂_comp : IsCompact C₂ := (h₁₃.isCompact.union h₃₄.isCompact).union h₄₁.isCompact
  have hC₁_inter_C₂ : C₁ ∩ C₂ = A₁₃ := by
    ext x
    constructor
    · rintro ⟨(hx12 | hx23) | hx13, (hx13' | hx34) | hx41⟩
      · exact hx13'
      · exact False.elim ((h₁₂₃₄ ▸ ⟨hx12, hx34⟩ : x ∈ (∅ : Set ℂ)))
      · have hx1 : x ∈ ({v₁} : Set ℂ) := h₄₁₁₂ ▸ ⟨hx41, hx12⟩
        rw [mem_singleton_iff] at hx1; subst hx1; exact h₁₃.mem_left
      · exact hx13'
      · have hx3 : x ∈ ({v₃} : Set ℂ) := h₂₃₃₄ ▸ ⟨hx23, hx34⟩
        rw [mem_singleton_iff] at hx3; subst hx3; exact h₁₃.mem_right
      · exact False.elim ((h₂₃₄₁ ▸ ⟨hx23, hx41⟩ : x ∈ (∅ : Set ℂ)))
      · exact hx13
      · exact hx13
      · exact hx13
    · intro hx
      exact ⟨Or.inr hx, Or.inl (Or.inl hx)⟩
  have hC₁_union_C₂ : C₁ ∪ C₂ = C ∪ I := by
    ext x
    constructor
    · rintro (((hx12 | hx23) | hx13) | ((hx13 | hx34) | hx41))
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx12)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx23)))
      · by_cases h1 : x = v₁
        · subst h1; exact Or.inl (Or.inl (Or.inl (Or.inl h₁₂.mem_left)))
        · by_cases h3 : x = v₃
          · subst h3; exact Or.inl (Or.inl (Or.inl (Or.inr h₂₃.mem_right)))
          · exact Or.inr ⟨hx13, by simp [h1, h3]⟩
      · by_cases h1 : x = v₁
        · subst h1; exact Or.inl (Or.inl (Or.inl (Or.inl h₁₂.mem_left)))
        · by_cases h3 : x = v₃
          · subst h3; exact Or.inl (Or.inl (Or.inl (Or.inr h₂₃.mem_right)))
          · exact Or.inr ⟨hx13, by simp [h1, h3]⟩
      · exact Or.inl (Or.inl (Or.inr hx34))
      · exact Or.inl (Or.inr hx41)
    · rintro ((((hx12 | hx23) | hx34) | hx41) | ⟨hx13, _⟩)
      · exact Or.inl (Or.inl (Or.inl hx12))
      · exact Or.inl (Or.inl (Or.inr hx23))
      · exact Or.inr (Or.inl (Or.inr hx34))
      · exact Or.inr (Or.inr hx41)
      · exact Or.inl (Or.inr hx13)
  have hUnb_C_sub_union : ∀ z, InUnboundedComp C z →
      connectedComponentIn Cᶜ z ⊆ (C₁ ∪ C₂)ᶜ := by
    intro z hz w hw hwU
    rw [hC₁_union_C₂] at hwU
    rcases hwU with hwC | hwI
    · exact connectedComponentIn_subset Cᶜ z hw hwC
    · have hw_int := hI hwI
      have hw_unb : ¬ Bornology.IsBounded (connectedComponentIn Cᶜ w) := by
        rw [← connectedComponentIn_eq hw]
        exact hz.2
      exact hw_unb hw_int.2
  have hUnb_C_sub_C₁ : ∀ z, InUnboundedComp C z → InUnboundedComp C₁ z := by
    intro z hz
    have hsub : connectedComponentIn Cᶜ z ⊆ C₁ᶜ :=
      (hUnb_C_sub_union z hz).trans (compl_subset_compl.mpr subset_union_left)
    refine ⟨hsub (mem_connectedComponentIn hz.1), fun hbdd => hz.2 ?_⟩
    exact hbdd.subset (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz.1) hsub)
  have hUnb_C_sub_C₂ : ∀ z, InUnboundedComp C z → InUnboundedComp C₂ z := by
    intro z hz
    have hsub : connectedComponentIn Cᶜ z ⊆ C₂ᶜ :=
      (hUnb_C_sub_union z hz).trans (compl_subset_compl.mpr subset_union_right)
    refine ⟨hsub (mem_connectedComponentIn hz.1), fun hbdd => hz.2 ?_⟩
    exact hbdd.subset (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz.1) hsub)
  have hv₄_cl : v₄ ∈ closure { z | InUnboundedComp C z } :=
    mem_closure_unbounded_of_cycle hv₁₄.symm hv₃₄.symm h₁₂ h₂₃ h₃₄ h₄₁
      h₁₂₂₃ h₂₃₃₄ h₃₄₄₁ h₄₁₁₂ h₁₂₃₄ h₂₃₄₁
  have hv₂_cl : v₂ ∈ closure { z | InUnboundedComp C z } := by
    have hC_rot : A₃₄ ∪ A₄₁ ∪ A₁₂ ∪ A₂₃ = C := by
      ext x; simp only [C, mem_union]; tauto
    rw [← hC_rot]
    exact mem_closure_unbounded_of_cycle hv₂₃ hv₁₂.symm h₃₄ h₄₁ h₁₂ h₂₃
      h₃₄₄₁ h₄₁₁₂ h₁₂₂₃ h₂₃₃₄ (inter_comm A₁₂ A₃₄ ▸ h₁₂₃₄) (inter_comm A₂₃ A₄₁ ▸ h₂₃₄₁)
  have hv₄_notC₁ : v₄ ∉ C₁ := by
    rintro ((h12 | h23) | h13)
    · have hmem : v₄ ∈ A₄₁ ∩ A₁₂ := ⟨h₄₁.mem_left, h12⟩
      rw [h₄₁₁₂, mem_singleton_iff] at hmem; exact hv₁₄ hmem.symm
    · have hmem : v₄ ∈ A₂₃ ∩ A₃₄ := ⟨h23, h₃₄.mem_right⟩
      rw [h₂₃₃₄, mem_singleton_iff] at hmem; exact hv₃₄ hmem.symm
    · have hv₄I : v₄ ∈ I := ⟨h13, by simp [hv₁₄.symm, hv₃₄.symm]⟩
      exact (hI hv₄I).1 (Or.inr h₄₁.mem_left)
  have hv₂_notC₂ : v₂ ∉ C₂ := by
    rintro ((h13 | h34) | h41)
    · have hv₂I : v₂ ∈ I := ⟨h13, by simp [hv₁₂.symm, hv₂₃]⟩
      exact (hI hv₂I).1 (Or.inl (Or.inl (Or.inr h₂₃.mem_left)))
    · have hmem : v₂ ∈ A₂₃ ∩ A₃₄ := ⟨h₂₃.mem_left, h34⟩
      rw [h₂₃₃₄, mem_singleton_iff] at hmem; exact hv₂₃ hmem
    · exact (h₂₃₄₁ ▸ ⟨h₂₃.mem_left, h41⟩ : v₂ ∈ (∅ : Set ℂ))
  have hv₄_unbC₁ : InUnboundedComp C₁ v₄ := by
    have hcl₁ : v₄ ∈ closure { z | InUnboundedComp C₁ z } :=
      closure_mono hUnb_C_sub_C₁ hv₄_cl
    have hopen : IsOpen (connectedComponentIn C₁ᶜ v₄) :=
      hC₁_comp.isClosed.isOpen_compl.connectedComponentIn
    obtain ⟨w, hw_comp, hw_unb⟩ := mem_closure_iff.mp hcl₁
      (connectedComponentIn C₁ᶜ v₄) hopen (mem_connectedComponentIn hv₄_notC₁)
    refine ⟨hv₄_notC₁, fun hbdd => hw_unb.2 ?_⟩
    rwa [← connectedComponentIn_eq hw_comp]
  have hv₂_unbC₂ : InUnboundedComp C₂ v₂ := by
    have hcl₂ : v₂ ∈ closure { z | InUnboundedComp C₂ z } :=
      closure_mono hUnb_C_sub_C₂ hv₂_cl
    have hopen : IsOpen (connectedComponentIn C₂ᶜ v₂) :=
      hC₂_comp.isClosed.isOpen_compl.connectedComponentIn
    obtain ⟨w, hw_comp, hw_unb⟩ := mem_closure_iff.mp hcl₂
      (connectedComponentIn C₂ᶜ v₂) hopen (mem_connectedComponentIn hv₂_notC₂)
    refine ⟨hv₂_notC₂, fun hbdd => hw_unb.2 ?_⟩
    rwa [← connectedComponentIn_eq hw_comp]
  have hB₁_sub : (A₃₄ \ {v₃}) ∪ (A₄₁ \ {v₁}) ⊆ C₁ᶜ := by
    rintro x (⟨hx34, hxne3⟩ | ⟨hx41, hxne1⟩) ((hx12 | hx23) | hx13)
    · exact (h₁₂₃₄ ▸ ⟨hx12, hx34⟩ : x ∈ (∅ : Set ℂ))
    · exact hxne3 (h₂₃₃₄ ▸ ⟨hx23, hx34⟩)
    · by_cases h1 : x = v₁
      · have hmem : v₁ ∈ A₃₄ ∩ A₄₁ := ⟨h1 ▸ hx34, h₄₁.mem_right⟩
        rw [h₃₄₄₁, mem_singleton_iff] at hmem
        exact hv₁₄ hmem
      · exact (hI ⟨hx13, by simp [h1, mem_singleton_iff.not.mp hxne3]⟩).1 (Or.inl (Or.inr hx34))
    · exact hxne1 (h₄₁₁₂ ▸ ⟨hx41, hx12⟩)
    · exact (h₂₃₄₁ ▸ ⟨hx23, hx41⟩ : x ∈ (∅ : Set ℂ))
    · by_cases h3 : x = v₃
      · have hmem : v₃ ∈ A₃₄ ∩ A₄₁ := ⟨h₃₄.mem_left, h3 ▸ hx41⟩
        rw [h₃₄₄₁, mem_singleton_iff] at hmem
        exact hv₃₄ hmem
      · exact (hI ⟨hx13, by simp [mem_singleton_iff.not.mp hxne1, h3]⟩).1 (Or.inr hx41)
  have hB₁_conn : IsPreconnected ((A₃₄ \ {v₃}) ∪ (A₄₁ \ {v₁})) :=
    h₃₄.sdiff_left_isPreconnected.union v₄
      ⟨h₃₄.mem_right, hv₃₄.symm⟩ ⟨h₄₁.mem_left, hv₁₄.symm⟩ h₄₁.sdiff_right_isPreconnected
  have hB₁_unb : ∀ z ∈ (A₃₄ \ {v₃}) ∪ (A₄₁ \ {v₁}), InUnboundedComp C₁ z := fun z hz =>
    inUnboundedComp_of_connected hC₁_comp hB₁_conn hB₁_sub hz (Or.inl ⟨h₃₄.mem_right, hv₃₄.symm⟩) hv₄_unbC₁
  have hB₂_sub : (A₁₂ \ {v₁}) ∪ (A₂₃ \ {v₃}) ⊆ C₂ᶜ := by
    rintro x (⟨hx12, hxne1⟩ | ⟨hx23, hxne3⟩) ((hx13 | hx34) | hx41)
    · by_cases h3 : x = v₃
      · have hmem : v₃ ∈ A₁₂ ∩ A₂₃ := ⟨h3 ▸ hx12, h₂₃.mem_right⟩
        rw [h₁₂₂₃, mem_singleton_iff] at hmem
        exact hv₂₃ hmem.symm
      · exact (hI ⟨hx13, by simp [mem_singleton_iff.not.mp hxne1, h3]⟩).1 (Or.inl (Or.inl (Or.inl hx12)))
    · exact (h₁₂₃₄ ▸ ⟨hx12, hx34⟩ : x ∈ (∅ : Set ℂ))
    · exact hxne1 (h₄₁₁₂ ▸ ⟨hx41, hx12⟩)
    · by_cases h1 : x = v₁
      · have hmem : v₁ ∈ A₁₂ ∩ A₂₃ := ⟨h₁₂.mem_left, h1 ▸ hx23⟩
        rw [h₁₂₂₃, mem_singleton_iff] at hmem
        exact hv₁₂ hmem
      · exact (hI ⟨hx13, by simp [h1, mem_singleton_iff.not.mp hxne3]⟩).1 (Or.inl (Or.inl (Or.inr hx23)))
    · exact hxne3 (h₂₃₃₄ ▸ ⟨hx23, hx34⟩)
    · exact (h₂₃₄₁ ▸ ⟨hx23, hx41⟩ : x ∈ (∅ : Set ℂ))
  have hB₂_conn : IsPreconnected ((A₁₂ \ {v₁}) ∪ (A₂₃ \ {v₃})) :=
    h₁₂.sdiff_left_isPreconnected.union v₂
      ⟨h₁₂.mem_right, hv₁₂.symm⟩ ⟨h₂₃.mem_left, hv₂₃⟩ h₂₃.sdiff_right_isPreconnected
  have hB₂_unb : ∀ z ∈ (A₁₂ \ {v₁}) ∪ (A₂₃ \ {v₃}), InUnboundedComp C₂ z := fun z hz =>
    inUnboundedComp_of_connected hC₂_comp hB₂_conn hB₂_sub hz (Or.inl ⟨h₁₂.mem_right, hv₁₂.symm⟩) hv₂_unbC₂
  ext z
  constructor
  · intro hzC
    rw [mem_interiorRegionC_iff] at hzC
    by_cases hzI : z ∈ I
    · exact Or.inl (Or.inr hzI)
    have hz_notU : z ∉ C₁ ∪ C₂ := by
      rw [hC₁_union_C₂]
      rintro (h | h)
      · exact hzC.1 h
      · exact hzI h
    have hzC₁ : z ∉ C₁ := fun h => hz_notU (Or.inl h)
    have hzC₂ : z ∉ C₂ := fun h => hz_notU (Or.inr h)
    by_cases h1 : z ∈ interiorRegionC C₁
    · exact Or.inl (Or.inl h1)
    by_cases h2 : z ∈ interiorRegionC C₂
    · exact Or.inr h2
    exfalso
    rw [mem_interiorRegionC_iff] at h1 h2
    have hu1 : InUnboundedComp C₁ z := by tauto
    have hu2 : InUnboundedComp C₂ z := by tauto
    have hXY_ne : (C₁ ∩ C₂).Nonempty := ⟨v₁, by rw [hC₁_inter_C₂]; exact h₁₃.mem_left⟩
    have hXY_conn : IsPreconnected (C₁ ∩ C₂) := by
      rw [hC₁_inter_C₂]; exact h₁₃.isConnected.isPreconnected
    have hu12 : InUnboundedComp (C₁ ∪ C₂) z :=
      janiszewski_unbounded hC₁_comp hC₂_comp hXY_ne hXY_conn hzC₁ hzC₂ hu1 hu2
    have hC_sub_U : C ⊆ C₁ ∪ C₂ := by
      rw [hC₁_union_C₂]; exact subset_union_left
    exact hzC.2 (inUnboundedComp_mono hC_sub_U hu12)
  · rintro ((hz1 | hzI) | hz2)
    · rw [mem_interiorRegionC_iff] at hz1 ⊢
      have hz_notB₁ : z ∉ (A₃₄ \ {v₃}) ∪ (A₄₁ \ {v₁}) := fun h => hz1.2 (hB₁_unb z h)
      refine ⟨?_, fun h => hz1.2 (hUnb_C_sub_C₁ z h)⟩
      rintro (((h12 | h23) | h34) | h41)
      · exact hz1.1 (Or.inl (Or.inl h12))
      · exact hz1.1 (Or.inl (Or.inr h23))
      · by_cases h3 : z = v₃
        · subst h3; exact hz1.1 (Or.inr h₁₃.mem_right)
        · exact hz_notB₁ (Or.inl ⟨h34, h3⟩)
      · by_cases h1 : z = v₁
        · subst h1; exact hz1.1 (Or.inr h₁₃.mem_left)
        · exact hz_notB₁ (Or.inr ⟨h41, h1⟩)
    · exact hI hzI
    · rw [mem_interiorRegionC_iff] at hz2 ⊢
      have hz_notB₂ : z ∉ (A₁₂ \ {v₁}) ∪ (A₂₃ \ {v₃}) := fun h => hz2.2 (hB₂_unb z h)
      refine ⟨?_, fun h => hz2.2 (hUnb_C_sub_C₂ z h)⟩
      rintro (((h12 | h23) | h34) | h41)
      · by_cases h1 : z = v₁
        · subst h1; exact hz2.1 (Or.inl (Or.inl h₁₃.mem_left))
        · exact hz_notB₂ (Or.inl ⟨h12, h1⟩)
      · by_cases h3 : z = v₃
        · subst h3; exact hz2.1 (Or.inl (Or.inl h₁₃.mem_right))
        · exact hz_notB₂ (Or.inr ⟨h23, h3⟩)
      · exact hz2.1 (Or.inl (Or.inr h34))
      · exact hz2.1 (Or.inr h41)

noncomputable def planeToComplex : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

lemma isArcC_image {A : Set Plane} {a b : Plane} (h : IsArc A a b) :
    IsArcC (planeToComplex '' A) (planeToComplex a) (planeToComplex b) := by
  rcases h with ⟨γ, hcont, hinj, rfl, rfl, rfl⟩
  refine ⟨fun t => planeToComplex (γ t), planeToComplex.continuous.comp_continuousOn hcont, ?_,
    rfl, rfl, by ext x; simp⟩
  intro t₁ ht₁ t₂ ht₂ heq
  exact hinj ht₁ ht₂ (planeToComplex.injective heq)

lemma image_connectedComponentIn_planeToComplex (K : Set Plane) (z : Plane) :
    planeToComplex '' connectedComponentIn Kᶜ z =
      connectedComponentIn (planeToComplex '' K)ᶜ (planeToComplex z) := by
  have himg : planeToComplex '' Kᶜ = (planeToComplex '' K)ᶜ :=
    planeToComplex.toHomeomorph.image_compl K
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsub : planeToComplex '' connectedComponentIn Kᶜ z ⊆
        connectedComponentIn (planeToComplex '' K)ᶜ (planeToComplex z) := by
      refine (isPreconnected_connectedComponentIn.image planeToComplex
        planeToComplex.continuous.continuousOn).subset_connectedComponentIn ?_ ?_
      · by_cases hz : z ∈ K
        · exfalso
          rw [connectedComponentIn_eq_empty (notMem_compl_iff.mpr hz)] at hx
          exact hx
        · exact ⟨z, mem_connectedComponentIn hz, rfl⟩
      · rw [← himg]
        exact image_mono (connectedComponentIn_subset Kᶜ z)
    exact hsub ⟨x, hx, rfl⟩
  · intro hw
    have hw_compl : w ∈ (planeToComplex '' K)ᶜ := connectedComponentIn_subset _ _ hw
    have hz_compl : planeToComplex z ∈ (planeToComplex '' K)ᶜ := by
      by_contra h
      have : connectedComponentIn (planeToComplex '' K)ᶜ (planeToComplex z) = ∅ :=
        connectedComponentIn_eq_empty h
      rw [this] at hw
      exact hw
    have hsub : planeToComplex.symm '' connectedComponentIn (planeToComplex '' K)ᶜ (planeToComplex z) ⊆
        connectedComponentIn Kᶜ z := by
      refine (isPreconnected_connectedComponentIn.image planeToComplex.symm
        planeToComplex.symm.continuous.continuousOn).subset_connectedComponentIn ?_ ?_
      · refine ⟨planeToComplex z, mem_connectedComponentIn hz_compl, planeToComplex.symm_apply_apply z⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hyc := connectedComponentIn_subset _ _ hy
        rw [← himg] at hyc
        rcases hyc with ⟨x, hx, rfl⟩
        simpa using hx
    refine ⟨planeToComplex.symm w, hsub ⟨w, hw, rfl⟩, planeToComplex.apply_symm_apply w⟩

lemma mem_interiorRegion_iff (K : Set Plane) (z : Plane) :
    z ∈ interiorRegion K ↔ planeToComplex z ∈ interiorRegionC (planeToComplex '' K) := by
  simp only [interiorRegion, interiorRegionC, mem_ofPred_eq]
  constructor
  · rintro ⟨hzK, hbdd⟩
    refine ⟨fun h => hzK ?_, ?_⟩
    · rcases h with ⟨x, hx, heq⟩
      exact (planeToComplex.injective heq) ▸ hx
    · rw [← image_connectedComponentIn_planeToComplex, Metric.isBounded_image_iff]
      rw [Metric.isBounded_iff] at hbdd
      obtain ⟨C, hC⟩ := hbdd
      exact ⟨C, fun x hx y hy => by rw [planeToComplex.isometry.dist_eq]; exact hC hx hy⟩
  · rintro ⟨hzK, hbdd⟩
    refine ⟨fun h => hzK ⟨z, h, rfl⟩, ?_⟩
    rw [← image_connectedComponentIn_planeToComplex, Metric.isBounded_image_iff] at hbdd
    rw [Metric.isBounded_iff]
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, fun x hx y hy => by rw [← planeToComplex.isometry.dist_eq]; exact hC x hx y hy⟩

end OMA.P_mo_295013

theorem OMA.solution : type_of% @OMA.S_mo_295013.main := by
  intro v₁ v₂ v₃ v₄ hv₁₂ hv₁₃ hv₁₄ hv₂₃ hv₂₄ hv₃₄
  intro A₁₂ A₂₃ A₃₄ A₄₁ A₁₃ h₁₂ h₂₃ h₃₄ h₄₁ h₁₃ h₁₂₂₃ h₂₃₃₄ h₃₄₄₁ h₄₁₁₂ h₁₂₃₄ h₂₃₄₁ hI
  open OMA.P_mo_295013 in
  have himg_inter : ∀ X Y : Set Plane, planeToComplex '' (X ∩ Y) =
      (planeToComplex '' X) ∩ (planeToComplex '' Y) := fun X Y =>
    Set.image_inter planeToComplex.injective
  have himg_union : ∀ X Y : Set Plane, planeToComplex '' (X ∪ Y) =
      (planeToComplex '' X) ∪ (planeToComplex '' Y) := fun X Y => Set.image_union _ X Y
  have himg_sing : ∀ x : Plane, planeToComplex '' ({x} : Set Plane) = {planeToComplex x} :=
    fun x => Set.image_singleton
  have himg_pair : ∀ x y : Plane, planeToComplex '' ({x, y} : Set Plane) =
      {planeToComplex x, planeToComplex y} := fun x y => by simp [Set.image_insert_eq]
  have himg_sdiff : ∀ X Y : Set Plane, planeToComplex '' (X \ Y) =
      (planeToComplex '' X) \ (planeToComplex '' Y) := fun X Y =>
    Set.image_diff planeToComplex.injective X Y
  have hI' : (planeToComplex '' A₁₃) \ {planeToComplex v₁, planeToComplex v₃} ⊆
      interiorRegionC ((planeToComplex '' A₁₂) ∪ (planeToComplex '' A₂₃) ∪
        (planeToComplex '' A₃₄) ∪ (planeToComplex '' A₄₁)) := by
    rw [← himg_pair, ← himg_sdiff, ← himg_union, ← himg_union, ← himg_union]
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_interiorRegion_iff _ z).mp (hI hz)
  have hmain := main_complex
    (planeToComplex v₁) (planeToComplex v₂) (planeToComplex v₃) (planeToComplex v₄)
    (planeToComplex.injective.ne hv₁₂) (planeToComplex.injective.ne hv₁₃)
    (planeToComplex.injective.ne hv₁₄) (planeToComplex.injective.ne hv₂₃)
    (planeToComplex.injective.ne hv₂₄) (planeToComplex.injective.ne hv₃₄)
    (planeToComplex '' A₁₂) (planeToComplex '' A₂₃) (planeToComplex '' A₃₄)
    (planeToComplex '' A₄₁) (planeToComplex '' A₁₃)
    (isArcC_image h₁₂) (isArcC_image h₂₃) (isArcC_image h₃₄) (isArcC_image h₄₁) (isArcC_image h₁₃)
    (by rw [← himg_inter, h₁₂₂₃, himg_sing])
    (by rw [← himg_inter, h₂₃₃₄, himg_sing])
    (by rw [← himg_inter, h₃₄₄₁, himg_sing])
    (by rw [← himg_inter, h₄₁₁₂, himg_sing])
    (by rw [← himg_inter, h₁₂₃₄, Set.image_empty])
    (by rw [← himg_inter, h₂₃₄₁, Set.image_empty])
    hI'
  ext z
  simp only [Set.mem_union, mem_interiorRegion_iff, Set.mem_diff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hz_eq := Set.ext_iff.mp hmain (planeToComplex z)
  simp only [Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff,
    himg_union] at hz_eq
  have hz13 : planeToComplex z ∈ planeToComplex '' A₁₃ ↔ z ∈ A₁₃ :=
    planeToComplex.injective.mem_set_image
  have hzv1 : planeToComplex z = planeToComplex v₁ ↔ z = v₁ :=
    planeToComplex.injective.eq_iff
  have hzv3 : planeToComplex z = planeToComplex v₃ ↔ z = v₃ :=
    planeToComplex.injective.eq_iff
  simpa only [hz13, hzv1, hzv3, himg_union] using hz_eq
