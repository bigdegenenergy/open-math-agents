import OMAStatements.S_mo_264797

open OMA.S_mo_264797
open MeasureTheory Set Filter Topology

namespace OMA.P_mo_264797

lemma int_prod {g H : ℝ → ℝ} (hg : Integrable g) (hn : ∀ y, 0 ≤ g y)
    (hm : Measurable H) (C x : ℝ) (hb : ∀ t ≥ 0, |H t| ≤ C) :
    IntegrableOn (fun y => H (x-y) * g y) (Ioc 0 x) := by
  apply (hg.const_mul C).integrableOn.mono'
  · exact ((hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn y)]
    exact mul_le_mul_of_nonneg_right (hb _ (sub_nonneg.mpr hy.2)) (hn y)

lemma upper_mass {g : ℝ → ℝ} (hg : Integrable g) (hn : ∀ y, 0 ≤ g y)
    (hi : ∫ y, g y = 1) (x : ℝ) : ∫ y in Ioc 0 x, g y ≤ 1 := by
  rw [← hi]
  exact setIntegral_le_integral hg (Eventually.of_forall hn)

lemma mono_step {η : ℝ} (he : 0 < η) {g H : ℝ → ℝ} (hg : Integrable g)
    (hn : ∀ y, 0 ≤ g y) (hm : Monotone H) (hb : ∀ t, 0 ≤ H t ∧ H t ≤ 1) :
    Monotone (step η g H) := by
  have hI := int_prod hg hn hm.measurable 1
  have hB : ∀ t ≥ 0, |H t| ≤ 1 := fun t _ => by rw [abs_of_nonneg (hb t).1]; exact (hb t).2
  intro a b hab
  apply Real.exp_le_exp.mpr
  have h : (∫ y in Ioc 0 a, H (a-y)*g y) ≤ ∫ y in Ioc 0 b, H (b-y)*g y := by
    calc
      _ ≤ ∫ y in Ioc 0 a, H (b-y)*g y := by
        apply setIntegral_mono_on (hI a hB) ((hI b hB).mono_set (Ioc_subset_Ioc_right hab)) measurableSet_Ioc
        intro y hy
        exact mul_le_mul_of_nonneg_right (hm (sub_le_sub_right hab y)) (hn y)
      _ ≤ _ := setIntegral_mono_set (hI b hB) (Eventually.of_forall fun y => mul_nonneg (hb _).1 (hn _)) (Eventually.of_forall fun y hy => Ioc_subset_Ioc_right hab hy)
  nlinarith

lemma step_bound {η : ℝ} (he : 0 < η) {g H : ℝ → ℝ} (hg : Integrable g)
    (hn : ∀ y, 0 ≤ g y) (hi : ∫ y, g y = 1) (hm : Measurable H)
    (hb : ∀ t, 0 ≤ H t ∧ H t ≤ 1) (x : ℝ) :
    0 < step η g H x ∧ step η g H x ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  have h : (∫ y in Ioc 0 x, H (x-y)*g y) ≤ 1 := by
    refine le_trans (setIntegral_mono_on (int_prod hg hn hm 1 x (fun t _ => by rw [abs_of_nonneg (hb t).1]; exact (hb t).2)) hg.integrableOn measurableSet_Ioc ?_) (upper_mass hg hn hi x)
    intro y hy
    simpa using mul_le_mul_of_nonneg_right (hb (x-y)).2 (hn y)
  nlinarith

end OMA.P_mo_264797

open OMA.P_mo_264797

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_264797.main := by
  intro η he g hn hs hg hi
  let P : ℕ → ℝ → ℝ := fun k => (step η g)^[k] (fun _ => 0)
  have ps : ∀ k, P (k+1) = step η g (P k) := fun k => Function.iterate_succ_apply' _ _ _
  have pb : ∀ k, Monotone (P k) ∧ ∀ t, 0 ≤ P k t ∧ P k t ≤ 1 := by
    intro k
    induction k with
    | zero => simp [P, Monotone]
    | succ k ih =>
      rw [ps]
      exact ⟨mono_step he hg hn ih.1 ih.2, fun t => ⟨(step_bound he hg hn hi ih.1.measurable ih.2 t).1.le, (step_bound he hg hn hi ih.1.measurable ih.2 t).2⟩⟩
  have pk : ∀ t, Monotone (fun k => P k t) := by
    intro t
    apply monotone_nat_of_le_succ
    intro k
    induction k generalizing t with
    | zero => exact (pb 1).2 t |>.1
    | succ k ih =>
      change P (k+1) t ≤ P (k+1+1) t
      conv_lhs => rw [ps k]
      conv_rhs => rw [ps (k+1)]
      apply Real.exp_le_exp.mpr
      have hI (n : ℕ) := int_prod hg hn (pb n).1.measurable 1 t (fun a _ => by rw [abs_of_nonneg ((pb n).2 a).1]; exact ((pb n).2 a).2)
      have h := setIntegral_mono_on (hI k) (hI (k+1)) measurableSet_Ioc (fun y _ => mul_le_mul_of_nonneg_right (ih (t-y)) (hn y))
      nlinarith
  let F : ℝ → ℝ := fun t => ⨆ k, P k t
  have bd (t : ℝ) : BddAbove (range (fun k => P k t)) := ⟨1, by rintro _ ⟨k,rfl⟩; exact ((pb k).2 t).2⟩
  have lim (t : ℝ) : Tendsto (fun k => P k t) atTop (𝓝 (F t)) := tendsto_atTop_ciSup (pk t) (bd t)
  have fm : Monotone F := fun a b hab => le_of_tendsto_of_tendsto (lim a) (lim b) (Eventually.of_forall fun k => (pb k).1 hab)
  have fb (t : ℝ) : 0 ≤ F t ∧ F t ≤ 1 :=
    ⟨ge_of_tendsto (lim t) (Eventually.of_forall fun k => ((pb k).2 t).1), le_of_tendsto' (lim t) (fun k => ((pb k).2 t).2)⟩
  have fix (x : ℝ) : F x = step η g F x := by
    have hlim : Tendsto (fun k => ∫ y in Ioc 0 x, P k (x-y)*g y) atTop (𝓝 (∫ y in Ioc 0 x, F (x-y)*g y)) := by
      apply tendsto_integral_filter_of_dominated_convergence g
      · exact Eventually.of_forall fun k => (((pb k).1.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable).mono_measure Measure.restrict_le_self
      · exact Eventually.of_forall fun k => Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((pb k).2 _).1, abs_of_nonneg (hn y)]
          simpa using mul_le_mul_of_nonneg_right ((pb k).2 (x-y)).2 (hn y)
      · exact hg.integrableOn
      · exact Eventually.of_forall fun y => (lim (x-y)).mul_const (g y)
    have hh : Tendsto (fun k => step η g (P k) x) atTop (𝓝 (step η g F x)) :=
      Real.continuous_exp.continuousAt.tendsto.comp (((tendsto_const_nhds (x := (1:ℝ))).sub hlim).const_mul (-η))
    have ll := (lim x).comp (tendsto_add_atTop_nat 1)
    apply tendsto_nhds_unique ll
    simpa only [Function.comp_def, ps] using hh
  refine ⟨F, fm.monotoneOn _, fun x _ => ⟨by rw [fix x]; exact Real.exp_pos _, (fb x).2⟩,
    fun x _ => fix x, fun x _ => lim x, ?_⟩
  intro G gm ⟨C,hC⟩ gf
  let B := η * (C+1)
  have c0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
  have b0 : 0 < B := mul_pos he (by linarith)
  let L := Real.exp B * η
  have l0 : 0 < L := mul_pos (Real.exp_pos _) he
  have GI (x : ℝ) := int_prod hg hn gm C x hC
  have FI (x : ℝ) := int_prod hg hn fm.measurable 1 x (fun t _ => by rw [abs_of_nonneg (fb t).1]; exact (fb t).2)
  have gu (x : ℝ) : ∫ y in Ioc 0 x, G (x-y)*g y ≤ C := by
    calc
      _ ≤ ∫ y in Ioc 0 x, C*g y := by
        apply setIntegral_mono_on (GI x) (hg.const_mul C).integrableOn measurableSet_Ioc
        intro y hy
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC _ (sub_nonneg.mpr hy.2))) (hn y)
      _ = C*(∫ y in Ioc 0 x, g y) := integral_const_mul _ _
      _ ≤ C := by simpa using mul_le_mul_of_nonneg_left (upper_mass hg hn hi x) c0
  have fu (x : ℝ) : ∫ y in Ioc 0 x, F (x-y)*g y ≤ 1 := by
    refine le_trans (setIntegral_mono_on (FI x) hg.integrableOn measurableSet_Ioc ?_) (upper_mass hg hn hi x)
    intro y hy
    simpa using mul_le_mul_of_nonneg_right (fb (x-y)).2 (hn y)
  have err (x : ℝ) (hx : 0 ≤ x) : |G x-F x| ≤ L * (∫ y in Ioc 0 x, |G (x-y)-F (x-y)| * g y) := by
    let a := -η * (1-∫ y in Ioc 0 x, F (x-y)*g y)
    let b := -η * (1-∫ y in Ioc 0 x, G (x-y)*g y)
    have ha : a ∈ Iic B := by change a ≤ B; dsimp [a]; have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (sub_nonneg.mpr (fu x)); exact h.trans b0.le
    have hb : b ∈ Iic B := by change b ≤ B; dsimp [b,B]; have h := mul_le_mul_of_nonneg_left (gu x) he.le; nlinarith
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (C := Real.exp B)
      (fun _ _ => Real.differentiable_exp _) (fun z hz => by rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr hz)
      (convex_Iic B) ha hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have heq : b-a = η * (∫ y in Ioc 0 x, (G (x-y)*g y - F (x-y)*g y)) := by
      dsimp [a,b]; rw [integral_sub (GI x) (FI x)]; ring
    rw [heq, abs_mul, abs_of_pos he] at h
    rw [gf x hx, fix x]
    change |Real.exp b - Real.exp a| ≤ _
    calc
      _ ≤ Real.exp B * (η * |∫ y in Ioc 0 x, (G (x-y)*g y - F (x-y)*g y)|) := h
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt l0)
        simpa only [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hn _)] using
          (norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 x)) (f := fun y => G (x-y)*g y - F (x-y)*g y))
  have cont := (hg.continuous_primitive 0).continuousAt (x := (0:ℝ))
  have small : ∀ᶠ d in 𝓝 (0 : ℝ), (∫ y in (0:ℝ)..d, g y) < 1 / L := by
    apply cont.eventually_lt tendsto_const_nhds
    simpa using l0
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp small
  let d := δ/2
  have d0 : 0 < d := by dsimp [d]; linarith
  have dm : (∫ y in Ioc 0 d, g y) < 1/L := by
    rw [← intervalIntegral.integral_of_le d0.le]
    apply hsmall
    rw [Real.dist_eq, sub_zero, abs_of_pos d0]
    dsimp [d]; linarith
  have mass0 : 0 ≤ ∫ y in Ioc 0 d, g y := integral_nonneg hn
  have contraction : L * (∫ y in Ioc 0 d, g y) < 1 := by
    calc
      _ < L * (1/L) := mul_lt_mul_of_pos_left dm l0
      _ = 1 := by field_simp
  have all : ∀ n : ℕ, ∀ x ∈ Icc 0 ((n:ℝ)*d), G x = F x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have : x = 0 := by simpa using hx
      subst x
      rw [gf 0 le_rfl, fix 0]
      simp [step]
    | succ n ih =>
      let S := (fun x => |G x-F x|) '' Icc 0 (((n+1:ℕ):ℝ)*d)
      let D := sSup S
      have nn : 0 ≤ (((n+1:ℕ):ℝ)*d) := by positivity
      have sne : S.Nonempty := ⟨_, 0, ⟨le_rfl,nn⟩, rfl⟩
      have sbd : BddAbove S := ⟨C+1, by
        rintro _ ⟨t,ht,rfl⟩
        exact (abs_sub _ _).trans (add_le_add (hC t ht.1) (by rw [abs_of_nonneg (fb t).1]; exact (fb t).2))⟩
      have D0 : 0 ≤ D := (abs_nonneg _).trans (le_csSup sbd (show |G 0-F 0| ∈ S from ⟨0,⟨le_rfl,nn⟩,rfl⟩))
      have est (x : ℝ) (hx : x ∈ Icc 0 (((n+1:ℕ):ℝ)*d)) : |G x-F x| ≤ L * (D * ∫ y in Ioc 0 d, g y) := by
        have hJ : IntegrableOn (fun y => |G (x-y)-F (x-y)| * g y) (Ioc 0 x) := by
          unfold IntegrableOn
          simpa only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (hn _), Real.norm_eq_abs] using ((GI x).sub (FI x)).norm
        have hK : Integrable ((Ioc 0 d).indicator (fun y => D*g y)) :=
          (hg.const_mul D).integrableOn.integrable_indicator measurableSet_Ioc
        have hle : (∫ y in Ioc 0 x, |G (x-y)-F (x-y)| * g y) ≤ D * ∫ y in Ioc 0 d, g y := by
          calc
            _ ≤ ∫ y in Ioc 0 x, (Ioc 0 d).indicator (fun y => D*g y) y := by
              apply setIntegral_mono_on hJ hK.integrableOn measurableSet_Ioc
              intro y hy
              by_cases h : y ∈ Ioc 0 d
              · rw [indicator_of_mem h]
                apply mul_le_mul_of_nonneg_right _ (hn y)
                apply le_csSup sbd
                exact ⟨x-y, ⟨sub_nonneg.mpr hy.2, by linarith [hx.2, hy.1]⟩, rfl⟩
              · rw [indicator_of_notMem h]
                have hd : d < y := lt_of_not_ge fun hh => h ⟨hy.1,hh⟩
                have hm : x-y ∈ Icc 0 ((n:ℝ)*d) := by
                  refine ⟨sub_nonneg.mpr hy.2, ?_⟩
                  push_cast at hx
                  nlinarith [hx.2]
                rw [ih _ hm, sub_self, abs_zero, zero_mul]
            _ ≤ ∫ y, (Ioc 0 d).indicator (fun y => D*g y) y := by
              apply setIntegral_le_integral hK
              exact Eventually.of_forall fun y => indicator_nonneg (fun y _ => mul_nonneg D0 (hn y)) _
            _ = _ := by rw [integral_indicator measurableSet_Ioc, integral_const_mul]
        exact (err x hx.1).trans (mul_le_mul_of_nonneg_left hle l0.le)
      have hD : D ≤ L * (D * ∫ y in Ioc 0 d, g y) := by
        apply csSup_le sne
        rintro _ ⟨x,hx,rfl⟩
        exact est x hx
      have Dz : D = 0 := by
        by_contra h
        have dp : 0 < D := lt_of_le_of_ne D0 (Ne.symm h)
        nlinarith [mul_lt_mul_of_pos_right contraction dp]
      intro x hx
      have h := est x hx
      rw [Dz, zero_mul, mul_zero] at h
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (x/d)
  exact all n x ⟨hx, (div_lt_iff₀ d0).mp hn |>.le⟩
