import OMAStatements.S_mo_140702

open OMA.S_mo_140702
open MeasureTheory Set Finset ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.P_mo_140702

noncomputable def bit (p : ℕ → ℕ) (k i : ℕ) : Bool :=
  if i + 1 < p k then digits p i else false

def C (p : ℕ → ℕ) (k : ℕ) : Set (ℕ → Bool) :=
  Set.pi (↑(Finset.range (p k)) : Set ℕ) (fun i => {bit p k i})

lemma dtrue (p : ℕ → ℕ) (i : ℕ) :
    digits p i = true ↔ ∃ k, p k = i+1 := by
  classical
  simp [digits]

lemma posp {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) (k : ℕ) :
    0 < p k := h0.trans_le (hp.monotone (Nat.zero_le k))

lemma memC {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) (k : ℕ)
    (w : ℕ → Bool) :
    w ∈ C p k ↔ (∀ i < p k - 1, w i = digits p i) ∧ w (p k - 1) = false := by
  have hk := posp hp h0 k
  simp only [C, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [bit, show i+1 < p k by omega] using h i (by omega),
      by simpa [bit, show ¬ (p k - 1 + 1 < p k) by omega] using h (p k - 1) (by omega)⟩
  · rintro ⟨h, hf⟩ i hi
    by_cases hi' : i+1 < p k
    · simpa [bit, hi'] using h i (by omega)
    · have : i = p k - 1 := by omega
      subst i
      simpa [bit, hi'] using hf

lemma unionC {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) :
    lexBelow (digits p) = ⋃ k, C p k := by
  ext w
  simp only [lexBelow, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn, hf, hd⟩
    obtain ⟨k,hk⟩ := (dtrue p n).mp hd
    exact ⟨k, (memC hp h0 k w).mpr (by simpa [hk] using And.intro hn hf)⟩
  · rintro ⟨k,hk⟩
    obtain ⟨h,hf⟩ := (memC hp h0 k w).mp hk
    exact ⟨p k - 1, h, hf, (dtrue p _).mpr ⟨k, by have := posp hp h0 k; omega⟩⟩

lemma disjC {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) :
    Pairwise (Function.onFun Disjoint (C p)) := by
  have H : ∀ i j : ℕ, i < j → Disjoint (C p i) (C p j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro w hi hj
    obtain ⟨_,hi⟩ := (memC hp h0 i w).mp hi
    obtain ⟨hj,_⟩ := (memC hp h0 j w).mp hj
    have hd := (dtrue p (p i - 1)).mpr ⟨i, by have := posp hp h0 i; omega⟩
    have hl := hp hij
    have h := hj (p i - 1) (by have := posp hp h0 i; omega)
    rw [hi, hd] at h
    contradiction
  intro i j h
  rcases lt_or_gt_of_ne h with hij | hij
  · exact H i j hij
  · exact (H j i hij).symm

lemma measurableC (p : ℕ → ℕ) (k : ℕ) : MeasurableSet (C p k) :=
  MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton _)

lemma countTrue {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) (k : ℕ) :
    ((Finset.range (p k)).filter (fun i => bit p k i = true)).card = k := by
  classical
  have he : (Finset.range (p k)).filter (fun i => bit p k i = true) =
      (Finset.range k).image (fun j => p j - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi,hb⟩
      by_cases h : i+1 < p k
      · have hd : digits p i = true := by simpa [bit,h] using hb
        obtain ⟨j,hj⟩ := (dtrue p i).mp hd
        exact ⟨j, hp.lt_iff_lt.mp (hj ▸ h), by omega⟩
      · simp [bit,h] at hb
    · rintro ⟨j,hj,rfl⟩
      have hjp := posp hp h0 j
      have hjk := hp hj
      exact ⟨by omega, by rw [bit, if_pos (by omega : p j - 1 + 1 < p k)];
                           exact (dtrue p _).mpr ⟨j, by omega⟩⟩
  rw [he, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  apply hp.injective
  change p i - 1 = p j - 1 at h
  have := posp hp h0 i
  have := posp hp h0 j
  omega

lemma mass {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ((Measure.infinitePi (fun _ : ℕ => coin t)) (C p k)).toReal =
      t^k * (1-t)^(p k-k) := by
  classical
  have hc : (Set.projIcc (0:ℝ) 1 zero_le_one t : ℝ) = t := by
    simp [Set.coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]
  have hc' : (Set.projIcc (0:ℝ) 1 zero_le_one (1-t) : ℝ) = 1-t := by
    rw [Set.coe_projIcc, min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
  rw [C, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), ENNReal.toReal_prod]
  have hprod : ∀ i : ℕ, (coin t {bit p k i}).toReal =
      if bit p k i = true then t else 1-t := by
    intro i
    cases h : bit p k i <;>
      simp [h, coin, ← measureReal_def, ProbabilityTheory.bernoulliMeasure_real_apply, hc, hc']
  simp_rw [hprod]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, countTrue hp h0 k]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (p k))
    (fun i => bit p k i = true)
  rw [countTrue hp h0 k, Finset.card_range] at h
  have hcard : ((Finset.range (p k)).filter (fun i => ¬ bit p k i = true)).card = p k-k := by omega
  rw [hcard]

lemma betaNat (k n : ℕ) :
    (∫ t in (0:ℝ)..1, t^k * (1-t)^n) =
      1 / (((k+n : ℕ) : ℝ)+1) / ((k+n).choose k : ℝ) := by
  have H := Complex.betaIntegral_eq_Gamma_mul_div ((k:ℂ)+1) ((n:ℂ)+1)
    (by simp; positivity) (by simp; positivity)
  rw [Complex.betaIntegral] at H
  simp only [add_sub_cancel_right, Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial] at H
  have ha : (k:ℂ)+1+((n:ℂ)+1) = ((k+n+1:ℕ):ℂ)+1 := by push_cast; ring
  rw [ha, Complex.Gamma_nat_eq_factorial] at H
  have H' : Complex.ofReal (∫ t in (0:ℝ)..1, t^k * (1-t)^n) =
      (k.factorial : ℂ) * (n.factorial : ℂ) / ((k+n+1).factorial : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    convert H using 1
    push_cast
    rfl
  have Hr := congrArg Complex.re H'
  have hh : (∫ t in (0:ℝ)..1, t^k * (1-t)^n) =
      (k.factorial : ℝ) * (n.factorial : ℝ) / ((k+n+1).factorial : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_natCast]
    exact H'
  rw [hh, Nat.factorial_succ]
  push_cast
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k n)
  rw [Nat.add_sub_cancel_left] at h
  have hR : ((k+n).choose k : ℝ) * k.factorial * n.factorial = (k+n).factorial := by exact_mod_cast h
  rw [← hR]
  have hc : 0 < ((k+n).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right k n)
  field_simp
  <;> ring

end OMA.P_mo_140702

open OMA.P_mo_140702

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_140702.main := by
  intro p hp h0
  let f : ℕ → ℝ → ℝ := fun k t => t^k * (1-t)^(p k-k)
  have hm (k : ℕ) : Continuous (f k) := by dsimp [f]; fun_prop
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hsum (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (Measure.infinitePi (fun _ : ℕ => coin t) (lexBelow (digits p))).toReal =
        ∑' k, f k t := by
    rw [unionC hp h0, measure_iUnion (disjC hp h0) (measurableC p),
      ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    exact tsum_congr fun k => mass hp h0 k ⟨ht.1.le,ht.2⟩
  have hbound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∑' k, ‖f k t‖ₑ) ≤ 1 := by
    have he (k : ℕ) : ‖f k t‖ₑ = Measure.infinitePi (fun _ : ℕ => coin t) (C p k) := by
      dsimp [f]
      rw [← mass hp h0 k (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩),
        Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [he]
    rw [← measure_iUnion (disjC hp h0) (measurableC p)]
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  rw [intervalIntegral.integral_of_le (by norm_num)]
  change _ = ∫ t, _ ∂μ
  rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc hsum),
      integral_tsum (fun k => (hm k).aestronglyMeasurable)]
  · apply tsum_congr
    intro k
    change _ = ∫ t in Ioc (0:ℝ) 1, f k t
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    have hk : k ≤ p k := hp.id_le k
    dsimp [f]
    rw [betaNat, Nat.add_sub_of_le hk, div_div]
  · rw [← lintegral_tsum (fun k => (hm k).measurable.enorm.aemeasurable)]
    exact ne_top_of_le_ne_top (by simp : (∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂μ) ≠ ⊤)
      (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hbound))
