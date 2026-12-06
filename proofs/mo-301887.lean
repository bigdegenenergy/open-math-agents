import OMAStatements.S_mo_301887

open OMA.S_mo_301887
open MeasureTheory
open scoped BigOperators

namespace OMA.P_mo_301887

noncomputable def h (δ x : ℝ) : ℝ :=
  Set.indicator (Set.Iio δ) (fun _ => (1 : ℝ)) (Int.fract x) +
    Set.indicator (Set.Ioi (1 - δ)) (fun _ => (1 : ℝ)) (Int.fract x)

lemma h_nonneg (δ x : ℝ) : 0 ≤ h δ x := by
  unfold h
  exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) (Int.fract x))
    (Set.indicator_nonneg (fun _ _ => zero_le_one) (Int.fract x))

lemma h_le_two (δ x : ℝ) : h δ x ≤ 2 := by
  unfold h
  have h1 : Set.indicator (Set.Iio δ) (fun _ => (1 : ℝ)) (Int.fract x) ≤ 1 := by
    by_cases hx : Int.fract x ∈ Set.Iio δ <;> simp [hx]
  have h2 : Set.indicator (Set.Ioi (1 - δ)) (fun _ => (1 : ℝ)) (Int.fract x) ≤ 1 := by
    by_cases hx : Int.fract x ∈ Set.Ioi (1 - δ) <;> simp [hx]
  linarith

lemma h_periodic (δ x : ℝ) : h δ (x + 1) = h δ x := by
  simp [h, Int.fract_add_one]

lemma h_periodic_nat (δ x : ℝ) (n : ℕ) : h δ (x + n) = h δ x := by
  simp [h, Int.fract_add_natCast]

lemma measurable_h (δ : ℝ) : Measurable (h δ) := by
  unfold h
  exact ((measurable_const.indicator measurableSet_Iio).comp measurable_fract).add
    ((measurable_const.indicator measurableSet_Ioi).comp measurable_fract)

lemma intervalIntegrable_of_bounded_measurable {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  ⟨Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hM),
   Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hM)⟩

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1.add h2

lemma intervalIntegrable_h_mul (δ c : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x => h δ (c * x)) volume a b := by
  refine intervalIntegrable_of_bounded_measurable
    ((measurable_h δ).comp (measurable_const.mul measurable_id)) (M := 2) (fun x => ?_) a b
  dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
  rw [Real.norm_of_nonneg (h_nonneg _ _)]
  exact h_le_two _ _

lemma intervalIntegrable_h_mul_h (δ₁ δ₂ c₁ c₂ : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x => h δ₁ (c₁ * x) * h δ₂ (c₂ * x)) volume a b := by
  refine intervalIntegrable_of_bounded_measurable
    (((measurable_h δ₁).comp (measurable_const.mul measurable_id)).mul
      ((measurable_h δ₂).comp (measurable_const.mul measurable_id)))
    (M := 4) (fun x => ?_) a b
  dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
  rw [Real.norm_of_nonneg (mul_nonneg (h_nonneg _ _) (h_nonneg _ _))]
  nlinarith [h_nonneg δ₁ (c₁ * x), h_le_two δ₁ (c₁ * x), h_nonneg δ₂ (c₂ * x), h_le_two δ₂ (c₂ * x)]

lemma integral_h {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ x in (0 : ℝ)..1, h δ x = 2 * δ := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_Ioc_eq_integral_Ioo]
  have hEq : Set.EqOn (h δ)
      (fun x => Set.indicator (Set.Iio δ) (fun _ => (1 : ℝ)) x +
        Set.indicator (Set.Ioi (1 - δ)) (fun _ => (1 : ℝ)) x)
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    unfold h
    rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩]
  rw [setIntegral_congr_fun measurableSet_Ioo hEq]
  have hint1 : IntegrableOn (Set.indicator (Set.Iio δ) (fun _ => (1 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume := by
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Iio
  have hint2 : IntegrableOn (Set.indicator (Set.Ioi (1 - δ)) (fun _ => (1 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume := by
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ioi
  rw [integral_add hint1 hint2]
  rw [setIntegral_indicator measurableSet_Iio, setIntegral_indicator measurableSet_Ioi]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hset1 : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio δ = Set.Ioo (0 : ℝ) δ := by
    ext x; constructor
    · rintro ⟨⟨h0, _⟩, hlt⟩; exact ⟨h0, hlt⟩
    · rintro ⟨h0, hlt⟩; exact ⟨⟨h0, lt_of_lt_of_le hlt hδ1⟩, hlt⟩
  have hset2 : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi (1 - δ) = Set.Ioo (1 - δ) 1 := by
    ext x; constructor
    · rintro ⟨⟨_, h1⟩, hgt⟩; exact ⟨hgt, h1⟩
    · rintro ⟨hgt, h1⟩; exact ⟨⟨lt_of_le_of_lt (by linarith) hgt, h1⟩, hgt⟩
  rw [hset1, hset2, Real.volume_Ioo, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

lemma integral_periodic_nat_aux {f : ℝ → ℝ} (hper : ∀ x, f (x + 1) = f x)
    (hint : ∀ a b, IntervalIntegrable f volume a b) (n : ℕ) :
    ∫ x in (0 : ℝ)..(n : ℝ), f x = (n : ℝ) * ∫ x in (0 : ℝ)..1, f x := by
  have hper_nat : ∀ k : ℕ, ∀ x : ℝ, f (x + k) = f x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      push_cast
      rw [← add_assoc, hper, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (n : ℝ)) (hint (n : ℝ) ((n : ℝ) + 1))
    push_cast
    rw [← hsplit, ih]
    have hshift : ∫ x in (n : ℝ)..((n : ℝ) + 1), f x = ∫ x in (0 : ℝ)..1, f x := by
      have h1 := intervalIntegral.integral_comp_add_right f (n : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [zero_add] at h1
      rw [add_comm (1 : ℝ) (n : ℝ)] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr (fun x _ => hper_nat n x)
    rw [hshift]
    ring

lemma integral_periodic_nat {f : ℝ → ℝ} (hper : ∀ x, f (x + 1) = f x)
    (hint : ∀ a b, IntervalIntegrable f volume a b) {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..1, f ((n : ℝ) * x) = ∫ x in (0 : ℝ)..1, f x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [intervalIntegral.integral_comp_mul_left f hn0]
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [integral_periodic_nat_aux hper hint n]
  field_simp [hn0]

lemma integral_h_mul_nat {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q : ℕ} (hq : 0 < q) :
    ∫ x in (0 : ℝ)..1, h δ ((q : ℝ) * x) = 2 * δ := by
  rw [integral_periodic_nat (h_periodic δ) (fun a b => by
    simpa using intervalIntegrable_h_mul δ 1 a b) hq]
  exact integral_h hδ0 hδ1

lemma card_int_Ioo_le (S : Finset ℤ) {a c : ℝ} (hac : a ≤ c)
    (hS : ∀ m ∈ S, a < (m : ℝ) ∧ (m : ℝ) < c) :
    (S.card : ℝ) ≤ c - a + 1 := by
  by_cases hne : S.Nonempty
  · let m₀ := S.min' hne
    let m₁ := S.max' hne
    have hm₀ : m₀ ∈ S := Finset.min'_mem S hne
    have hm₁ : m₁ ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc m₀ m₁ := by
      intro m hm
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S m hm, Finset.le_max' S m hm⟩
    have hcard : S.card ≤ (Finset.Icc m₀ m₁).card := Finset.card_le_card hsub
    have hle : m₀ ≤ m₁ := Finset.min'_le S m₁ hm₁
    have hcard_icc : ((Finset.Icc m₀ m₁).card : ℝ) = (m₁ : ℝ) - (m₀ : ℝ) + 1 := by
      rw [Int.card_Icc]
      have h0 : 0 ≤ m₁ + 1 - m₀ := by omega
      have htoNat : ((m₁ + 1 - m₀).toNat : ℤ) = m₁ + 1 - m₀ := Int.toNat_of_nonneg h0
      have hcast : ((m₁ + 1 - m₀).toNat : ℝ) = ((m₁ + 1 - m₀ : ℤ) : ℝ) := by
        exact_mod_cast htoNat
      rw [hcast]
      push_cast
      ring
    have h1 : (S.card : ℝ) ≤ (m₁ : ℝ) - (m₀ : ℝ) + 1 := by
      calc (S.card : ℝ) ≤ ((Finset.Icc m₀ m₁).card : ℝ) := by exact_mod_cast hcard
        _ = (m₁ : ℝ) - (m₀ : ℝ) + 1 := hcard_icc
    have ha : a < (m₀ : ℝ) := (hS m₀ hm₀).1
    have hc : (m₁ : ℝ) < c := (hS m₁ hm₁).2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp
    linarith

lemma sum_h_shift_le {b : ℕ} (hb : 0 < b) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (s : ℝ) :
    ∑ u ∈ Finset.range b, h δ (((u : ℝ) + s) / (b : ℝ)) ≤ 2 * (b : ℝ) * δ + 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  let f : ℕ → ℝ := fun u => ((u : ℝ) + s) / (b : ℝ)
  let A : Finset ℕ := (Finset.range b).filter (fun u => Int.fract (f u) < δ)
  let B : Finset ℕ := (Finset.range b).filter (fun u => 1 - δ < Int.fract (f u))
  have hsum_eq : ∑ u ∈ Finset.range b, h δ (f u) = (A.card : ℝ) + (B.card : ℝ) := by
    have h1 : ∑ u ∈ Finset.range b,
        Set.indicator (Set.Iio δ) (fun _ => (1 : ℝ)) (Int.fract (f u)) = (A.card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : Int.fract (f u) < δ <;> simp [hu]
    have h2 : ∑ u ∈ Finset.range b,
        Set.indicator (Set.Ioi (1 - δ)) (fun _ => (1 : ℝ)) (Int.fract (f u)) = (B.card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : 1 - δ < Int.fract (f u) <;> simp [hu]
    simpa [h, Finset.sum_add_distrib] using congrArg₂ (· + ·) h1 h2
  let g₁ : ℕ → ℤ := fun u => (u : ℤ) - (b : ℤ) * ⌊f u⌋
  let g₂ : ℕ → ℤ := fun u => (u : ℤ) - (b : ℤ) * (⌊f u⌋ + 1)
  have hmod_inj : ∀ {u₁ u₂ : ℕ} {k₁ k₂ : ℤ}, u₁ < b → u₂ < b →
      (u₁ : ℤ) - (b : ℤ) * k₁ = (u₂ : ℤ) - (b : ℤ) * k₂ → u₁ = u₂ ∧ k₁ = k₂ := by
    intro u₁ u₂ k₁ k₂ hu₁ hu₂ heq
    have hmod : ((u₁ : ℤ) - (b : ℤ) * k₁) % (b : ℤ) = ((u₂ : ℤ) - (b : ℤ) * k₂) % (b : ℤ) :=
      congrArg (· % (b : ℤ)) heq
    have h1 : ((u₁ : ℤ) - (b : ℤ) * k₁) % (b : ℤ) = (u₁ : ℤ) := by
      rw [sub_eq_add_neg, mul_comm, ← neg_mul, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg u₁) (by exact_mod_cast hu₁)
    have h2 : ((u₂ : ℤ) - (b : ℤ) * k₂) % (b : ℤ) = (u₂ : ℤ) := by
      rw [sub_eq_add_neg, mul_comm, ← neg_mul, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg u₂) (by exact_mod_cast hu₂)
    rw [h1, h2] at hmod
    have hu : u₁ = u₂ := by exact_mod_cast hmod
    subst hu
    have hbk : (b : ℤ) * k₁ = (b : ℤ) * k₂ := by linarith
    have hbZ : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
    exact ⟨rfl, mul_left_cancel₀ hbZ hbk⟩
  let S₁ : Finset ℤ := A.image g₁
  let S₂ : Finset ℤ := B.image g₂
  have hS₁ : S₁.card = A.card := by
    refine Finset.card_image_of_injOn (fun u₁ hu₁ u₂ hu₂ heq => ?_)
    exact (hmod_inj (Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1) heq).1
  have hS₂ : S₂.card = B.card := by
    refine Finset.card_image_of_injOn (fun u₁ hu₁ u₂ hu₂ heq => ?_)
    exact (hmod_inj (Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1) heq).1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases Finset.mem_image.mp hm₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨u₂, hu₂, heq⟩
    have hpair := hmod_inj (Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1) heq
    rcases hpair with ⟨rfl, hk⟩
    omega
  have hcard_union : ((S₁ ∪ S₂).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj, hS₁, hS₂]
    push_cast
    rfl
  rw [hsum_eq, ← hcard_union]
  have hbounds : ∀ m ∈ S₁ ∪ S₂, -s - (b : ℝ) * δ < (m : ℝ) ∧ (m : ℝ) < -s + (b : ℝ) * δ := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · rcases Finset.mem_image.mp hm₁ with ⟨u, hu, rfl⟩
      have hlt : Int.fract (f u) < δ := (Finset.mem_filter.mp hu).2
      have h0 : 0 ≤ Int.fract (f u) := Int.fract_nonneg (f u)
      have hmul : (g₁ u : ℝ) + s = (b : ℝ) * Int.fract (f u) := by
        simp only [g₁, Int.cast_sub, Int.cast_natCast, Int.cast_mul]
        rw [Int.fract]
        simp only [f]
        field_simp [hbR.ne']
        ring
      have hpos : 0 < (b : ℝ) * δ := mul_pos hbR hδ0
      have h1 : 0 ≤ (b : ℝ) * Int.fract (f u) := mul_nonneg hbR.le h0
      have h2 : (b : ℝ) * Int.fract (f u) < (b : ℝ) * δ := mul_lt_mul_of_pos_left hlt hbR
      constructor <;> linarith
    · rcases Finset.mem_image.mp hm₂ with ⟨u, hu, rfl⟩
      have hgt : 1 - δ < Int.fract (f u) := (Finset.mem_filter.mp hu).2
      have h1 : Int.fract (f u) < 1 := Int.fract_lt_one (f u)
      have hmul : (g₂ u : ℝ) + s = (b : ℝ) * (Int.fract (f u) - 1) := by
        simp only [g₂, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_add, Int.cast_one]
        rw [Int.fract]
        simp only [f]
        field_simp [hbR.ne']
        ring
      have hpos : 0 < (b : ℝ) * δ := mul_pos hbR hδ0
      have hlo : -(b : ℝ) * δ < (b : ℝ) * (Int.fract (f u) - 1) := by
        nlinarith
      have hhi : (b : ℝ) * (Int.fract (f u) - 1) < 0 := by
        nlinarith
      constructor <;> linarith
  have hle := card_int_Ioo_le (S₁ ∪ S₂) (a := -s - (b : ℝ) * δ) (c := -s + (b : ℝ) * δ)
    (by nlinarith) hbounds
  linarith

lemma sum_coprime_prod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (F G : ℕ → ℝ) :
    ∑ j ∈ Finset.range (a * b), F (j % b) * G (j % a) =
      (∑ u ∈ Finset.range b, F u) * (∑ v ∈ Finset.range a, G v) := by
  let φ : ℕ → ℕ × ℕ := fun j => (j % b, j % a)
  have hmaps : ∀ j ∈ Finset.range (a * b), φ j ∈ Finset.range b ×ˢ Finset.range a := by
    intro j _
    simp only [Finset.mem_product, Finset.mem_range, φ]
    exact ⟨Nat.mod_lt j hb, Nat.mod_lt j ha⟩
  have hinj : Set.InjOn φ (Finset.range (a * b)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hmb : j₁ % b = j₂ % b := congrArg Prod.fst heq
    have hma : j₁ % a = j₂ % a := congrArg Prod.snd heq
    have aux : ∀ x y : ℕ, x ≤ y → y < a * b → x % b = y % b → x % a = y % a → x = y := by
      intro x y hxy hy hxb hxa
      have hdb : b ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp hxb
      have hda : a ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp hxa
      have hdab : a * b ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd hda hdb
      have hlt : y - x < a * b := lt_of_le_of_lt (Nat.sub_le y x) hy
      have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdab hlt
      omega
    rcases le_total j₁ j₂ with h | h
    · exact aux j₁ j₂ h hj₂ hmb hma
    · exact (aux j₂ j₁ h hj₁ hmb.symm hma.symm).symm
  have hsurj : Set.SurjOn φ (↑(Finset.range (a * b)) : Set ℕ)
      (↑(Finset.range b ×ˢ Finset.range a) : Set (ℕ × ℕ)) := by
    have himg_sub : (Finset.range (a * b)).image φ ⊆ Finset.range b ×ˢ Finset.range a := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      exact hmaps j hj
    have himg_card : ((Finset.range (a * b)).image φ).card = (Finset.range b ×ˢ Finset.range a).card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_product,
        Finset.card_range, Finset.card_range, mul_comm]
    have himg_eq : (Finset.range (a * b)).image φ = Finset.range b ×ˢ Finset.range a :=
      Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
    intro p hp
    have hp' : p ∈ (Finset.range (a * b)).image φ := by
      rw [himg_eq]; exact Finset.mem_coe.mp hp
    rcases Finset.mem_image.mp hp' with ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_coe.mpr hj, rfl⟩
  have hbij : ∑ j ∈ Finset.range (a * b), F (j % b) * G (j % a) =
      ∑ p ∈ Finset.range b ×ˢ Finset.range a, F p.1 * G p.2 := by
    refine Finset.sum_nbij φ hmaps hinj hsurj (fun j _ => rfl)
  rw [hbij, Finset.sum_product, Finset.sum_mul_sum]

lemma integral_h_mul_h_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    {δ₁ δ₂ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1) :
    ∫ t in (0 : ℝ)..1, h δ₁ ((a : ℝ) * t) * h δ₂ ((b : ℝ) * t) ≤
      4 * δ₁ * δ₂ + 2 * δ₁ / (a : ℝ) + 2 * δ₂ / (b : ℝ) + 1 / ((a : ℝ) * (b : ℝ)) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have habR : (0 : ℝ) < ((a * b : ℕ) : ℝ) := Nat.cast_pos.mpr hab
  let N : ℕ := a * b
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hab.ne'
  let g : ℝ → ℝ := fun t => h δ₁ ((a : ℝ) * t) * h δ₂ ((b : ℝ) * t)
  have hsplit : ∑ j ∈ Finset.range N,
      ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), g t =
      ∫ t in (0 : ℝ)..1, g t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / (N : ℝ))
      (f := g) (n := N) (fun k _ => intervalIntegrable_h_mul_h δ₁ δ₂ a b _ _)
    simpa [div_self hN0] using h
  rw [← hsplit]
  have hterm : ∀ j : ℕ,
      ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), g t =
      ((N : ℝ)⁻¹) * ∫ s in (0 : ℝ)..1,
        h δ₁ (((j % b : ℕ) + s) / (b : ℝ)) * h δ₂ (((j % a : ℕ) + s) / (a : ℝ)) := by
    intro j
    have hinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero hN0
    have hsub := intervalIntegral.integral_comp_add_mul g hinv ((j : ℝ) / (N : ℝ))
      (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul, inv_inv] at hsub
    have hright : (j : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ = ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by
      push_cast
      field_simp [hN0]
    rw [hright] at hsub
    have hsub' : ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), g t =
        (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1, g ((j : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s) := by
      calc ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), g t
          = (N : ℝ)⁻¹ * ((N : ℝ) * ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), g t) := by
            rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
        _ = (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1, g ((j : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s) := by
            rw [← hsub]
    rw [hsub']
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    have h1 : (a : ℝ) * ((j : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s) =
        (((j % b : ℕ) : ℝ) + s) / (b : ℝ) + ((j / b : ℕ) : ℝ) := by
      have hj : (j : ℝ) = ((j % b : ℕ) : ℝ) + (b : ℝ) * ((j / b : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div j b).symm
      simp only [N, Nat.cast_mul]
      rw [hj]
      field_simp [haR.ne', hbR.ne']
      ring
    have h2 : (b : ℝ) * ((j : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s) =
        (((j % a : ℕ) : ℝ) + s) / (a : ℝ) + ((j / a : ℕ) : ℝ) := by
      have hj : (j : ℝ) = ((j % a : ℕ) : ℝ) + (a : ℝ) * ((j / a : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div j a).symm
      simp only [N, Nat.cast_mul]
      rw [hj]
      field_simp [haR.ne', hbR.ne']
      ring
    simp only [g, h1, h2, h_periodic_nat]
  have hsum_eq : ∑ j ∈ Finset.range N,
      ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), g t =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1,
        ∑ j ∈ Finset.range N,
          h δ₁ (((j % b : ℕ) + s) / (b : ℝ)) * h δ₂ (((j % a : ℕ) + s) / (a : ℝ)) := by
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
    congr 1
    rw [← intervalIntegral.integral_finset_sum]
    intro j _
    refine intervalIntegrable_of_bounded_measurable ?_ (M := 4) (fun s => ?_) 0 1
    · exact (((measurable_h δ₁).comp ((measurable_const.add measurable_id).div_const _)).mul
        ((measurable_h δ₂).comp ((measurable_const.add measurable_id).div_const _)))
    · rw [Real.norm_of_nonneg (mul_nonneg (h_nonneg _ _) (h_nonneg _ _))]
      nlinarith [h_nonneg δ₁ (((j % b : ℕ) + s) / (b : ℝ)),
        h_le_two δ₁ (((j % b : ℕ) + s) / (b : ℝ)),
        h_nonneg δ₂ (((j % a : ℕ) + s) / (a : ℝ)),
        h_le_two δ₂ (((j % a : ℕ) + s) / (a : ℝ))]
  rw [hsum_eq]
  have hpoint : ∀ s : ℝ,
      ∑ j ∈ Finset.range N,
        h δ₁ (((j % b : ℕ) + s) / (b : ℝ)) * h δ₂ (((j % a : ℕ) + s) / (a : ℝ)) ≤
      (2 * (b : ℝ) * δ₁ + 1) * (2 * (a : ℝ) * δ₂ + 1) := by
    intro s
    rw [sum_coprime_prod ha hb hcop
      (fun u => h δ₁ (((u : ℝ) + s) / (b : ℝ)))
      (fun v => h δ₂ (((v : ℝ) + s) / (a : ℝ)))]
    exact mul_le_mul (sum_h_shift_le hb hδ₁0 hδ₁1 s) (sum_h_shift_le ha hδ₂0 hδ₂1 s)
      (Finset.sum_nonneg (fun _ _ => h_nonneg _ _))
      (by nlinarith)
  have hint_sum : IntervalIntegrable (fun s =>
      ∑ j ∈ Finset.range N,
        h δ₁ (((j % b : ℕ) + s) / (b : ℝ)) * h δ₂ (((j % a : ℕ) + s) / (a : ℝ)))
      volume 0 1 := by
    refine intervalIntegrable_finset_sum (Finset.range N) _ 0 1 (fun j _ => ?_)
    refine intervalIntegrable_of_bounded_measurable ?_ (M := 4) (fun s => ?_) 0 1
    · exact (((measurable_h δ₁).comp ((measurable_const.add measurable_id).div_const _)).mul
        ((measurable_h δ₂).comp ((measurable_const.add measurable_id).div_const _)))
    · rw [Real.norm_of_nonneg (mul_nonneg (h_nonneg _ _) (h_nonneg _ _))]
      nlinarith [h_nonneg δ₁ (((j % b : ℕ) + s) / (b : ℝ)),
        h_le_two δ₁ (((j % b : ℕ) + s) / (b : ℝ)),
        h_nonneg δ₂ (((j % a : ℕ) + s) / (a : ℝ)),
        h_le_two δ₂ (((j % a : ℕ) + s) / (a : ℝ))]
  have hint_le : ∫ s in (0 : ℝ)..1,
      (∑ j ∈ Finset.range N,
        h δ₁ (((j % b : ℕ) + s) / (b : ℝ)) * h δ₂ (((j % a : ℕ) + s) / (a : ℝ))) ≤
      ∫ _s in (0 : ℝ)..1, ((2 * (b : ℝ) * δ₁ + 1) * (2 * (a : ℝ) * δ₂ + 1)) :=
    intervalIntegral.integral_mono_on (by norm_num) hint_sum intervalIntegrable_const
      (fun s _ => hpoint s)
  rw [intervalIntegral.integral_const] at hint_le
  simp only [sub_zero, one_smul] at hint_le
  have hmul_le := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr habR.le)
  have hcalc : (N : ℝ)⁻¹ * ((2 * (b : ℝ) * δ₁ + 1) * (2 * (a : ℝ) * δ₂ + 1)) =
      4 * δ₁ * δ₂ + 2 * δ₁ / (a : ℝ) + 2 * δ₂ / (b : ℝ) + 1 / ((a : ℝ) * (b : ℝ)) := by
    simp only [N, Nat.cast_mul]
    field_simp [haR.ne', hbR.ne']
    ring
  linarith

lemma cov_h_le {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {δ₁ δ₂ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1) :
    ∫ x in (0 : ℝ)..1, (h δ₁ ((q : ℝ) * x) - 2 * δ₁) * (h δ₂ ((r : ℝ) * x) - 2 * δ₂) ≤
      3 * (Nat.gcd q r : ℝ) / (q : ℝ) + 2 * (Nat.gcd q r : ℝ) / (r : ℝ) := by
  let d := Nat.gcd q r
  have hd : 0 < d := Nat.gcd_pos_of_pos_left r hq
  let a := q / d
  let b := r / d
  have hqa : d * a = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)
  have hrb : d * b = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · rw [h0, mul_zero] at hqa; omega
    · exact hpos
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · rw [h0, mul_zero] at hrb; omega
    · exact hpos
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd
  have h1 : IntervalIntegrable (fun x => h δ₁ ((q : ℝ) * x) * h δ₂ ((r : ℝ) * x)) volume 0 1 :=
    intervalIntegrable_h_mul_h δ₁ δ₂ q r 0 1
  have h2 : IntervalIntegrable (fun x => 2 * δ₂ * h δ₁ ((q : ℝ) * x)) volume 0 1 :=
    (intervalIntegrable_h_mul δ₁ q 0 1).const_mul _
  have h3 : IntervalIntegrable (fun x => 2 * δ₁ * h δ₂ ((r : ℝ) * x)) volume 0 1 :=
    (intervalIntegrable_h_mul δ₂ r 0 1).const_mul _
  have h4 : IntervalIntegrable (fun _ : ℝ => 4 * δ₁ * δ₂) volume 0 1 := intervalIntegrable_const
  have hexp : ∫ x in (0 : ℝ)..1,
      (h δ₁ ((q : ℝ) * x) - 2 * δ₁) * (h δ₂ ((r : ℝ) * x) - 2 * δ₂) =
      (∫ x in (0 : ℝ)..1, h δ₁ ((q : ℝ) * x) * h δ₂ ((r : ℝ) * x)) - 4 * δ₁ * δ₂ := by
    have hfun : (fun x => (h δ₁ ((q : ℝ) * x) - 2 * δ₁) * (h δ₂ ((r : ℝ) * x) - 2 * δ₂)) =
        (fun x => ((h δ₁ ((q : ℝ) * x) * h δ₂ ((r : ℝ) * x) - 2 * δ₂ * h δ₁ ((q : ℝ) * x)) -
          2 * δ₁ * h δ₂ ((r : ℝ) * x)) + 4 * δ₁ * δ₂) := by
      ext x; ring
    rw [hfun]
    rw [intervalIntegral.integral_add ((h1.sub h2).sub h3) h4]
    rw [intervalIntegral.integral_sub (h1.sub h2) h3]
    rw [intervalIntegral.integral_sub h1 h2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [integral_h_mul_nat hδ₁0 hδ₁1 hq, integral_h_mul_nat hδ₂0 hδ₂1 hr]
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    ring
  rw [hexp]
  have hper_prod : ∫ x in (0 : ℝ)..1, h δ₁ ((q : ℝ) * x) * h δ₂ ((r : ℝ) * x) =
      ∫ t in (0 : ℝ)..1, h δ₁ ((a : ℝ) * t) * h δ₂ ((b : ℝ) * t) := by
    have hq_eq : (q : ℝ) = (a : ℝ) * (d : ℝ) := by
      have : q = a * d := by rw [mul_comm, hqa]
      exact_mod_cast this
    have hr_eq : (r : ℝ) = (b : ℝ) * (d : ℝ) := by
      have : r = b * d := by rw [mul_comm, hrb]
      exact_mod_cast this
    have hrew : (fun x => h δ₁ ((q : ℝ) * x) * h δ₂ ((r : ℝ) * x)) =
        (fun x => (fun t => h δ₁ ((a : ℝ) * t) * h δ₂ ((b : ℝ) * t)) ((d : ℝ) * x)) := by
      ext x
      rw [hq_eq, hr_eq, mul_assoc, mul_assoc]
    rw [hrew]
    refine integral_periodic_nat (fun t => ?_) (fun u v => intervalIntegrable_h_mul_h δ₁ δ₂ a b u v) hd
    rw [mul_add, mul_one, mul_add, mul_one, h_periodic_nat, h_periodic_nat]
  rw [hper_prod]
  have hcop_le := integral_h_mul_h_coprime ha hb hcop hδ₁0 hδ₁1 hδ₂0 hδ₂1
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hqR : (q : ℝ) = (d : ℝ) * (a : ℝ) := by exact_mod_cast hqa.symm
  have hrR : (r : ℝ) = (d : ℝ) * (b : ℝ) := by exact_mod_cast hrb.symm
  have h1a : 1 / ((a : ℝ) * (b : ℝ)) ≤ 1 / (a : ℝ) := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    rw [div_le_div_iff₀ (mul_pos haR hbR) haR]
    nlinarith
  have hda : (d : ℝ) / (q : ℝ) = 1 / (a : ℝ) := by
    rw [hqR]; field_simp [hdR.ne', haR.ne']
  have hdb : (d : ℝ) / (r : ℝ) = 1 / (b : ℝ) := by
    rw [hrR]; field_simp [hdR.ne', hbR.ne']
  have hδ₁a : 2 * δ₁ / (a : ℝ) ≤ 2 / (a : ℝ) := by
    exact div_le_div_of_nonneg_right (by linarith) haR.le
  have hδ₂b : 2 * δ₂ / (b : ℝ) ≤ 2 / (b : ℝ) := by
    exact div_le_div_of_nonneg_right (by linarith) hbR.le
  change _ ≤ 3 * (d : ℝ) / (q : ℝ) + 2 * (d : ℝ) / (r : ℝ)
  have h3d : 3 * (d : ℝ) / (q : ℝ) = 3 * ((d : ℝ) / (q : ℝ)) := by ring
  have h2d : 2 * (d : ℝ) / (r : ℝ) = 2 * ((d : ℝ) / (r : ℝ)) := by ring
  have h3a : 3 * (1 / (a : ℝ)) = 2 / (a : ℝ) + 1 / (a : ℝ) := by ring
  have h2b : 2 * (1 / (b : ℝ)) = 2 / (b : ℝ) := by ring
  rw [h3d, h2d, hda, hdb, h3a, h2b]
  linarith

lemma card_filter_lt_le_h {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) :
    (((Finset.Icc 1 (q - 1)).filter (fun p : ℕ => |x - (p : ℝ) / (q : ℝ)| < δ / (q : ℝ))).card : ℝ) ≤
      h δ ((q : ℝ) * x) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let S : Finset ℕ := (Finset.Icc 1 (q - 1)).filter (fun p : ℕ => |x - (p : ℝ) / (q : ℝ)| < δ / (q : ℝ))
  let k : ℤ := ⌊(q : ℝ) * x⌋
  let T₁ : Finset ℤ := if Int.fract ((q : ℝ) * x) < δ then {k} else ∅
  let T₂ : Finset ℤ := if 1 - δ < Int.fract ((q : ℝ) * x) then {k + 1} else ∅
  have hsub : S.image (fun p : ℕ => (p : ℤ)) ⊆ T₁ ∪ T₂ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    have hlt : |x - (p : ℝ) / (q : ℝ)| < δ / (q : ℝ) := (Finset.mem_filter.mp hp).2
    have hmul : |(q : ℝ) * x - (p : ℝ)| < δ := by
      have hrew : (q : ℝ) * (x - (p : ℝ) / (q : ℝ)) = (q : ℝ) * x - (p : ℝ) := by
        field_simp [hqR.ne']
      calc |(q : ℝ) * x - (p : ℝ)| = |(q : ℝ) * (x - (p : ℝ) / (q : ℝ))| := by rw [hrew]
        _ = (q : ℝ) * |x - (p : ℝ) / (q : ℝ)| := by rw [abs_mul, abs_of_pos hqR]
        _ < (q : ℝ) * (δ / (q : ℝ)) := mul_lt_mul_of_pos_left hlt hqR
        _ = δ := mul_div_cancel₀ δ hqR.ne'
    have hfx : (q : ℝ) * x = (k : ℝ) + Int.fract ((q : ℝ) * x) := by
      rw [Int.fract]; ring
    have hf0 : 0 ≤ Int.fract ((q : ℝ) * x) := Int.fract_nonneg _
    have hf1 : Int.fract ((q : ℝ) * x) < 1 := Int.fract_lt_one _
    have habs := abs_lt.mp hmul
    have hlo : (k : ℝ) - 1 < (p : ℝ) := by linarith
    have hhi : (p : ℝ) < (k : ℝ) + 2 := by linarith
    have hloZ : k - 1 < (p : ℤ) := by exact_mod_cast hlo
    have hhiZ : (p : ℤ) < k + 2 := by exact_mod_cast hhi
    have hcases : (p : ℤ) = k ∨ (p : ℤ) = k + 1 := by omega
    rcases hcases with hpk | hpk1
    · rw [Finset.mem_union]
      left
      have hfr : Int.fract ((q : ℝ) * x) < δ := by
        have hpR : (p : ℝ) = (k : ℝ) := by exact_mod_cast hpk
        linarith
      simp [T₁, hfr, hpk]
    · rw [Finset.mem_union]
      right
      have hfr : 1 - δ < Int.fract ((q : ℝ) * x) := by
        have hpR : (p : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hpk1
        linarith
      simp [T₂, hfr, hpk1]
  have hcard1 : S.card = (S.image (fun p : ℕ => (p : ℤ))).card := by
    rw [Finset.card_image_of_injective S Nat.cast_injective]
  have hcard2 : (S.image (fun p : ℕ => (p : ℤ))).card ≤ T₁.card + T₂.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le T₁ T₂)
  have hT₁ : (T₁.card : ℝ) = Set.indicator (Set.Iio δ) (fun _ => (1 : ℝ)) (Int.fract ((q : ℝ) * x)) := by
    by_cases hlt : Int.fract ((q : ℝ) * x) < δ <;> simp [T₁, hlt]
  have hT₂ : (T₂.card : ℝ) = Set.indicator (Set.Ioi (1 - δ)) (fun _ => (1 : ℝ)) (Int.fract ((q : ℝ) * x)) := by
    by_cases hgt : 1 - δ < Int.fract ((q : ℝ) * x) <;> simp [T₂, hgt]
  calc (S.card : ℝ) = ((S.image (fun p : ℕ => (p : ℤ))).card : ℝ) := by exact_mod_cast hcard1
    _ ≤ (T₁.card : ℝ) + (T₂.card : ℝ) := by exact_mod_cast hcard2
    _ = h δ ((q : ℝ) * x) := by rw [hT₁, hT₂]; rfl

lemma count_le_sum_h {α : ℝ} (hα : 0 < α) (x : ℝ) (K : ℕ) :
    (count α x K : ℝ) ≤ ∑ q ∈ Finset.Icc 1 (K - 1), h ((q : ℝ) ^ (-α)) ((q : ℝ) * x) := by
  unfold count hits
  let B : Finset (ℕ × ℕ) := (Finset.Icc 1 (K - 1)).biUnion (fun q =>
    ((Finset.Icc 1 (q - 1)).filter (fun p : ℕ =>
      |x - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-α) / (q : ℝ))).image (fun p => (q, p)))
  have hsub : ((Finset.Icc 1 (K - 1) ×ˢ Finset.Icc 1 (K - 1)).filter fun u =>
      u.2 < u.1 ∧ |x - (u.2 : ℝ) / u.1| < (u.1 : ℝ) ^ (-α) / u.1) ⊆ B := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hmem, hlt, habs⟩
    rcases Finset.mem_product.mp hmem with ⟨hq, hp⟩
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hp with ⟨hp1, _⟩
    refine Finset.mem_biUnion.mpr ⟨u.1, Finset.mem_Icc.mpr ⟨hq1, hq2⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, by omega⟩, habs⟩, rfl⟩
  have hcard : (((Finset.Icc 1 (K - 1) ×ˢ Finset.Icc 1 (K - 1)).filter fun u =>
      u.2 < u.1 ∧ |x - (u.2 : ℝ) / u.1| < (u.1 : ℝ) ^ (-α) / u.1).card : ℝ) ≤
      ∑ q ∈ Finset.Icc 1 (K - 1),
        (((Finset.Icc 1 (q - 1)).filter (fun p : ℕ =>
          |x - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-α) / (q : ℝ))).card : ℝ) := by
    have h1 : _ ≤ B.card := Finset.card_le_card hsub
    have h2 : B.card ≤ ∑ q ∈ Finset.Icc 1 (K - 1),
        (((Finset.Icc 1 (q - 1)).filter (fun p : ℕ =>
          |x - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-α) / (q : ℝ))).image (fun p => (q, p))).card :=
      Finset.card_biUnion_le
    have h3 : ∀ q : ℕ, (((Finset.Icc 1 (q - 1)).filter (fun p : ℕ =>
          |x - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-α) / (q : ℝ))).image (fun p => (q, p))).card =
        ((Finset.Icc 1 (q - 1)).filter (fun p : ℕ =>
          |x - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-α) / (q : ℝ))).card := by
      intro q
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have h4 := le_trans h1 h2
    simp_rw [h3] at h4
    exact_mod_cast h4
  refine le_trans hcard (Finset.sum_le_sum (fun q hq => ?_))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hδ0 : 0 < (q : ℝ) ^ (-α) := Real.rpow_pos_of_pos hqpos (-α)
  have hδ1 : (q : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hqge1 (by linarith)
  exact card_filter_lt_le_h hq1 hδ0 hδ1 x

lemma harmonic_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ 6 * (K : ℝ) ^ ((1 : ℝ) / 6) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ) / (k : ℝ) ≤ 6 * ((k : ℝ) ^ ((1 : ℝ) / 6) - ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    let x : ℝ := (k : ℝ) ^ ((1 : ℝ) / 6)
    let y : ℝ := ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)
    have hx0 : 0 ≤ x := Real.rpow_nonneg hkpos.le _
    have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hyx : y ≤ x := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le k 1) (by norm_num)
    have hx6 : x ^ 6 = (k : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
      norm_num
    have hy6 : y ^ 6 = ((k - 1 : ℕ) : ℝ) := by
      dsimp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hdiff : x ^ 6 - y ^ 6 = 1 := by
      rw [hx6, hy6, Nat.cast_sub hk, Nat.cast_one]
      ring
    have hfact : x ^ 6 - y ^ 6 = (x - y) * (x ^ 5 + x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x * y ^ 4 + y ^ 5) := by
      ring
    have hsum6 : x ^ 5 + x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x * y ^ 4 + y ^ 5 ≤ 6 * x ^ 5 := by
      have h1 : x ^ 4 * y ≤ x ^ 5 := by nlinarith [pow_nonneg hx0 4]
      have h2 : x ^ 3 * y ^ 2 ≤ x ^ 5 := by
        have : y ^ 2 ≤ x ^ 2 := by nlinarith
        nlinarith [pow_nonneg hx0 3]
      have h3 : x ^ 2 * y ^ 3 ≤ x ^ 5 := by
        have : y ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hy0 hyx 3
        nlinarith [pow_nonneg hx0 2]
      have h4 : x * y ^ 4 ≤ x ^ 5 := by
        have : y ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hy0 hyx 4
        nlinarith
      have h5 : y ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ hy0 hyx 5
      linarith
    have hx5_le : x ^ 5 ≤ (k : ℝ) := by
      have : x ^ 5 = (k : ℝ) ^ ((5 : ℝ) / 6) := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
        norm_num
      rw [this]
      calc (k : ℝ) ^ ((5 : ℝ) / 6) ≤ (k : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
        _ = (k : ℝ) := Real.rpow_one _
    have hxy0 : 0 ≤ x - y := by linarith
    have h1le : 1 ≤ (x - y) * (6 * (k : ℝ)) := by
      calc (1 : ℝ) = (x - y) * (x ^ 5 + x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x * y ^ 4 + y ^ 5) := by
            rw [← hfact, hdiff]
        _ ≤ (x - y) * (6 * x ^ 5) := mul_le_mul_of_nonneg_left hsum6 hxy0
        _ ≤ (x - y) * (6 * (k : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hxy0
    rw [div_le_iff₀ hkpos]
    linarith
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n,
      ((k : ℝ) ^ ((1 : ℝ) / 6) - ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) = (n : ℝ) ^ ((1 : ℝ) / 6) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih]
      simp
  calc ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 K, 6 * ((k : ℝ) ^ ((1 : ℝ) / 6) - ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) :=
        Finset.sum_le_sum (fun k hk => hstep k (Finset.mem_Icc.mp hk).1)
    _ = 6 * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ ((1 : ℝ) / 6) - ((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) := by
        rw [← Finset.mul_sum]
    _ = 6 * (K : ℝ) ^ ((1 : ℝ) / 6) := by rw [htele K]

lemma sum_gcd_div_le (K : ℕ) :
    ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K, (Nat.gcd q r : ℝ) / (q : ℝ) ≤
      (K : ℝ) * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) ^ 2 := by
  let H : ℝ := ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)
  have hterm : ∀ q ∈ Finset.Icc 1 K, ∀ r ∈ Finset.Icc 1 K,
      (Nat.gcd q r : ℝ) / (q : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 K, if d ∣ q ∧ d ∣ r then (d : ℝ) / (q : ℝ) else 0 := by
    intro q hq r hr
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqK : q ≤ K := (Finset.mem_Icc.mp hq).2
    have hd_mem : Nat.gcd q r ∈ Finset.Icc 1 K := by
      refine Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left r hq1, le_trans (Nat.gcd_le_left r hq1) hqK⟩
    have hle := Finset.single_le_sum (f := fun d => if d ∣ q ∧ d ∣ r then (d : ℝ) / (q : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hd_mem
    simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using hle
  have h1 : ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K, (Nat.gcd q r : ℝ) / (q : ℝ) ≤
      ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K,
        ∑ d ∈ Finset.Icc 1 K, if d ∣ q ∧ d ∣ r then (d : ℝ) / (q : ℝ) else 0 :=
    Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun r hr => hterm q hq r hr))
  have hswap : ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K,
      ∑ d ∈ Finset.Icc 1 K, (if d ∣ q ∧ d ∣ r then (d : ℝ) / (q : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 K,
        (∑ q ∈ (Finset.Icc 1 K).filter (fun q => d ∣ q), (d : ℝ) / (q : ℝ)) *
        (((Finset.Icc 1 K).filter (fun r => d ∣ r)).card : ℝ) := by
    calc ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K,
          ∑ d ∈ Finset.Icc 1 K, (if d ∣ q ∧ d ∣ r then (d : ℝ) / (q : ℝ) else 0)
        = ∑ q ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 K,
            ∑ r ∈ Finset.Icc 1 K, (if d ∣ q ∧ d ∣ r then (d : ℝ) / (q : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun q _ => Finset.sum_comm)
      _ = ∑ d ∈ Finset.Icc 1 K, ∑ q ∈ Finset.Icc 1 K,
            ∑ r ∈ Finset.Icc 1 K, (if d ∣ q ∧ d ∣ r then (d : ℝ) / (q : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 K,
            (∑ q ∈ (Finset.Icc 1 K).filter (fun q => d ∣ q), (d : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 K).filter (fun r => d ∣ r)).card : ℝ) := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          by_cases hdq : d ∣ q
          · simp only [hdq, true_and, ↓reduceIte, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
              Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            by_cases hdr : d ∣ r <;> simp [hdr]
          · simp [hdq]
  have hmult : ∀ d ∈ Finset.Icc 1 K,
      (Finset.Icc 1 K).filter (fun n => d ∣ n) = (Finset.Icc 1 (K / d)).image (fun a => d * a) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnK⟩, ⟨a, rfl⟩⟩
      refine ⟨a, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp at hn1
        · exact ha
      · exact (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact hnK)
    · rintro ⟨a, ⟨ha1, haK⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd1 ha1, ?_⟩, ⟨a, rfl⟩⟩
      have := (Nat.le_div_iff_mul_le hd1).mp haK
      rwa [mul_comm] at this
  have hinner : ∀ d ∈ Finset.Icc 1 K,
      (∑ q ∈ (Finset.Icc 1 K).filter (fun q => d ∣ q), (d : ℝ) / (q : ℝ)) *
      (((Finset.Icc 1 K).filter (fun r => d ∣ r)).card : ℝ) ≤
      H * ((K : ℝ) / (d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd0 : d ≠ 0 := by omega
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hinj : Function.Injective (fun a : ℕ => d * a) := mul_right_injective₀ hd0
    have hsum_q : ∑ q ∈ (Finset.Icc 1 K).filter (fun q => d ∣ q), (d : ℝ) / (q : ℝ) ≤ H := by
      rw [hmult d hd, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      have heq : ∑ a ∈ Finset.Icc 1 (K / d), (d : ℝ) / ((d * a : ℕ) : ℝ) =
          ∑ a ∈ Finset.Icc 1 (K / d), (1 : ℝ) / (a : ℝ) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        push_cast
        field_simp [hdR.ne']
      rw [heq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      exact Finset.Icc_subset_Icc_right (Nat.div_le_self K d)
    have hcard_r : (((Finset.Icc 1 K).filter (fun r => d ∣ r)).card : ℝ) ≤ (K : ℝ) / (d : ℝ) := by
      rw [hmult d hd, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
      have hsub : K / d + 1 - 1 = K / d := Nat.add_sub_cancel (K / d) 1
      rw [hsub, le_div_iff₀ hdR]
      have : (K / d) * d ≤ K := Nat.div_mul_le_self K d
      exact_mod_cast this
    exact mul_le_mul hsum_q hcard_r (Nat.cast_nonneg _)
      (Finset.sum_nonneg (fun _ _ => by positivity))
  calc ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K, (Nat.gcd q r : ℝ) / (q : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 K,
          (∑ q ∈ (Finset.Icc 1 K).filter (fun q => d ∣ q), (d : ℝ) / (q : ℝ)) *
          (((Finset.Icc 1 K).filter (fun r => d ∣ r)).card : ℝ) := by
        rw [← hswap]; exact h1
    _ ≤ ∑ d ∈ Finset.Icc 1 K, H * ((K : ℝ) / (d : ℝ)) :=
        Finset.sum_le_sum (fun d hd => hinner d hd)
    _ = (K : ℝ) * H ^ 2 := by
        have : ∑ d ∈ Finset.Icc 1 K, H * ((K : ℝ) / (d : ℝ)) =
            H * (K : ℝ) * ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun d _ => by ring)
        rw [this]
        dsimp only [H]
        ring

lemma psiSum_ge {α : ℝ} (hα : 0 < α) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) ^ (1 - α) ≤ psiSum α K := by
  unfold psiSum
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  calc (K : ℝ) ^ (1 - α)
      = (K : ℝ) * (K : ℝ) ^ (-α) := by
        rw [sub_eq_add_neg, Real.rpow_add hKpos, Real.rpow_one]
    _ = ∑ _q ∈ Finset.Icc 1 K, (K : ℝ) ^ (-α) := by
        simp [Nat.card_Icc]
    _ ≤ ∑ q ∈ Finset.Icc 1 K, (q : ℝ) ^ (-α) := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
        have hqK : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
        exact Real.rpow_le_rpow_of_nonpos hqpos hqK (by linarith)

end OMA.P_mo_301887

theorem OMA.solution : type_of% @OMA.S_mo_301887.main := by
  refine ⟨180, 3, by norm_num, by norm_num, ?_⟩
  intro α hα0 hα1 K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  let Q : ℕ := K - 1
  let G : ℝ → ℝ := fun x => ∑ q ∈ Finset.Icc 1 Q, OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x)
  let μ : ℝ := ∑ q ∈ Finset.Icc 1 Q, 2 * (q : ℝ) ^ (-α)
  have hμ_le : μ ≤ 2 * psiSum α K := by
    dsimp only [μ, psiSum]
    rw [← Finset.mul_sum]
    have hsub : Finset.Icc 1 Q ⊆ Finset.Icc 1 K := Finset.Icc_subset_Icc_right (Nat.sub_le K 1)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => Real.rpow_nonneg (Nat.cast_nonneg q) (-α))
    linarith
  have hψ_ge : (K : ℝ) ^ (1 - α) ≤ psiSum α K := OMA.P_mo_301887.psiSum_ge hα0 hK
  have hψ_pos : 0 < psiSum α K := lt_of_lt_of_le (Real.rpow_pos_of_pos hKpos _) hψ_ge
  let A : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | 3 * psiSum α K < (count α x K : ℝ)}
  let B : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | (psiSum α K) ^ 2 ≤ (G x - μ) ^ 2}
  have hAB : A ⊆ B := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hcnt : (count α x K : ℝ) ≤ G x := OMA.P_mo_301887.count_le_sum_h hα0 x K
    have hdiff : psiSum α K ≤ G x - μ := by linarith [hx.2, hcnt, hμ_le]
    nlinarith
  have hvol_le : volume A ≤ volume B := measure_mono hAB
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hB_eq : volume B = ν {x | (psiSum α K) ^ 2 ≤ (G x - μ) ^ 2} := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    congr 1
    ext x
    simp [B, and_comm]
  have hG_meas : Measurable G := by
    refine Finset.measurable_sum _ (fun q _ => ?_)
    exact (OMA.P_mo_301887.measurable_h _).comp (measurable_const.mul measurable_id)
  have hF_meas : Measurable (fun x => (G x - μ) ^ 2) :=
    (hG_meas.sub measurable_const).pow_const 2
  have hG_bound : ∀ x, |G x| ≤ 2 * (K : ℝ) := by
    intro x
    have h0 : 0 ≤ G x := Finset.sum_nonneg (fun q _ => OMA.P_mo_301887.h_nonneg _ _)
    rw [abs_of_nonneg h0]
    calc G x ≤ ∑ _q ∈ Finset.Icc 1 Q, (2 : ℝ) :=
          Finset.sum_le_sum (fun q _ => OMA.P_mo_301887.h_le_two _ _)
      _ = (Q : ℝ) * 2 := by simp [Nat.card_Icc]
      _ ≤ 2 * (K : ℝ) := by
          have : (Q : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
          linarith
  have hF_int : Integrable (fun x => (G x - μ) ^ 2) ν := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable ((2 * (K : ℝ) + |μ|) ^ 2) ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |G x - μ| ≤ 2 * (K : ℝ) + |μ| := by
      calc |G x - μ| ≤ |G x| + |μ| := abs_sub _ _
        _ ≤ 2 * (K : ℝ) + |μ| := by linarith [hG_bound x]
    have h2 : (G x - μ) ^ 2 = |G x - μ| ^ 2 := (sq_abs _).symm
    rw [h2]
    nlinarith [abs_nonneg (G x - μ)]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => sq_nonneg (G x - μ))) hF_int ((psiSum α K) ^ 2)
  have hint_eq : ∫ x, (G x - μ) ^ 2 ∂ν = ∫ x in (0 : ℝ)..1, (G x - μ) ^ 2 := by
    dsimp only [ν]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hvar_le : ∫ x in (0 : ℝ)..1, (G x - μ) ^ 2 ≤ 180 * (K : ℝ) ^ ((4 : ℝ) / 3) := by
    have hexp : ∀ x, (G x - μ) ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ Finset.Icc 1 Q,
          (OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x) - 2 * (q : ℝ) ^ (-α)) *
          (OMA.P_mo_301887.h ((r : ℝ) ^ (-α)) ((r : ℝ) * x) - 2 * (r : ℝ) ^ (-α)) := by
      intro x
      have hsub : G x - μ =
          ∑ q ∈ Finset.Icc 1 Q,
            (OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x) - 2 * (q : ℝ) ^ (-α)) := by
        dsimp only [G, μ]
        rw [Finset.sum_sub_distrib]
      rw [hsub, sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    have hcov_int : ∀ q ∈ Finset.Icc 1 Q, ∀ r ∈ Finset.Icc 1 Q,
        IntervalIntegrable (fun x =>
          (OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x) - 2 * (q : ℝ) ^ (-α)) *
          (OMA.P_mo_301887.h ((r : ℝ) ^ (-α)) ((r : ℝ) * x) - 2 * (r : ℝ) ^ (-α))) volume 0 1 := by
      intro q _ r _
      have h1 := OMA.P_mo_301887.intervalIntegrable_h_mul_h ((q : ℝ) ^ (-α)) ((r : ℝ) ^ (-α)) q r 0 1
      have h2 := (OMA.P_mo_301887.intervalIntegrable_h_mul ((q : ℝ) ^ (-α)) q 0 1).const_mul (2 * (r : ℝ) ^ (-α))
      have h3 := (OMA.P_mo_301887.intervalIntegrable_h_mul ((r : ℝ) ^ (-α)) r 0 1).const_mul (2 * (q : ℝ) ^ (-α))
      have h4 : IntervalIntegrable (fun _ : ℝ => 4 * (q : ℝ) ^ (-α) * (r : ℝ) ^ (-α)) volume 0 1 :=
        intervalIntegrable_const
      have hfun : (fun x =>
          (OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x) - 2 * (q : ℝ) ^ (-α)) *
          (OMA.P_mo_301887.h ((r : ℝ) ^ (-α)) ((r : ℝ) * x) - 2 * (r : ℝ) ^ (-α))) =
          (fun x => ((OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x) *
            OMA.P_mo_301887.h ((r : ℝ) ^ (-α)) ((r : ℝ) * x) -
            2 * (r : ℝ) ^ (-α) * OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x)) -
            2 * (q : ℝ) ^ (-α) * OMA.P_mo_301887.h ((r : ℝ) ^ (-α)) ((r : ℝ) * x)) +
            4 * (q : ℝ) ^ (-α) * (r : ℝ) ^ (-α)) := by
        ext x; ring
      rw [hfun]
      exact ((h1.sub h2).sub h3).add h4
    have hinner_int : ∀ q ∈ Finset.Icc 1 Q,
        IntervalIntegrable (fun x => ∑ r ∈ Finset.Icc 1 Q,
          (OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x) - 2 * (q : ℝ) ^ (-α)) *
          (OMA.P_mo_301887.h ((r : ℝ) ^ (-α)) ((r : ℝ) * x) - 2 * (r : ℝ) ^ (-α))) volume 0 1 := by
      intro q hq
      exact OMA.P_mo_301887.intervalIntegrable_finset_sum (Finset.Icc 1 Q) _ 0 1 (fun r hr => hcov_int q hq r hr)
    rw [intervalIntegral.integral_finset_sum hinner_int]
    have hsum_int : ∑ q ∈ Finset.Icc 1 Q, ∫ x in (0 : ℝ)..1,
        ∑ r ∈ Finset.Icc 1 Q,
          (OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x) - 2 * (q : ℝ) ^ (-α)) *
          (OMA.P_mo_301887.h ((r : ℝ) ^ (-α)) ((r : ℝ) * x) - 2 * (r : ℝ) ^ (-α)) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ Finset.Icc 1 Q, ∫ x in (0 : ℝ)..1,
          (OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x) - 2 * (q : ℝ) ^ (-α)) *
          (OMA.P_mo_301887.h ((r : ℝ) ^ (-α)) ((r : ℝ) * x) - 2 * (r : ℝ) ^ (-α)) := by
      refine Finset.sum_congr rfl (fun q hq => ?_)
      exact intervalIntegral.integral_finset_sum (fun r hr => hcov_int q hq r hr)
    rw [hsum_int]
    have hle1 : ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ Finset.Icc 1 Q, ∫ x in (0 : ℝ)..1,
          (OMA.P_mo_301887.h ((q : ℝ) ^ (-α)) ((q : ℝ) * x) - 2 * (q : ℝ) ^ (-α)) *
          (OMA.P_mo_301887.h ((r : ℝ) ^ (-α)) ((r : ℝ) * x) - 2 * (r : ℝ) ^ (-α)) ≤
        ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ Finset.Icc 1 Q,
          (3 * (Nat.gcd q r : ℝ) / (q : ℝ) + 2 * (Nat.gcd q r : ℝ) / (r : ℝ)) := by
      refine Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun r hr => ?_))
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hrge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      exact OMA.P_mo_301887.cov_h_le hq1 hr1
        (Real.rpow_pos_of_pos hqpos _) (Real.rpow_le_one_of_one_le_of_nonpos hqge1 (by linarith))
        (Real.rpow_pos_of_pos hrpos _) (Real.rpow_le_one_of_one_le_of_nonpos hrge1 (by linarith))
    have hsubQ : Finset.Icc 1 Q ⊆ Finset.Icc 1 K := Finset.Icc_subset_Icc_right (Nat.sub_le K 1)
    have hle2 : ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ Finset.Icc 1 Q,
          (3 * (Nat.gcd q r : ℝ) / (q : ℝ) + 2 * (Nat.gcd q r : ℝ) / (r : ℝ)) ≤
        ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K,
          (3 * (Nat.gcd q r : ℝ) / (q : ℝ) + 2 * (Nat.gcd q r : ℝ) / (r : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) |>.trans ?_
      refine Finset.sum_le_sum (fun q _ => ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => by positivity)
    have hsplit_sum : ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K,
          (3 * (Nat.gcd q r : ℝ) / (q : ℝ) + 2 * (Nat.gcd q r : ℝ) / (r : ℝ)) =
        5 * ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K, (Nat.gcd q r : ℝ) / (q : ℝ) := by
      have hA : ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K,
            (3 * (Nat.gcd q r : ℝ) / (q : ℝ) + 2 * (Nat.gcd q r : ℝ) / (r : ℝ)) =
          3 * (∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K, (Nat.gcd q r : ℝ) / (q : ℝ)) +
          2 * (∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K, (Nat.gcd q r : ℝ) / (r : ℝ)) := by
        simp_rw [Finset.sum_add_distrib, mul_div_assoc, ← Finset.mul_sum]
      have hsym : ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K, (Nat.gcd q r : ℝ) / (r : ℝ) =
          ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K, (Nat.gcd q r : ℝ) / (q : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun q _ => ?_))
        rw [Nat.gcd_comm]
      rw [hA, hsym]
      ring
    have hH := OMA.P_mo_301887.harmonic_le K
    have hH0 : 0 ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hHsq : (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) ^ 2 ≤ 36 * (K : ℝ) ^ ((1 : ℝ) / 3) := by
      have hsq : (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) ^ 2 ≤ (6 * (K : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by
        nlinarith [Real.rpow_nonneg hKpos.le ((1 : ℝ) / 6)]
      have hrpow : (6 * (K : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = 36 * (K : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ ((1 : ℝ) / 6)), ← Real.rpow_mul hKpos.le]
        norm_num
      linarith
    have hK43 : (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 3) = (K : ℝ) ^ ((4 : ℝ) / 3) := by
      have h1 : ((4 : ℝ) / 3) = 1 + (1 : ℝ) / 3 := by norm_num
      rw [h1, Real.rpow_add hKpos, Real.rpow_one]
    calc _ ≤ 5 * ∑ q ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 1 K, (Nat.gcd q r : ℝ) / (q : ℝ) := by
          rw [← hsplit_sum]; exact le_trans hle1 hle2
      _ ≤ 5 * ((K : ℝ) * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) ^ 2) := by
          linarith [OMA.P_mo_301887.sum_gcd_div_le K]
      _ ≤ 5 * ((K : ℝ) * (36 * (K : ℝ) ^ ((1 : ℝ) / 3))) := by
          have := mul_le_mul_of_nonneg_left hHsq hKpos.le
          linarith
      _ = 180 * (K : ℝ) ^ ((4 : ℝ) / 3) := by
          rw [← hK43]; ring
  have hreal_le : ν.real {x | (psiSum α K) ^ 2 ≤ (G x - μ) ^ 2} ≤
      180 * (K : ℝ) ^ (α - 1 / 3) := by
    have h1 : (psiSum α K) ^ 2 * ν.real {x | (psiSum α K) ^ 2 ≤ (G x - μ) ^ 2} ≤
        180 * (K : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [hint_eq] at hmarkov
      exact le_trans hmarkov hvar_le
    have hψ2_pos : 0 < (psiSum α K) ^ 2 := sq_pos_of_pos hψ_pos
    have hψ2_ge : (K : ℝ) ^ (2 - 2 * α) ≤ (psiSum α K) ^ 2 := by
      have hr : ((K : ℝ) ^ (1 - α)) ^ 2 = (K : ℝ) ^ (2 - 2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hKpos.le]
        congr 1; ring
      rw [← hr]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hKpos.le _) hψ_ge 2
    have h2 : ν.real {x | (psiSum α K) ^ 2 ≤ (G x - μ) ^ 2} ≤
        180 * (K : ℝ) ^ ((4 : ℝ) / 3) / (psiSum α K) ^ 2 := by
      rwa [le_div_iff₀ hψ2_pos, mul_comm]
    have h3 : 180 * (K : ℝ) ^ ((4 : ℝ) / 3) / (psiSum α K) ^ 2 ≤
        180 * (K : ℝ) ^ ((4 : ℝ) / 3) / (K : ℝ) ^ (2 - 2 * α) := by
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hKpos _) hψ2_ge
    have h4 : 180 * (K : ℝ) ^ ((4 : ℝ) / 3) / (K : ℝ) ^ (2 - 2 * α) =
        180 * (K : ℝ) ^ (2 * α - 2 / 3) := by
      rw [mul_div_assoc, ← Real.rpow_sub hKpos]
      congr 2; ring
    have h5 : (K : ℝ) ^ (2 * α - 2 / 3) ≤ (K : ℝ) ^ (α - 1 / 3) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    linarith
  have hν_ne_top : ν {x | (psiSum α K) ^ 2 ≤ (G x - μ) ^ 2} ≠ ⊤ := by
    have hle : ν {x | (psiSum α K) ^ 2 ≤ (G x - μ) ^ 2} ≤ ν Set.univ :=
      measure_mono (Set.subset_univ _)
    have huniv : ν Set.univ < ⊤ := by
      dsimp only [ν]
      rw [Measure.restrict_apply_univ]
      exact measure_Icc_lt_top
    exact (lt_of_le_of_lt hle huniv).ne
  calc volume A ≤ volume B := hvol_le
    _ = ν {x | (psiSum α K) ^ 2 ≤ (G x - μ) ^ 2} := hB_eq
    _ = ENNReal.ofReal (ν.real {x | (psiSum α K) ^ 2 ≤ (G x - μ) ^ 2}) := by
        rw [Measure.real, ENNReal.ofReal_toReal hν_ne_top]
    _ ≤ ENNReal.ofReal (180 * (K : ℝ) ^ (α - 1 / 3)) := ENNReal.ofReal_le_ofReal hreal_le
