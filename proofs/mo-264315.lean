import OMAStatements.S_mo_264315

open OMA.S_mo_264315

namespace OMA.P_mo_264315

/-- Positive reduced form condition after taking absolute values and normalizing `a ≤ c`. -/
abbrev PosReduced (D a b c : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ c ∧ 1 ≤ b ∧ b ^ 2 + 4 * a * c = D ∧ c - a < b

/-- Number of solutions `x ∈ [0, n)` to `x ^ 2 ≡ D [MOD n]`. -/
def numSqRoots (D n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun x => x ^ 2 ≡ D [MOD n])).card

private lemma posReduced_le_D {D a b c : ℕ} (h : PosReduced D a b c) :
    a ≤ D ∧ b ≤ D ∧ c ≤ D := by
  rcases h with ⟨ha, hac, hb, hEq, _⟩
  have hc1 : 1 ≤ c := ha.trans hac
  have h4ac : 4 * a * c ≤ D := by omega
  have ha_le : a ≤ 4 * a * c := by
    calc a = 1 * a * 1 := by ring
      _ ≤ 4 * a * c := by gcongr; omega
  have hc_le : c ≤ 4 * a * c := by
    calc c = 1 * 1 * c := by ring
      _ ≤ 4 * a * c := by gcongr; omega
  have hb_le : b ≤ b ^ 2 := Nat.le_self_pow (by omega) b
  omega

private lemma mem_reducedForms_iff {d : ℤ} {t : ℤ × ℤ × ℤ} :
    t ∈ reducedForms d → OMA.S_mo_264315.IsReduced d t.1 t.2.1 t.2.2 := by
  classical
  intro ht
  unfold reducedForms at ht
  exact (Finset.mem_filter.mp ht).2

/-- The card of `reducedForms d` is at most 4 times the card of `PosReduced D` triples. -/
lemma reducedForms_card_le (d : ℤ) (hd : 0 < d) :
    let D := d.natAbs
    let S := ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)).filter
      (fun t => PosReduced D t.1 t.2.1 t.2.2)
    (reducedForms d).card ≤ 4 * S.card := by
  intro D S
  have hD_eq : (D : ℤ) = d := Int.natAbs_of_nonneg hd.le
  let f : (ℤ × ℤ × ℤ) → (Bool × Bool × (ℕ × ℕ × ℕ)) := fun t =>
    (decide (0 < t.1), decide (t.1.natAbs ≤ t.2.2.natAbs),
      if t.1.natAbs ≤ t.2.2.natAbs
      then (t.1.natAbs, t.2.1.natAbs, t.2.2.natAbs)
      else (t.2.2.natAbs, t.2.1.natAbs, t.1.natAbs))
  have hle : (reducedForms d).card ≤
      ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ S).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro t ht
      rw [Finset.mem_coe] at ht
      rcases mem_reducedForms_iff ht with ⟨hgcd, hdisc, hac_neg, hab_lt⟩
      have hb_pos : 0 < t.2.1 := lt_of_le_of_lt (abs_nonneg _) hab_lt
      have hb_abs : (t.2.1.natAbs : ℤ) = t.2.1 := Int.natAbs_of_nonneg hb_pos.le
      have ha_ne : t.1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hac_neg
        exact lt_irrefl 0 hac_neg
      have hc_ne : t.2.2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hac_neg
        exact lt_irrefl 0 hac_neg
      have ha_pos1 : 1 ≤ t.1.natAbs := Int.natAbs_pos.mpr ha_ne
      have hc_pos1 : 1 ≤ t.2.2.natAbs := Int.natAbs_pos.mpr hc_ne
      have hb_pos1 : 1 ≤ t.2.1.natAbs := Int.natAbs_pos.mpr hb_pos.ne'
      have h4ac : -(4 * t.1 * t.2.2) = 4 * (t.1.natAbs : ℤ) * (t.2.2.natAbs : ℤ) := by
        have h2 : |t.1 * t.2.2| = -(t.1 * t.2.2) := abs_of_neg hac_neg
        have h3 : (t.1.natAbs : ℤ) * (t.2.2.natAbs : ℤ) = |t.1 * t.2.2| := by
          rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, ← abs_mul]
        linarith only [h2, h3]
      have hEq_int : (t.2.1.natAbs : ℤ) ^ 2 + 4 * (t.1.natAbs : ℤ) * (t.2.2.natAbs : ℤ) = (D : ℤ) := by
        rw [hb_abs, hD_eq]
        linarith only [hdisc, h4ac]
      have hEq_nat : t.2.1.natAbs ^ 2 + 4 * t.1.natAbs * t.2.2.natAbs = D := by
        exact_mod_cast hEq_int
      have hab_abs : |(t.1.natAbs : ℤ) - (t.2.2.natAbs : ℤ)| < (t.2.1.natAbs : ℤ) := by
        rw [hb_abs]
        rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
        · have hc_pos : 0 < t.2.2 := by nlinarith only [ha_neg, hac_neg]
          have ha_e : (t.1.natAbs : ℤ) = -t.1 := Int.ofNat_natAbs_of_nonpos ha_neg.le
          have hc_e : (t.2.2.natAbs : ℤ) = t.2.2 := Int.natAbs_of_nonneg hc_pos.le
          rw [ha_e, hc_e, abs_sub_comm]
          simpa [sub_eq_add_neg, add_comm] using hab_lt
        · have hc_neg : t.2.2 < 0 := by nlinarith only [ha_pos, hac_neg]
          have ha_e : (t.1.natAbs : ℤ) = t.1 := Int.natAbs_of_nonneg ha_pos.le
          have hc_e : (t.2.2.natAbs : ℤ) = -t.2.2 := Int.ofNat_natAbs_of_nonpos hc_neg.le
          rw [ha_e, hc_e]
          simpa [sub_neg_eq_add] using hab_lt
      have hdiff1 : t.2.2.natAbs - t.1.natAbs < t.2.1.natAbs := by
        have := (abs_lt.mp hab_abs).1
        omega
      have hdiff2 : t.1.natAbs - t.2.2.natAbs < t.2.1.natAbs := by
        have := (abs_lt.mp hab_abs).2
        omega
      have hPos : PosReduced D (f t).2.2.1 (f t).2.2.2.1 (f t).2.2.2.2 := by
        dsimp only [f]
        split_ifs with hle_ac
        · refine ⟨ha_pos1, hle_ac, hb_pos1, hEq_nat, hdiff1⟩
        · refine ⟨hc_pos1, le_of_not_ge hle_ac, hb_pos1, ?_, hdiff2⟩
          linarith only [hEq_nat]
      have hbd := posReduced_le_D hPos
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, S,
        Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hPos.1, hbd.1⟩, ⟨hPos.2.2.1, hbd.2.1⟩, ⟨hPos.1.trans hPos.2.1, hbd.2.2⟩⟩, hPos⟩
    · intro t₁ ht₁ t₂ ht₂ hfeq
      rw [Finset.mem_coe] at ht₁ ht₂
      rcases mem_reducedForms_iff ht₁ with ⟨_, _, hac₁, hab₁⟩
      rcases mem_reducedForms_iff ht₂ with ⟨_, _, hac₂, hab₂⟩
      have hb₁_pos : 0 < t₁.2.1 := lt_of_le_of_lt (abs_nonneg _) hab₁
      have hb₂_pos : 0 < t₂.2.1 := lt_of_le_of_lt (abs_nonneg _) hab₂
      have hsign : decide (0 < t₁.1) = decide (0 < t₂.1) := congrArg Prod.fst hfeq
      have hflip : decide (t₁.1.natAbs ≤ t₁.2.2.natAbs) = decide (t₂.1.natAbs ≤ t₂.2.2.natAbs) :=
        congrArg (fun x => x.2.1) hfeq
      have htrip : (f t₁).2.2 = (f t₂).2.2 := congrArg (fun x => x.2.2) hfeq
      have hb_eq : t₁.2.1 = t₂.2.1 := by
        have hbabs : t₁.2.1.natAbs = t₂.2.1.natAbs := by
          dsimp only [f] at htrip
          split_ifs at htrip with h1 h2 <;> exact congrArg (fun x => x.2.1) htrip
        rw [← Int.natAbs_of_nonneg hb₁_pos.le, ← Int.natAbs_of_nonneg hb₂_pos.le, hbabs]
      have ha_abs_eq : t₁.1.natAbs = t₂.1.natAbs ∧ t₁.2.2.natAbs = t₂.2.2.natAbs := by
        dsimp only [f] at htrip
        by_cases h1 : t₁.1.natAbs ≤ t₁.2.2.natAbs
        · have h2 : t₂.1.natAbs ≤ t₂.2.2.natAbs := by simpa [h1] using hflip
          simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at htrip
          exact ⟨htrip.1, htrip.2.2⟩
        · have h2 : ¬ (t₂.1.natAbs ≤ t₂.2.2.natAbs) := by simpa [h1] using hflip
          simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at htrip
          exact ⟨htrip.2.2, htrip.1⟩
      have ha_ne₁ : t₁.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hac₁; exact lt_irrefl 0 hac₁
      have ha_ne₂ : t₂.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hac₂; exact lt_irrefl 0 hac₂
      have ha_eq : t₁.1 = t₂.1 := by
        by_cases hpos : 0 < t₁.1
        · have hpos2 : 0 < t₂.1 := by simpa [hpos] using hsign
          rw [← Int.natAbs_of_nonneg hpos.le, ← Int.natAbs_of_nonneg hpos2.le, ha_abs_eq.1]
        · have hneg1 : t₁.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha_ne₁
          have hpos2 : ¬ 0 < t₂.1 := by simpa [hpos] using hsign
          have hneg2 : t₂.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos2) ha_ne₂
          have e1 := Int.ofNat_natAbs_of_nonpos hneg1.le
          have e2 := Int.ofNat_natAbs_of_nonpos hneg2.le
          have hcast : (t₁.1.natAbs : ℤ) = (t₂.1.natAbs : ℤ) := congrArg Nat.cast ha_abs_eq.1
          linarith only [e1, e2, hcast]
      have hc_eq : t₁.2.2 = t₂.2.2 := by
        by_cases hpos : 0 < t₁.1
        · have hpos2 : 0 < t₂.1 := by simpa [hpos] using hsign
          have hc1 : t₁.2.2 < 0 := by nlinarith only [hpos, hac₁]
          have hc2 : t₂.2.2 < 0 := by nlinarith only [hpos2, hac₂]
          have e1 := Int.ofNat_natAbs_of_nonpos hc1.le
          have e2 := Int.ofNat_natAbs_of_nonpos hc2.le
          have hcast : (t₁.2.2.natAbs : ℤ) = (t₂.2.2.natAbs : ℤ) := congrArg Nat.cast ha_abs_eq.2
          linarith only [e1, e2, hcast]
        · have hneg1 : t₁.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha_ne₁
          have hpos2 : ¬ 0 < t₂.1 := by simpa [hpos] using hsign
          have hneg2 : t₂.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos2) ha_ne₂
          have hc1 : 0 < t₁.2.2 := by nlinarith only [hneg1, hac₁]
          have hc2 : 0 < t₂.2.2 := by nlinarith only [hneg2, hac₂]
          rw [← Int.natAbs_of_nonneg hc1.le, ← Int.natAbs_of_nonneg hc2.le, ha_abs_eq.2]
      exact Prod.ext ha_eq (Prod.ext hb_eq hc_eq)
  calc (reducedForms d).card
      ≤ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ S).card := hle
    _ = 4 * S.card := by simp [Finset.card_product]; ring

/-- Bound the count of `PosReduced D` triples by `∑ n ∈ Icc 1 (2 * √D), numSqRoots D n`. -/
lemma posReduced_card_le_sum (D : ℕ) :
    let S := ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)).filter
      (fun t => PosReduced D t.1 t.2.1 t.2.2)
    S.card ≤ ∑ n ∈ Finset.Icc 1 (2 * Nat.sqrt D), numSqRoots D n := by
  intro S
  let X := Nat.sqrt D / 2
  have hS_le : S.card ≤ ∑ a ∈ Finset.Icc 1 X, numSqRoots D (4 * a) := by
    let T := (Finset.Icc 1 X).sigma
      (fun a => (Finset.range (4 * a)).filter (fun x => x ^ 2 ≡ D [MOD 4 * a]))
    have hT_card : T.card = ∑ a ∈ Finset.Icc 1 X, numSqRoots D (4 * a) := by
      simp [T, numSqRoots, Finset.card_sigma]
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun t => ⟨t.1, t.2.1 % (4 * t.1)⟩) ?_ ?_
    · intro t ht
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      rcases ht with ⟨_, ha, hac, hb, hEq, _⟩
      have h4a2 : (2 * t.1) ^ 2 < D := by
        have h1 : 4 * t.1 * t.1 ≤ 4 * t.1 * t.2.2 := Nat.mul_le_mul_left (4 * t.1) hac
        have h2 : 0 < t.2.1 ^ 2 := Nat.pow_pos hb
        nlinarith
      have h2a_le : 2 * t.1 ≤ Nat.sqrt D := Nat.le_sqrt.mpr (by nlinarith)
      have haX : t.1 ≤ X := by omega
      have h4a_pos : 0 < 4 * t.1 := by omega
      simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_range]
      refine ⟨⟨ha, haX⟩, Nat.mod_lt _ h4a_pos, ?_⟩
      change (t.2.1 % (4 * t.1)) ^ 2 ≡ D [MOD 4 * t.1]
      calc (t.2.1 % (4 * t.1)) ^ 2 ≡ t.2.1 ^ 2 [MOD 4 * t.1] :=
            (Nat.mod_modEq t.2.1 (4 * t.1)).pow 2
        _ ≡ D [MOD 4 * t.1] := by
            rw [← hEq, Nat.ModEq]
            exact (Nat.add_mul_mod_self_left (t.2.1 ^ 2) (4 * t.1) t.2.2).symm
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht₁ ht₂
      rcases ht₁ with ⟨_, ha₁, hac₁, hb₁, hEq₁, hdiff₁⟩
      rcases ht₂ with ⟨_, ha₂, hac₂, hb₂, hEq₂, hdiff₂⟩
      have ha_eq : t₁.1 = t₂.1 := congrArg Sigma.fst heq
      have hmod_eq : t₁.2.1 % (4 * t₁.1) = t₂.2.1 % (4 * t₁.1) := by
        have := congrArg (fun p : Sigma (fun _ : ℕ => ℕ) => p.2) heq
        dsimp only at this
        rwa [← ha_eq] at this
      have hpos_b_lt : ∀ {b₁ c₁ b₂ c₂ : ℕ}, PosReduced D t₁.1 b₁ c₁ → PosReduced D t₁.1 b₂ c₂ →
          b₁ < b₂ → b₁ % (4 * t₁.1) = b₂ % (4 * t₁.1) → False := by
        intro b₁ c₁ b₂ c₂ h1 h2 hlt hmod
        have hdvd : 4 * t₁.1 ∣ b₂ - b₁ := (Nat.modEq_iff_dvd' hlt.le).mp hmod
        rcases hdvd with ⟨q, hq⟩
        have hq_pos : 1 ≤ q := by
          by_contra hq0
          have hq' : q = 0 := by omega
          rw [hq', mul_zero] at hq
          omega
        have hb2_ge : b₁ + 2 * t₁.1 ≤ b₂ := by
          have : 4 * t₁.1 ≤ b₂ - b₁ := by
            rw [hq]
            exact Nat.le_mul_of_pos_right _ hq_pos
          omega
        have hc_lt : c₁ < t₁.1 + b₁ := by
          have := h1.2.2.2.2
          omega
        have h4_lt : 4 * t₁.1 * c₁ < 4 * t₁.1 * (t₁.1 + b₁) :=
          Nat.mul_lt_mul_of_pos_left hc_lt (by omega)
        have hD_lt : D < (b₁ + 2 * t₁.1) ^ 2 := by
          have hsq_id : b₁ ^ 2 + 4 * t₁.1 * (t₁.1 + b₁) = (b₁ + 2 * t₁.1) ^ 2 := by ring
          have hEq := h1.2.2.2.1
          omega
        have h_ge : (b₁ + 2 * t₁.1) ^ 2 ≤ b₂ ^ 2 := Nat.pow_le_pow_left hb2_ge 2
        have hb2_sq_lt : b₂ ^ 2 < D := by
          have h4_pos : 0 < 4 * t₁.1 * c₂ :=
            Nat.mul_pos (Nat.mul_pos (by omega) h2.1) (h2.1.trans h2.2.1)
          have hEq := h2.2.2.2.1
          omega
        omega
      have hb_eq : t₁.2.1 = t₂.2.1 := by
        have h1 : PosReduced D t₁.1 t₁.2.1 t₁.2.2 := ⟨ha₁, hac₁, hb₁, hEq₁, hdiff₁⟩
        have h2 : PosReduced D t₁.1 t₂.2.1 t₂.2.2 := by
          rw [ha_eq]
          exact ⟨ha₂, hac₂, hb₂, hEq₂, hdiff₂⟩
        rcases lt_trichotomy t₁.2.1 t₂.2.1 with hlt | heq_b | hgt
        · exact absurd (hpos_b_lt h1 h2 hlt hmod_eq) id
        · exact heq_b
        · exact absurd (hpos_b_lt h2 h1 hgt hmod_eq.symm) id
      have hc_eq : t₁.2.2 = t₂.2.2 := by
        rw [← ha_eq] at hEq₂
        rw [hb_eq] at hEq₁
        have h1 : 4 * t₁.1 * t₁.2.2 = 4 * t₁.1 * t₂.2.2 :=
          Nat.add_left_cancel (hEq₁.trans hEq₂.symm)
        exact Nat.mul_left_cancel (by omega) h1
      exact Prod.ext ha_eq (Prod.ext hb_eq hc_eq)
  refine hS_le.trans ?_
  calc ∑ a ∈ Finset.Icc 1 X, numSqRoots D (4 * a)
      = ∑ n ∈ (Finset.Icc 1 X).image (4 * ·), numSqRoots D n := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        exact Nat.mul_left_cancel (by omega) hxy
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 * Nat.sqrt D), numSqRoots D n := by
        refine Finset.sum_le_sum_of_subset ?_
        intro n hn
        simp only [Finset.mem_image, Finset.mem_Icc] at hn ⊢
        rcases hn with ⟨a, ⟨ha1, haX⟩, rfl⟩
        have h4a : 4 * a ≤ 2 * Nat.sqrt D := by
          have : 2 * a ≤ Nat.sqrt D := by omega
          omega
        exact ⟨by omega, h4a⟩

/-- `numSqRoots D` is multiplicative on coprime arguments. -/
lemma numSqRoots_coprime (D x y : ℕ) (hxy : x.Coprime y) :
    numSqRoots D (x * y) = numSqRoots D x * numSqRoots D y := by
  by_cases hx : x = 0
  · subst hx; simp [numSqRoots]
  by_cases hy : y = 0
  · subst hy; simp [numSqRoots]
  haveI : NeZero x := ⟨hx⟩
  haveI : NeZero y := ⟨hy⟩
  haveI : NeZero (x * y) := ⟨mul_ne_zero hx hy⟩
  have hcard_eq : ∀ (n : ℕ) [NeZero n],
      numSqRoots D n = ((Finset.univ : Finset (ZMod n)).filter (fun z => z ^ 2 = (D : ZMod n))).card := by
    intro n _
    unfold numSqRoots
    refine Finset.card_bij (fun r _ => (r : ZMod n)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      exact hr.2
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      rw [ZMod.natCast_eq_natCast_iff'] at h
      rwa [Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt z, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val]
      exact hz
  rw [hcard_eq (x * y), hcard_eq x, hcard_eq y, ← Finset.card_product]
  let e := ZMod.chineseRemainder hxy
  refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : (e z).1 ^ 2 = (D : ZMod x) := by
      have := congrArg Prod.fst (congrArg e hz)
      simpa [map_pow, map_natCast] using this
    have h2 : (e z).2 ^ 2 = (D : ZMod y) := by
      have := congrArg Prod.snd (congrArg e hz)
      simpa [map_pow, map_natCast] using this
    exact ⟨h1, h2⟩
  · intro z₁ _ z₂ _ h
    exact e.injective h
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_pow, e.apply_symm_apply, map_natCast]
    ext
    · simpa using hp.1
    · simpa using hp.2

lemma numSqRoots_one (D : ℕ) : numSqRoots D 1 = 1 := by
  simp [numSqRoots, Nat.ModEq, Nat.mod_one]

/-- Helper: `p ^ k ∣ x ^ 2 ↔ p ^ ((k + 1) / 2) ∣ x` for prime `p`. -/
private lemma prime_pow_dvd_sq_iff {p k x : ℕ} (hp : p.Prime) :
    p ^ k ∣ x ^ 2 ↔ p ^ ((k + 1) / 2) ∣ x := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [hp.pow_dvd_iff_le_factorization hx2, hp.pow_dvd_iff_le_factorization hx,
    Nat.factorization_pow]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  omega

/-- Helper: if `¬ p ∣ D₀` and `p ≠ 2`, then `numSqRoots D₀ (p ^ m) ≤ 2` for `m ≥ 1`. -/
private lemma numSqRoots_prime_pow_odd_coprime {p D₀ m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hD₀ : ¬ p ∣ D₀) (hm : 1 ≤ m) : numSqRoots D₀ (p ^ m) ≤ 2 := by
  set S := (Finset.range (p ^ m)).filter (fun z => z ^ 2 ≡ D₀ [MOD p ^ m])
  change S.card ≤ 2
  by_cases hne : S.Nonempty
  · rcases hne with ⟨z₀, hz₀⟩
    have hz₀_mem := Finset.mem_filter.mp hz₀
    have hz₀_lt : z₀ < p ^ m := Finset.mem_range.mp hz₀_mem.1
    have hz₀_mod : z₀ ^ 2 ≡ D₀ [MOD p ^ m] := hz₀_mem.2
    have hz₀_ndvd : ¬ p ∣ z₀ := by
      intro hd
      have hp_dvd_pm : p ∣ p ^ m := dvd_pow_self p (by omega)
      have hmod : z₀ ^ 2 ≡ D₀ [MOD p] := hz₀_mod.of_dvd hp_dvd_pm
      have hp_dvd_z02 : p ∣ z₀ ^ 2 := dvd_trans hd (dvd_pow_self z₀ (by omega))
      exact hD₀ (Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hp_dvd_z02))
    have h2z₀_ndvd : ¬ p ∣ 2 * z₀ := by
      intro h
      rcases hp.dvd_mul.mp h with h2 | hz
      · have hle := Nat.le_of_dvd (by omega) h2
        have hp2_le := hp.two_le
        omega
      · exact hz₀_ndvd hz
    have hsub : S ⊆ {z₀, p ^ m - z₀} := by
      intro z hz
      have hz_mem := Finset.mem_filter.mp hz
      have hz_lt : z < p ^ m := Finset.mem_range.mp hz_mem.1
      have hz_mod : z ^ 2 ≡ D₀ [MOD p ^ m] := hz_mem.2
      have hsq : ((z : ℤ) - z₀) * ((z : ℤ) + z₀) = (z : ℤ) ^ 2 - (z₀ : ℤ) ^ 2 := by ring
      have hdvd_mul : (p ^ m : ℤ) ∣ ((z : ℤ) - z₀) * ((z : ℤ) + z₀) := by
        rw [hsq]
        have h1 : (z : ℤ) ^ 2 ≡ (D₀ : ℤ) [ZMOD (p ^ m : ℤ)] := by exact_mod_cast hz_mod
        have h2 : (z₀ : ℤ) ^ 2 ≡ (D₀ : ℤ) [ZMOD (p ^ m : ℤ)] := by exact_mod_cast hz₀_mod
        exact Int.ModEq.dvd (h2.trans h1.symm)
      have hnot_both : ¬ p ∣ ((z : ℤ) - z₀).natAbs ∨ ¬ p ∣ ((z : ℤ) + z₀).natAbs := by
        by_contra hboth
        push_neg at hboth
        have h1 : (p : ℤ) ∣ (z : ℤ) - z₀ := Int.natCast_dvd.mpr hboth.1
        have h2 : (p : ℤ) ∣ (z : ℤ) + z₀ := Int.natCast_dvd.mpr hboth.2
        have h3 : (p : ℤ) ∣ ((z : ℤ) + z₀) - ((z : ℤ) - z₀) := dvd_sub h2 h1
        have h4 : ((z : ℤ) + z₀) - ((z : ℤ) - z₀) = ((2 * z₀ : ℕ) : ℤ) := by push_cast; ring
        rw [h4, Int.natCast_dvd_natCast] at h3
        exact h2z₀_ndvd h3
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hnot_both with hna | hnb
      · have hcop : IsCoprime (p ^ m : ℤ) ((z : ℤ) - z₀) := by
          rw [Int.isCoprime_iff_nat_coprime]
          simpa using (hp.coprime_iff_not_dvd.mpr hna).pow_left m
        have hdvd_add : (p ^ m : ℤ) ∣ (z : ℤ) + z₀ :=
          hcop.dvd_of_dvd_mul_left hdvd_mul
        have hz0_pos : 0 < z₀ := Nat.pos_of_ne_zero (fun h0 => hz₀_ndvd (h0 ▸ dvd_zero p))
        rcases hdvd_add with ⟨q, hq⟩
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
        have hpm_pos : (0 : ℤ) < p ^ m := by positivity
        have hq1 : q = 1 := by nlinarith
        have hsum : z + z₀ = p ^ m := by
          exact_mod_cast (by rw [hq, hq1, mul_one] : (z : ℤ) + z₀ = (p ^ m : ℤ))
        right
        omega
      · have hcop : IsCoprime (p ^ m : ℤ) ((z : ℤ) + z₀) := by
          rw [Int.isCoprime_iff_nat_coprime]
          simpa using (hp.coprime_iff_not_dvd.mpr hnb).pow_left m
        have hdvd_sub : (p ^ m : ℤ) ∣ (z : ℤ) - z₀ :=
          hcop.dvd_of_dvd_mul_right hdvd_mul
        rcases hdvd_sub with ⟨q, hq⟩
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
        have hpm_pos : (0 : ℤ) < p ^ m := by positivity
        have hq0 : q = 0 := by nlinarith
        have hdiff : (z : ℤ) - z₀ = 0 := by rw [hq, hq0, mul_zero]
        left
        omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Helper: if `¬ 2 ∣ D₀`, then `numSqRoots D₀ (2 ^ m) ≤ 4` for `m ≥ 1`. -/
private lemma numSqRoots_two_pow_odd_coprime {D₀ m : ℕ} (hD₀ : ¬ 2 ∣ D₀) (hm : 1 ≤ m) :
    numSqRoots D₀ (2 ^ m) ≤ 4 := by
  set S := (Finset.range (2 ^ m)).filter (fun z => z ^ 2 ≡ D₀ [MOD 2 ^ m])
  change S.card ≤ 4
  by_cases hm1 : m = 1
  · subst hm1
    calc S.card ≤ (Finset.range (2 ^ 1)).card := Finset.card_filter_le _ _
      _ = 2 := by simp
      _ ≤ 4 := by omega
  have hm2 : 2 ≤ m := by omega
  by_cases hne : S.Nonempty
  · rcases hne with ⟨z₀, hz₀⟩
    have hz₀_mem := Finset.mem_filter.mp hz₀
    have hz₀_lt : z₀ < 2 ^ m := Finset.mem_range.mp hz₀_mem.1
    have hz₀_mod : z₀ ^ 2 ≡ D₀ [MOD 2 ^ m] := hz₀_mem.2
    have hz₀_odd : ¬ 2 ∣ z₀ := by
      intro hd
      have h2_dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
      have hmod : z₀ ^ 2 ≡ D₀ [MOD 2] := hz₀_mod.of_dvd h2_dvd
      have h2_z02 : 2 ∣ z₀ ^ 2 := dvd_trans hd (dvd_pow_self z₀ (by omega))
      exact hD₀ (Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd h2_z02))
    have h4_ndvd : ¬ 4 ∣ 2 * z₀ := by omega
    have h_either : ∀ z ∈ S, 2 ^ (m - 1) ∣ ((z : ℤ) - z₀).natAbs ∨
        2 ^ (m - 1) ∣ ((z : ℤ) + z₀).natAbs := by
      intro z hz
      have hz_mod := (Finset.mem_filter.mp hz).2
      have hsq : ((z : ℤ) - z₀) * ((z : ℤ) + z₀) = (z : ℤ) ^ 2 - (z₀ : ℤ) ^ 2 := by ring
      have hdvd_mul : 2 ^ m ∣ ((z : ℤ) - z₀).natAbs * ((z : ℤ) + z₀).natAbs := by
        rw [← Int.natAbs_mul, hsq, ← Int.natCast_dvd]
        have h1 : (z : ℤ) ^ 2 ≡ (D₀ : ℤ) [ZMOD (2 ^ m : ℤ)] := by exact_mod_cast hz_mod
        have h2 : (z₀ : ℤ) ^ 2 ≡ (D₀ : ℤ) [ZMOD (2 ^ m : ℤ)] := by exact_mod_cast hz₀_mod
        exact Int.ModEq.dvd (h2.trans h1.symm)
      have hnot4_both : ¬ 4 ∣ ((z : ℤ) - z₀).natAbs ∨ ¬ 4 ∣ ((z : ℤ) + z₀).natAbs := by
        by_contra hboth
        push_neg at hboth
        have h1 : (4 : ℤ) ∣ (z : ℤ) - z₀ := Int.natCast_dvd.mpr hboth.1
        have h2 : (4 : ℤ) ∣ (z : ℤ) + z₀ := Int.natCast_dvd.mpr hboth.2
        have h3 : (4 : ℤ) ∣ ((z : ℤ) + z₀) - ((z : ℤ) - z₀) := dvd_sub h2 h1
        have h4 : ((z : ℤ) + z₀) - ((z : ℤ) - z₀) = ((2 * z₀ : ℕ) : ℤ) := by push_cast; ring
        rw [h4] at h3
        exact h4_ndvd (by exact_mod_cast h3)
      have h_pow_helper : ∀ A B : ℕ, 2 ^ m ∣ A * B → ¬ 4 ∣ A → 2 ^ (m - 1) ∣ B := by
        intro A B hAB hA4
        by_cases hB0 : B = 0
        · subst hB0; exact dvd_zero _
        have hA0 : A ≠ 0 := fun h => hA4 (h ▸ dvd_zero 4)
        have hA_fac : A.factorization 2 ≤ 1 := by
          by_contra hge
          have h2le : 2 ≤ A.factorization 2 := by omega
          have h4_eq : (4 : ℕ) = 2 ^ 2 := by norm_num
          rw [h4_eq] at hA4
          exact hA4 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hA0).mpr h2le)
        have hm_le := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
          (mul_ne_zero hA0 hB0)).mp hAB
        rw [Nat.factorization_mul hA0 hB0, Finsupp.add_apply] at hm_le
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hB0).mpr (by omega)
      rcases hnot4_both with hna | hnb
      · right; exact h_pow_helper _ _ hdvd_mul hna
      · left; exact h_pow_helper _ _ (by rwa [mul_comm]) hnb
    let r₀ := z₀ % 2 ^ (m - 1)
    let r₁ := (2 ^ (m - 1) - r₀) % 2 ^ (m - 1)
    let f : ℕ → Bool × Fin 2 := fun z =>
      (decide (z % 2 ^ (m - 1) = r₀), ⟨(z / 2 ^ (m - 1)) % 2, Nat.mod_lt _ (by omega)⟩)
    have hcard_le : S.card ≤ (Finset.univ : Finset (Bool × Fin 2)).card := by
      refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
      intro z₁ hz₁ z₂ hz₂ hfeq
      have hz₁_lt : z₁ < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hz₁).1
      have hz₂_lt : z₂ < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hz₂).1
      have hdiv_pos : 0 < 2 ^ (m - 1) := by positivity
      have h2m_eq : 2 ^ m = 2 ^ (m - 1) * 2 := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      have hq₁ : z₁ / 2 ^ (m - 1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
      have hq₂ : z₂ / 2 ^ (m - 1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
      have hq_eq : z₁ / 2 ^ (m - 1) = z₂ / 2 ^ (m - 1) := by
        have := congrArg (fun p : Bool × Fin 2 => p.2.1) hfeq
        dsimp only [f] at this
        rwa [Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] at this
      have hbool_eq : decide (z₁ % 2 ^ (m - 1) = r₀) = decide (z₂ % 2 ^ (m - 1) = r₀) :=
        congrArg Prod.fst hfeq
      have hrem_mem : ∀ z ∈ S, z % 2 ^ (m - 1) = r₀ ∨ z % 2 ^ (m - 1) = r₁ := by
        intro z hz
        rcases h_either z hz with hsub | hadd
        · left
          have h1 : (2 ^ (m - 1) : ℤ) ∣ (z : ℤ) - z₀ := Int.natCast_dvd.mpr hsub
          have h2 : (z : ℤ) ≡ (z₀ : ℤ) [ZMOD (2 ^ (m - 1) : ℤ)] :=
            (Int.modEq_iff_dvd.mpr h1).symm
          exact Int.natCast_modEq_iff.mp h2
        · right
          have h1 : (2 ^ (m - 1) : ℤ) ∣ (z : ℤ) + z₀ := Int.natCast_dvd.mpr hadd
          have hz_add : (z + z₀) % 2 ^ (m - 1) = 0 := by
            rw [← Nat.dvd_iff_mod_eq_zero]
            exact_mod_cast h1
          have hsum_mod : (z % 2 ^ (m - 1) + r₀) % 2 ^ (m - 1) = 0 := by
            calc (z % 2 ^ (m - 1) + r₀) % 2 ^ (m - 1)
                = (z + z₀) % 2 ^ (m - 1) := by dsimp [r₀]; simp [Nat.add_mod]
              _ = 0 := hz_add
          have hr0_lt : r₀ < 2 ^ (m - 1) := Nat.mod_lt z₀ hdiv_pos
          have hz_lt_m : z % 2 ^ (m - 1) < 2 ^ (m - 1) := Nat.mod_lt z hdiv_pos
          by_cases hr0 : r₀ = 0
          · have hzm : z % 2 ^ (m - 1) = 0 := by
              rw [hr0, add_zero, Nat.mod_mod] at hsum_mod
              exact hsum_mod
            simp [hr0, hzm, r₁]
          · have hdvd_sum : 2 ^ (m - 1) ∣ z % 2 ^ (m - 1) + r₀ := Nat.dvd_of_mod_eq_zero hsum_mod
            rcases hdvd_sum with ⟨q, hq⟩
            have hq1 : q = 1 := by
              have hlt2 : z % 2 ^ (m - 1) + r₀ < 2 ^ (m - 1) * 2 := by omega
              have hpos : 0 < z % 2 ^ (m - 1) + r₀ := by omega
              nlinarith
            have hsum_eq : z % 2 ^ (m - 1) + r₀ = 2 ^ (m - 1) := by rw [hq, hq1, mul_one]
            have hlt_sub : 2 ^ (m - 1) - r₀ < 2 ^ (m - 1) := Nat.sub_lt hdiv_pos (Nat.pos_of_ne_zero hr0)
            have : z % 2 ^ (m - 1) = 2 ^ (m - 1) - r₀ := by omega
            rw [this]
            exact (Nat.mod_eq_of_lt hlt_sub).symm
      have hrem_eq : z₁ % 2 ^ (m - 1) = z₂ % 2 ^ (m - 1) := by
        rcases hrem_mem z₁ hz₁ with h1 | h1
        · have h2 : z₂ % 2 ^ (m - 1) = r₀ := by simpa [h1] using hbool_eq
          rw [h1, h2]
        · by_cases heq_r : r₁ = r₀
          · have h1' : z₁ % 2 ^ (m - 1) = r₀ := h1.trans heq_r
            have h2 : z₂ % 2 ^ (m - 1) = r₀ := by simpa [h1'] using hbool_eq
            rw [h1', h2]
          · have h1' : ¬ (z₁ % 2 ^ (m - 1) = r₀) := by rw [h1]; exact heq_r
            have h2' : ¬ (z₂ % 2 ^ (m - 1) = r₀) := by simpa [h1'] using hbool_eq
            rcases hrem_mem z₂ hz₂ with h2 | h2
            · exact absurd h2 h2'
            · rw [h1, h2]
      calc z₁ = z₁ % 2 ^ (m - 1) + 2 ^ (m - 1) * (z₁ / 2 ^ (m - 1)) := (Nat.mod_add_div z₁ _).symm
        _ = z₂ % 2 ^ (m - 1) + 2 ^ (m - 1) * (z₂ / 2 ^ (m - 1)) := by rw [hrem_eq, hq_eq]
        _ = z₂ := Nat.mod_add_div z₂ _
    simpa using hcard_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Prime power bound for `numSqRoots D (p ^ k)`. -/
lemma numSqRoots_prime_pow_le {D p k : ℕ} (hD : 0 < D) (hp : p.Prime) (hk : 1 ≤ k) :
    let v := D.factorization p
    numSqRoots D (p ^ k) ≤
      if k ≤ v then p ^ (k / 2)
      else if v % 2 = 1 then 0
      else (if p = 2 then 4 else 2) * p ^ (v / 2) := by
  intro v
  split_ifs with hkv hv_odd hp2
  · -- Case 1: k ≤ v
    have hpk_dvd_D : p ^ k ∣ D :=
      (hp.pow_dvd_iff_le_factorization hD.ne').mpr hkv
    have hD_mod : D ≡ 0 [MOD p ^ k] := Nat.modEq_zero_iff_dvd.mpr hpk_dvd_D
    have heq_set : (Finset.range (p ^ k)).filter (fun x => x ^ 2 ≡ D [MOD p ^ k]) =
        (Finset.range (p ^ k)).filter (fun x => p ^ ((k + 1) / 2) ∣ x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro _
      rw [← prime_pow_dvd_sq_iff hp, ← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h => h.trans hD_mod, fun h => h.trans hD_mod.symm⟩
    unfold numSqRoots
    rw [heq_set]
    let a := (k + 1) / 2
    let b := k / 2
    have hab : a + b = k := by omega
    have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
    have hcard : ((Finset.range (p ^ k)).filter (fun x => p ^ a ∣ x)).card =
        (Finset.range (p ^ b)).card := by
      refine Finset.card_bij (fun x _ => x / p ^ a) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
        simp only [Finset.mem_range]
        have hlt : x < p ^ a * p ^ b := by rw [← pow_add, hab]; exact hx.1
        exact Nat.div_lt_of_lt_mul hlt
      · intro x₁ hx₁ x₂ hx₂ hdiv
        simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
        have h1 := Nat.mul_div_cancel' hx₁.2
        have h2 := Nat.mul_div_cancel' hx₂.2
        rw [← h1, ← h2, hdiv]
      · intro q hq
        simp only [Finset.mem_range] at hq
        refine ⟨p ^ a * q, ?_, Nat.mul_div_cancel_left q hpa_pos⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right _ _⟩
        rw [← hab, pow_add]
        exact Nat.mul_lt_mul_of_pos_left hq hpa_pos
    rw [hcard, Finset.card_range]
  · -- Case 2: v < k and v % 2 = 1
    unfold numSqRoots
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hmod
    have hvk : v + 1 ≤ k := by omega
    have hp_v1_dvd : p ^ (v + 1) ∣ p ^ k := Nat.pow_dvd_pow p hvk
    have hmod_v1 : x ^ 2 ≡ D [MOD p ^ (v + 1)] := hmod.of_dvd hp_v1_dvd
    have hp_v_dvd : p ^ v ∣ D := (hp.pow_dvd_iff_le_factorization hD.ne').mpr (le_refl v)
    have hmod_v : x ^ 2 ≡ D [MOD p ^ v] := hmod_v1.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ v))
    have hpv_x2 : p ^ v ∣ x ^ 2 :=
      Nat.modEq_zero_iff_dvd.mp (hmod_v.trans (Nat.modEq_zero_iff_dvd.mpr hp_v_dvd))
    have hp_x : p ^ ((v + 1) / 2) ∣ x := (prime_pow_dvd_sq_iff hp).mp hpv_x2
    have hpv1_x2 : p ^ (v + 1) ∣ x ^ 2 := by
      rw [prime_pow_dvd_sq_iff hp]
      rwa [show (v + 1 + 1) / 2 = (v + 1) / 2 by omega]
    have hpv1_D : p ^ (v + 1) ∣ D :=
      Nat.modEq_zero_iff_dvd.mp (hmod_v1.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpv1_x2))
    have hle := (hp.pow_dvd_iff_le_factorization hD.ne').mp hpv1_D
    omega
  · -- Case 3a: v < k, v % 2 = 0, p = 2
    subst hp2
    have hvk : v < k := Nat.lt_of_not_ge hkv
    have hv_even : v % 2 = 0 := by omega
    let j := v / 2
    have hv_eq : v = 2 * j := by omega
    let m := k - 2 * j
    have hm : 1 ≤ m := by omega
    have h2v_dvd : 2 ^ (2 * j) ∣ D := by
      rw [← hv_eq]
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hD.ne').mpr (le_refl v)
    let D₀ := D / 2 ^ (2 * j)
    have hD_eq : D = 2 ^ (2 * j) * D₀ := (Nat.mul_div_cancel' h2v_dvd).symm
    have hD₀_ndvd : ¬ 2 ∣ D₀ := by
      intro hd
      have h2v1_dvd : 2 ^ (v + 1) ∣ D := by
        rw [hv_eq, pow_succ]
        rcases hd with ⟨q, hq⟩
        exact ⟨q, by rw [hD_eq, hq]; ring⟩
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hD.ne').mp h2v1_dvd
      omega
    have hcard_le : numSqRoots D (2 ^ k) ≤ numSqRoots D₀ (2 ^ m) * 2 ^ j := by
      unfold numSqRoots
      rw [← Finset.card_range (2 ^ j), ← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun x => ((x / 2 ^ j) % 2 ^ m, (x / 2 ^ j) / 2 ^ m)) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
        have h2j_dvd_2k : 2 ^ (2 * j) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        have hmod_2j : x ^ 2 ≡ D [MOD 2 ^ (2 * j)] := hx.2.of_dvd h2j_dvd_2k
        have h2j_x2 : 2 ^ (2 * j) ∣ x ^ 2 :=
          Nat.modEq_zero_iff_dvd.mp (hmod_2j.trans (Nat.modEq_zero_iff_dvd.mpr h2v_dvd))
        have hj_x : 2 ^ j ∣ x := by
          rw [prime_pow_dvd_sq_iff Nat.prime_two] at h2j_x2
          simpa [show (2 * j + 1) / 2 = j by omega] using h2j_x2
        have hx_eq : x = 2 ^ j * (x / 2 ^ j) := (Nat.mul_div_cancel' hj_x).symm
        have hy_lt : x / 2 ^ j < 2 ^ m * 2 ^ j := by
          have hk_eq : k = j + (m + j) := by omega
          have hx1 := hx.1
          rw [hk_eq, pow_add, pow_add] at hx1
          exact Nat.div_lt_of_lt_mul hx1
        have hmod_m : (x / 2 ^ j) ^ 2 ≡ D₀ [MOD 2 ^ m] := by
          set y := x / 2 ^ j
          have hdvd_z : (2 ^ k : ℤ) ∣ (x : ℤ) ^ 2 - (D : ℤ) :=
            Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hx.2).symm
          have hk_eq2 : k = 2 * j + m := by omega
          rw [hk_eq2, pow_add, hx_eq, hD_eq] at hdvd_z
          change ((2 ^ (2 * j) * 2 ^ m : ℕ) : ℤ) ∣
              ((2 ^ j * y : ℕ) : ℤ) ^ 2 - ((2 ^ (2 * j) * D₀ : ℕ) : ℤ) at hdvd_z
          have hfac : ((2 ^ j * y : ℕ) : ℤ) ^ 2 - ((2 ^ (2 * j) * D₀ : ℕ) : ℤ) =
              (2 : ℤ) ^ (2 * j) * ((y : ℤ) ^ 2 - (D₀ : ℤ)) := by push_cast; ring
          rw [hfac, Nat.cast_mul, Nat.cast_pow] at hdvd_z
          have hdvd_m : ((2 ^ m : ℕ) : ℤ) ∣ (y : ℤ) ^ 2 - (D₀ : ℤ) :=
            Int.dvd_of_mul_dvd_mul_left (by positivity) hdvd_z
          exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd_m).symm)
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨Nat.mod_lt _ (by positivity), ?_⟩, Nat.div_lt_of_lt_mul hy_lt⟩
        calc ((x / 2 ^ j) % 2 ^ m) ^ 2 ≡ (x / 2 ^ j) ^ 2 [MOD 2 ^ m] :=
              (Nat.mod_modEq _ _).pow 2
          _ ≡ D₀ [MOD 2 ^ m] := hmod_m
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
        have hget : ∀ x : ℕ, x ^ 2 ≡ D [MOD 2 ^ k] → 2 ^ j ∣ x := by
          intro x hx
          have hmod_2j : x ^ 2 ≡ D [MOD 2 ^ (2 * j)] :=
            hx.of_dvd (Nat.pow_dvd_pow 2 (by omega))
          have h2j_x2 : 2 ^ (2 * j) ∣ x ^ 2 :=
            Nat.modEq_zero_iff_dvd.mp (hmod_2j.trans (Nat.modEq_zero_iff_dvd.mpr h2v_dvd))
          rw [prime_pow_dvd_sq_iff Nat.prime_two] at h2j_x2
          simpa [show (2 * j + 1) / 2 = j by omega] using h2j_x2
        have hj1 := hget x₁ hx₁.2
        have hj2 := hget x₂ hx₂.2
        have hrem : (x₁ / 2 ^ j) % 2 ^ m = (x₂ / 2 ^ j) % 2 ^ m := congrArg Prod.fst heq
        have hdiv : (x₁ / 2 ^ j) / 2 ^ m = (x₂ / 2 ^ j) / 2 ^ m := congrArg Prod.snd heq
        have hy_eq : x₁ / 2 ^ j = x₂ / 2 ^ j := by
          rw [← Nat.mod_add_div (x₁ / 2 ^ j) (2 ^ m), ← Nat.mod_add_div (x₂ / 2 ^ j) (2 ^ m),
            hrem, hdiv]
        rw [← Nat.mul_div_cancel' hj1, ← Nat.mul_div_cancel' hj2, hy_eq]
    have h4 := numSqRoots_two_pow_odd_coprime hD₀_ndvd hm
    calc numSqRoots D (2 ^ k) ≤ numSqRoots D₀ (2 ^ m) * 2 ^ j := hcard_le
      _ ≤ 4 * 2 ^ j := Nat.mul_le_mul_right _ h4
  · -- Case 3b: v < k, v % 2 = 0, p ≠ 2
    have hvk : v < k := Nat.lt_of_not_ge hkv
    have hv_even : v % 2 = 0 := by omega
    let j := v / 2
    have hv_eq : v = 2 * j := by omega
    let m := k - 2 * j
    have hm : 1 ≤ m := by omega
    have hpv_dvd : p ^ (2 * j) ∣ D := by
      rw [← hv_eq]
      exact (hp.pow_dvd_iff_le_factorization hD.ne').mpr (le_refl v)
    let D₀ := D / p ^ (2 * j)
    have hD_eq : D = p ^ (2 * j) * D₀ := (Nat.mul_div_cancel' hpv_dvd).symm
    have hD₀_ndvd : ¬ p ∣ D₀ := by
      intro hd
      have hpv1_dvd : p ^ (v + 1) ∣ D := by
        rw [hv_eq, pow_succ]
        rcases hd with ⟨q, hq⟩
        exact ⟨q, by rw [hD_eq, hq]; ring⟩
      have hle := (hp.pow_dvd_iff_le_factorization hD.ne').mp hpv1_dvd
      omega
    have hcard_le : numSqRoots D (p ^ k) ≤ numSqRoots D₀ (p ^ m) * p ^ j := by
      unfold numSqRoots
      rw [← Finset.card_range (p ^ j), ← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun x => ((x / p ^ j) % p ^ m, (x / p ^ j) / p ^ m)) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
        have hpj_dvd_pk : p ^ (2 * j) ∣ p ^ k := Nat.pow_dvd_pow p (by omega)
        have hmod_2j : x ^ 2 ≡ D [MOD p ^ (2 * j)] := hx.2.of_dvd hpj_dvd_pk
        have h2j_x2 : p ^ (2 * j) ∣ x ^ 2 :=
          Nat.modEq_zero_iff_dvd.mp (hmod_2j.trans (Nat.modEq_zero_iff_dvd.mpr hpv_dvd))
        have hj_x : p ^ j ∣ x := by
          rw [prime_pow_dvd_sq_iff hp] at h2j_x2
          simpa [show (2 * j + 1) / 2 = j by omega] using h2j_x2
        have hx_eq : x = p ^ j * (x / p ^ j) := (Nat.mul_div_cancel' hj_x).symm
        have hy_lt : x / p ^ j < p ^ m * p ^ j := by
          have hk_eq : k = j + (m + j) := by omega
          have hx1 := hx.1
          rw [hk_eq, pow_add, pow_add] at hx1
          exact Nat.div_lt_of_lt_mul hx1
        have hmod_m : (x / p ^ j) ^ 2 ≡ D₀ [MOD p ^ m] := by
          set y := x / p ^ j
          have hdvd_z : (p ^ k : ℤ) ∣ (x : ℤ) ^ 2 - (D : ℤ) :=
            Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hx.2).symm
          have hk_eq2 : k = 2 * j + m := by omega
          rw [hk_eq2, pow_add, hx_eq, hD_eq] at hdvd_z
          change ((p ^ (2 * j) * p ^ m : ℕ) : ℤ) ∣
              ((p ^ j * y : ℕ) : ℤ) ^ 2 - ((p ^ (2 * j) * D₀ : ℕ) : ℤ) at hdvd_z
          have hfac : ((p ^ j * y : ℕ) : ℤ) ^ 2 - ((p ^ (2 * j) * D₀ : ℕ) : ℤ) =
              (p : ℤ) ^ (2 * j) * ((y : ℤ) ^ 2 - (D₀ : ℤ)) := by push_cast; ring
          rw [hfac, Nat.cast_mul, Nat.cast_pow] at hdvd_z
          have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
          have hdvd_m : ((p ^ m : ℕ) : ℤ) ∣ (y : ℤ) ^ 2 - (D₀ : ℤ) :=
            Int.dvd_of_mul_dvd_mul_left (by positivity) hdvd_z
          exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd_m).symm)
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
        refine ⟨⟨Nat.mod_lt _ hpm_pos, ?_⟩, Nat.div_lt_of_lt_mul hy_lt⟩
        calc ((x / p ^ j) % p ^ m) ^ 2 ≡ (x / p ^ j) ^ 2 [MOD p ^ m] :=
              (Nat.mod_modEq _ _).pow 2
          _ ≡ D₀ [MOD p ^ m] := hmod_m
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
        have hget : ∀ x : ℕ, x ^ 2 ≡ D [MOD p ^ k] → p ^ j ∣ x := by
          intro x hx
          have hmod_2j : x ^ 2 ≡ D [MOD p ^ (2 * j)] :=
            hx.of_dvd (Nat.pow_dvd_pow p (by omega))
          have h2j_x2 : p ^ (2 * j) ∣ x ^ 2 :=
            Nat.modEq_zero_iff_dvd.mp (hmod_2j.trans (Nat.modEq_zero_iff_dvd.mpr hpv_dvd))
          rw [prime_pow_dvd_sq_iff hp] at h2j_x2
          simpa [show (2 * j + 1) / 2 = j by omega] using h2j_x2
        have hj1 := hget x₁ hx₁.2
        have hj2 := hget x₂ hx₂.2
        have hrem : (x₁ / p ^ j) % p ^ m = (x₂ / p ^ j) % p ^ m := congrArg Prod.fst heq
        have hdiv : (x₁ / p ^ j) / p ^ m = (x₂ / p ^ j) / p ^ m := congrArg Prod.snd heq
        have hy_eq : x₁ / p ^ j = x₂ / p ^ j := by
          rw [← Nat.mod_add_div (x₁ / p ^ j) (p ^ m), ← Nat.mod_add_div (x₂ / p ^ j) (p ^ m),
            hrem, hdiv]
        rw [← Nat.mul_div_cancel' hj1, ← Nat.mul_div_cancel' hj2, hy_eq]
    have h2 := numSqRoots_prime_pow_odd_coprime hp hp2 hD₀_ndvd hm
    calc numSqRoots D (p ^ k) ≤ numSqRoots D₀ (p ^ m) * p ^ j := hcard_le
      _ ≤ 2 * p ^ j := Nat.mul_le_mul_right _ h2

/-- The square-part `mOf D n` with `mOf^2 ∣ n` and `mOf^2 ∣ D`. -/
def mOf (D n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ min (n.factorization p / 2) (D.factorization p / 2)

/-- Odd prime factors `p` of `n` where `D.factorization p < n.factorization p` and even. -/
def badPrimes (D n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ D.factorization p < n.factorization p ∧ D.factorization p % 2 = 0)

lemma mOf_pos (D n : ℕ) : 0 < mOf D n := by
  unfold mOf
  exact Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)

lemma mOf_factorization {D n p : ℕ} (hn : n ≠ 0) :
    (mOf D n).factorization p = min (n.factorization p / 2) (D.factorization p / 2) := by
  unfold mOf
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  by_cases hp : p ∈ n.primeFactors
  · rw [Finset.sum_eq_single p]
    · exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors hp)
    · intro q hq hqp
      have hqp_prime := Nat.prime_of_mem_primeFactors hq
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        hqp_prime.factorization, Finsupp.single_apply, if_neg hqp, mul_zero]
    · intro habs; exact absurd hp habs
  · have hnp : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [hnp, Nat.zero_div, Nat.zero_min]
    apply Finset.sum_eq_zero
    intro q hq
    have hqp : q ≠ p := fun h => hp (h ▸ hq)
    have hqp_prime := Nat.prime_of_mem_primeFactors hq
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      hqp_prime.factorization, Finsupp.single_apply, if_neg hqp, mul_zero]

/-- Multiplicative bound on `numSqRoots D n`. -/
lemma numSqRoots_le_four_mul_mOf_pow {D n : ℕ} (hD : 0 < D) (hn : 0 < n) :
    numSqRoots D n ≤ 4 * mOf D n * 2 ^ (badPrimes D n).card := by
  rw [Nat.multiplicative_factorization (numSqRoots D) (numSqRoots_coprime D) (numSqRoots_one D) hn.ne',
    Nat.prod_factorization_eq_prod_primeFactors]
  by_cases hex : ∃ p ∈ n.primeFactors,
      D.factorization p < n.factorization p ∧ D.factorization p % 2 = 1
  · rcases hex with ⟨p, hp_mem, hlt, hodd⟩
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hk : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
    have h0 := numSqRoots_prime_pow_le hD hp hk
    simp only [not_le.mpr hlt, ↓reduceIte, hodd] at h0
    have hprod0 : ∏ q ∈ n.primeFactors, numSqRoots D (q ^ n.factorization q) = 0 :=
      Finset.prod_eq_zero hp_mem (Nat.le_zero.mp h0)
    rw [hprod0]
    exact Nat.zero_le _
  · push_neg at hex
    have hpt : ∀ p ∈ n.primeFactors,
        numSqRoots D (p ^ n.factorization p) ≤
          (if p = 2 then 4 else 1) * (if p ∈ badPrimes D n then 2 else 1) *
            p ^ min (n.factorization p / 2) (D.factorization p / 2) := by
      intro p hp_mem
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      have hk : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
      have hbd := numSqRoots_prime_pow_le hD hp hk
      by_cases hle : n.factorization p ≤ D.factorization p
      · simp only [hle, ↓reduceIte] at hbd
        have hmin : min (n.factorization p / 2) (D.factorization p / 2) = n.factorization p / 2 :=
          min_eq_left (Nat.div_le_div_right hle)
        rw [hmin]
        have h1 : 1 ≤ (if p = 2 then 4 else 1) * (if p ∈ badPrimes D n then 2 else 1) := by
          split_ifs <;> omega
        exact hbd.trans (Nat.le_mul_of_pos_left _ h1)
      · have hlt : D.factorization p < n.factorization p := lt_of_not_ge hle
        have heven : D.factorization p % 2 = 0 := by
          have := hex p hp_mem hlt
          omega
        simp only [hle, ↓reduceIte, heven, Nat.zero_ne_one] at hbd
        have hmin : min (n.factorization p / 2) (D.factorization p / 2) = D.factorization p / 2 :=
          min_eq_right (Nat.div_le_div_right hlt.le)
        rw [hmin]
        by_cases hp2 : p = 2
        · have hnot : 2 ∉ badPrimes D n := by simp [badPrimes]
          simpa [hp2, hnot] using hbd
        · have hmem : p ∈ badPrimes D n := by
            simp only [badPrimes, Finset.mem_filter]
            exact ⟨hp_mem, hp2, hlt, heven⟩
          simpa [hp2, hmem] using hbd
    have hprod_le : (∏ p ∈ n.primeFactors, numSqRoots D (p ^ n.factorization p)) ≤
        ∏ p ∈ n.primeFactors, (if p = 2 then 4 else 1) * (if p ∈ badPrimes D n then 2 else 1) *
          p ^ min (n.factorization p / 2) (D.factorization p / 2) :=
      Finset.prod_le_prod' hpt
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_le
    have h4_le : (∏ p ∈ n.primeFactors, if p = 2 then 4 else 1) ≤ 4 := by
      by_cases h2 : 2 ∈ n.primeFactors
      · rw [Finset.prod_eq_single 2]
        · simp
        · intro q _ hq2; simp [hq2]
        · intro habs; exact absurd h2 habs
      · rw [Finset.prod_eq_one (fun q hq => by simp [show q ≠ 2 from fun h => h2 (h ▸ hq)])]
        omega
    have h2_eq : (∏ p ∈ n.primeFactors, if p ∈ badPrimes D n then 2 else 1) =
        2 ^ (badPrimes D n).card := by
      rw [← Finset.prod_filter]
      have hsub : n.primeFactors.filter (fun p => p ∈ badPrimes D n) = badPrimes D n := by
        ext p; simp [badPrimes]
      rw [hsub, Finset.prod_const]
    have hm_eq : (∏ p ∈ n.primeFactors, p ^ min (n.factorization p / 2) (D.factorization p / 2)) =
        mOf D n := rfl
    rw [h2_eq, hm_eq] at hprod_le
    calc ∏ p ∈ n.primeFactors, numSqRoots D (p ^ n.factorization p)
        ≤ (∏ p ∈ n.primeFactors, if p = 2 then 4 else 1) * 2 ^ (badPrimes D n).card * mOf D n := hprod_le
      _ ≤ 4 * 2 ^ (badPrimes D n).card * mOf D n := by gcongr
      _ = 4 * mOf D n * 2 ^ (badPrimes D n).card := by ring

/-- Key combinatorial sum bound via the `(n, U, r) ↦ (w, t')` injection. -/
lemma sum_numSqRoots_le (D Y : ℕ) (hD : 0 < D) :
    ∑ n ∈ Finset.Icc 1 Y, numSqRoots D n ≤ 4 * ∑ w ∈ Finset.Icc 1 Y, (Y / w) := by
  have h1 : ∑ n ∈ Finset.Icc 1 Y, numSqRoots D n ≤
      4 * ∑ n ∈ Finset.Icc 1 Y, mOf D n * (badPrimes D n).powerset.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [Finset.card_powerset, ← mul_assoc]
    exact numSqRoots_le_four_mul_mOf_pow hD hn_pos
  refine h1.trans ?_
  apply Nat.mul_le_mul_left 4
  let Dom := (Finset.Icc 1 Y).sigma (fun n => (badPrimes D n).powerset.sigma (fun _ => Finset.range (mOf D n)))
  let Cod := (Finset.Icc 1 Y).sigma (fun w => Finset.Icc 1 (Y / w))
  have hDom_card : Dom.card = ∑ n ∈ Finset.Icc 1 Y, mOf D n * (badPrimes D n).powerset.card := by
    simp only [Dom, Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_range]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_comm]
  have hCod_card : Cod.card = ∑ w ∈ Finset.Icc 1 Y, (Y / w) := by
    simp [Cod, Finset.card_sigma]
  rw [← hDom_card, ← hCod_card]
  let sOf : Finset ℕ → ℕ := fun U => ∏ p ∈ U, p
  have hsOf_fac : ∀ (n : ℕ) (U : Finset ℕ), U ⊆ badPrimes D n → ∀ p : ℕ,
      (sOf U).factorization p = if p ∈ U then 1 else 0 := by
    intro n U hU p
    unfold sOf
    rw [Nat.factorization_prod_apply (fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU hq)).1).ne_zero)]
    by_cases hpU : p ∈ U
    · rw [Finset.sum_eq_single p]
      · simp [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU hpU)).1).factorization_self, hpU]
      · intro q hq hqp
        have hqp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU hq)).1
        rw [hqp_prime.factorization, Finsupp.single_apply, if_neg hqp]
      · intro habs; exact absurd hpU habs
    · simp only [if_neg hpU]
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := fun h => hpU (h ▸ hq)
      have hqp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU hq)).1
      rw [hqp_prime.factorization, Finsupp.single_apply, if_neg hqp]
  have hms_dvd_helper : ∀ (n : ℕ) (U : Finset ℕ), n ≠ 0 → U ⊆ badPrimes D n →
      mOf D n ^ 2 * sOf U ∣ n := by
    intro n U hn0 hU
    have hs_pos : 0 < sOf U := Finset.prod_pos (fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU hq)).1).pos)
    have hm_pos : 0 < mOf D n := mOf_pos D n
    rw [← Nat.factorization_le_iff_dvd (by positivity) hn0]
    intro p
    rw [Nat.factorization_mul (pow_ne_zero 2 hm_pos.ne') hs_pos.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      mOf_factorization hn0, hsOf_fac n U hU p]
    split_ifs with hpU
    · have hbad := Finset.mem_filter.mp (hU hpU)
      have hmin : min (n.factorization p / 2) (D.factorization p / 2) = D.factorization p / 2 :=
        min_eq_right (Nat.div_le_div_right hbad.2.2.1.le)
      rw [hmin]
      have hlt : D.factorization p < n.factorization p := hbad.2.2.1
      have hev : D.factorization p % 2 = 0 := hbad.2.2.2
      omega
    · simp only [add_zero]
      have := Nat.min_le_left (n.factorization p / 2) (D.factorization p / 2)
      omega
  let phi : (Σ n : ℕ, Σ _U : Finset ℕ, ℕ) → (Σ w : ℕ, ℕ) := fun x =>
    let n := x.1
    let U := x.2.1
    let r := x.2.2
    let m := mOf D n
    let s := sOf U
    let t := n / (m ^ 2 * s)
    ⟨m * s, m * (t - 1) + r + 1⟩
  refine Finset.card_le_card_of_injOn phi ?_ ?_
  · intro x hx
    simp only [Dom, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_powerset,
      Finset.mem_range] at hx
    rcases hx with ⟨⟨hn1, hnY⟩, hU_sub, hr_lt⟩
    set n := x.1
    set U := x.2.1
    set r := x.2.2
    have hn0 : n ≠ 0 := by omega
    set m := mOf D n
    set s := sOf U
    have hs_pos : 0 < s := Finset.prod_pos (fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU_sub hp)).1).pos)
    have hm_pos : 0 < m := mOf_pos D n
    have hms_dvd : m ^ 2 * s ∣ n := hms_dvd_helper n U hn0 hU_sub
    set t := n / (m ^ 2 * s)
    have hmt_eq : m ^ 2 * s * t = n := Nat.mul_div_cancel' hms_dvd
    have ht_pos : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd (by omega) hms_dvd) (by positivity)
    have hw_pos : 1 ≤ m * s := Nat.mul_pos hm_pos hs_pos
    have hw_le_n : m * s ≤ n := by
      calc m * s = (m * s) * 1 := by ring
        _ ≤ (m * s) * (m * t) := Nat.mul_le_mul_left _ (Nat.mul_pos hm_pos ht_pos)
        _ = m ^ 2 * s * t := by ring
        _ = n := hmt_eq
    have hw_le_Y : m * s ≤ Y := hw_le_n.trans hnY
    have ht'_pos : 1 ≤ m * (t - 1) + r + 1 := by omega
    have hwt'_le : m * s * (m * (t - 1) + r + 1) ≤ Y := by
      have h1 : m * (t - 1) + r + 1 ≤ m * t := by
        have : m * t = m * (t - 1) + m := by
          conv_lhs => rw [← Nat.sub_add_cancel ht_pos]
          rw [mul_add, mul_one]
        omega
      calc m * s * (m * (t - 1) + r + 1) ≤ m * s * (m * t) := Nat.mul_le_mul_left _ h1
        _ = m ^ 2 * s * t := by ring
        _ = n := hmt_eq
        _ ≤ Y := hnY
    have ht'_le : m * (t - 1) + r + 1 ≤ Y / (m * s) :=
      Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hwt'_le)
    simp only [Cod, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, phi]
    exact ⟨⟨hw_pos, hw_le_Y⟩, ht'_pos, ht'_le⟩
  · intro x₁ hx₁ x₂ hx₂ hphi
    simp only [Dom, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_powerset,
      Finset.mem_range] at hx₁ hx₂
    rcases hx₁ with ⟨⟨hn1_pos, _⟩, hU1_sub, hr1_lt⟩
    rcases hx₂ with ⟨⟨hn2_pos, _⟩, hU2_sub, hr2_lt⟩
    have hn1_0 : x₁.1 ≠ 0 := by omega
    have hn2_0 : x₂.1 ≠ 0 := by omega
    have hw_eq : mOf D x₁.1 * sOf x₁.2.1 = mOf D x₂.1 * sOf x₂.2.1 := congrArg Sigma.fst hphi
    have ht'_eq : mOf D x₁.1 * (x₁.1 / (mOf D x₁.1 ^ 2 * sOf x₁.2.1) - 1) + x₁.2.2 + 1 =
        mOf D x₂.1 * (x₂.1 / (mOf D x₂.1 ^ 2 * sOf x₂.2.1) - 1) + x₂.2.2 + 1 := by
      have := congrArg Sigma.snd hphi
      exact this
    have hs1_pos : 0 < sOf x₁.2.1 := Finset.prod_pos (fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU1_sub hp)).1).pos)
    have hs2_pos : 0 < sOf x₂.2.1 := Finset.prod_pos (fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU2_sub hp)).1).pos)
    have hm1_pos : 0 < mOf D x₁.1 := mOf_pos D x₁.1
    have hm2_pos : 0 < mOf D x₂.1 := mOf_pos D x₂.1
    have hfac_char : ∀ (n : ℕ) (U : Finset ℕ), n ≠ 0 → U ⊆ badPrimes D n → ∀ p : ℕ,
        (mOf D n * sOf U).factorization p =
          if p ∈ U then D.factorization p / 2 + 1 else min (n.factorization p / 2) (D.factorization p / 2) := by
      intro n U hn0 hU p
      have hs_pos : 0 < sOf U := Finset.prod_pos (fun q hq =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU hq)).1).pos)
      rw [Nat.factorization_mul (mOf_pos D n).ne' hs_pos.ne', Finsupp.add_apply,
        mOf_factorization hn0, hsOf_fac n U hU p]
      split_ifs with hpU
      · have hbad := Finset.mem_filter.mp (hU hpU)
        have hmin : min (n.factorization p / 2) (D.factorization p / 2) = D.factorization p / 2 :=
          min_eq_right (Nat.div_le_div_right hbad.2.2.1.le)
        rw [hmin]
      · simp
    have hU_eq : x₁.2.1 = x₂.2.1 := by
      ext p
      have heq_p := congrArg (fun k : ℕ => k.factorization p) hw_eq
      rw [hfac_char x₁.1 x₁.2.1 hn1_0 hU1_sub p, hfac_char x₂.1 x₂.2.1 hn2_0 hU2_sub p] at heq_p
      constructor
      · intro hp1
        by_contra hp2
        simp only [hp1, hp2, ↓reduceIte] at heq_p
        have := Nat.min_le_right (x₂.1.factorization p / 2) (D.factorization p / 2)
        omega
      · intro hp2
        by_contra hp1
        simp only [hp1, hp2, ↓reduceIte] at heq_p
        have := Nat.min_le_right (x₁.1.factorization p / 2) (D.factorization p / 2)
        omega
    have hs_eq : sOf x₁.2.1 = sOf x₂.2.1 := by rw [hU_eq]
    have hm_eq : mOf D x₁.1 = mOf D x₂.1 := by
      rw [hs_eq] at hw_eq
      exact Nat.mul_right_cancel hs2_pos hw_eq
    set t₁ := x₁.1 / (mOf D x₁.1 ^ 2 * sOf x₁.2.1)
    set t₂ := x₂.1 / (mOf D x₂.1 ^ 2 * sOf x₂.2.1)
    have hr_eq : x₁.2.2 = x₂.2.2 := by
      have hsub1 : mOf D x₁.1 * (t₁ - 1) + x₁.2.2 =
          mOf D x₁.1 * (t₂ - 1) + x₂.2.2 := by
        have ht'_eq' : mOf D x₁.1 * (t₁ - 1) + x₁.2.2 + 1 =
            mOf D x₂.1 * (t₂ - 1) + x₂.2.2 + 1 := ht'_eq
        rw [← hm_eq] at ht'_eq'
        omega
      have hmod_eq := congrArg (· % mOf D x₁.1) hsub1
      simp only [Nat.mul_add_mod_self_left] at hmod_eq
      rwa [Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt (hm_eq ▸ hr2_lt)] at hmod_eq
    have hdvd1 : mOf D x₁.1 ^ 2 * sOf x₁.2.1 ∣ x₁.1 := hms_dvd_helper x₁.1 x₁.2.1 hn1_0 hU1_sub
    have hdvd2 : mOf D x₂.1 ^ 2 * sOf x₂.2.1 ∣ x₂.1 := hms_dvd_helper x₂.1 x₂.2.1 hn2_0 hU2_sub
    have ht_eq : t₁ = t₂ := by
      have ht1_pos : 1 ≤ t₁ := Nat.div_pos (Nat.le_of_dvd hn1_pos hdvd1) (by positivity)
      have ht2_pos : 1 ≤ t₂ := Nat.div_pos (Nat.le_of_dvd hn2_pos hdvd2) (by positivity)
      have hmul_eq : mOf D x₁.1 * (t₁ - 1) = mOf D x₁.1 * (t₂ - 1) := by
        have ht'_eq' : mOf D x₁.1 * (t₁ - 1) + x₁.2.2 + 1 =
            mOf D x₂.1 * (t₂ - 1) + x₂.2.2 + 1 := ht'_eq
        rw [← hm_eq, hr_eq] at ht'_eq'
        omega
      have hsub_eq := Nat.mul_left_cancel hm1_pos hmul_eq
      omega
    have hn_eq : x₁.1 = x₂.1 := by
      calc x₁.1 = mOf D x₁.1 ^ 2 * sOf x₁.2.1 * t₁ := (Nat.mul_div_cancel' hdvd1).symm
        _ = mOf D x₂.1 ^ 2 * sOf x₂.2.1 * t₂ := by rw [hm_eq, hs_eq, ht_eq]
        _ = x₂.1 := Nat.mul_div_cancel' hdvd2
    rcases x₁ with ⟨n₁, U₁, r₁⟩
    rcases x₂ with ⟨n₂, U₂, r₂⟩
    dsimp only at hn_eq hU_eq hr_eq
    subst hn_eq hU_eq hr_eq
    rfl

end OMA.P_mo_264315

theorem OMA.solution : type_of% @OMA.S_mo_264315.main := by
  refine ⟨200, fun d hd hns => ?_⟩
  have hd_ne1 : d ≠ 1 := by
    intro h1
    subst h1
    exact hns ⟨1, rfl⟩
  have hd2 : 2 ≤ d := by omega
  let D := d.natAbs
  have hD_eq : (D : ℤ) = d := Int.natAbs_of_nonneg hd.le
  have hD2 : 2 ≤ D := by omega
  have hD_pos : 0 < D := by omega
  let Y := 2 * Nat.sqrt D
  have hY2 : 2 ≤ Y := by
    have : 1 ≤ Nat.sqrt D := Nat.sqrt_pos.mpr hD_pos
    omega
  have hcard_nat : (reducedForms d).card ≤ 16 * ∑ w ∈ Finset.Icc 1 Y, (Y / w) := by
    have h1 := OMA.P_mo_264315.reducedForms_card_le d hd
    have h2 := OMA.P_mo_264315.posReduced_card_le_sum D
    have h3 := OMA.P_mo_264315.sum_numSqRoots_le D Y hD_pos
    calc (reducedForms d).card
        ≤ 4 * _ := h1
      _ ≤ 4 * ∑ n ∈ Finset.Icc 1 Y, OMA.P_mo_264315.numSqRoots D n := Nat.mul_le_mul_left 4 h2
      _ ≤ 4 * (4 * ∑ w ∈ Finset.Icc 1 Y, (Y / w)) := Nat.mul_le_mul_left 4 h3
      _ = 16 * ∑ w ∈ Finset.Icc 1 Y, (Y / w) := by ring
  have hcard_real : ((reducedForms d).card : ℝ) ≤ 200 * Real.sqrt d * Real.log d := by
    have hD_real : (D : ℝ) = (d : ℝ) := by exact_mod_cast hD_eq
    have hsum_real : (∑ w ∈ Finset.Icc 1 Y, (Y / w) : ℕ) ≤ (Y : ℝ) * (1 + Real.log Y) := by
      calc ((∑ w ∈ Finset.Icc 1 Y, (Y / w) : ℕ) : ℝ)
          = ∑ w ∈ Finset.Icc 1 Y, ((Y / w : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ∑ w ∈ Finset.Icc 1 Y, (Y : ℝ) / (w : ℝ) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hw_pos : (0 : ℝ) < w := by
              exact_mod_cast (Finset.mem_Icc.mp hw).1
            rw [le_div_iff₀ hw_pos]
            exact_mod_cast Nat.div_mul_le_self Y w
        _ = (Y : ℝ) * ∑ w ∈ Finset.Icc 1 Y, (w : ℝ)⁻¹ := by
            simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
        _ = (Y : ℝ) * (harmonic Y : ℝ) := by
            rw [harmonic_eq_sum_Icc]
            push_cast
            rfl
        _ ≤ (Y : ℝ) * (1 + Real.log Y) := by
            gcongr
            exact harmonic_le_one_add_log Y
    have hY_le_sqrt : (Y : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
      have hsq : ((Nat.sqrt D : ℝ) ^ 2) ≤ (d : ℝ) := by
        rw [← hD_real]
        simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le D)
      have hsqrt_le : (Nat.sqrt D : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.le_sqrt_of_sq_le hsq
      have hY_cast : (Y : ℝ) = 2 * (Nat.sqrt D : ℝ) := by
        simp [Y, Nat.cast_mul]
      linarith
    have hD_ge2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hlog_ge : (1 : ℝ) / 2 < Real.log (d : ℝ) := by
      have h2_le : Real.log 2 ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by norm_num) hD_ge2_real
      linarith [Real.log_two_gt_d9]
    have hlogY_le : 1 + Real.log Y ≤ (7 / 2 : ℝ) * Real.log (d : ℝ) := by
      have hY_pos : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
      have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hlog_mono : Real.log Y ≤ Real.log (2 * Real.sqrt (d : ℝ)) :=
        Real.log_le_log hY_pos hY_le_sqrt
      rw [Real.log_mul (by norm_num) hsqrt_pos.ne', Real.log_sqrt (by linarith)] at hlog_mono
      have h2_le : Real.log 2 ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by norm_num) hD_ge2_real
      linarith
    have hsqrt_nonneg : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    have hlog_nonneg : 0 ≤ Real.log (d : ℝ) := by linarith
    have hY_nonneg : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
    have hcast_16 : ((reducedForms d).card : ℝ) ≤ 16 * ((∑ w ∈ Finset.Icc 1 Y, (Y / w) : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    calc ((reducedForms d).card : ℝ)
        ≤ 16 * ((∑ w ∈ Finset.Icc 1 Y, (Y / w) : ℕ) : ℝ) := hcast_16
      _ ≤ 16 * ((Y : ℝ) * (1 + Real.log Y)) := by gcongr
      _ ≤ 16 * ((2 * Real.sqrt (d : ℝ)) * ((7 / 2 : ℝ) * Real.log (d : ℝ))) := by
          have h1p : 0 ≤ 1 + Real.log Y := by
            have : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
            linarith [Real.log_nonneg this]
          gcongr
      _ = 112 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by ring
      _ ≤ 200 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by
          gcongr; norm_num
  refine ⟨hcard_real, fun f _ => ?_⟩
  have hcyc_le : (cycle d f).card ≤ (reducedForms d).card := by
    classical
    unfold cycle
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact (Nat.cast_le.mpr hcyc_le).trans hcard_real
