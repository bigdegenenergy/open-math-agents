import OMAStatements.S_mo_321556

open OMA.S_mo_321556
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction

namespace OMA.P_mo_321556

/-! ### Section 1: 1D Euclidean Hausdorff measure and connected distance bound -/

lemma parallelepiped_basisFun_fin_one :
    parallelepiped (EuclideanSpace.basisFun (Fin 1) ℝ) =
      segment ℝ (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.basisFun (Fin 1) ℝ 0) := by
  ext x
  rw [mem_parallelepiped_iff, segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t 0, ⟨ht.1 0, ht.2 0⟩, ?_⟩
    simp [Fin.sum_univ_one]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun _ => r, ⟨fun _ => hr.1, fun _ => hr.2⟩, ?_⟩
    simp [Fin.sum_univ_one]

lemma addHaarScalarFactor_fin_one :
    Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 1))) = 1 := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (parallelepiped b) = 1 := by
    simpa using b.volume_parallelepiped
  have hhaus : (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 1))) (parallelepiped b) = 1 := by
    rw [show parallelepiped b = segment ℝ (0 : EuclideanSpace ℝ (Fin 1)) (b 0) from
      parallelepiped_basisFun_fin_one]
    rw [Nat.cast_one, hausdorffMeasure_segment]
    simp [b, edist_zero_right]
  have hsmul := Measure.isAddLeftInvariant_eq_smul
    (volume : Measure (EuclideanSpace ℝ (Fin 1)))
    (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 1)))
  have hpt : (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 1))) •
      (μH[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 1)))) (parallelepiped b) =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (parallelepiped b) :=
    congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 1)) => m (parallelepiped b)) hsmul.symm
  rw [Measure.smul_apply, hvol, hhaus, ENNReal.smul_def, smul_eq_mul, mul_one,
    ENNReal.coe_eq_one] at hpt
  exact hpt

lemma euclideanHausdorffMeasure_one_eq {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    (Measure.euclideanHausdorffMeasure 1 : Measure X) = μH[1] := by
  rw [Measure.euclideanHausdorffMeasure_def, addHaarScalarFactor_fin_one, one_smul]
  norm_cast

lemma edist_le_hausdorffMeasure_of_isConnected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS : IsConnected S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    edist x y ≤ μH[1] S := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  let u : E := (‖y - x‖⁻¹) • (y - x)
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hxy.symm)
  let f : E → ℝ := fun z => ⟪z - x, u⟫
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, f]
    have hsub : ⟪z₁ - x, u⟫ - ⟪z₂ - x, u⟫ = ⟪z₁ - z₂, u⟫ := by
      rw [← inner_sub_left]
      congr 1
      abel
    rw [hsub]
    calc |⟪z₁ - z₂, u⟫| ≤ ‖z₁ - z₂‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ = dist z₁ z₂ := by rw [hu, mul_one, dist_eq_norm]
  have hfS_conn : IsConnected (f '' S) := hS.image f hf_lip.continuous.continuousOn
  have h0 : (0 : ℝ) ∈ f '' S := ⟨x, hx, by simp [f]⟩
  have hd : ‖y - x‖ ∈ f '' S := ⟨y, hy, by
    simp only [f, u, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
    field_simp⟩
  have hIcc : Icc 0 ‖y - x‖ ⊆ f '' S :=
    hfS_conn.isPreconnected.ordConnected.out h0 hd
  have hmeas : μH[1] (Icc 0 ‖y - x‖) = edist x y := by
    rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, edist_comm, edist_eq_enorm_sub]
    exact ofReal_norm (y - x)
  calc edist x y = μH[1] (Icc 0 ‖y - x‖) := hmeas.symm
    _ ≤ μH[1] (f '' S) := measure_mono hIcc
    _ ≤ (1 : ℝ≥0) ^ (1 : ℝ) * μH[1] S := hf_lip.hausdorffMeasure_image_le (by norm_num) S
    _ = μH[1] S := by simp

/-! ### Section 2: Path connectedness and injective Lipschitz paths -/

def IsAdjPath {α : Type*} (adj : α → α → Prop) : List α → Prop
  | [] => False
  | [_] => True
  | a :: b :: t => adj a b ∧ IsAdjPath adj (b :: t)

lemma isAdjPath_append_singleton {α : Type*} {adj : α → α → Prop} {l : List α} {x : α}
    (hl : IsAdjPath adj l) (hlast : ∀ a ∈ l.getLast?, adj a x) :
    IsAdjPath adj (l ++ [x]) := by
  induction l with
  | nil => cases hl
  | cons y ys ih =>
    cases ys with
    | nil => exact ⟨hlast y (by simp), trivial⟩
    | cons z zs =>
      simp only [List.cons_append]
      exact ⟨hl.1, ih hl.2 (by simpa using hlast)⟩

lemma exists_nodup_adjPath_aux {α : Type*} [DecidableEq α] {adj : α → α → Prop} :
    ∀ k : ℕ, ∀ l : List α, l.length = k → ∀ a b : α,
      IsAdjPath adj l → l.head? = some a → l.getLast? = some b →
      ∃ l' : List α, IsAdjPath adj l' ∧ l'.head? = some a ∧ l'.getLast? = some b ∧
        l'.Nodup ∧ (∀ z ∈ l', z ∈ l) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l hlen a b hpath hhead hlast
    cases l with
    | nil => cases hpath
    | cons x xs =>
      cases xs with
      | nil =>
        refine ⟨[x], trivial, hhead, hlast, List.nodup_singleton x, fun z hz => hz⟩
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        by_cases hx : x ∈ y :: ys
        · rw [List.mem_iff_append] at hx
          rcases hx with ⟨t₁, t₂, heq⟩
          have hsub_len : (x :: t₂).length < (x :: y :: ys).length := by
            have hlen_eq : (y :: ys).length = t₁.length + (x :: t₂).length := by
              rw [heq, List.length_append]
            simp only [List.length_cons] at hlen_eq ⊢
            omega
          have hsub_path : IsAdjPath adj (x :: t₂) := by
            have : ∀ u₁ u₂ : List α, IsAdjPath adj (u₁ ++ u₂) → u₂ ≠ [] → IsAdjPath adj u₂ := by
              intro u₁ u₂ hu hne
              induction u₁ with
              | nil => simpa using hu
              | cons w ws ihu =>
                cases ws with
                | nil =>
                  cases u₂ with
                  | nil => contradiction
                  | cons u us => exact hu.2
                | cons w' ws' => exact ihu hu.2
            have hcat : x :: y :: ys = (x :: t₁) ++ (x :: t₂) := by simp [heq]
            exact this (x :: t₁) (x :: t₂) (hcat ▸ hpath) (by simp)
          have hsub_last : (x :: t₂).getLast? = some b := by
            have : (x :: y :: ys).getLast? = (y :: ys).getLast? := List.getLast?_cons_cons
            rw [this, heq, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
            simpa [List.getLast?_cons_cons] using hlast
          obtain ⟨l', hl'1, hl'2, hl'3, hl'4, hl'5⟩ :=
            ih (x :: t₂).length (hlen ▸ hsub_len) (x :: t₂) rfl x b hsub_path rfl hsub_last
          refine ⟨l', hl'1, hl'2, hl'3, hl'4, fun z hz => ?_⟩
          have hz' := hl'5 z hz
          simp only [List.mem_cons] at hz'
          rcases hz' with rfl | hz'
          · simp [List.mem_cons]
          · right
            have hmem : z ∈ y :: ys := by
              rw [heq]
              simp [hz']
            exact hmem
        · have hlast' : (y :: ys).getLast? = some b := by
            simpa [List.getLast?_cons_cons] using hlast
          have hlt : (y :: ys).length < k := by rw [← hlen]; simp
          obtain ⟨l', hl'1, hl'2, hl'3, hl'4, hl'5⟩ :=
            ih (y :: ys).length hlt (y :: ys) rfl y b hpath.2 rfl hlast'
          have hxl' : x ∉ l' := fun hmem => hx (hl'5 x hmem)
          have hpath' : IsAdjPath adj (x :: l') := by
            cases l' with
            | nil => simp at hl'2
            | cons w ws =>
              simp only [List.head?_cons, Option.some.injEq] at hl'2
              subst hl'2
              exact ⟨hpath.1, hl'1⟩
          have hlast'' : (x :: l').getLast? = some b := by
            cases l' with
            | nil => simp at hl'2
            | cons w ws => simpa [List.getLast?_cons_cons] using hl'3
          refine ⟨x :: l', hpath', rfl, hlast'', List.nodup_cons.mpr ⟨hxl', hl'4⟩, fun z hz => ?_⟩
          simp only [List.mem_cons] at hz ⊢
          rcases hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons.mp (hl'5 z hz))

lemma exists_nodup_adjPath {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    {a b : α} (h : ∃ l : List α, IsAdjPath adj l ∧ l.head? = some a ∧ l.getLast? = some b) :
    ∃ l : List α, IsAdjPath adj l ∧ l.head? = some a ∧ l.getLast? = some b ∧ l.Nodup := by
  rcases h with ⟨l, h1, h2, h3⟩
  obtain ⟨l', h1', h2', h3', h4', -⟩ := exists_nodup_adjPath_aux l.length l rfl a b h1 h2 h3
  exact ⟨l', h1', h2', h3', h4'⟩

lemma fin_sum_sub {E : Type*} [AddCommGroup E] {m : ℕ} (f : Fin (m + 1) → E) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => f i.castSucc)
    simp only [Fin.castSucc_succ] at h1
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
    have hzero : (0 : Fin (m + 1)).castSucc = 0 := Fin.ext rfl
    rw [h1, hlast, hzero]
    abel

lemma fin_sum_sub_lt {E : Type*} [AddCommGroup E] {m : ℕ} (f : Fin (m + 1) → E)
    {k : ℕ} (hk : k ≤ m) :
    (∑ i : Fin m, if (i : ℕ) < k then f i.succ - f i.castSucc else 0) =
      f ⟨k, Nat.lt_succ_of_le hk⟩ - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hsplit : ∀ i : Fin m,
        (if (i : ℕ) < k + 1 then f i.succ - f i.castSucc else 0) =
        (if (i : ℕ) < k then f i.succ - f i.castSucc else 0) +
        (if i = ⟨k, hk⟩ then f i.succ - f i.castSucc else 0) := by
      intro i
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; simp
      · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        by_cases hlt : (i : ℕ) < k
        · have hlt' : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt', hi]
        · have hlt' : ¬ (i : ℕ) < k + 1 := by omega
          simp [hlt, hlt', hi]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [ih hk']
    simp only [Fin.succ_mk, Fin.castSucc_mk]
    abel

private def clampInterval (a b x : ℝ) : ℝ := max a (min b x) - a

lemma clampInterval_nonneg {a b x : ℝ} : 0 ≤ clampInterval a b x := by
  simp [clampInterval]

lemma clampInterval_le {a b x : ℝ} (hab : a ≤ b) : clampInterval a b x ≤ b - a := by
  simp only [clampInterval, tsub_le_iff_right, sub_add_cancel]
  exact max_le hab (min_le_left _ _)

lemma clampInterval_mono {a b : ℝ} : Monotone (clampInterval a b) := by
  intro x y hxy
  simp only [clampInterval]
  exact sub_le_sub_right (max_le_max_left a (min_le_min_left b hxy)) a

lemma clampInterval_add {a b c x : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    clampInterval a b x + clampInterval b c x = clampInterval a c x := by
  simp only [clampInterval]
  rcases le_total x b with hxb | hbx
  · have hx1 : min b x = x := min_eq_right hxb
    have hx2 : min c x = x := min_eq_right (hxb.trans hbc)
    rw [hx1, hx2]
    have : max b x = b := max_eq_left hxb
    rw [this, sub_self, add_zero]
  · have hx1 : min b x = b := min_eq_left hbx
    rw [hx1, max_eq_right hab]
    have : max b (min c x) = min c x := max_eq_right (le_min hbc hbx)
    rw [this]
    have : max a (min c x) = min c x := max_eq_right (hab.trans (le_min hbc hbx))
    rw [this]
    ring

lemma clampInterval_sum_fin {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ℝ) :
    let t : Fin (m + 1) → ℝ := fun i => ∑ j : Fin m, if (j : ℕ) < i then w j else 0
    ∑ i : Fin m, clampInterval (t i.castSucc) (t i.succ) x =
      clampInterval 0 (∑ j : Fin m, w j) x := by
  intro t
  induction m with
  | zero => simp [clampInterval]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    let w' : Fin m → ℝ := fun i => w i.castSucc
    have hw' : ∀ i, 0 ≤ w' i := fun i => hw i.castSucc
    have hsplit : ∀ i : Fin (m + 1),
        t i.castSucc = ∑ j : Fin m, if (j : ℕ) < i then w' j else 0 := by
      intro i
      simp only [t, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, w']
      have hlast : ¬ (m < (i : ℕ)) := not_lt.mpr (Nat.lt_succ_iff.mp i.isLt)
      simp [hlast]
    have h_ih := ih w' hw'
    have hsum_eq : ∑ i : Fin m, clampInterval (t i.castSucc.castSucc) (t i.castSucc.succ) x =
        ∑ i : Fin m, clampInterval (∑ j : Fin m, if (j : ℕ) < i.castSucc then w' j else 0)
          (∑ j : Fin m, if (j : ℕ) < i.succ then w' j else 0) x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Fin.castSucc_succ, hsplit i.castSucc, hsplit i.succ]
    rw [hsum_eq, h_ih]
    have htm : t (Fin.last m).castSucc = ∑ j : Fin m, w' j := by
      simpa [Fin.isLt] using hsplit (Fin.last m)
    have htm1 : t (Fin.last m).succ = ∑ j : Fin (m + 1), w j := by
      simp only [t, Fin.val_succ, Fin.val_last]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.isLt]
    rw [htm, htm1]
    refine clampInterval_add (Finset.sum_nonneg fun i _ => hw' i) ?_
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (hw (Fin.last m))

noncomputable def piecewisePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p : Fin (m + 1) → E) (w : Fin m → ℝ) (x : ℝ) : E :=
  let W : ℝ := ∑ j : Fin m, w j
  let t : Fin (m + 1) → ℝ := fun i => ∑ j : Fin m, if (j : ℕ) < i then w j else 0
  p 0 + ∑ i : Fin m, (clampInterval (t i.castSucc) (t i.succ) (W * x) / w i) •
    (p i.succ - p i.castSucc)

lemma piecewisePath_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p : Fin (m + 1) → E) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    piecewisePath p w 0 = p 0 := by
  simp only [piecewisePath, mul_zero]
  have ht0 : ∀ i : Fin m, 0 ≤ ∑ j : Fin m, if (j : ℕ) < (i.castSucc : ℕ) then w j else 0 :=
    fun i => Finset.sum_nonneg fun j _ => by split_ifs <;> linarith [hw j]
  have hts : ∀ i : Fin m, 0 ≤ ∑ j : Fin m, if (j : ℕ) < (i.succ : ℕ) then w j else 0 :=
    fun i => Finset.sum_nonneg fun j _ => by split_ifs <;> linarith [hw j]
  have hsum : ∑ i : Fin m, (clampInterval (∑ j : Fin m, if (j : ℕ) < i.castSucc then w j else 0)
      (∑ j : Fin m, if (j : ℕ) < i.succ then w j else 0) 0 / w i) •
      (p i.succ - p i.castSucc) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hc : clampInterval (∑ j : Fin m, if (j : ℕ) < i.castSucc then w j else 0)
        (∑ j : Fin m, if (j : ℕ) < i.succ then w j else 0) 0 = 0 := by
      simp only [clampInterval, min_eq_right (hts i), max_eq_left (ht0 i), sub_self]
    rw [hc, zero_div, zero_smul]
  rw [hsum, add_zero]

lemma piecewisePath_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p : Fin (m + 1) → E) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    piecewisePath p w 1 = p (Fin.last m) := by
  simp only [piecewisePath, mul_one]
  have hle : ∀ i : Fin m,
      (∑ j : Fin m, if (j : ℕ) < (i.succ : ℕ) then w j else 0) ≤ ∑ j : Fin m, w j := by
    intro i
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> linarith [hw j]
  have hle0 : ∀ i : Fin m,
      (∑ j : Fin m, if (j : ℕ) < (i.castSucc : ℕ) then w j else 0) ≤
      (∑ j : Fin m, if (j : ℕ) < (i.succ : ℕ) then w j else 0) := by
    intro i
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (Nat.lt_succ_of_lt h1)
    · exact (hw j).le
    · exact le_rfl
  have hdiff : ∀ i : Fin m,
      (∑ j : Fin m, if (j : ℕ) < (i.succ : ℕ) then w j else 0) -
      (∑ j : Fin m, if (j : ℕ) < (i.castSucc : ℕ) then w j else 0) = w i := by
    intro i
    rw [← Finset.sum_sub_distrib]
    trans ∑ j : Fin m, if j = i then w j else 0
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have h1 : ((j : ℕ) < i.succ) ↔ ((j : ℕ) < i.castSucc) := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          have : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
          omega
        by_cases hlt : (j : ℕ) < i.castSucc
        · have hlt' : (j : ℕ) < i.succ := h1.mpr hlt
          simp only [hlt, hlt', ↓reduceIte, sub_self, hji]
        · have hlt' : ¬ (j : ℕ) < i.succ := mt h1.mp hlt
          simp only [hlt, hlt', ↓reduceIte, sub_self, hji]
    · simp
  have hsum : ∑ i : Fin m, (clampInterval (∑ j : Fin m, if (j : ℕ) < i.castSucc then w j else 0)
      (∑ j : Fin m, if (j : ℕ) < i.succ then w j else 0) (∑ j : Fin m, w j) / w i) •
      (p i.succ - p i.castSucc) = ∑ i : Fin m, (p i.succ - p i.castSucc) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : clampInterval (∑ j : Fin m, if (j : ℕ) < i.castSucc then w j else 0)
        (∑ j : Fin m, if (j : ℕ) < i.succ then w j else 0) (∑ j : Fin m, w j) = w i := by
      simp only [clampInterval, min_eq_left (hle i), max_eq_right (hle0 i), hdiff i]
    rw [hc, div_self (hw i).ne', one_smul]
  rw [hsum, fin_sum_sub]
  abel

lemma piecewisePath_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (p : Fin (m + 1) → E) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hdist : ∀ i : Fin m, dist (p i.castSucc) (p i.succ) ≤ w i)
    {M : ℝ≥0} (hW : ∑ j : Fin m, w j ≤ M) :
    LipschitzWith M (piecewisePath p w) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y x (le_of_not_ge hxy)
  let W := ∑ j : Fin m, w j
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun j _ => (hw j).le
  let t : Fin (m + 1) → ℝ := fun i => ∑ j : Fin m, if (j : ℕ) < i then w j else 0
  have hsub : piecewisePath p w y - piecewisePath p w x =
      ∑ i : Fin m, ((clampInterval (t i.castSucc) (t i.succ) (W * y) -
        clampInterval (t i.castSucc) (t i.succ) (W * x)) / w i) •
        (p i.succ - p i.castSucc) := by
    simp only [piecewisePath]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    congr 1
    ring
  rw [dist_comm, dist_eq_norm, hsub]
  calc ‖∑ i : Fin m, ((clampInterval (t i.castSucc) (t i.succ) (W * y) -
        clampInterval (t i.castSucc) (t i.succ) (W * x)) / w i) •
        (p i.succ - p i.castSucc)‖
      ≤ ∑ i : Fin m, ‖((clampInterval (t i.castSucc) (t i.succ) (W * y) -
        clampInterval (t i.castSucc) (t i.succ) (W * x)) / w i) •
        (p i.succ - p i.castSucc)‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, ((clampInterval (t i.castSucc) (t i.succ) (W * y) -
        clampInterval (t i.castSucc) (t i.succ) (W * x)) / w i) *
        dist (p i.succ) (p i.castSucc) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg, dist_eq_norm]
          exact div_nonneg (sub_nonneg.mpr (clampInterval_mono (mul_le_mul_of_nonneg_left hxy hW_nn)))
            (hw i).le
    _ ≤ ∑ i : Fin m, (clampInterval (t i.castSucc) (t i.succ) (W * y) -
        clampInterval (t i.castSucc) (t i.succ) (W * x)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hnn : 0 ≤ clampInterval (t i.castSucc) (t i.succ) (W * y) -
              clampInterval (t i.castSucc) (t i.succ) (W * x) :=
            sub_nonneg.mpr (clampInterval_mono (mul_le_mul_of_nonneg_left hxy hW_nn))
          rw [div_mul_eq_mul_div, div_le_iff₀ (hw i)]
          exact mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hdist i) hnn
    _ = (∑ i : Fin m, clampInterval (t i.castSucc) (t i.succ) (W * y)) -
        (∑ i : Fin m, clampInterval (t i.castSucc) (t i.succ) (W * x)) := by
          rw [Finset.sum_sub_distrib]
    _ = clampInterval 0 W (W * y) - clampInterval 0 W (W * x) := by
          rw [clampInterval_sum_fin w (fun j => (hw j).le) (W * y),
              clampInterval_sum_fin w (fun j => (hw j).le) (W * x)]
    _ ≤ W * y - W * x := by
          simp only [clampInterval, sub_zero]
          have hmin : min W (W * y) - min W (W * x) ≤ W * y - W * x := by
            rcases le_total W (W * x) with h1 | h1
            · rw [min_eq_left h1, min_eq_left (h1.trans (mul_le_mul_of_nonneg_left hxy hW_nn)), sub_self, ← mul_sub]
              exact mul_nonneg hW_nn (sub_nonneg.mpr hxy)
            · rw [min_eq_right h1]
              exact sub_le_sub_right (min_le_right _ _) _
          rcases le_total 0 (min W (W * x)) with h2 | h2
          · rw [max_eq_right h2, max_eq_right (h2.trans (min_le_min_left W
              (mul_le_mul_of_nonneg_left hxy hW_nn)))]
            exact hmin
          · rw [max_eq_left h2]
            rcases le_total 0 (min W (W * y)) with h3 | h3
            · rw [max_eq_right h3, sub_zero]
              calc min W (W * y) ≤ W * y := min_le_right _ _
                _ ≤ W * y - W * x := by
                    have : W * x ≤ 0 := by
                      rcases le_total (W * x) W with h4 | h4
                      · rwa [min_eq_right h4] at h2
                      · have hW0 : W = 0 := le_antisymm (by rwa [min_eq_left h4] at h2) hW_nn
                        simp [hW0]
                    linarith
            · rw [max_eq_left h3, sub_self, ← mul_sub]
              exact mul_nonneg hW_nn (sub_nonneg.mpr hxy)
    _ = W * (y - x) := by ring
    _ ≤ (M : ℝ) * (y - x) := mul_le_mul_of_nonneg_right hW (sub_nonneg.mpr hxy)
    _ = (M : ℝ) * dist y x := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
    _ = (M : ℝ) * dist x y := by rw [dist_comm]

lemma piecewisePath_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 0 < m) (p : Fin (m + 1) → E) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    {δ : ℝ} (hdist : ∀ i : Fin m, dist (p i.castSucc) (p i.succ) ≤ δ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ k : Fin (m + 1), dist (piecewisePath p w x) (p k) ≤ δ := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · refine ⟨Fin.last m, ?_⟩
    rw [piecewisePath_one p w hw, dist_self]
    exact le_trans dist_nonneg (hdist ⟨0, hm⟩)
  let W := ∑ j : Fin m, w j
  let t : Fin (m + 1) → ℝ := fun i => ∑ j : Fin m, if (j : ℕ) < i then w j else 0
  have ht0 : t 0 = 0 := by simp [t]
  have hW_pos : 0 < W := Finset.sum_pos (fun j _ => hw j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hWx_lt : W * x < W := mul_lt_of_lt_one_right hW_pos hx_lt
  have hWx_nn : 0 ≤ W * x := mul_nonneg hW_pos.le hx.1
  have htm : t (Fin.last m) = W := by
    simp only [t, W, Fin.val_last]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]
  classical
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => t i ≤ W * x)
  have h0S : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0.le.trans hWx_nn⟩
  let k₀ := S.max' ⟨0, h0S⟩
  have hk₀_mem : t k₀ ≤ W * x := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  have hk₀_lt : k₀.1 < m := by
    by_contra hge
    have hlast : k₀ = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := k₀.isLt; omega)
    rw [hlast, htm] at hk₀_mem
    linarith
  let k : Fin m := ⟨k₀.1, hk₀_lt⟩
  have hk_succ_not : k.succ ∉ S := by
    intro hmem
    have hle := S.le_max' k.succ hmem
    change (k.succ : ℕ) ≤ k₀.1 at hle
    simp [k] at hle
  have hk_succ_gt : W * x < t k.succ := by
    by_contra hle
    push_neg at hle
    exact hk_succ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  have hdiff_all : ∀ i : Fin m, t i.succ - t i.castSucc = w i := by
    intro i
    simp only [t, ← Finset.sum_sub_distrib]
    trans ∑ j : Fin m, if j = i then w j else 0
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have h1 : ((j : ℕ) < i.succ) ↔ ((j : ℕ) < i.castSucc) := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          have : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
          omega
        by_cases hlt : (j : ℕ) < i.castSucc
        · have hlt' : (j : ℕ) < i.succ := h1.mpr hlt
          simp only [hlt, hlt', ↓reduceIte, sub_self, hji]
        · have hlt' : ¬ (j : ℕ) < i.succ := mt h1.mp hlt
          simp only [hlt, hlt', ↓reduceIte, sub_self, hji]
    · simp
  have hmono : Monotone t := fun a b hab => Finset.sum_le_sum fun j _ => by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (lt_of_lt_of_le h1 hab)
    · exact (hw j).le
    · exact le_rfl
  have hlt_eq : ∀ i : Fin m, (i.1 < k.1 → clampInterval (t i.castSucc) (t i.succ) (W * x) = w i) ∧
      (k.1 < i.1 → clampInterval (t i.castSucc) (t i.succ) (W * x) = 0) := by
    intro i
    constructor
    · intro hik
      have h1 : t i.succ ≤ t k₀ :=
        hmono (Fin.le_def.mpr (by simp only [Fin.val_succ]; exact Nat.succ_le_of_lt hik))
      have h2 : t i.castSucc ≤ t i.succ := hmono i.castSucc_le_succ
      simp only [clampInterval, min_eq_left (h1.trans hk₀_mem), max_eq_right h2, hdiff_all i]
    · intro hki
      have h1 : t k.succ ≤ t i.castSucc :=
        hmono (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact Nat.succ_le_of_lt hki))
      have h2 : t i.castSucc ≤ t i.succ := hmono i.castSucc_le_succ
      have hwx : W * x ≤ t i.castSucc := hk_succ_gt.le.trans h1
      simp only [clampInterval, min_eq_right (hwx.trans h2), max_eq_left hwx, sub_self]
  let c : ℝ := clampInterval (t k.castSucc) (t k.succ) (W * x) / w k
  have hc_nonneg : 0 ≤ c := div_nonneg clampInterval_nonneg (hw k).le
  have hc_le : c ≤ 1 := by
    rw [div_le_one (hw k), ← hdiff_all k]
    exact clampInterval_le (hmono k.castSucc_le_succ)
  have hval : piecewisePath p w x = p k₀ + c • (p k.succ - p k.castSucc) := by
    simp only [piecewisePath]
    have hsplit : ∀ i : Fin m,
        (clampInterval (t i.castSucc) (t i.succ) (W * x) / w i) • (p i.succ - p i.castSucc) =
        (if i.1 < k.1 then p i.succ - p i.castSucc else 0) +
        (if i = k then c • (p i.succ - p i.castSucc) else 0) := by
      intro i
      rcases lt_trichotomy i.1 k.1 with hik | hik | hki
      · have hne : i ≠ k := fun h => hik.ne (congrArg Fin.val h)
        simp only [hik, ↓reduceIte, hne, add_zero]
        rw [(hlt_eq i).1 hik, div_self (hw i).ne', one_smul]
      · have hik' : i = k := Fin.ext hik
        subst hik'
        simp [c]
      · have hne : i ≠ k := fun h => hki.ne' (congrArg Fin.val h)
        simp only [not_lt.mpr hki.le, ↓reduceIte, hne, add_zero]
        rw [(hlt_eq i).2 hki, zero_div, zero_smul]
    trans p 0 + ∑ i : Fin m, ((if i.1 < k.1 then p i.succ - p i.castSucc else 0) +
        (if i = k then c • (p i.succ - p i.castSucc) else 0))
    · congr 1
      exact Finset.sum_congr rfl fun i _ => hsplit i
    rw [Finset.sum_add_distrib]
    have hsum_k : ∑ i : Fin m, (if i = k then c • (p i.succ - p i.castSucc) else 0) =
        c • (p k.succ - p k.castSucc) := by
      rw [Finset.sum_eq_single k (fun i _ hi => if_neg hi) (fun hk => absurd (Finset.mem_univ k) hk),
        if_pos rfl]
    rw [hsum_k]
    rw [fin_sum_sub_lt p hk₀_lt.le]
    have hk_eq : (⟨k.1, Nat.lt_succ_of_le hk₀_lt.le⟩ : Fin (m + 1)) = k₀ := Fin.ext rfl
    rw [hk_eq]
    abel
  refine ⟨k₀, ?_⟩
  rw [hval, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
  have hpk : p k.castSucc = p k₀ := congrArg p (Fin.ext rfl)
  rw [← dist_eq_norm, dist_comm, hpk]
  calc c * dist (p k.castSucc) (p k.succ) ≤ 1 * δ :=
        mul_le_mul hc_le (hdist k) dist_nonneg zero_le_one
    _ = δ := one_mul δ

lemma exists_good_cover {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hC_comp : IsCompact C) (hC_len : μH[1] C < ⊤)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ (S : Finset ℕ) (U : ℕ → Set E) (d : ℕ → ℝ),
      (∀ i, IsOpen (U i)) ∧
      C ⊆ ⋃ i ∈ S, U i ∧
      (∀ i ∈ S, (U i ∩ C).Nonempty) ∧
      (∀ i, 0 ≤ d i) ∧
      (∀ i ∈ S, ∀ y ∈ U i, ∀ z ∈ U i, dist y z ≤ d i) ∧
      (∀ i, d i ≤ δ) ∧
      ∑ i ∈ S, d i ≤ (μH[1] C).toReal + 2 := by
    let L : ℝ := (μH[1] C).toReal
    have hlt_top : μH[1] C < ENNReal.ofReal (L + 1) := by
      rw [← ENNReal.ofReal_toReal hC_len.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := μH[1] C)])).mpr (by linarith)
    have hinf_lt : ⨅ (t : ℕ → Set E) (_ : C ⊆ ⋃ i, t i)
        (_ : ∀ i, ediam (t i) ≤ ENNReal.ofReal (δ / 2)),
        ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (1 : ℝ) < ENNReal.ofReal (L + 1) := by
      have hle : ⨅ (t : ℕ → Set E) (_ : C ⊆ ⋃ i, t i)
          (_ : ∀ i, ediam (t i) ≤ ENNReal.ofReal (δ / 2)),
          ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (1 : ℝ) ≤ μH[1] C := by
        rw [Measure.hausdorffMeasure_apply]
        refine le_iSup₂_of_le (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.mpr (by positivity)) le_rfl
      exact lt_of_le_of_lt hle hlt_top
    rcases (iInf_lt_iff.mp hinf_lt) with ⟨t, ht⟩
    rcases (iInf_lt_iff.mp ht) with ⟨ht_cov, ht⟩
    rcases (iInf_lt_iff.mp ht) with ⟨ht_diam, ht_sum⟩
    let η : ℕ → ℝ := fun i => min (δ / 4) (1 / 4 / (2 : ℝ) ^ i)
    have hη_pos : ∀ i, 0 < η i := fun i => lt_min (by positivity) (by positivity)
    let U : ℕ → Set E := fun i => ⋃ x ∈ t i, ball x (η i)
    have hU_open : ∀ i, IsOpen (U i) := fun i => isOpen_biUnion fun _ _ => isOpen_ball
    have htU : ∀ i, t i ⊆ U i := fun i x hx => mem_biUnion hx (mem_ball_self (hη_pos i))
    have hU_cov : C ⊆ ⋃ i, U i := ht_cov.trans (iUnion_mono htU)
    let d : ℕ → ℝ := fun i => (ediam (t i)).toReal + 2 * η i
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i =>
      add_nonneg ENNReal.toReal_nonneg (mul_nonneg zero_le_two (hη_pos i).le)
    have hU_bound : ∀ i, (t i).Nonempty → ∀ y ∈ U i, ∀ z ∈ U i, dist y z ≤ d i := by
      intro i hne y hy z hz
      rw [mem_iUnion₂] at hy hz
      rcases hy with ⟨x₁, hx₁, hyx₁⟩
      rcases hz with ⟨x₂, hx₂, hzx₂⟩
      have hx₁₂ : dist x₁ x₂ ≤ (ediam (t i)).toReal :=
        dist_le_diam_of_mem' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam i)) hx₁ hx₂
      calc dist y z ≤ dist y x₁ + dist x₁ x₂ + dist x₂ z := dist_triangle4 _ _ _ _
        _ ≤ η i + (ediam (t i)).toReal + η i := by
          gcongr
          · exact (mem_ball.mp hyx₁).le
          · exact (mem_ball'.mp hzx₂).le
        _ = d i := by simp only [d]; ring
    have hd_le_δ : ∀ i, d i ≤ δ := fun i => by
      calc d i = (ediam (t i)).toReal + 2 * η i := rfl
        _ ≤ δ / 2 + 2 * (δ / 4) := by
          gcongr
          · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (ht_diam i)
          · exact min_le_left _ _
        _ = δ := by ring
    obtain ⟨S₀, hS₀⟩ := hC_comp.elim_finite_subcover U hU_open (fun x hx => hU_cov hx)
    classical
    let S : Finset ℕ := S₀.filter (fun i => (U i ∩ C).Nonempty)
    have hS_cov : C ⊆ ⋃ i ∈ S, U i := by
      intro x hx
      obtain ⟨i, hiS₀, hxi⟩ := mem_iUnion₂.mp (hS₀ hx)
      exact mem_biUnion (Finset.mem_filter.mpr ⟨hiS₀, x, hxi, hx⟩) hxi
    have hS_ne : ∀ i ∈ S, (U i ∩ C).Nonempty := fun i hi => (Finset.mem_filter.mp hi).2
    have hS_t_ne : ∀ i ∈ S, (t i).Nonempty := by
      intro i hi
      rcases hS_ne i hi with ⟨x, hxU, -⟩
      rw [mem_iUnion₂] at hxU
      rcases hxU with ⟨y, hy, -⟩
      exact ⟨y, hy⟩
    have hS_sum : ∑ i ∈ S, d i ≤ L + 2 := by
      have h1 : ∑ i ∈ S, d i = ∑ i ∈ S, (ediam (t i)).toReal + ∑ i ∈ S, 2 * η i :=
        Finset.sum_add_distrib
      have h2 : ∑ i ∈ S, (ediam (t i)).toReal ≤ L + 1 := by
        have hsum_enn : ∑ i ∈ S, ediam (t i) ≤ ENNReal.ofReal (L + 1) := by
          calc ∑ i ∈ S, ediam (t i)
              = ∑ i ∈ S, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (1 : ℝ) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have := hS_t_ne i hi
                simp [this]
            _ ≤ ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (1 : ℝ) := ENNReal.sum_le_tsum S
            _ ≤ ENNReal.ofReal (L + 1) := ht_sum.le
        have hne_top : ∀ i ∈ S, ediam (t i) ≠ ⊤ := fun i _ =>
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam i)
        rw [← ENNReal.toReal_sum hne_top]
        exact ENNReal.toReal_le_of_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := μH[1] C)]) hsum_enn
      have h3 : ∑ i ∈ S, 2 * η i ≤ 1 := by
        calc ∑ i ∈ S, 2 * η i ≤ ∑ i ∈ S, (1 / 2 / (2 : ℝ) ^ i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have : η i ≤ 1 / 4 / (2 : ℝ) ^ i := min_le_right _ _
              rw [show (1 : ℝ) / 2 / (2 : ℝ) ^ i = 2 * (1 / 4 / (2 : ℝ) ^ i) by ring]
              linarith
          _ ≤ ∑' i : ℕ, (1 / 2 / (2 : ℝ) ^ i) :=
            Summable.sum_le_tsum S (fun i _ => by positivity) (summable_geometric_two' 1)
          _ = 1 := tsum_geometric_two' 1
      linarith
    exact ⟨S, U, d, hU_open, hS_cov, hS_ne, hd_nonneg,
      fun i hi => hU_bound i (hS_t_ne i hi), hd_le_δ, hS_sum⟩

lemma exists_chain_cover {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hC_comp : IsCompact C) (hC_conn : IsConnected C) (hC_len : μH[1] C < ⊤)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (k : ℕ) :
    ∃ (m : ℕ) (_ : 0 < m) (p : Fin (m + 1) → E) (w : Fin m → ℝ),
      (∀ j : Fin m, 0 < w j) ∧ p 0 = a ∧ p (Fin.last m) = b ∧
      (∀ j : Fin (m + 1), p j ∈ C) ∧
      (∀ j : Fin m, dist (p j.castSucc) (p j.succ) ≤ 1 / (k + 1 : ℝ)) ∧
      (∀ j : Fin m, dist (p j.castSucc) (p j.succ) ≤ w j) ∧
      ∑ j : Fin m, w j ≤ (μH[1] C).toReal + 3 := by
    let δ : ℝ := 1 / (k + 1 : ℝ)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨S, U, d, hU_open, hS_cov, hS_ne, hd_nonneg, hU_bound, hd_le_δ, hS_sum⟩ :=
      exists_good_cover hC_comp hC_len hδ_pos
    obtain ⟨i₀, hi₀S, haU⟩ := mem_iUnion₂.mp (hS_cov ha)
    obtain ⟨i₁, hi₁S, hbU⟩ := mem_iUnion₂.mp (hS_cov hb)
    let adj : S → S → Prop := fun i j => (U i.1 ∩ U j.1 ∩ C).Nonempty
    let R : Set S := { j : S | ∃ l : List S, IsAdjPath adj l ∧
      l.head? = some ⟨i₀, hi₀S⟩ ∧ l.getLast? = some j }
    have hi₀R : ⟨i₀, hi₀S⟩ ∈ R := ⟨[⟨i₀, hi₀S⟩], trivial, rfl, rfl⟩
    let V₁ : Set E := ⋃ j ∈ R, U j.1
    let V₂ : Set E := ⋃ j ∈ Rᶜ, U j.1
    have hV₁_open : IsOpen V₁ := isOpen_biUnion fun j _ => hU_open j.1
    have hV₂_open : IsOpen V₂ := isOpen_biUnion fun j _ => hU_open j.1
    have hC_V₁₂ : C ⊆ V₁ ∪ V₂ := by
      intro x hx
      obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp (hS_cov hx)
      by_cases hjR : ⟨j, hjS⟩ ∈ R
      · exact Or.inl (mem_biUnion hjR hxj)
      · exact Or.inr (mem_biUnion hjR hxj)
    have hdisj : C ∩ (V₁ ∩ V₂) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxC hxV₁ hxV₂
      rw [mem_iUnion₂] at hxV₁ hxV₂
      rcases hxV₁ with ⟨j₁, hj₁R, hxj₁⟩
      rcases hxV₂ with ⟨j₂, hj₂R, hxj₂⟩
      apply hj₂R
      rcases hj₁R with ⟨l, hl1, hl2, hl3⟩
      refine ⟨l ++ [j₂], isAdjPath_append_singleton hl1 ?_, ?_, ?_⟩
      · intro w hw
        have hw' : w = j₁ := by simpa [hl3, eq_comm] using hw
        subst hw'
        exact ⟨x, ⟨hxj₁, hxj₂⟩, hxC⟩
      · cases l with
        | nil => cases hl1
        | cons y ys => simpa using hl2
      · simp
    have hC_V₁ : C ⊆ V₁ := by
      have h := isPreconnected_iff_subset_of_disjoint.mp hC_conn.isPreconnected V₁ V₂
        hV₁_open hV₂_open hC_V₁₂ hdisj
      rcases h with h1 | h2
      · exact h1
      · exfalso
        have haV₁ : a ∈ V₁ := mem_biUnion hi₀R haU
        have haV₂ : a ∈ V₂ := h2 ha
        have : a ∈ C ∩ (V₁ ∩ V₂) := ⟨ha, haV₁, haV₂⟩
        rw [hdisj] at this
        exact this
    have hi₁R : ⟨i₁, hi₁S⟩ ∈ R := by
      rcases hS_ne i₁ hi₁S with ⟨z, hzU, hzC⟩
      have hzV₁ : z ∈ V₁ := hC_V₁ hzC
      rw [mem_iUnion₂] at hzV₁
      rcases hzV₁ with ⟨j, ⟨l, hl1, hl2, hl3⟩, hzj⟩
      refine ⟨l ++ [⟨i₁, hi₁S⟩], isAdjPath_append_singleton hl1 ?_, ?_, by simp⟩
      · intro w hw
        have hw' : w = j := by simpa [hl3, eq_comm] using hw
        subst hw'
        exact ⟨z, ⟨hzj, hzU⟩, hzC⟩
      · cases l with
        | nil => cases hl1
        | cons y ys => simpa using hl2
    obtain ⟨l, hl_path, hl_head, hl_last, hl_nodup⟩ := exists_nodup_adjPath hi₁R
    let m : ℕ := l.length
    have hm_pos : 0 < m := by
      cases l with
      | nil => cases hl_path
      | cons _ _ => simp [m]
    have hl_head0 : l[0] = ⟨i₀, hi₀S⟩ := by
      cases l with
      | nil => cases hl_path
      | cons y ys => simpa using hl_head
    have hl_last_m : l[m - 1] = ⟨i₁, hi₁S⟩ := by
      have : l.getLast? = l[l.length - 1]? := List.getLast?_eq_getElem?
      rw [hl_last] at this
      have hm1 : m - 1 < l.length := Nat.sub_lt hm_pos Nat.one_pos
      simpa [m, List.getElem?_eq_getElem hm1] using this.symm
    have hl_adj : ∀ j : Fin (m - 1), adj l[j.1] l[j.1 + 1] := by
      intro j
      have haux : ∀ (u : List S) (idx : ℕ) (hidx : idx + 1 < u.length),
          IsAdjPath adj u → adj u[idx] u[idx + 1] := by
        intro u
        induction u with
        | nil => intro idx hidx; simp at hidx
        | cons x xs ihu =>
          intro idx hidx hpu
          cases xs with
          | nil => simp at hidx
          | cons y ys =>
            cases idx with
            | zero => exact hpu.1
            | succ idx' => exact ihu idx' (by simpa using hidx) hpu.2
      exact haux l j.1 (by omega) hl_path
    let mid : Fin (m - 1) → E := fun j => Classical.choose (hl_adj j)
    have hmid_spec : ∀ j : Fin (m - 1),
        mid j ∈ U l[j.1].1 ∧ mid j ∈ U l[j.1 + 1].1 ∧ mid j ∈ C :=
      fun j => by
        have h := Classical.choose_spec (hl_adj j)
        exact ⟨h.1.1, h.1.2, h.2⟩
    let p : Fin (m + 1) → E := fun j =>
      if hj0 : j.1 = 0 then a
      else if hjm : j.1 = m then b
      else mid ⟨j.1 - 1, by omega⟩
    have hp0 : p 0 = a := by simp [p]
    have hpm : p (Fin.last m) = b := by simp [p, hm_pos.ne']
    have hp_mem : ∀ j : Fin (m + 1), p j ∈ C := by
      intro j
      by_cases hj0 : j.1 = 0
      · simp only [p, hj0, ↓reduceDIte]; exact ha
      · by_cases hjm : j.1 = m
        · simp only [p, hj0, hjm, hm_pos.ne', ↓reduceDIte]; exact hb
        · simp only [p, hj0, hjm, ↓reduceDIte]; exact (hmid_spec ⟨j.1 - 1, by omega⟩).2.2
    have hp_in_U : ∀ j : Fin m, p j.castSucc ∈ U l[j.1].1 ∧ p j.succ ∈ U l[j.1].1 := by
      intro j
      constructor
      · by_cases hj0 : j.1 = 0
        · simp only [p, Fin.val_castSucc, hj0, ↓reduceDIte, hl_head0]
          exact haU
        · have hjm : j.1 ≠ m := by omega
          simp only [p, Fin.val_castSucc, hj0, ↓reduceDIte, hjm]
          have := (hmid_spec ⟨j.1 - 1, by omega⟩).2.1
          dsimp only at this
          have hj_fin : (⟨j.1 - 1 + 1, by omega⟩ : Fin l.length) = ⟨j.1, j.2⟩ :=
            Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0))
          have hl_eq : l[j.1 - 1 + 1] = l[j.1] :=
            congrArg (fun k : Fin l.length => l[k.1]) hj_fin
          rwa [hl_eq] at this
      · by_cases hjm : j.1 + 1 = m
        · have h0 : j.1 + 1 ≠ 0 := by omega
          simp only [p, Fin.val_succ, h0, ↓reduceDIte, hjm, hm_pos.ne']
          have hl_eq : l[j.1] = ⟨i₁, hi₁S⟩ := by
            have hj_fin : (⟨j.1, j.2⟩ : Fin l.length) = ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ :=
              Fin.ext (Nat.eq_sub_of_add_eq hjm)
            exact (congrArg (fun k : Fin l.length => l[k.1]) hj_fin).trans hl_last_m
          rw [hl_eq]
          exact hbU
        · have h0 : j.1 + 1 ≠ 0 := by omega
          simp only [p, Fin.val_succ, h0, ↓reduceDIte, hjm]
          have := (hmid_spec ⟨j.1, by omega⟩).1
          simpa using this
    have hp_dist : ∀ j : Fin m, dist (p j.castSucc) (p j.succ) ≤ d l[j.1].1 := fun j =>
      hU_bound l[j.1].1 l[j.1].2 _ (hp_in_U j).1 _ (hp_in_U j).2
    let w : Fin m → ℝ := fun j => d l[j.1].1 + 1 / (m : ℝ)
    have hw_pos : ∀ j : Fin m, 0 < w j := fun j => by
      have := hd_nonneg l[j.1].1
      have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      linarith
    have hp_dist_w : ∀ j : Fin m, dist (p j.castSucc) (p j.succ) ≤ w j := fun j => by
      have := hp_dist j
      have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      linarith [this]
    have hW_le : ∑ j : Fin m, w j ≤ (μH[1] C).toReal + 3 := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hm_mul : (m : ℝ) * (1 / (m : ℝ)) = 1 := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        field_simp
      have h_inj : Function.Injective (fun j : Fin m => l[j.1].1) := by
        intro j₁ j₂ heq
        have heq' : l[j₁.1] = l[j₂.1] := Subtype.ext heq
        exact Fin.ext (hl_nodup.getElem_inj_iff.mp heq')
      have hd_sum : ∑ j : Fin m, d l[j.1].1 ≤ ∑ i ∈ S, d i := by
        calc ∑ j : Fin m, d l[j.1].1
            = ∑ i ∈ Finset.univ.image (fun j : Fin m => l[j.1].1), d i := by
              rw [Finset.sum_image (fun j₁ _ j₂ _ h => h_inj h)]
          _ ≤ ∑ i ∈ S, d i := Finset.sum_le_sum_of_subset_of_nonneg
              (fun i hi => by
                rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
                exact l[j.1].2)
              (fun i _ _ => hd_nonneg i)
      rw [hm_mul]
      linarith [hd_sum, hS_sum]
    have hp_δ : ∀ j : Fin m, dist (p j.castSucc) (p j.succ) ≤ 1 / (k + 1 : ℝ) :=
      fun j => (hp_dist j).trans (hd_le_δ l[j.1].1)
    exact ⟨m, hm_pos, p, w, hw_pos, hp0, hpm, hp_mem, hp_δ, hp_dist_w, hW_le⟩

lemma exists_approx_lipschitz_path {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hC_comp : IsCompact C) (hC_conn : IsConnected C) (hC_len : μH[1] C < ⊤)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (k : ℕ) :
    ∃ γ : Set.Icc (0 : ℝ) 1 →ᵇ E,
      γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = a ∧
      γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = b ∧
      LipschitzWith ⟨(μH[1] C).toReal + 3, by linarith [ENNReal.toReal_nonneg (a := μH[1] C)]⟩ γ ∧
      (∀ t, ∃ c ∈ C, dist (γ t) c ≤ 1 / (k + 1 : ℝ)) := by
  let M₀ : ℝ≥0 := ⟨(μH[1] C).toReal + 3, by linarith [ENNReal.toReal_nonneg (a := μH[1] C)]⟩
  obtain ⟨m, hm_pos, p, w, hw_pos, hp0, hpm, hp_mem, hp_δ, hp_dist_w, hW_le⟩ :=
    exists_chain_cover hC_comp hC_conn hC_len ha hb k
  have hW_le' : ∑ j : Fin m, w j ≤ (M₀ : ℝ) := hW_le
  have hlip : LipschitzWith M₀ (fun t : Set.Icc (0 : ℝ) 1 => piecewisePath p w t.1) := by
    have hcomp := (piecewisePath_lip p w hw_pos hp_dist_w hW_le').comp
      (LipschitzWith.subtype_val (Set.Icc (0 : ℝ) 1))
    rw [mul_one] at hcomp
    exact hcomp
  let γ : Set.Icc (0 : ℝ) 1 →ᵇ E :=
    BoundedContinuousFunction.mkOfCompact ⟨fun t => piecewisePath p w t.1, hlip.continuous⟩
  refine ⟨γ, ?_, ?_, hlip, fun t => ?_⟩
  · simp [γ, piecewisePath_zero p w hw_pos, hp0]
  · simp [γ, piecewisePath_one p w hw_pos, hpm]
  · obtain ⟨j, hj⟩ := piecewisePath_near hm_pos p w hw_pos hp_δ t.2
    exact ⟨p j, hp_mem j, hj⟩

lemma exists_lipschitz_path {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hC_comp : IsCompact C) (hC_conn : IsConnected C) (hC_len : μH[1] C < ⊤)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ (M : ℝ≥0) (γ : Set.Icc (0 : ℝ) 1 →ᵇ E),
      γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = a ∧
      γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = b ∧
      (∀ t, γ t ∈ C) ∧ LipschitzWith M γ := by
  let L : ℝ := (μH[1] C).toReal
  let M₀ : ℝ≥0 := ⟨L + 3, by linarith [ENNReal.toReal_nonneg (a := μH[1] C)]⟩
  have happrox : ∀ k : ℕ, ∃ γ : Set.Icc (0 : ℝ) 1 →ᵇ E,
      γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = a ∧
      γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = b ∧
      LipschitzWith M₀ γ ∧
      (∀ t, ∃ c ∈ C, dist (γ t) c ≤ 1 / (k + 1 : ℝ)) :=
    fun k => exists_approx_lipschitz_path hC_comp hC_conn hC_len ha hb k
  choose γ_seq hγ0 hγ1 hγ_lip hγ_near using happrox
  let s : Set E := closedBall a (M₀ : ℝ)
  have hs_comp : IsCompact s := isCompact_closedBall a (M₀ : ℝ)
  let A : Set (Set.Icc (0 : ℝ) 1 →ᵇ E) := Set.range γ_seq
  have hA_in : ∀ f ∈ A, ∀ t, f t ∈ s := by
    rintro _ ⟨k, rfl⟩ t
    simp only [s, mem_closedBall]
    calc dist (γ_seq k t) a = dist (γ_seq k t) (γ_seq k ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
          rw [hγ0 k]
      _ ≤ (M₀ : ℝ) * dist t ⟨0, left_mem_Icc.mpr zero_le_one⟩ := (hγ_lip k).dist_le_mul _ _
      _ ≤ (M₀ : ℝ) * 1 := by
          gcongr
          rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
          exact t.2.2
      _ = (M₀ : ℝ) := mul_one _
  have hA_eq : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) 1 → E) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => (M₀ : ℝ) * r) ?_ _ ?_
    · have hcont : Continuous (fun r : ℝ => (M₀ : ℝ) * r) := by fun_prop
      simpa using hcont.tendsto 0
    · rintro t₁ t₂ ⟨_, ⟨k, rfl⟩⟩
      exact (hγ_lip k).dist_le_mul t₁ t₂
  have hcl_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli s hs_comp A (fun f t hf => hA_in f hf t) hA_eq
  obtain ⟨γ, _, φ, hφ_mono, hφ_tend⟩ := hcl_comp.tendsto_subseq (fun k => subset_closure ⟨k, rfl⟩)
  refine ⟨M₀, γ, ?_, ?_, ?_, ?_⟩
  · have h_ev : Tendsto (fun k => γ_seq (φ k) ⟨0, left_mem_Icc.mpr zero_le_one⟩) atTop
        (𝓝 (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩)) :=
      ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) _).continuousAt.tendsto.comp hφ_tend
    have h_const : (fun k => γ_seq (φ k) ⟨0, left_mem_Icc.mpr zero_le_one⟩) = fun _ => a := by
      ext k; exact hγ0 (φ k)
    rw [h_const] at h_ev
    exact (tendsto_const_nhds_iff.mp h_ev).symm
  · have h_ev : Tendsto (fun k => γ_seq (φ k) ⟨1, right_mem_Icc.mpr zero_le_one⟩) atTop
        (𝓝 (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩)) :=
      ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) _).continuousAt.tendsto.comp hφ_tend
    have h_const : (fun k => γ_seq (φ k) ⟨1, right_mem_Icc.mpr zero_le_one⟩) = fun _ => b := by
      ext k; exact hγ1 (φ k)
    rw [h_const] at h_ev
    exact (tendsto_const_nhds_iff.mp h_ev).symm
  · intro t
    have h_ev : Tendsto (fun k => γ_seq (φ k) t) atTop (𝓝 (γ t)) :=
      ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) t).continuousAt.tendsto.comp hφ_tend
    choose c hc_mem hc_dist using fun k => hγ_near (φ k) t
    have hc_tend : Tendsto c atTop (𝓝 (γ t)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr ?_
      have h_zero : Tendsto (fun k => 1 / ((φ k : ℝ) + 1) + dist (γ_seq (φ k) t) (γ t))
          atTop (𝓝 0) := by
        simpa only [add_zero, Function.comp_apply] using
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).add
            (tendsto_iff_dist_tendsto_zero.mp h_ev)
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h_zero
      calc dist (c k) (γ t) ≤ dist (c k) (γ_seq (φ k) t) + dist (γ_seq (φ k) t) (γ t) :=
            dist_triangle _ _ _
        _ ≤ 1 / ((φ k : ℝ) + 1) + dist (γ_seq (φ k) t) (γ t) := by
            gcongr; rw [dist_comm]; exact hc_dist k
    exact hC_comp.isClosed.mem_of_tendsto hc_tend (Eventually.of_forall hc_mem)
  · refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
    have h1 : Tendsto (fun k => γ_seq (φ k) t₁) atTop (𝓝 (γ t₁)) :=
      ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) t₁).continuousAt.tendsto.comp hφ_tend
    have h2 : Tendsto (fun k => γ_seq (φ k) t₂) atTop (𝓝 (γ t₂)) :=
      ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) t₂).continuousAt.tendsto.comp hφ_tend
    have hd : Tendsto (fun k => dist (γ_seq (φ k) t₁) (γ_seq (φ k) t₂)) atTop
        (𝓝 (dist (γ t₁) (γ t₂))) := h1.dist h2
    exact le_of_tendsto hd (Eventually.of_forall fun k => (hγ_lip (φ k)).dist_le_mul t₁ t₂)

lemma exists_inj_lipschitz_path {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hC_comp : IsCompact C) (hC_conn : IsConnected C) (hC_len : μH[1] C < ⊤)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    ∃ γ : Set.Icc (0 : ℝ) 1 → E,
      Continuous γ ∧ Function.Injective γ ∧
      γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = a ∧
      γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = b ∧
      (∀ t, γ t ∈ C) := by
  let K : ℝ≥0 → Set (Set.Icc (0 : ℝ) 1 →ᵇ E) := fun M =>
    { γ | γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = a ∧
          γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = b ∧
          (∀ t, γ t ∈ C) ∧ LipschitzWith M γ }
  have hK_closed : ∀ M, IsClosed (K M) := by
    intro M
    have hK_eq : K M =
        { γ : Set.Icc (0 : ℝ) 1 →ᵇ E | γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = a } ∩
        ({ γ : Set.Icc (0 : ℝ) 1 →ᵇ E | γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = b } ∩
        ((⋂ t : Set.Icc (0 : ℝ) 1, (fun γ : Set.Icc (0 : ℝ) 1 →ᵇ E => γ t) ⁻¹' C) ∩
        (⋂ (t₁ : Set.Icc (0 : ℝ) 1) (t₂ : Set.Icc (0 : ℝ) 1),
          { γ : Set.Icc (0 : ℝ) 1 →ᵇ E | dist (γ t₁) (γ t₂) ≤ (M : ℝ) * dist t₁ t₂ }))) := by
      ext γ
      simp only [K, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        lipschitzWith_iff_dist_le_mul]
    rw [hK_eq]
    refine IsClosed.inter (isClosed_eq ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) _) continuous_const) ?_
    refine IsClosed.inter (isClosed_eq ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) _) continuous_const) ?_
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun t => hC_comp.isClosed.preimage ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) t)
    · refine isClosed_iInter fun t₁ => isClosed_iInter fun t₂ => ?_
      exact isClosed_le (((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) t₁).dist
        ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) t₂)) continuous_const
  obtain ⟨M₀, γ₀, h0, h1, hmem, hlip⟩ := exists_lipschitz_path hC_comp hC_conn hC_len ha hb
  let S : Set ℝ≥0 := { M | (K M).Nonempty }
  have hS_ne : S.Nonempty := ⟨M₀, γ₀, h0, h1, hmem, hlip⟩
  let M_inf : ℝ≥0 := sInf S
  let eps_nn : ℕ → ℝ≥0 := fun k => ⟨1 / (k + 1 : ℝ), by positivity⟩
  have hM_le : ∀ k : ℕ, ∃ M ∈ S, M ≤ M_inf + eps_nn k := by
    intro k
    have hlt : M_inf < M_inf + eps_nn k := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_add]
      have heps_pos : (0 : ℝ) < (eps_nn k : ℝ) := by
        change 0 < 1 / (k + 1 : ℝ)
        positivity
      linarith
    obtain ⟨M, hMS, hMlt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨M, hMS, hMlt.le⟩
  choose Mk hMk_mem hMk_le using hM_le
  choose γk hγk_mem using hMk_mem
  have hγk_in_big : ∀ k : ℕ, γk k ∈ K (M_inf + 1) := by
    intro k
    have hle : Mk k ≤ M_inf + 1 := by
      refine (hMk_le k).trans (add_le_add le_rfl ?_)
      rw [← NNReal.coe_le_coe]
      change 1 / (k + 1 : ℝ) ≤ 1
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    exact ⟨(hγk_mem k).1, (hγk_mem k).2.1, (hγk_mem k).2.2.1, (hγk_mem k).2.2.2.weaken hle⟩
  have hKbig_comp : IsCompact (K (M_inf + 1)) := by
    refine BoundedContinuousFunction.arzela_ascoli₂ C hC_comp (K (M_inf + 1)) (hK_closed _)
      (fun γ t hγ => hγ.2.2.1 t) ?_
    refine Metric.equicontinuous_of_continuity_modulus (fun r => ((M_inf + 1 : ℝ≥0) : ℝ) * r) ?_ _ ?_
    · have hcont : Continuous (fun r : ℝ => ((M_inf + 1 : ℝ≥0) : ℝ) * r) := by fun_prop
      simpa using hcont.tendsto 0
    · rintro t₁ t₂ ⟨γ, hγ⟩
      exact hγ.2.2.2.dist_le_mul t₁ t₂
  obtain ⟨γ, hγ_in, φ, hφ_mono, hφ_tend⟩ := hKbig_comp.tendsto_subseq hγk_in_big
  have hγ_lip : LipschitzWith M_inf γ := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
    have h1 : Tendsto (fun k => γk (φ k) t₁) atTop (𝓝 (γ t₁)) :=
      ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) t₁).continuousAt.tendsto.comp hφ_tend
    have h2 : Tendsto (fun k => γk (φ k) t₂) atTop (𝓝 (γ t₂)) :=
      ((fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous) t₂).continuousAt.tendsto.comp hφ_tend
    have hd : Tendsto (fun k => dist (γk (φ k) t₁) (γk (φ k) t₂)) atTop
        (𝓝 (dist (γ t₁) (γ t₂))) := h1.dist h2
    have h_rhs : Tendsto (fun k => (Mk (φ k) : ℝ) * dist t₁ t₂) atTop
        (𝓝 ((M_inf : ℝ) * dist t₁ t₂)) := by
      have hM_lim : Tendsto (fun k => (Mk (φ k) : ℝ)) atTop (𝓝 (M_inf : ℝ)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        have hle_M : (M_inf : ℝ) ≤ (Mk (φ k) : ℝ) :=
          NNReal.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S) ⟨γk (φ k), hγk_mem (φ k)⟩)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_M)]
        have := hMk_le (φ k)
        change (Mk (φ k) : ℝ) ≤ (M_inf : ℝ) + 1 / ((φ k : ℝ) + 1) at this
        dsimp only [Function.comp_apply]
        linarith
      exact hM_lim.mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' hd h_rhs fun k => (hγk_mem (φ k)).2.2.2.dist_le_mul t₁ t₂
  have hM_pos : 0 < M_inf := by
    by_contra h0
    have hMeq : M_inf = 0 := Subtype.ext (le_antisymm (NNReal.coe_le_coe.mpr (not_lt.mp h0)) M_inf.2)
    have hd := hγ_lip.dist_le_mul ⟨0, left_mem_Icc.mpr zero_le_one⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩
    rw [hγ_in.1, hγ_in.2.1, hMeq, NNReal.coe_zero, zero_mul] at hd
    exact hab (dist_le_zero.mp hd)
  refine ⟨γ, γ.continuous, ?_, hγ_in.1, hγ_in.2.1, hγ_in.2.2.1⟩
  suffices haux : ∀ s t : Set.Icc (0 : ℝ) 1, γ s = γ t → s.1 < t.1 → False by
    intro s t hst
    rcases lt_trichotomy s.1 t.1 with hlt | heq | hlt
    · exact False.elim (haux s t hst hlt)
    · exact Subtype.ext heq
    · exact False.elim (haux t s hst.symm hlt)
  intro s t hst hlt
  have hts_lt : t.1 - s.1 < 1 := by
    by_contra hge
    have hs0 : s.1 = 0 := by linarith [s.2.1, t.2.2]
    have ht1 : t.1 = 1 := by linarith [s.2.1, t.2.2]
    have hs' : s = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hs0
    have ht' : t = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht1
    rw [hs', ht', hγ_in.1, hγ_in.2.1] at hst
    exact hab hst
  let d : ℝ := 1 - (t.1 - s.1)
  have hd_pos : 0 < d := by linarith [s.2.1, t.2.2]
  have hd_lt : d < 1 := by linarith
  let d_nn : ℝ≥0 := ⟨d, hd_pos.le⟩
  let f_raw : Set.Icc (0 : ℝ) 1 → E := fun u =>
    if hu : d * u.1 ≤ s.1 then
      γ ⟨d * u.1, mul_nonneg hd_pos.le u.2.1, (mul_le_mul_of_nonneg_left u.2.2 hd_pos.le).trans (by linarith)⟩
    else
      γ ⟨d * u.1 + (t.1 - s.1), by linarith [not_le.mp hu, s.2.1, hlt],
        by have := mul_le_mul_of_nonneg_left u.2.2 hd_pos.le; dsimp [d] at *; linarith⟩
  have hf_lip : LipschitzWith (d_nn * M_inf) f_raw := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_
    wlog hu : u₁.1 ≤ u₂.1 generalizing u₁ u₂
    · rw [dist_comm, dist_comm u₁ u₂]
      exact this u₂ u₁ (le_of_not_ge hu)
    have hdu : d * u₁.1 ≤ d * u₂.1 := mul_le_mul_of_nonneg_left hu hd_pos.le
    by_cases h1 : d * u₁.1 ≤ s.1 <;> by_cases h2 : d * u₂.1 ≤ s.1
    · simp only [f_raw, h1, h2, ↓reduceDIte]
      calc dist (γ _) (γ _) ≤ (M_inf : ℝ) * dist _ _ := hγ_lip.dist_le_mul _ _
        _ = (M_inf : ℝ) * (d * u₂.1 - d * u₁.1) := by
            rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hdu)]
        _ = (d_nn * M_inf : ℝ≥0) * dist u₁ u₂ := by
            rw [dist_comm u₁ u₂, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu),
              NNReal.coe_mul, show (d_nn : ℝ) = d from rfl]
            ring
    · simp only [f_raw, h1, h2, ↓reduceDIte]
      have h1s : dist (γ ⟨d * u₁.1, mul_nonneg hd_pos.le u₁.2.1, by linarith [h1, s.2.2]⟩) (γ s) ≤
          (M_inf : ℝ) * (s.1 - d * u₁.1) := by
        calc dist (γ _) (γ s) ≤ (M_inf : ℝ) * dist _ s := hγ_lip.dist_le_mul _ _
          _ = (M_inf : ℝ) * (s.1 - d * u₁.1) := by
              rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
      have h2t : dist (γ t) (γ ⟨d * u₂.1 + (t.1 - s.1), by linarith [not_le.mp h2, s.2.1, hlt],
          by have := mul_le_mul_of_nonneg_left u₂.2.2 hd_pos.le; dsimp [d] at *; linarith⟩) ≤
          (M_inf : ℝ) * (d * u₂.1 - s.1) := by
        calc dist (γ t) (γ _) ≤ (M_inf : ℝ) * dist t _ := hγ_lip.dist_le_mul _ _
          _ = (M_inf : ℝ) * (d * u₂.1 - s.1) := by
              rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [not_le.mp h2])]
              ring_nf
      calc dist (γ _) (γ _) ≤ dist (γ _) (γ s) + dist (γ t) (γ _) := by
            rw [← hst]; exact dist_triangle _ _ _
        _ ≤ (M_inf : ℝ) * (s.1 - d * u₁.1) + (M_inf : ℝ) * (d * u₂.1 - s.1) := add_le_add h1s h2t
        _ = (d_nn * M_inf : ℝ≥0) * dist u₁ u₂ := by
            rw [dist_comm u₁ u₂, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu),
              NNReal.coe_mul, show (d_nn : ℝ) = d from rfl]
            ring
    · exfalso; exact h1 (hdu.trans h2)
    · simp only [f_raw, h1, h2, ↓reduceDIte]
      calc dist (γ _) (γ _) ≤ (M_inf : ℝ) * dist _ _ := hγ_lip.dist_le_mul _ _
        _ = (M_inf : ℝ) * (d * u₂.1 - d * u₁.1) := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hdu])]
            ring
        _ = (d_nn * M_inf : ℝ≥0) * dist u₁ u₂ := by
            rw [dist_comm u₁ u₂, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu),
              NNReal.coe_mul, show (d_nn : ℝ) = d from rfl]
            ring
  let f : Set.Icc (0 : ℝ) 1 →ᵇ E :=
    BoundedContinuousFunction.mkOfCompact ⟨f_raw, hf_lip.continuous⟩
  have hf_in : f ∈ K (d_nn * M_inf) := by
    refine ⟨?_, ?_, ?_, hf_lip⟩
    · change f_raw ⟨0, left_mem_Icc.mpr zero_le_one⟩ = a
      dsimp only [f_raw]
      rw [dif_pos (by simp [s.2.1])]
      trans γ ⟨0, left_mem_Icc.mpr zero_le_one⟩
      · exact congrArg γ (Subtype.ext (mul_zero d))
      · exact hγ_in.1
    · change f_raw ⟨1, right_mem_Icc.mpr zero_le_one⟩ = b
      dsimp only [f_raw]
      split_ifs with hd1
      · have hs_eq : d * 1 = s.1 := by dsimp [d] at hd1 ⊢; linarith [t.2.2]
        have ht1 : t.1 = 1 := by dsimp [d] at hd1; linarith [t.2.2]
        trans γ s
        · exact congrArg γ (Subtype.ext hs_eq)
        · rw [hst]
          trans γ ⟨1, right_mem_Icc.mpr zero_le_one⟩
          · exact congrArg γ (Subtype.ext ht1)
          · exact hγ_in.2.1
      · trans γ ⟨1, right_mem_Icc.mpr zero_le_one⟩
        · exact congrArg γ (Subtype.ext (by dsimp [d]; ring))
        · exact hγ_in.2.1
    · intro u
      change f_raw u ∈ C
      dsimp only [f_raw]
      split_ifs <;> exact hγ_in.2.2.1 _
  have hM_le' : M_inf ≤ d_nn * M_inf := csInf_le (OrderBot.bddBelow S) ⟨f, hf_in⟩
  have hM_lt' : d_nn * M_inf < M_inf := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul]
    exact mul_lt_of_lt_one_left hM_pos hd_lt
  exact absurd hM_le' (not_le.mpr hM_lt')

/-! ### Section 3: Tree approximation inside `C` -/

structure ArcItem {E : Type*} [TopologicalSpace E] (C : Set E) where
  γ : Set.Icc (0 : ℝ) 1 → E
  cont : Continuous γ
  inj : Function.Injective γ
  mem : ∀ t, γ t ∈ C
  t₀ : ℝ
  ht₀_ge : 0 ≤ t₀
  ht₀_lt : t₀ < 1

noncomputable def arcSet {E : Type*} [TopologicalSpace E] {C : Set E} (a : ArcItem C) : Set E :=
  a.γ '' { t : Set.Icc (0 : ℝ) 1 | a.t₀ ≤ t.1 }

noncomputable def arcOpenSet {E : Type*} [TopologicalSpace E] {C : Set E} (a : ArcItem C) : Set E :=
  a.γ '' { t : Set.Icc (0 : ℝ) 1 | a.t₀ < t.1 }

lemma arcSet_isCompact {E : Type*} [TopologicalSpace E] {C : Set E} (a : ArcItem C) :
    IsCompact (arcSet a) := by
  have hsub : IsCompact { t : Set.Icc (0 : ℝ) 1 | a.t₀ ≤ t.1 } :=
    IsCompact.of_isClosed_subset isCompact_univ
      (isClosed_le continuous_const continuous_subtype_val) (subset_univ _)
  exact hsub.image a.cont

lemma arcOpenSet_measurableSet_of_gt {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (a : ArcItem C) (s₀ : ℝ) :
    MeasurableSet (a.γ '' { t : Set.Icc (0 : ℝ) 1 | s₀ < t.1 }) := by
  have heq : { t : Set.Icc (0 : ℝ) 1 | s₀ < t.1 } =
      ⋃ k : ℕ, { t : Set.Icc (0 : ℝ) 1 | s₀ + 1 / (k + 1 : ℝ) ≤ t.1 } := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      linarith
  rw [heq, image_iUnion]
  refine MeasurableSet.iUnion fun k => ?_
  have hsub : IsCompact { t : Set.Icc (0 : ℝ) 1 | s₀ + 1 / (k + 1 : ℝ) ≤ t.1 } :=
    IsCompact.of_isClosed_subset isCompact_univ
      (isClosed_le continuous_const continuous_subtype_val) (subset_univ _)
  exact (hsub.image a.cont).measurableSet

lemma arcOpenSet_measurableSet {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (a : ArcItem C) : MeasurableSet (arcOpenSet a) :=
  arcOpenSet_measurableSet_of_gt a a.t₀

lemma arcSet_eq_insert_arcOpenSet {E : Type*} [TopologicalSpace E] {C : Set E} (a : ArcItem C) :
    arcSet a = insert (a.γ ⟨a.t₀, a.ht₀_ge, a.ht₀_lt.le⟩) (arcOpenSet a) := by
  ext x
  simp only [arcSet, arcOpenSet, mem_image, mem_ofPred_eq, mem_insert_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht with h | h
    · left; congr 1; exact Subtype.ext h.symm
    · right; exact ⟨t, h, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨⟨a.t₀, a.ht₀_ge, a.ht₀_lt.le⟩, le_rfl, rfl⟩
    · exact ⟨t, ht.le, rfl⟩

lemma exists_arc_cover {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hC_comp : IsCompact C) (hC_conn : IsConnected C) (hC_len : μH[1] C < ⊤)
    (p₀ : E) (hp₀ : p₀ ∈ C) (ps : List E) (hps : ∀ p ∈ ps, p ∈ C) :
    ∃ arcs : List (ArcItem C),
      (∀ i : Fin arcs.length,
        arcs[i].γ ⟨arcs[i].t₀, arcs[i].ht₀_ge, arcs[i].ht₀_lt.le⟩ ∈
          ({p₀} ∪ ⋃ (j : Fin arcs.length) (_ : j.1 < i.1), arcSet arcs[j])) ∧
      (∀ i : Fin arcs.length,
        Disjoint (arcOpenSet arcs[i])
          ({p₀} ∪ ⋃ (j : Fin arcs.length) (_ : j.1 < i.1), arcSet arcs[j])) ∧
      (∀ p ∈ ps, p ∈ ({p₀} ∪ ⋃ (i : Fin arcs.length), arcSet arcs[i])) := by
  induction ps with
  | nil =>
    refine ⟨[], fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun p hp => by cases hp⟩
  | cons q qs ih =>
    obtain ⟨arcs, h_start, h_disj, h_cov⟩ := ih (fun p hp => hps p (List.mem_cons_of_mem q hp))
    let U : Set E := {p₀} ∪ ⋃ (i : Fin arcs.length), arcSet arcs[i]
    by_cases hq : q ∈ U
    · refine ⟨arcs, h_start, h_disj, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hq
      · exact h_cov p hp'
    · have hqC : q ∈ C := hps q List.mem_cons_self
      have hne : p₀ ≠ q := fun h => hq (by subst h; exact Or.inl rfl)
      obtain ⟨γ, hγ_cont, hγ_inj, hγ0, hγ1, hγ_mem⟩ :=
        exists_inj_lipschitz_path hC_comp hC_conn hC_len hp₀ hqC hne
      have hU_comp : IsCompact U :=
        isCompact_singleton.union (isCompact_iUnion fun i => arcSet_isCompact arcs[i])
      let S_set : Set ℝ := { t : ℝ | ∃ ht : t ∈ Icc (0 : ℝ) 1, γ ⟨t, ht⟩ ∈ U }
      have h0S : 0 ∈ S_set := ⟨left_mem_Icc.mpr zero_le_one, by rw [hγ0]; exact Or.inl rfl⟩
      have hS_bdd : BddAbove S_set := ⟨1, fun t ht => ht.1.2⟩
      let t₀ : ℝ := sSup S_set
      have hS_closed : IsClosed S_set := by
        have : S_set = (Subtype.val) '' { u : Set.Icc (0 : ℝ) 1 | γ u ∈ U } := by
          ext t
          simp only [S_set, mem_ofPred_eq, mem_image, Subtype.exists]
          constructor
          · rintro ⟨ht, hmem⟩; exact ⟨t, ht, hmem, rfl⟩
          · rintro ⟨u, hu, hmem, rfl⟩; exact ⟨hu, hmem⟩
        rw [this]
        have hcomp_u : IsCompact { u : Set.Icc (0 : ℝ) 1 | γ u ∈ U } :=
          IsCompact.of_isClosed_subset isCompact_univ
            (hU_comp.isClosed.preimage hγ_cont) (subset_univ _)
        exact (hcomp_u.image continuous_subtype_val).isClosed
      have ht₀_mem : t₀ ∈ S_set := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
      have ht₀_ge : 0 ≤ t₀ := ht₀_mem.1.1
      have ht₀_lt : t₀ < 1 := by
        rcases eq_or_lt_of_le ht₀_mem.1.2 with h1 | h1
        · exfalso
          have hmem1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∈ U := by
            have := ht₀_mem.2
            convert this using 2
            exact Subtype.ext h1.symm
          rw [hγ1] at hmem1
          exact hq hmem1
        · exact h1
      let a_new : ArcItem C := ⟨γ, hγ_cont, hγ_inj, hγ_mem, t₀, ht₀_ge, ht₀_lt⟩
      let arcs' := arcs ++ [a_new]
      have h_len_arcs' : arcs'.length = arcs.length + 1 := List.length_append
      have h_arcs'_lt : ∀ j : Fin arcs.length, j.1 < arcs'.length := fun j => by
        rw [h_len_arcs']; exact Nat.lt_succ_of_lt j.isLt
      have h_pt_eq : ∀ {a₁ a₂ : ArcItem C}, a₁ = a₂ →
          a₁.γ ⟨a₁.t₀, a₁.ht₀_ge, a₁.ht₀_lt.le⟩ =
            a₂.γ ⟨a₂.t₀, a₂.ht₀_ge, a₂.ht₀_lt.le⟩ := by
        rintro a _ rfl; rfl
      refine ⟨arcs', ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i.1 < arcs.length
        · have hi_eq : arcs'[i] = arcs[(⟨i.1, hi⟩ : Fin arcs.length)] :=
            List.getElem_append_left (as := arcs) (bs := [a_new]) hi
          have hst := h_start ⟨i.1, hi⟩
          have h_pref_eq :
              ({p₀} ∪ ⋃ (j : Fin arcs'.length) (_ : j.1 < i.1), arcSet arcs'[j]) =
              ({p₀} ∪ ⋃ (j : Fin arcs.length) (_ : j.1 < (⟨i.1, hi⟩ : Fin arcs.length).1),
                arcSet arcs[j]) := by
            ext x
            simp only [mem_union, mem_singleton_iff, mem_iUnion, exists_prop]
            constructor
            · rintro (rfl | ⟨j, hj, hxj⟩)
              · exact Or.inl rfl
              · right
                refine ⟨⟨j.1, hj.trans hi⟩, hj, ?_⟩
                have hj_eq : arcs'[j] = arcs[(⟨j.1, hj.trans hi⟩ : Fin arcs.length)] :=
                  List.getElem_append_left (as := arcs) (bs := [a_new]) (hj.trans hi)
                rwa [← hj_eq]
            · rintro (rfl | ⟨j, hj, hxj⟩)
              · exact Or.inl rfl
              · right
                refine ⟨⟨j.1, h_arcs'_lt j⟩, hj, ?_⟩
                have hj_eq : arcs'[(⟨j.1, h_arcs'_lt j⟩ : Fin arcs'.length)] = arcs[j] :=
                  List.getElem_append_left (as := arcs) (bs := [a_new]) j.isLt
                rwa [hj_eq]
          rw [h_pref_eq]
          rw [h_pt_eq hi_eq]
          exact hst
        · have hi_eq : i.1 = arcs.length := by
            have hi_lt : i.1 < arcs.length + 1 := h_len_arcs' ▸ i.isLt
            omega
          have h_elt : arcs'[i] = a_new := by
            have h_fin_eq : arcs'[i] =
                arcs'[(⟨arcs.length, by rw [h_len_arcs']; exact Nat.lt_succ_self _⟩ : Fin arcs'.length)] :=
              congrArg (fun k : Fin arcs'.length => arcs'[k]) (Fin.ext hi_eq)
            rw [h_fin_eq]
            dsimp only [arcs']
            change (arcs ++ [a_new])[arcs.length] = a_new
            simp only [List.getElem_append_right le_rfl, List.getElem_singleton]
          have h_mem_u : a_new.γ ⟨t₀, ht₀_mem.1⟩ ∈ U := ht₀_mem.2
          have h_eq_u : ({p₀} ∪ ⋃ (j : Fin arcs'.length) (_ : j.1 < i.1), arcSet arcs'[j]) = U := by
            ext x
            simp only [U, mem_union, mem_singleton_iff, mem_iUnion, exists_prop]
            constructor
            · rintro (rfl | ⟨j, hj, hxj⟩)
              · exact Or.inl rfl
              · right
                have hj' : j.1 < arcs.length := by omega
                refine ⟨⟨j.1, hj'⟩, ?_⟩
                have hj_eq : arcs'[j] = arcs[(⟨j.1, hj'⟩ : Fin arcs.length)] :=
                  List.getElem_append_left (as := arcs) (bs := [a_new]) hj'
                rwa [← hj_eq]
            · rintro (rfl | ⟨j, hxj⟩)
              · exact Or.inl rfl
              · right
                refine ⟨⟨j.1, h_arcs'_lt j⟩, by rw [hi_eq]; exact j.isLt, ?_⟩
                have hj_eq : arcs'[(⟨j.1, h_arcs'_lt j⟩ : Fin arcs'.length)] = arcs[j] :=
                  List.getElem_append_left (as := arcs) (bs := [a_new]) j.isLt
                rwa [hj_eq]
          rw [h_eq_u]
          rw [h_pt_eq h_elt]
          exact h_mem_u
      · intro i
        by_cases hi : i.1 < arcs.length
        · have hd := h_disj ⟨i.1, hi⟩
          have hi_eq : arcs'[i] = arcs[(⟨i.1, hi⟩ : Fin arcs.length)] :=
            List.getElem_append_left (as := arcs) (bs := [a_new]) hi
          rw [Set.disjoint_left] at hd ⊢
          intro x hx1 hx2
          apply hd
          · rwa [← hi_eq]
          · rcases hx2 with rfl | hx2
            · exact Or.inl rfl
            · right
              simp only [mem_iUnion, exists_prop] at hx2 ⊢
              rcases hx2 with ⟨j, hj, hxj⟩
              refine ⟨⟨j.1, hj.trans hi⟩, hj, ?_⟩
              have hj_eq : arcs'[j] = arcs[(⟨j.1, hj.trans hi⟩ : Fin arcs.length)] :=
                List.getElem_append_left (as := arcs) (bs := [a_new]) (hj.trans hi)
              rwa [← hj_eq]
        · have hi_eq : i.1 = arcs.length := by
            have hi_lt : i.1 < arcs.length + 1 := h_len_arcs' ▸ i.isLt
            omega
          have h_elt : arcs'[i] = a_new := by
            have h_fin_eq : arcs'[i] =
                arcs'[(⟨arcs.length, by rw [h_len_arcs']; exact Nat.lt_succ_self _⟩ : Fin arcs'.length)] :=
              congrArg (fun k : Fin arcs'.length => arcs'[k]) (Fin.ext hi_eq)
            rw [h_fin_eq]
            dsimp only [arcs']
            change (arcs ++ [a_new])[arcs.length] = a_new
            simp only [List.getElem_append_right le_rfl, List.getElem_singleton]
          rw [Set.disjoint_left]
          intro x hx1 hx2
          rcases hx1 with ⟨t, ht, rfl⟩
          have ht_gt : t₀ < t.1 := by
            rw [h_elt] at ht
            exact ht
          have hx_in_U : a_new.γ t ∈ U := by
            rw [← h_elt]
            rcases hx2 with hx2 | hx2
            · exact Or.inl hx2
            · right
              simp only [mem_iUnion, exists_prop] at hx2 ⊢
              rcases hx2 with ⟨j, hj, hxj⟩
              have hj' : j.1 < arcs.length := by omega
              refine ⟨⟨j.1, hj'⟩, ?_⟩
              have hjeq : arcs'[j] = arcs[(⟨j.1, hj'⟩ : Fin arcs.length)] :=
                List.getElem_append_left (as := arcs) (bs := [a_new]) hj'
              rwa [← hjeq]
          have ht_in_S : t.1 ∈ S_set := ⟨t.2, hx_in_U⟩
          have hle := le_csSup hS_bdd ht_in_S
          exact absurd hle (not_le.mpr ht_gt)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · right
          have hk_lt : arcs.length < arcs'.length := by rw [h_len_arcs']; exact Nat.lt_succ_self _
          refine mem_iUnion.mpr ⟨⟨arcs.length, hk_lt⟩, ?_⟩
          have h_last : arcs'[(⟨arcs.length, hk_lt⟩ : Fin arcs'.length)] = a_new := by
            dsimp only [arcs']
            change (arcs ++ [a_new])[arcs.length] = a_new
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
          rw [h_last]
          exact ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, ht₀_lt.le, hγ1⟩
        · rcases h_cov p hp' with rfl | hpU
          · exact Or.inl rfl
          · right
            rcases mem_iUnion.mp hpU with ⟨j, hj⟩
            refine mem_iUnion.mpr ⟨⟨j.1, h_arcs'_lt j⟩, ?_⟩
            have hjeq : arcs'[(⟨j.1, h_arcs'_lt j⟩ : Fin arcs'.length)] = arcs[j] :=
              List.getElem_append_left (as := arcs) (bs := [a_new]) j.isLt
            rwa [hjeq]

structure TreeData (E : Type*) where
  r : ℕ
  pts : Fin (r + 1) → E
  parent : ∀ k : Fin r, Fin (k.1 + 1)

def TreeData.parentFin {E : Type*} (T : TreeData E) (k : Fin T.r) : Fin (T.r + 1) :=
  ⟨(T.parent k).1, Nat.lt_trans (T.parent k).isLt (Nat.succ_lt_succ k.isLt)⟩

noncomputable def TreeData.edgeSum {E : Type*} [PseudoMetricSpace E] (T : TreeData E) : ℝ :=
  ∑ k : Fin T.r, dist (T.pts (T.parentFin k)) (T.pts k.succ)

lemma TreeData.edgeSum_eq_parentFin {E : Type*} [PseudoMetricSpace E] (T : TreeData E) :
    T.edgeSum = ∑ k : Fin T.r, dist (T.pts (T.parentFin k)) (T.pts k.succ) :=
  rfl

lemma TreeData.edgeSum_nonneg {E : Type*} [PseudoMetricSpace E] (T : TreeData E) :
    0 ≤ T.edgeSum :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

def TreeData.snoc {E : Type*} (T : TreeData E) (y : E) (q : Fin (T.r + 1)) : TreeData E where
  r := T.r + 1
  pts := Fin.snoc T.pts y
  parent k := if hk : k.1 < T.r then T.parent ⟨k.1, hk⟩
    else ⟨q.1, by have := k.isLt; have := q.isLt; omega⟩

lemma TreeData.snoc_pts_castSucc {E : Type*} (T : TreeData E) (y : E) (q : Fin (T.r + 1))
    (i : Fin (T.r + 1)) : (T.snoc y q).pts i.castSucc = T.pts i := by
  dsimp only [TreeData.snoc]
  rw [Fin.snoc_castSucc]

lemma TreeData.snoc_pts_last {E : Type*} (T : TreeData E) (y : E) (q : Fin (T.r + 1)) :
    (T.snoc y q).pts (Fin.last (T.r + 1)) = y := by
  dsimp only [TreeData.snoc]
  rw [Fin.snoc_last]

lemma TreeData.edgeSum_snoc {E : Type*} [PseudoMetricSpace E]
    (T : TreeData E) (y : E) (q : Fin (T.r + 1)) :
    (T.snoc y q).edgeSum = T.edgeSum + dist (T.pts q) y := by
  simp only [TreeData.edgeSum]
  change (∑ k : Fin (T.r + 1),
      dist ((T.snoc y q).pts ((T.snoc y q).parentFin k)) ((T.snoc y q).pts k.succ)) =
    (∑ k : Fin T.r, dist (T.pts (T.parentFin k)) (T.pts k.succ)) + dist (T.pts q) y
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (T.snoc y q).parentFin k.castSucc = (T.parentFin k).castSucc := by
      ext
      simp [TreeData.parentFin, TreeData.snoc, k.isLt]
    have h2 : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
    rw [h1, h2, TreeData.snoc_pts_castSucc, TreeData.snoc_pts_castSucc]
  · have h1 : (T.snoc y q).parentFin (Fin.last T.r) = q.castSucc := by
      ext
      simp [TreeData.parentFin, TreeData.snoc]
    have h2 : (Fin.last T.r).succ = Fin.last (T.r + 1) := Fin.ext rfl
    rw [h1, h2, TreeData.snoc_pts_castSucc, TreeData.snoc_pts_last]

def TreeData.addArc {E : Type*} [TopologicalSpace E] {C : Set E} (a : ArcItem C) :
    (T : TreeData E) → Fin (T.r + 1) → List (Set.Icc (0 : ℝ) 1) → TreeData E
  | T, _, [] => T
  | T, q, s :: ss =>
    TreeData.addArc a (T.snoc (a.γ s) q) (Fin.last (T.r + 1)) ss

lemma TreeData.addArc_mem {E : Type*} [TopologicalSpace E] {C : Set E} (a : ArcItem C)
    (T : TreeData E) (q : Fin (T.r + 1)) (ss : List (Set.Icc (0 : ℝ) 1)) :
    (∀ i, T.pts i ∈ C) →
    (∀ i, (TreeData.addArc a T q ss).pts i ∈ C) := by
  induction ss generalizing T q with
  | nil => intro h; exact h
  | cons s ss ih =>
    intro h
    apply ih
    intro i
    induction i using Fin.lastCases with
    | last =>
      change (T.snoc (a.γ s) q).pts (Fin.last (T.r + 1)) ∈ C
      rw [TreeData.snoc_pts_last]
      exact a.mem s
    | cast j =>
      let j' : Fin (T.r + 1) := j
      change (T.snoc (a.γ s) q).pts j'.castSucc ∈ C
      rw [TreeData.snoc_pts_castSucc]
      exact h j'

lemma TreeData.addArc_preserves {E : Type*} [TopologicalSpace E] {C : Set E} (a : ArcItem C)
    (T : TreeData E) (q : Fin (T.r + 1)) (ss : List (Set.Icc (0 : ℝ) 1))
    {x : E} (hx : x ∈ Set.range T.pts) :
    x ∈ Set.range (TreeData.addArc a T q ss).pts := by
  induction ss generalizing T q with
  | nil => exact hx
  | cons s ss ih =>
    apply ih
    rcases hx with ⟨i, rfl⟩
    exact ⟨i.castSucc, T.snoc_pts_castSucc (a.γ s) q i⟩

lemma TreeData.addArc_contains {E : Type*} [TopologicalSpace E] {C : Set E} (a : ArcItem C)
    (T : TreeData E) (q : Fin (T.r + 1)) (ss : List (Set.Icc (0 : ℝ) 1))
    {s : Set.Icc (0 : ℝ) 1} (hs : s ∈ ss) :
    a.γ s ∈ Set.range (TreeData.addArc a T q ss).pts := by
  induction ss generalizing T q with
  | nil => cases hs
  | cons s₀ ss ih =>
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact TreeData.addArc_preserves a (T.snoc (a.γ s) q) (Fin.last (T.r + 1)) ss
        ⟨Fin.last (T.r + 1), T.snoc_pts_last (a.γ s) q⟩
    · exact ih _ _ hs'

lemma TreeData.addArc_edgeSum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {C : Set E} (a : ArcItem C)
    (T : TreeData E) (q : Fin (T.r + 1)) (s₀ : Set.Icc (0 : ℝ) 1)
    (hq : T.pts q = a.γ s₀)
    (ss : List (Set.Icc (0 : ℝ) 1))
    (h_strict : List.Pairwise (fun u v : Set.Icc (0 : ℝ) 1 => u.1 < v.1) (s₀ :: ss)) :
    T.edgeSum ≤ (TreeData.addArc a T q ss).edgeSum ∧
      ENNReal.ofReal ((TreeData.addArc a T q ss).edgeSum - T.edgeSum) ≤
        μH[1] (a.γ '' { t : Set.Icc (0 : ℝ) 1 | s₀.1 < t.1 }) := by
  induction ss generalizing T q s₀ with
  | nil =>
    exact ⟨le_rfl, by simp [TreeData.addArc]⟩
  | cons s₁ ss ih =>
    have hs₀₁ : s₀.1 < s₁.1 := (List.pairwise_cons.mp h_strict).1 s₁ List.mem_cons_self
    have h_sub_strict : List.Pairwise (fun u v : Set.Icc (0 : ℝ) 1 => u.1 < v.1) (s₁ :: ss) :=
      (List.pairwise_cons.mp h_strict).2
    let T' := T.snoc (a.γ s₁) q
    have hq' : T'.pts (Fin.last (T.r + 1)) = a.γ s₁ := T.snoc_pts_last (a.γ s₁) q
    obtain ⟨h_tail_mono, h_tail_le⟩ := ih T' (Fin.last (T.r + 1)) s₁ hq' h_sub_strict
    have hT'_eq : T'.edgeSum = T.edgeSum + dist (a.γ s₀) (a.γ s₁) := by
      rw [TreeData.edgeSum_snoc, hq]
    have h_mono : T.edgeSum ≤ (TreeData.addArc a T q (s₁ :: ss)).edgeSum := by
      calc T.edgeSum ≤ T'.edgeSum := by rw [hT'_eq]; exact le_add_of_nonneg_right dist_nonneg
        _ ≤ (TreeData.addArc a T' (Fin.last (T.r + 1)) ss).edgeSum := h_tail_mono
    refine ⟨h_mono, ?_⟩
    let piece1 : Set E := a.γ '' { t : Set.Icc (0 : ℝ) 1 | s₀.1 < t.1 ∧ t.1 ≤ s₁.1 }
    let piece2 : Set E := a.γ '' { t : Set.Icc (0 : ℝ) 1 | s₁.1 < t.1 }
    have h_meas1 : MeasurableSet piece1 := by
      have heq : { t : Set.Icc (0 : ℝ) 1 | s₀.1 < t.1 ∧ t.1 ≤ s₁.1 } =
          ⋃ k : ℕ, { t : Set.Icc (0 : ℝ) 1 | s₀.1 + 1 / (k + 1 : ℝ) ≤ t.1 ∧ t.1 ≤ s₁.1 } := by
        ext t; simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
          exact ⟨k, by linarith, h2⟩
        · rintro ⟨k, h1, h2⟩
          have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
          exact ⟨by linarith, h2⟩
      dsimp only [piece1]
      rw [heq, image_iUnion]
      refine MeasurableSet.iUnion fun k => ?_
      have hcomp : IsCompact { t : Set.Icc (0 : ℝ) 1 | s₀.1 + 1 / (k + 1 : ℝ) ≤ t.1 ∧ t.1 ≤ s₁.1 } :=
        IsCompact.of_isClosed_subset isCompact_univ
          ((isClosed_le continuous_const continuous_subtype_val).inter
            (isClosed_le continuous_subtype_val continuous_const)) (subset_univ _)
      exact (hcomp.image a.cont).measurableSet
    have h_meas2 : MeasurableSet piece2 := arcOpenSet_measurableSet_of_gt a s₁.1
    have h_disj : Disjoint piece1 piece2 := by
      rw [Set.disjoint_left]
      rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      have h_eq12 : t₂.1 = t₁.1 := congrArg Subtype.val (a.inj heq)
      have ht₁' : s₀.1 < t₁.1 ∧ t₁.1 ≤ s₁.1 := ht₁
      have ht₂' : s₁.1 < t₂.1 := ht₂
      linarith [ht₁'.2, ht₂', h_eq12]
    have h_union : piece1 ∪ piece2 ⊆ a.γ '' { t : Set.Icc (0 : ℝ) 1 | s₀.1 < t.1 } := by
      rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t, ht.1, rfl⟩
      · exact ⟨t, hs₀₁.trans ht, rfl⟩
    have h_edge1 : ENNReal.ofReal (dist (a.γ s₀) (a.γ s₁)) ≤ μH[1] piece1 := by
      let seg_set : Set E := a.γ '' { t : Set.Icc (0 : ℝ) 1 | s₀.1 ≤ t.1 ∧ t.1 ≤ s₁.1 }
      have h_conn : IsConnected seg_set := by
        have h_ic : IsConnected { t : Set.Icc (0 : ℝ) 1 | s₀.1 ≤ t.1 ∧ t.1 ≤ s₁.1 } := by
          have heq : { t : Set.Icc (0 : ℝ) 1 | s₀.1 ≤ t.1 ∧ t.1 ≤ s₁.1 } = Icc s₀ s₁ := rfl
          rw [heq]
          exact isConnected_Icc (Subtype.coe_le_coe.mp hs₀₁.le)
        exact h_ic.image a.γ a.cont.continuousOn
      have h_ed := edist_le_hausdorffMeasure_of_isConnected h_conn
        ⟨s₀, ⟨le_rfl, hs₀₁.le⟩, rfl⟩ ⟨s₁, ⟨hs₀₁.le, le_rfl⟩, rfl⟩
      have h_sub_seg : seg_set ⊆ insert (a.γ s₀) piece1 := by
        rintro _ ⟨t, ht, rfl⟩
        rcases eq_or_lt_of_le ht.1 with h | h
        · left; congr 1; exact Subtype.ext h.symm
        · right; exact ⟨t, ⟨h, ht.2⟩, rfl⟩
      have h_null : μH[1] ({a.γ s₀} : Set E) = 0 := by
        have := MeasureTheory.Measure.nullSingletonClass_hausdorff E one_pos
        simp
      rw [← edist_dist]
      calc edist (a.γ s₀) (a.γ s₁) ≤ μH[1] seg_set := h_ed
        _ ≤ μH[1] (insert (a.γ s₀) piece1) := measure_mono h_sub_seg
        _ ≤ μH[1] ({a.γ s₀} : Set E) + μH[1] piece1 := measure_union_le _ _
        _ = μH[1] piece1 := by rw [h_null, zero_add]
    have hsplit : (TreeData.addArc a T' (Fin.last (T.r + 1)) ss).edgeSum - T.edgeSum =
        dist (a.γ s₀) (a.γ s₁) +
          ((TreeData.addArc a T' (Fin.last (T.r + 1)) ss).edgeSum - T'.edgeSum) := by
      rw [hT'_eq]; ring
    change ENNReal.ofReal ((TreeData.addArc a T' (Fin.last (T.r + 1)) ss).edgeSum - T.edgeSum) ≤ _
    rw [hsplit, ENNReal.ofReal_add dist_nonneg (sub_nonneg.mpr h_tail_mono)]
    calc ENNReal.ofReal (dist (a.γ s₀) (a.γ s₁)) +
          ENNReal.ofReal ((TreeData.addArc a T' (Fin.last (T.r + 1)) ss).edgeSum - T'.edgeSum)
        ≤ μH[1] piece1 + μH[1] piece2 := add_le_add h_edge1 h_tail_le
      _ = μH[1] (piece1 ∪ piece2) := (measure_union h_disj h_meas2).symm
      _ ≤ μH[1] (a.γ '' { t : Set.Icc (0 : ℝ) 1 | s₀.1 < t.1 }) := measure_mono h_union

lemma pairwise_lt_of_nodup_pairwise_le (l : List (Set.Icc (0 : ℝ) 1))
    (hnodup : l.Nodup) (hle : l.Pairwise (fun u v : Set.Icc (0 : ℝ) 1 => u.1 ≤ v.1)) :
    l.Pairwise (fun u v : Set.Icc (0 : ℝ) 1 => u.1 < v.1) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.pairwise_cons] at hle ⊢
    refine ⟨fun b hb => ?_, ih hnodup.2 hle.2⟩
    have hle_ab := hle.1 b hb
    have hne : a ≠ b := fun h => hnodup.1 (h ▸ hb)
    exact lt_of_le_of_ne hle_ab (fun h => hne (Subtype.ext h))

lemma exists_tree_approx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hC_comp : IsCompact C) (hC_conn : IsConnected C) (hC_len : μH[1] C < ⊤)
    (F : Finset E) (hF_ne : F.Nonempty) (hF_sub : ↑F ⊆ C) :
    ∃ T : TreeData E,
      (∀ i, T.pts i ∈ C) ∧
      ↑F ⊆ Set.range T.pts ∧
      T.edgeSum ≤ (μH[1] C).toReal := by
  classical
  obtain ⟨p₀, hp₀F⟩ := hF_ne
  have hp₀C : p₀ ∈ C := hF_sub hp₀F
  obtain ⟨arcs, h_start, h_disj, h_cov⟩ :=
    exists_arc_cover hC_comp hC_conn hC_len p₀ hp₀C F.toList (fun p hp => hF_sub (Finset.mem_toList.mp hp))
  let prefixSet : ℕ → Set E := fun k =>
    {p₀} ∪ ⋃ (j : Fin arcs.length) (_ : j.1 < k), arcSet arcs[j]
  have h_prefix_open : ∀ k, prefixSet k = {p₀} ∪ ⋃ (j : Fin arcs.length) (_ : j.1 < k), arcOpenSet arcs[j] := by
    intro k
    induction k with
    | zero => simp [prefixSet]
    | succ k ih =>
      by_cases hk : k < arcs.length
      · have h_eq1 : prefixSet (k + 1) = prefixSet k ∪ arcSet arcs[k] := by
          ext x
          simp only [prefixSet, mem_union, mem_singleton_iff, mem_iUnion, exists_prop]
          constructor
          · rintro (rfl | ⟨j, hj, hxj⟩)
            · exact Or.inl (Or.inl rfl)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · exact Or.inl (Or.inr ⟨j, hlt, hxj⟩)
              · right
                have hjeq : j = ⟨k, hk⟩ := Fin.ext heq
                subst j
                exact hxj
          · rintro ((rfl | ⟨j, hj, hxj⟩) | hxk)
            · exact Or.inl rfl
            · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self k), hxj⟩
            · exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hxk⟩
        have h_eq2 : ({p₀} ∪ ⋃ (j : Fin arcs.length) (_ : j.1 < k + 1), arcOpenSet arcs[j]) =
            ({p₀} ∪ ⋃ (j : Fin arcs.length) (_ : j.1 < k), arcOpenSet arcs[j]) ∪
              arcOpenSet arcs[k] := by
          ext x
          simp only [mem_union, mem_singleton_iff, mem_iUnion, exists_prop]
          constructor
          · rintro (rfl | ⟨j, hj, hxj⟩)
            · exact Or.inl (Or.inl rfl)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · exact Or.inl (Or.inr ⟨j, hlt, hxj⟩)
              · right
                have hjeq : j = ⟨k, hk⟩ := Fin.ext heq
                subst j
                exact hxj
          · rintro ((rfl | ⟨j, hj, hxj⟩) | hxk)
            · exact Or.inl rfl
            · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self k), hxj⟩
            · exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hxk⟩
        rw [h_eq1, h_eq2, ih]
        have hst : arcs[k].γ ⟨arcs[k].t₀, arcs[k].ht₀_ge, arcs[k].ht₀_lt.le⟩ ∈
            prefixSet k := h_start ⟨k, hk⟩
        rw [ih] at hst
        rw [arcSet_eq_insert_arcOpenSet]
        ext x
        simp only [mem_union, mem_insert_iff]
        constructor
        · rintro (hx | (rfl | hx))
          · exact Or.inl hx
          · exact Or.inl hst
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      · have h_eq1 : prefixSet (k + 1) = prefixSet k := by
          ext x; simp [prefixSet]; constructor <;>
            · rintro (rfl | ⟨j, hj, hxj⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨j, by omega, hxj⟩
        have h_eq2 : ({p₀} ∪ ⋃ (j : Fin arcs.length) (_ : j.1 < k + 1), arcOpenSet arcs[j]) =
            ({p₀} ∪ ⋃ (j : Fin arcs.length) (_ : j.1 < k), arcOpenSet arcs[j]) := by
          ext x; simp; constructor <;>
            · rintro (rfl | ⟨j, hj, hxj⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨j, by omega, hxj⟩
        rw [h_eq1, h_eq2, ih]
  have h_prefix_sub : ∀ k, prefixSet k ⊆ C := by
    intro k x hx
    rcases hx with rfl | hx
    · exact hp₀C
    · simp only [mem_iUnion, exists_prop] at hx
      rcases hx with ⟨j, _, t, _, rfl⟩
      exact arcs[j].mem t
  let attParams : ∀ i : Fin arcs.length, Finset (Set.Icc (0 : ℝ) 1) := fun i =>
    (Finset.univ.image (fun j : Fin arcs.length =>
      if h : i.1 < j.1 ∧
          arcs[j].γ ⟨arcs[j].t₀, arcs[j].ht₀_ge, arcs[j].ht₀_lt.le⟩ ∈ arcOpenSet arcs[i]
      then Classical.choose h.2
      else ⟨1, right_mem_Icc.mpr zero_le_one⟩)) ∪
    (F.image (fun p =>
      if h : p ∈ arcOpenSet arcs[i]
      then Classical.choose h
      else ⟨1, right_mem_Icc.mpr zero_le_one⟩))
  have hatt_gt : ∀ i (s : Set.Icc (0 : ℝ) 1), s ∈ attParams i → arcs[i].t₀ < s.1 := by
    intro i s hs
    simp only [attParams, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨j, hj⟩ | ⟨p, hpF, hp⟩
    · split_ifs at hj with h
      · subst hj; exact (Classical.choose_spec h.2).1
      · subst hj; exact arcs[i].ht₀_lt
    · split_ifs at hp with h
      · subst hp; exact (Classical.choose_spec h).1
      · subst hp; exact arcs[i].ht₀_lt
  let T₀ : TreeData E := ⟨0, fun _ => p₀, fun k => Fin.elim0 k⟩
  have h_ind : ∀ k : ℕ, k ≤ arcs.length →
      ∃ T : TreeData E,
        (∀ i, T.pts i ∈ C) ∧
        p₀ ∈ Set.range T.pts ∧
        (∀ (j : Fin arcs.length), j.1 < k → ∀ s ∈ attParams j, arcs[j].γ s ∈ Set.range T.pts) ∧
        ENNReal.ofReal T.edgeSum ≤ μH[1] (prefixSet k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨T₀, fun _ => hp₀C, ⟨0, rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
      simp [T₀, TreeData.edgeSum]
    | succ k ih =>
      intro hk
      obtain ⟨T, hT_mem, hp₀_in, hT_att, hT_sum⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin arcs.length := ⟨k, hk⟩
      let t₀pt : Set.Icc (0 : ℝ) 1 := ⟨arcs[i].t₀, arcs[i].ht₀_ge, arcs[i].ht₀_lt.le⟩
      have hstart_in : arcs[i].γ t₀pt ∈ prefixSet k := h_start i
      rw [h_prefix_open k] at hstart_in
      have hstart_in_T : arcs[i].γ t₀pt ∈ Set.range T.pts := by
        rcases hstart_in with heq | hx
        · rw [heq]; exact hp₀_in
        · simp only [mem_iUnion, exists_prop] at hx
          rcases hx with ⟨j, hj, hxj⟩
          have hj' : j.1 < k := hj
          have hmem_att : Classical.choose hxj ∈ attParams j := by
            simp only [attParams, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            left
            refine ⟨i, ?_⟩
            have hcond : j.1 < i.1 ∧
                arcs[i].γ ⟨arcs[i].t₀, arcs[i].ht₀_ge, arcs[i].ht₀_lt.le⟩ ∈ arcOpenSet arcs[j] :=
              ⟨hj', hxj⟩
            rw [dif_pos hcond]
          have hspec := (Classical.choose_spec hxj).2
          rw [← hspec]
          exact hT_att j hj' _ hmem_att
      obtain ⟨q, hq⟩ := hstart_in_T
      let ss : List (Set.Icc (0 : ℝ) 1) := (attParams i).sort (fun u v => u.1 ≤ v.1)
      have hss_nodup : ss.Nodup := (attParams i).sort_nodup _
      have hss_sorted : ss.Pairwise (fun u v => u.1 ≤ v.1) := (attParams i).pairwise_sort _
      have hss_strict : List.Pairwise (fun u v : Set.Icc (0 : ℝ) 1 => u.1 < v.1) (t₀pt :: ss) := by
        rw [List.pairwise_cons]
        exact ⟨fun s hs => hatt_gt i s ((Finset.mem_sort _).mp hs),
          pairwise_lt_of_nodup_pairwise_le ss hss_nodup hss_sorted⟩
      let T' := TreeData.addArc arcs[i] T q ss
      obtain ⟨h_mono, h_add⟩ := TreeData.addArc_edgeSum_le arcs[i] T q t₀pt hq ss hss_strict
      refine ⟨T', TreeData.addArc_mem arcs[i] T q ss hT_mem,
        TreeData.addArc_preserves arcs[i] T q ss hp₀_in, ?_, ?_⟩
      · intro j hj s hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact TreeData.addArc_preserves arcs[i] T q ss (hT_att j hlt s hs)
        · have hji : j = i := Fin.ext heq
          subst j
          exact TreeData.addArc_contains arcs[i] T q ss ((Finset.mem_sort _).mpr hs)
      · have h_pref_succ : prefixSet (k + 1) = prefixSet k ∪ arcOpenSet arcs[i] := by
          have h1 : prefixSet (k + 1) = prefixSet k ∪ arcSet arcs[i] := by
            ext x
            simp only [prefixSet, mem_union, mem_singleton_iff, mem_iUnion, exists_prop]
            constructor
            · rintro (rfl | ⟨j, hj, hxj⟩)
              · exact Or.inl (Or.inl rfl)
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
                · exact Or.inl (Or.inr ⟨j, hlt, hxj⟩)
                · right
                  have hjeq : j = i := Fin.ext heq
                  subst j
                  exact hxj
            · rintro ((rfl | ⟨j, hj, hxj⟩) | hxk)
              · exact Or.inl rfl
              · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self k), hxj⟩
              · exact Or.inr ⟨i, Nat.lt_succ_self k, hxk⟩
          rw [h1, arcSet_eq_insert_arcOpenSet]
          have hst : arcs[i].γ t₀pt ∈ prefixSet k := h_start i
          ext x
          simp only [mem_union, mem_insert_iff]
          constructor
          · rintro (hx | (rfl | hx))
            · exact Or.inl hx
            · exact Or.inl hst
            · exact Or.inr hx
          · rintro (hx | hx)
            · exact Or.inl hx
            · exact Or.inr (Or.inr hx)
        have h_disj_i : Disjoint (prefixSet k) (arcOpenSet arcs[i]) := (h_disj i).symm
        have h_meas_i : MeasurableSet (arcOpenSet arcs[i]) := arcOpenSet_measurableSet arcs[i]
        have h_sum_split : T'.edgeSum = T.edgeSum + (T'.edgeSum - T.edgeSum) := by ring
        rw [h_sum_split, ENNReal.ofReal_add T.edgeSum_nonneg (sub_nonneg.mpr h_mono),
          h_pref_succ, measure_union h_disj_i h_meas_i]
        exact add_le_add hT_sum h_add
  obtain ⟨T, hT_mem, hp₀_in, hT_att, hT_sum⟩ := h_ind arcs.length (le_refl _)
  refine ⟨T, hT_mem, ?_, ?_⟩
  · intro p hpF
    have hp_cov := h_cov p (Finset.mem_toList.mpr hpF)
    have h_eq : ({p₀} ∪ ⋃ (j : Fin arcs.length), arcSet arcs[j]) = prefixSet arcs.length := by
      ext x
      simp [prefixSet]
    rw [h_eq, h_prefix_open arcs.length] at hp_cov
    rcases hp_cov with rfl | hx
    · exact hp₀_in
    · simp only [mem_iUnion, exists_prop] at hx
      rcases hx with ⟨j, _, hxj⟩
      have hmem_att : Classical.choose hxj ∈ attParams j := by
        simp only [attParams, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        right
        refine ⟨p, hpF, ?_⟩
        rw [dif_pos hxj]
      have hspec := (Classical.choose_spec hxj).2
      rw [← hspec]
      exact hT_att j j.isLt _ hmem_att
  · have h_le_C : ENNReal.ofReal T.edgeSum ≤ μH[1] C :=
      hT_sum.trans (measure_mono (h_prefix_sub arcs.length))
    calc T.edgeSum = (ENNReal.ofReal T.edgeSum).toReal :=
          (ENNReal.toReal_ofReal T.edgeSum_nonneg).symm
      _ ≤ (μH[1] C).toReal := ENNReal.toReal_mono hC_len.ne h_le_C

/-! ### Section 4: Tree volume bound by induction on dimension -/

lemma real_pow_sub_ge_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (n + 1 : ℝ) * (b - a) * a ^ n ≤ b ^ (n + 1) - a ^ (n + 1) := by
  have hgeom : (∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i)) * (b - a) =
      b ^ (n + 1) - a ^ (n + 1) := by
    simpa [Nat.add_sub_cancel] using geom_sum₂_mul b a (n + 1)
  have hsum : (n + 1 : ℝ) * a ^ n ≤ ∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i) := by
    calc (n + 1 : ℝ) * a ^ n
        = ∑ i ∈ Finset.range (n + 1), a ^ i * a ^ (n - i) := by
          rw [← Finset.sum_congr rfl fun i hi => by
            rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]]
          simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab i) (pow_nonneg ha _)
  rw [← hgeom, mul_comm (∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i)) (b - a)]
  calc (n + 1 : ℝ) * (b - a) * a ^ n
      = (b - a) * ((n + 1 : ℝ) * a ^ n) := by ring
    _ ≤ (b - a) * ∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i) :=
        mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hab)

lemma isCompact_convexHull_insert_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) (a : E) :
    IsCompact (convexHull ℝ (insert a K)) := by
  have h1 : convexHull ℝ (insert a K) =
      (fun p : E × ℝ => (1 - p.2) • p.1 + p.2 • a) '' (K ×ˢ Icc (0 : ℝ) 1) := by
    rw [convexHull_insert hK_ne, hK_conv.convexHull_eq, convexJoin_singleton_left]
    ext z
    simp only [mem_iUnion, mem_image, mem_prod, mem_Icc]
    constructor
    · rintro ⟨x, hx, c, d, hc, hd, hcd, rfl⟩
      refine ⟨(x, c), ⟨hx, hc, by linarith⟩, ?_⟩
      have hd' : d = 1 - c := by linarith
      rw [hd', add_comm]
    · rintro ⟨⟨x, s⟩, ⟨hx, hs0, hs1⟩, rfl⟩
      exact ⟨x, hx, s, 1 - s, hs0, by linarith, by ring, add_comm _ _⟩
  rw [h1]
  exact (hK_comp.prod isCompact_Icc).image (by fun_prop)

open scoped Pointwise in
lemma volume_cone_section {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (hB_comp : IsCompact B) :
    volume ((fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.2 • p.1, p.2)) ''
      (B ×ˢ Icc (0 : ℝ) 1)) = ENNReal.ofReal (1 / (n + 1 : ℝ)) * volume B := by
  let H := EuclideanSpace ℝ (Fin n)
  let M : Set (H × ℝ) := (fun p : H × ℝ => (p.2 • p.1, p.2)) '' (B ×ˢ Icc (0 : ℝ) 1)
  have hM_comp : IsCompact M := (hB_comp.prod isCompact_Icc).image (by fun_prop)
  change volume M = ENNReal.ofReal (1 / (n + 1 : ℝ)) * volume B
  rw [Measure.volume_eq_prod H ℝ, Measure.prod_apply_symm hM_comp.measurableSet]
  have h_slice_M : ∀ s : ℝ, volume { y : H | (y, s) ∈ M } =
      if s ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (s ^ n) * volume B else 0 := by
    intro s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · simp only [hs, ↓reduceIte]
      have heq : { y : H | (y, s) ∈ M } = s • B := by
        ext y
        simp only [mem_ofPred_eq, M, mem_image, mem_prod, Prod.exists, mem_smul_set]
        constructor
        · rintro ⟨z, s', ⟨hzB, _⟩, heq⟩
          have hs' : s' = s := congrArg Prod.snd heq
          subst hs'
          exact ⟨z, hzB, congrArg Prod.fst heq⟩
        · rintro ⟨z, hzB, rfl⟩
          exact ⟨z, s, ⟨hzB, hs⟩, rfl⟩
      rw [heq, Measure.addHaar_smul_of_nonneg volume hs.1]
      simp [H]
    · simp only [hs, ↓reduceIte]
      have heq : { y : H | (y, s) ∈ M } = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, M, mem_image, mem_prod, Prod.exists]
        rintro ⟨z, s', ⟨_, hs'⟩, heq⟩
        have : s' = s := congrArg Prod.snd heq
        subst this
        exact hs hs'
      rw [heq, measure_empty]
  simp_rw [show ∀ s : ℝ, ((fun x => (x, s)) ⁻¹' M) = { y : H | (y, s) ∈ M } from fun _ => rfl,
    h_slice_M]
  have heq_fun : (fun s : ℝ => if s ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (s ^ n) * volume B else 0) =
      (Icc (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (s ^ n) * volume B) := by
    ext s; simp [Set.indicator]
  rw [heq_fun, lintegral_indicator measurableSet_Icc,
    lintegral_mul_const (volume B) (by fun_prop)]
  congr 1
  have h_int : IntegrableOn (fun s : ℝ => s ^ n) (Icc 0 1) :=
    (continuous_pow n).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal h_int
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => pow_nonneg hs.1 n)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp [one_div]

lemma volume_convexHull_insert_prod_le {n : ℕ} (hn : 1 ≤ n)
    (K₀ : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀) (h0_K₀ : (0, 0) ∈ K₀)
    {ℓ : ℝ} (hℓ_pos : 0 < ℓ) :
    volume (convexHull ℝ (insert (0, ℓ) K₀)) ≤
      volume K₀ + ENNReal.ofReal (ℓ / (n + 1 : ℝ)) * volume (Prod.fst '' K₀) := by
  let H := EuclideanSpace ℝ (Fin n)
  have : Nontrivial H := Module.finrank_pos_iff.mp (by dsimp [H]; rw [finrank_euclideanSpace_fin]; exact hn)
  let K₀' : Set (H × ℝ) := convexHull ℝ (insert (0, ℓ) K₀)
  have hK₀'_eq : K₀' = (fun p : (H × ℝ) × ℝ => (1 - p.2) • p.1 + p.2 • (0, ℓ)) ''
      (K₀ ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : K₀' = convexJoin ℝ {(0, ℓ)} K₀ := by
      dsimp [K₀']
      rw [convexHull_insert ⟨(0, 0), h0_K₀⟩, hK₀_conv.convexHull_eq]
    rw [h1, convexJoin_singleton_left]
    ext z
    simp only [mem_iUnion, mem_image, mem_prod, mem_Icc]
    constructor
    · rintro ⟨x, hx, a, b, ha, hb, hab, rfl⟩
      refine ⟨(x, a), ⟨hx, ha, by linarith⟩, ?_⟩
      have hb' : b = 1 - a := by linarith
      rw [hb', add_comm]
    · rintro ⟨⟨x, s⟩, ⟨hx, hs0, hs1⟩, rfl⟩
      exact ⟨x, hx, s, 1 - s, hs0, by linarith, by ring, add_comm _ _⟩
  have hK₀'_comp : IsCompact K₀' :=
    isCompact_convexHull_insert_of_convex hK₀_comp hK₀_conv ⟨(0, 0), h0_K₀⟩ (0, ℓ)
  let B : Set H := Prod.fst '' K₀
  have hB_comp : IsCompact B := hK₀_comp.image continuous_fst
  have hB_conv : Convex ℝ B := hK₀_conv.linear_image (LinearMap.fst ℝ H ℝ)
  have h0_B : (0 : H) ∈ B := ⟨(0, 0), h0_K₀, rfl⟩
  let M : Set (H × ℝ) := (fun p : H × ℝ => (p.2 • p.1, p.2)) '' (B ×ˢ Icc (0 : ℝ) 1)
  have hM_comp : IsCompact M := (hB_comp.prod isCompact_Icc).image (by fun_prop)
  have h_slice : ∀ y : H, y ≠ 0 →
      volume (Prod.mk y ⁻¹' K₀') ≤
        volume (Prod.mk y ⁻¹' K₀) + ENNReal.ofReal ℓ * volume (Prod.mk y ⁻¹' M) := by
    intro y hy0
    by_cases hyB : y ∈ B
    · have hKy_ne : (Prod.mk y ⁻¹' K₀).Nonempty := by
        rcases hyB with ⟨⟨y', t⟩, hmem, rfl⟩
        exact ⟨t, hmem⟩
      have hKy_comp : IsCompact (Prod.mk y ⁻¹' K₀) := by
        have hK₀_bdd := hK₀_comp.isBounded
        rcases hK₀_bdd.subset_closedBall (0, 0) with ⟨R, hR⟩
        exact (isCompact_closedBall (0 : ℝ) R).of_isClosed_subset
          (hK₀_comp.isClosed.preimage (continuous_const.prodMk continuous_id))
          fun t ht => by
            have hball := hR ht
            simp only [mem_closedBall, Prod.dist_eq, dist_zero_right] at hball ⊢
            exact (le_max_right _ _).trans hball
      have hKy_conv : Convex ℝ (Prod.mk y ⁻¹' K₀) := by
        intro t₁ ht₁ t₂ ht₂ a b ha hb hab
        have hmem := hK₀_conv ht₁ ht₂ ha hb hab
        simpa [← add_smul, hab, smul_eq_mul] using hmem
      have hKy_eq : Prod.mk y ⁻¹' K₀ = Icc (sInf (Prod.mk y ⁻¹' K₀)) (sSup (Prod.mk y ⁻¹' K₀)) :=
        eq_Icc_csInf_csSup_of_connected_bdd_closed (hKy_conv.isConnected hKy_ne)
          hKy_comp.bddBelow hKy_comp.bddAbove hKy_comp.isClosed
      let a₀ := sInf (Prod.mk y ⁻¹' K₀)
      let b₀ := sSup (Prod.mk y ⁻¹' K₀)
      have ha₀b₀ : a₀ ≤ b₀ := csInf_le_csSup hKy_ne hKy_comp.bddBelow hKy_comp.bddAbove
      let My : Set ℝ := Prod.mk y ⁻¹' M
      have h1My : (1 : ℝ) ∈ My := ⟨(y, 1), ⟨hyB, right_mem_Icc.mpr zero_le_one⟩, by simp⟩
      have hMy_bdd : BddBelow My := ⟨0, fun s hs => by
        rcases hs with ⟨⟨z, s'⟩, ⟨_, hs0, _⟩, heq⟩
        have := congrArg Prod.snd heq
        dsimp at this; rw [← this]; exact hs0⟩
      let s₀ := sInf My
      have hMy_comp : IsCompact My := by
        rcases hM_comp.isBounded.subset_closedBall (0, 0) with ⟨R, hR⟩
        exact (isCompact_closedBall (0 : ℝ) R).of_isClosed_subset
          (hM_comp.isClosed.preimage (continuous_const.prodMk continuous_id))
          fun s hs => by
            have hball := hR hs
            simp only [mem_closedBall, Prod.dist_eq, dist_zero_right] at hball ⊢
            exact (le_max_right _ _).trans hball
      have hs₀_mem : s₀ ∈ My := hMy_comp.isClosed.csInf_mem ⟨1, h1My⟩ hMy_bdd
      have hs₀_le1 : s₀ ≤ 1 := csInf_le hMy_bdd h1My
      have hs₀_pos : 0 < s₀ := by
        rcases hs₀_mem with ⟨⟨z, s'⟩, ⟨_, hs0, _⟩, heq⟩
        have hs' : s' = s₀ := congrArg Prod.snd heq
        have hz : s' • z = y := congrArg Prod.fst heq
        have hs0' : 0 ≤ s' := hs0
        rcases eq_or_lt_of_le hs0' with h0 | hpos
        · exfalso; rw [← h0, zero_smul] at hz; exact hy0 hz.symm
        · exact hs' ▸ hpos
      have hIcc_My : Icc s₀ 1 ⊆ My := by
        intro s hs
        rcases hs₀_mem with ⟨⟨z, s'⟩, ⟨hzB, _, _⟩, heq⟩
        have hs' : s' = s₀ := congrArg Prod.snd heq
        have hz : s' • z = y := congrArg Prod.fst heq
        rw [hs'] at hz
        have hzB' : z ∈ B := hzB
        have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
        refine ⟨((s₀ / s) • z, s), ⟨?_, hs₀_pos.le.trans hs.1, hs.2⟩, ?_⟩
        · have hconv : (1 - s₀ / s) • (0 : H) + (s₀ / s) • z ∈ B :=
            hB_conv h0_B hzB' (by rw [sub_nonneg]; exact div_le_one_of_le₀ hs.1 hs_pos.le)
              (div_nonneg hs₀_pos.le hs_pos.le) (by ring)
          simpa using hconv
        · refine Prod.ext ?_ rfl
          have hmul : s * (s₀ / s) = s₀ := by field_simp [hs_pos.ne']
          simp [smul_smul, hmul, hz]
      have h_vol_My : ENNReal.ofReal (1 - s₀) ≤ volume My := by
        rw [← Real.volume_Icc (a := s₀) (b := 1)]
        exact measure_mono hIcc_My
      have h_sub_K' : Prod.mk y ⁻¹' K₀' ⊆ Icc a₀ (b₀ + (1 - s₀) * ℓ) := by
        intro t' ht'
        rw [mem_preimage, hK₀'_eq] at ht'
        rcases ht' with ⟨⟨⟨z, t⟩, s⟩, ⟨hzK₀, hs0, hs1⟩, heq⟩
        have hzK₀' : (z, t) ∈ K₀ := hzK₀
        have hs0' : 0 ≤ s := hs0
        have hs1' : s ≤ 1 := hs1
        have hy_eq : (1 - s) • z = y := by
          have := congrArg Prod.fst heq
          simpa using this
        have ht'_eq : t' = (1 - s) * t + s * ℓ := by
          have := congrArg Prod.snd heq
          simpa [smul_eq_mul] using this.symm
        have h1s_mem : 1 - s ∈ My := ⟨(z, 1 - s), ⟨⟨(z, t), hzK₀', rfl⟩, by linarith, by linarith⟩,
          Prod.ext hy_eq rfl⟩
        have hs₀_le_1s : s₀ ≤ 1 - s := csInf_le hMy_bdd h1s_mem
        have hs_le : s ≤ 1 - s₀ := by linarith
        have h_in_Ky : (1 - s) * t ∈ Prod.mk y ⁻¹' K₀ := by
          have hmem : s • (0, 0) + (1 - s) • (z, t) ∈ K₀ :=
            hK₀_conv h0_K₀ hzK₀' hs0' (by linarith : 0 ≤ 1 - s) (by ring)
          have heq_pt : s • (0, 0) + (1 - s) • (z, t) = (y, (1 - s) * t) :=
            Prod.ext (by simp [hy_eq]) (by simp [smul_eq_mul])
          rwa [mem_preimage, ← heq_pt]
        rw [hKy_eq] at h_in_Ky
        refine ⟨h_in_Ky.1.trans ?_, ?_⟩
        · rw [ht'_eq]
          have := mul_nonneg hs0 hℓ_pos.le
          linarith
        · rw [ht'_eq]
          have := mul_le_mul_of_nonneg_right hs_le hℓ_pos.le
          linarith [h_in_Ky.2]
      calc volume (Prod.mk y ⁻¹' K₀')
          ≤ volume (Icc a₀ (b₀ + (1 - s₀) * ℓ)) := measure_mono h_sub_K'
        _ = ENNReal.ofReal (b₀ + (1 - s₀) * ℓ - a₀) := Real.volume_Icc
        _ = ENNReal.ofReal ((b₀ - a₀) + ℓ * (1 - s₀)) := by ring_nf
        _ = ENNReal.ofReal (b₀ - a₀) + ENNReal.ofReal (ℓ * (1 - s₀)) :=
            ENNReal.ofReal_add (sub_nonneg.mpr ha₀b₀) (mul_nonneg hℓ_pos.le (by linarith))
        _ = volume (Prod.mk y ⁻¹' K₀) + ENNReal.ofReal ℓ * ENNReal.ofReal (1 - s₀) := by
            rw [hKy_eq, Real.volume_Icc, ENNReal.ofReal_mul hℓ_pos.le]
        _ ≤ volume (Prod.mk y ⁻¹' K₀) + ENNReal.ofReal ℓ * volume My := by gcongr
    · have h_empty : Prod.mk y ⁻¹' K₀' = ∅ := by
        ext t'
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro ht'
        rw [hK₀'_eq] at ht'
        rcases ht' with ⟨⟨⟨z, t⟩, s⟩, ⟨hzK₀, hs0, hs1⟩, heq⟩
        have hs0' : 0 ≤ s := hs0
        have hs1' : s ≤ 1 := hs1
        have hy_eq : (1 - s) • z = y := by
          have := congrArg Prod.fst heq
          simpa using this
        have hzB : z ∈ B := ⟨(z, t), hzK₀, rfl⟩
        have hyB' : y ∈ B := by
          rw [← hy_eq]
          have hmem : s • (0 : H) + (1 - s) • z ∈ B :=
            hB_conv h0_B hzB hs0' (by linarith : 0 ≤ 1 - s) (by ring)
          simpa using hmem
        exact hyB hyB'
      rw [h_empty, measure_empty]
      exact bot_le
  have h_vol_M : volume M = ENNReal.ofReal (1 / (n + 1 : ℝ)) * volume B :=
    volume_cone_section B hB_comp
  have h_ae_ne : ∀ᵐ y ∂(volume : Measure H), y ≠ 0 := by
    rw [ae_iff]
    simp [measure_singleton]
  have h_main_est : volume K₀' ≤ volume K₀ + ENNReal.ofReal ℓ * volume M := by
    rw [Measure.volume_eq_prod H ℝ, Measure.prod_apply hK₀'_comp.measurableSet,
      Measure.prod_apply hK₀_comp.measurableSet, Measure.prod_apply hM_comp.measurableSet]
    have h_mono := lintegral_mono_ae (h_ae_ne.mono h_slice)
    calc ∫⁻ y, volume (Prod.mk y ⁻¹' K₀')
        ≤ ∫⁻ y, (volume (Prod.mk y ⁻¹' K₀) + ENNReal.ofReal ℓ * volume (Prod.mk y ⁻¹' M)) := h_mono
      _ = (∫⁻ y, volume (Prod.mk y ⁻¹' K₀)) + ENNReal.ofReal ℓ * ∫⁻ y, volume (Prod.mk y ⁻¹' M) := by
          rw [lintegral_add_left (measurable_measure_prodMk_left hK₀_comp.measurableSet),
            lintegral_const_mul _ (measurable_measure_prodMk_left hM_comp.measurableSet)]
  calc volume K₀'
      ≤ volume K₀ + ENNReal.ofReal ℓ * volume M := h_main_est
    _ = volume K₀ + ENNReal.ofReal ℓ * (ENNReal.ofReal (1 / (n + 1 : ℝ)) * volume B) := by
        rw [h_vol_M]
    _ = volume K₀ + ENNReal.ofReal (ℓ / (n + 1 : ℝ)) * volume B := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hℓ_pos.le, mul_one_div]

lemma volume_convexHull_insert_le {n : ℕ} (hn : 1 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ∈ K)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    ∃ π : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ x y, dist (π x) (π y) ≤ dist x y) ∧
      volume (convexHull ℝ (insert (w + v) K)) ≤
        volume K + ENNReal.ofReal (‖v‖ / (n + 1 : ℝ)) * volume (convexHull ℝ (π '' K)) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let H := EuclideanSpace ℝ (Fin n)
  have : Fact (Module.finrank ℝ E = n + 1) := ⟨by simp [E]⟩
  have : Nontrivial H := Module.finrank_pos_iff.mp (by dsimp [H]; rw [finrank_euclideanSpace_fin]; exact hn)
  let S : Submodule ℝ E := (ℝ ∙ v)ᗮ
  let b : OrthonormalBasis (Fin n) ℝ S := OrthonormalBasis.fromOrthogonalSpanSingleton n hv
  let u : E := (‖v‖⁻¹) • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hv_eq : v = ‖v‖ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hu_mem : u ∈ (ℝ ∙ v) := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hu_orth : u ∈ Sᗮ := Submodule.le_orthogonal_orthogonal _ hu_mem
  let π : E →ₗ[ℝ] H := b.repr.toLinearMap.comp S.orthogonalProjectionOnto.toLinearMap
  have hπ_lip : ∀ x y : E, dist (π x) (π y) ≤ dist x y := by
    intro x y
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    change ‖b.repr (S.orthogonalProjectionOnto (x - y))‖ ≤ ‖x - y‖
    rw [b.repr.norm_map]
    exact S.norm_orthogonalProjectionOnto_apply_le (x - y)
  have hdecomp : ∀ x : E, (b.repr.symm (π x) : E) + (inner ℝ u x) • u = x := by
    intro x
    let z : E := x - ((b.repr.symm (π x) : E) + (inner ℝ u x) • u)
    suffices hz : z = 0 by exact (sub_eq_zero.mp hz).symm
    have hπx : (b.repr.symm (π x) : E) = S.starProjection x := by
      simp [π, S.coe_orthogonalProjectionOnto_apply]
    have hz_orth_S : ∀ y ∈ S, inner ℝ y z = 0 := by
      intro y hy
      have hy1 : inner ℝ y (x - S.starProjection x) = 0 :=
        (Submodule.mem_orthogonal S _).mp (S.sub_starProjection_mem_orthogonal x) y hy
      have hy2 : inner ℝ y u = 0 := (Submodule.mem_orthogonal S u).mp hu_orth y hy
      have hzeq : z = (x - S.starProjection x) - (inner ℝ u x) • u := by
        dsimp [z]; rw [hπx]; abel
      rw [hzeq, inner_sub_right, inner_smul_right, hy1, hy2, mul_zero, sub_zero]
    have hz_orth_u : inner ℝ u z = 0 := by
      have h1 : inner ℝ u (S.starProjection x) = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S u).mp hu_orth (S.starProjection x)
          (by rw [← hπx]; exact (b.repr.symm (π x)).2)
      have h2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
      dsimp [z]
      rw [hπx, inner_sub_right, inner_add_right, h1, zero_add, inner_smul_right, h2, mul_one,
        sub_self]
    have hz_in_S : z ∈ S := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real]
      have hvu : inner ℝ v z = ‖v‖ * inner ℝ u z := by
        calc inner ℝ v z = inner ℝ (‖v‖ • u) z := by rw [← hv_eq]
          _ = ‖v‖ * inner ℝ u z := real_inner_smul_left _ _ _
      rw [hvu, hz_orth_u, mul_zero, mul_zero]
    exact inner_self_eq_zero.mp (hz_orth_S z hz_in_S)
  have h_lp_ext : ∀ p q : WithLp 2 (H × ℝ),
      (WithLp.ofLp p).1 = (WithLp.ofLp q).1 →
      (WithLp.ofLp p).2 = (WithLp.ofLp q).2 → p = q := by
    intro p q h1 h2
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    congr 1
    exact Prod.ext h1 h2
  let Φ_lp : E ≃ₗᵢ[ℝ] WithLp 2 (H × ℝ) :=
    { toFun := fun x => WithLp.toLp 2 (π x, inner ℝ u x)
      invFun := fun p => (b.repr.symm (WithLp.ofLp p).1 : E) + (WithLp.ofLp p).2 • u
      map_add' := fun x y => congrArg (WithLp.toLp 2)
        (Prod.ext (map_add π x y) (inner_add_right _ _ _))
      map_smul' := fun c x => congrArg (WithLp.toLp 2)
        (Prod.ext (map_smul π c x) (inner_smul_right _ _ _))
      left_inv := fun x => hdecomp x
      right_inv := fun p => by
        apply h_lp_ext
        · simp only [π, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
          rw [map_add, S.orthogonalProjectionOnto_mem_subspace_eq_self,
            S.orthogonalProjectionOnto_apply_of_mem_orthogonal (Submodule.smul_mem _ _ hu_orth)]
          simp
        · simp only [inner_add_right, inner_smul_right]
          have h1 : inner ℝ u (b.repr.symm (WithLp.ofLp p).1 : E) = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal S u).mp hu_orth _ (b.repr.symm _).2
          have h2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
          rw [h1, h2, zero_add, mul_one]
      norm_map' := fun x => by
        change ‖WithLp.toLp 2 (π x, inner ℝ u x)‖ = ‖x‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        have horth : inner ℝ (b.repr.symm (π x) : E) ((inner ℝ u x) • u) = 0 := by
          rw [inner_smul_right, real_inner_comm]
          have := (Submodule.mem_orthogonal S u).mp hu_orth _ (b.repr.symm (π x)).2
          rw [this, mul_zero]
        have hsq_raw := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
        rw [hdecomp x] at hsq_raw
        have hsq : ‖x‖ ^ 2 =
            ‖(b.repr.symm (π x) : E)‖ ^ 2 + ‖(inner ℝ u x) • u‖ ^ 2 := by
          simpa only [sq] using hsq_raw
        have h_norm_symm : ‖(b.repr.symm (π x) : E)‖ = ‖π x‖ := by
          change ‖b.repr.symm (π x)‖ = ‖π x‖
          exact b.repr.symm.norm_map (π x)
        have h_norm_u : ‖(inner ℝ u x) • u‖ = |inner ℝ u x| := by
          rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
        rw [hsq, h_norm_symm, h_norm_u]
        change ‖π x‖ ^ 2 + ‖inner ℝ u x‖ ^ 2 = ‖π x‖ ^ 2 + |inner ℝ u x| ^ 2
        rw [Real.norm_eq_abs] }
  let Φ : E → H × ℝ := fun x => (π x, inner ℝ u x)
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    (WithLp.volume_preserving_ofLp H ℝ).comp Φ_lp.measurePreserving
  let T : E → H × ℝ := fun x => Φ (x - w)
  have hT_mp : MeasurePreserving T volume volume := by
    have hsub : MeasurePreserving (fun x : E => x - w) volume volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure E) (-w)
    exact hΦ_mp.comp hsub
  let T_me : E ≃ᵐ H × ℝ :=
    { toFun := T
      invFun := fun p => w + Φ_lp.symm (WithLp.toLp 2 p)
      left_inv := fun x => by
        change w + Φ_lp.symm (Φ_lp (x - w)) = x
        rw [Φ_lp.symm_apply_apply]
        abel
      right_inv := fun p => by
        have h1 : (w + Φ_lp.symm (WithLp.toLp 2 p)) - w = Φ_lp.symm (WithLp.toLp 2 p) := by abel
        change Φ (w + Φ_lp.symm (WithLp.toLp 2 p) - w) = p
        rw [h1]
        have h2 := Φ_lp.apply_symm_apply (WithLp.toLp 2 p)
        exact congrArg WithLp.ofLp h2
      measurable_toFun := hT_mp.measurable
      measurable_invFun := by
        refine measurable_const.add ?_
        exact Φ_lp.symm.continuous.measurable.comp (WithLp.prod_continuous_toLp 2 H ℝ).measurable }
  have hT_vol : ∀ s : Set E, MeasurableSet s → volume (T '' s) = volume s := by
    intro s hs
    have himg : T '' s = T_me.symm ⁻¹' s := T_me.image_eq_preimage_symm s
    rw [himg]
    have hmp_me : MeasurePreserving T_me volume volume := hT_mp
    exact hmp_me.symm.measure_preimage hs.nullMeasurableSet
  let T_lin : E →ₗ[ℝ] H × ℝ :=
    { toFun := Φ
      map_add' := fun x y => by ext <;> simp [Φ, inner_add_right]
      map_smul' := fun c x => by ext <;> simp [Φ, inner_smul_right] }
  let T_aff : E →ᵃ[ℝ] H × ℝ :=
    { toFun := T
      linear := T_lin
      map_vadd' := fun v' x => by
        ext <;> simp [T, T_lin, Φ, vadd_eq_add, add_sub_assoc, inner_add_right] }
  let K₀ : Set (H × ℝ) := T '' K
  let ℓ : ℝ := ‖v‖
  have hℓ_pos : 0 < ℓ := norm_pos_iff.mpr hv
  have hTw : T w = (0, 0) := by simp [T, Φ]
  have hTwv : T (w + v) = (0, ℓ) := by
    have h1 : (w + v) - w = v := by abel
    simp only [T, h1, Φ]
    have hπv : π v = 0 := by
      simp only [π, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      rw [S.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self v))]
      simp
    have huv : inner ℝ u v = ℓ := by
      rw [hv_eq, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    rw [hπv, huv]
  have hT_cont : Continuous T := by
    simp only [T, Φ]
    fun_prop
  have hK₀_comp : IsCompact K₀ := hK_comp.image hT_cont
  have hK₀_conv : Convex ℝ K₀ := by
    have heq : K₀ = T_aff '' K := rfl
    rw [heq]
    exact hK_conv.affine_image T_aff
  have h0_K₀ : (0, 0) ∈ K₀ := ⟨w, hw, hTw⟩
  let K₀' : Set (H × ℝ) := convexHull ℝ (insert (0, ℓ) K₀)
  have hT_hull : T '' convexHull ℝ (insert (w + v) K) = K₀' := by
    have heq : T '' convexHull ℝ (insert (w + v) K) = T_aff '' convexHull ℝ (insert (w + v) K) := rfl
    have h_ins : T_aff (w + v) = (0, ℓ) := hTwv
    have h_img : T_aff '' K = K₀ := rfl
    rw [heq, T_aff.image_convexHull, image_insert_eq, h_ins, h_img]
  have h_vol_K : volume K = volume K₀ := (hT_vol K hK_comp.measurableSet).symm
  have h_vol_K' : volume (convexHull ℝ (insert (w + v) K)) = volume K₀' := by
    rw [← hT_hull]
    have h_conv_comp : IsCompact (convexHull ℝ (insert (w + v) K)) :=
      isCompact_convexHull_insert_of_convex hK_comp hK_conv ⟨w, hw⟩ (w + v)
    exact (hT_vol _ h_conv_comp.measurableSet).symm
  let B : Set H := Prod.fst '' K₀
  have h_B_vol : volume B = volume (convexHull ℝ (π '' K)) := by
    have hB_eq : B = (fun y : H => y + (-π w)) '' (π '' K) := by
      ext y
      simp only [B, mem_image]
      constructor
      · rintro ⟨p, ⟨x, hxK, rfl⟩, rfl⟩
        refine ⟨π x, ⟨x, hxK, rfl⟩, ?_⟩
        simp [T, Φ, sub_eq_add_neg]
      · rintro ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
        refine ⟨T x, ⟨x, hxK, rfl⟩, ?_⟩
        simp [T, Φ, sub_eq_add_neg]
    have h_pre : (fun y : H => y + (-π w)) '' (π '' K) =
        (fun y : H => y + π w) ⁻¹' (π '' K) := by
      ext y
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩; simpa [add_assoc] using hz
      · intro hy; exact ⟨y + π w, hy, by simp [add_assoc]⟩
    have h_inv : volume ((fun y : H => y + π w) ⁻¹' (π '' K)) = volume (π '' K) :=
      measure_preimage_add_right (volume : Measure H) (π w) (π '' K)
    rw [hB_eq, h_pre, h_inv, (hK_conv.linear_image π).convexHull_eq]
  have h_prod := volume_convexHull_insert_prod_le hn K₀ hK₀_comp hK₀_conv h0_K₀ hℓ_pos
  rw [← h_vol_K', ← h_vol_K, h_B_vol] at h_prod
  exact ⟨π, hπ_lip, h_prod⟩

lemma sum_fin_lt_eq {r : ℕ} (f : Fin r → ℝ) :
    ∀ s : ℕ, (hs : s ≤ r) →
      (∑ j : Fin s, f ⟨j.1, lt_of_lt_of_le j.isLt hs⟩) =
        ∑ j : Fin r, if j.1 < s then f j else 0 := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hs)]
    have hsplit : ∀ j : Fin r,
        (if j.1 < s + 1 then f j else 0) =
        (if j.1 < s then f j else 0) +
        (if j = ⟨s, hs⟩ then f j else 0) := by
      intro j
      by_cases hj : j = ⟨s, hs⟩
      · subst hj; simp
      · have hne : j.1 ≠ s := fun h => hj (Fin.ext h)
        by_cases h1 : j.1 < s
        · have h2 : j.1 < s + 1 := Nat.lt_succ_of_lt h1
          simp [h1, h2, hj]
        · have h2 : ¬ j.1 < s + 1 := by omega
          simp [h1, h2, hj]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]

theorem tree_volume_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ T : TreeData (EuclideanSpace ℝ (Fin n)),
      ((n.factorial : ℝ) ^ 2) * (volume (convexHull ℝ (Set.range T.pts))).toReal ≤
        T.edgeSum ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ T
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- Base case n = 1
      have hfac1 : (0 + 1).factorial = 1 := rfl
      have hpow1 : T.edgeSum ^ (0 + 1) = T.edgeSum := by simp
      rw [hfac1, hpow1, Nat.cast_one, one_pow, one_mul]
      let E := EuclideanSpace ℝ (Fin 1)
      let subSet : ℕ → Set E := fun s => { x | ∃ i : Fin (T.r + 1), i.1 ≤ s ∧ T.pts i = x }
      let subLen : ℕ → ℝ := fun s =>
        ∑ k : Fin T.r, if k.1 < s then
          dist (T.pts (T.parentFin k)) (T.pts k.succ)
        else 0
      have h_vol_eq : (volume : Measure E) = μH[1] := by
        rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1, euclideanHausdorffMeasure_one_eq]
      have h_sub1 : ∀ s : ℕ, s ≤ T.r →
          volume (convexHull ℝ (subSet s)) ≤ ENNReal.ofReal (subLen s) := by
        intro s
        induction s with
        | zero =>
          intro _
          have h0 : subSet 0 = {T.pts 0} := by
            ext x
            simp only [subSet, mem_ofPred_eq, mem_singleton_iff]
            constructor
            · rintro ⟨i, hi, rfl⟩
              congr 1; exact Fin.ext (Nat.eq_zero_of_le_zero hi)
            · rintro rfl; exact ⟨0, le_refl _, rfl⟩
          rw [h0, convexHull_singleton, measure_singleton]
          simp
        | succ s ihs =>
          intro hs
          have hs' : s ≤ T.r := Nat.le_of_succ_le hs
          let k : Fin T.r := ⟨s, hs⟩
          let w := T.pts (T.parentFin k)
          let p := T.pts k.succ
          have hw_mem : w ∈ convexHull ℝ (subSet s) := by
            apply subset_convexHull
            exact ⟨T.parentFin k, Nat.lt_succ_iff.mp (T.parent k).isLt, rfl⟩
          have h_set_eq : subSet (s + 1) = insert p (subSet s) := by
            ext x
            simp only [subSet, mem_ofPred_eq, mem_insert_iff]
            constructor
            · rintro ⟨i, hi, rfl⟩
              rcases eq_or_lt_of_le hi with heq | hlt
              · exact Or.inl (congrArg T.pts (Fin.ext (by simp [k, heq])))
              · exact Or.inr ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩
            · rintro (rfl | ⟨i, hi, rfl⟩)
              · exact ⟨k.succ, by simp [k], rfl⟩
              · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
          have h_incl : convexHull ℝ (subSet (s + 1)) ⊆
              convexHull ℝ (subSet s) ∪ segment ℝ w p := by
            rw [h_set_eq]
            refine (convexHull_mono (insert_subset_insert (subset_convexHull ℝ _))).trans ?_
            have hw_ne : (convexHull ℝ (subSet s)).Nonempty := ⟨w, hw_mem⟩
            rw [convexHull_insert hw_ne, (convex_convexHull ℝ _).convexHull_eq,
              convexJoin_singleton_left]
            rintro z hz
            rw [mem_iUnion₂] at hz
            rcases hz with ⟨x, hx, hz_seg⟩
            let φ : E → ℝ := fun y => y 0
            have hφ_inj : Function.Injective φ := fun y₁ y₂ h => by ext i; fin_cases i; exact h
            have hφ_aff : ∀ c d : ℝ, ∀ u₁ u₂ : E, φ (c • u₁ + d • u₂) = c * φ u₁ + d * φ u₂ :=
              fun _ _ _ _ => rfl
            have h_seg_of_Icc : ∀ u v y : E,
                (φ u ≤ φ y ∧ φ y ≤ φ v) ∨ (φ v ≤ φ y ∧ φ y ≤ φ u) → y ∈ segment ℝ u v := by
              intro u v y hy
              rcases hy with ⟨huy, hyv⟩ | ⟨hvy, hyu⟩
              · have hmem : φ y ∈ segment ℝ (φ u) (φ v) := by
                  rw [segment_eq_Icc (huy.trans hyv)]
                  exact ⟨huy, hyv⟩
                rcases hmem with ⟨c, d, hc, hd, hcd, heq⟩
                exact ⟨c, d, hc, hd, hcd, hφ_inj ((hφ_aff c d u v).trans (by simpa [smul_eq_mul] using heq))⟩
              · rw [segment_symm]
                have hmem : φ y ∈ segment ℝ (φ v) (φ u) := by
                  rw [segment_eq_Icc (hvy.trans hyu)]
                  exact ⟨hvy, hyu⟩
                rcases hmem with ⟨c, d, hc, hd, hcd, heq⟩
                exact ⟨c, d, hc, hd, hcd, hφ_inj ((hφ_aff c d v u).trans (by simpa [smul_eq_mul] using heq))⟩
            have h_seg_between : (φ p ≤ φ z ∧ φ z ≤ φ x) ∨ (φ x ≤ φ z ∧ φ z ≤ φ p) := by
              rcases hz_seg with ⟨a, b, ha, hb, hab, rfl⟩
              rw [hφ_aff a b p x]
              rcases le_total (φ p) (φ x) with hpx | hxp
              · refine Or.inl ⟨?_, ?_⟩
                · calc φ p = (a + b) * φ p := by rw [hab, one_mul]
                    _ = a * φ p + b * φ p := add_mul _ _ _
                    _ ≤ a * φ p + b * φ x := add_le_add le_rfl (mul_le_mul_of_nonneg_left hpx hb)
                · calc a * φ p + b * φ x ≤ a * φ x + b * φ x :=
                        add_le_add (mul_le_mul_of_nonneg_left hpx ha) le_rfl
                    _ = (a + b) * φ x := (add_mul _ _ _).symm
                    _ = φ x := by rw [hab, one_mul]
              · refine Or.inr ⟨?_, ?_⟩
                · calc φ x = (a + b) * φ x := by rw [hab, one_mul]
                    _ = a * φ x + b * φ x := add_mul _ _ _
                    _ ≤ a * φ p + b * φ x := add_le_add (mul_le_mul_of_nonneg_left hxp ha) le_rfl
                · calc a * φ p + b * φ x ≤ a * φ p + b * φ p :=
                        add_le_add le_rfl (mul_le_mul_of_nonneg_left hxp hb)
                    _ = (a + b) * φ p := (add_mul _ _ _).symm
                    _ = φ p := by rw [hab, one_mul]
            by_cases hwx : (φ w ≤ φ z ∧ φ z ≤ φ x) ∨ (φ x ≤ φ z ∧ φ z ≤ φ w)
            · left
              exact (convex_convexHull ℝ (subSet s)).segment_subset hw_mem hx (h_seg_of_Icc w x z hwx)
            · right
              apply h_seg_of_Icc w p z
              rcases h_seg_between with ⟨hpz, hzx⟩ | ⟨hxz, hzp⟩
              · rcases le_total (φ w) (φ z) with hwz | hzw
                · exact False.elim (hwx (Or.inl ⟨hwz, hzx⟩))
                · exact Or.inr ⟨hpz, hzw⟩
              · rcases le_total (φ z) (φ w) with hzw | hwz
                · exact False.elim (hwx (Or.inr ⟨hxz, hzw⟩))
                · exact Or.inl ⟨hwz, hzp⟩
          have h_seg_vol : volume (segment ℝ w p) = ENNReal.ofReal (dist w p) := by
            rw [h_vol_eq, hausdorffMeasure_segment, edist_dist]
          have h_len_diff : subLen (s + 1) = subLen s + dist w p := by
            simp only [subLen]
            have hsplit : ∀ j : Fin T.r,
                (if j.1 < s + 1 then
                  dist (T.pts (T.parentFin j)) (T.pts j.succ)
                else 0) =
                (if j.1 < s then
                  dist (T.pts (T.parentFin j)) (T.pts j.succ)
                else 0) +
                (if j = k then
                  dist (T.pts (T.parentFin j)) (T.pts j.succ)
                else 0) := by
              intro j
              by_cases hj : j = k
              · subst hj; simp [k]
              · have hne : j.1 ≠ s := fun h => hj (Fin.ext h)
                by_cases h1 : j.1 < s
                · have h2 : j.1 < s + 1 := Nat.lt_succ_of_lt h1
                  simp [h1, h2, hj]
                · have h2 : ¬ j.1 < s + 1 := by omega
                  simp [h1, h2, hj]
            simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            rfl
          calc volume (convexHull ℝ (subSet (s + 1)))
              ≤ volume (convexHull ℝ (subSet s) ∪ segment ℝ w p) := measure_mono h_incl
            _ ≤ volume (convexHull ℝ (subSet s)) + volume (segment ℝ w p) := measure_union_le _ _
            _ ≤ ENNReal.ofReal (subLen s) + ENNReal.ofReal (dist w p) := by
                rw [h_seg_vol]; exact add_le_add (ihs hs') le_rfl
            _ = ENNReal.ofReal (subLen (s + 1)) := by
                rw [h_len_diff, ENNReal.ofReal_add
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact dist_nonneg | exact le_rfl)
                  dist_nonneg]
      have h_final := h_sub1 T.r (le_refl _)
      have h_set_r : subSet T.r = Set.range T.pts := by
        ext x
        simp only [subSet, mem_ofPred_eq, mem_range]
        constructor
        · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨i, Nat.lt_succ_iff.mp i.isLt, rfl⟩
      have h_len_r : subLen T.r = T.edgeSum := by
        simp only [subLen, TreeData.edgeSum_eq_parentFin]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [j.isLt]
      rw [h_set_r, h_len_r] at h_final
      exact ENNReal.toReal_le_of_le_ofReal T.edgeSum_nonneg h_final
    · -- Inductive step n + 1 (with 1 ≤ n)
      let E := EuclideanSpace ℝ (Fin (n + 1))
      let H := EuclideanSpace ℝ (Fin n)
      let subSet : ℕ → Set E := fun s => { x | ∃ i : Fin (T.r + 1), i.1 ≤ s ∧ T.pts i = x }
      let subLen : ℕ → ℝ := fun s =>
        ∑ k : Fin T.r, if k.1 < s then
          dist (T.pts (T.parentFin k)) (T.pts k.succ)
        else 0
      have h_sub : ∀ s : ℕ, s ≤ T.r →
          (( (n + 1).factorial : ℝ) ^ 2) * (volume (convexHull ℝ (subSet s))).toReal ≤
            (subLen s) ^ (n + 1) := by
        intro s
        induction s with
        | zero =>
          intro _
          have h0 : subSet 0 = {T.pts 0} := by
            ext x
            simp only [subSet, mem_ofPred_eq, mem_singleton_iff]
            constructor
            · rintro ⟨i, hi, rfl⟩
              congr 1; exact Fin.ext (Nat.eq_zero_of_le_zero hi)
            · rintro rfl; exact ⟨0, le_refl _, rfl⟩
          rw [h0, convexHull_singleton, measure_singleton]
          simp [subLen]
        | succ s ihs =>
          intro hs
          have hs' : s ≤ T.r := Nat.le_of_succ_le hs
          have h_ihs := ihs hs'
          let k : Fin T.r := ⟨s, hs⟩
          let w := T.pts (T.parentFin k)
          let v := T.pts k.succ - w
          have hw_mem : w ∈ convexHull ℝ (subSet s) := by
            apply subset_convexHull
            exact ⟨T.parentFin k, Nat.lt_succ_iff.mp (T.parent k).isLt, rfl⟩
          have h_set_eq : subSet (s + 1) = insert (w + v) (subSet s) := by
            have hwv : w + v = T.pts k.succ := by simp [v]
            rw [hwv]
            ext x
            simp only [subSet, mem_ofPred_eq, mem_insert_iff]
            constructor
            · rintro ⟨i, hi, rfl⟩
              rcases eq_or_lt_of_le hi with heq | hlt
              · exact Or.inl (congrArg T.pts (Fin.ext (by simp [k, heq])))
              · exact Or.inr ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩
            · rintro (rfl | ⟨i, hi, rfl⟩)
              · exact ⟨k.succ, by simp [k], rfl⟩
              · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
          have h_sub_fin : (subSet s).Finite :=
            (Set.finite_range T.pts).subset fun x ⟨i, _, hi⟩ => ⟨i, hi⟩
          have h_comp_s : IsCompact (convexHull ℝ (subSet s)) := h_sub_fin.isCompact_convexHull ℝ
          have h_len_diff : subLen (s + 1) = subLen s + ‖v‖ := by
            simp only [subLen]
            have hsplit : ∀ j : Fin T.r,
                (if j.1 < s + 1 then
                  dist (T.pts (T.parentFin j)) (T.pts j.succ)
                else 0) =
                (if j.1 < s then
                  dist (T.pts (T.parentFin j)) (T.pts j.succ)
                else 0) +
                (if j = k then
                  dist (T.pts (T.parentFin j)) (T.pts j.succ)
                else 0) := by
              intro j
              by_cases hj : j = k
              · subst hj; simp [k]
              · have hne : j.1 ≠ s := fun h => hj (Fin.ext h)
                by_cases h1 : j.1 < s
                · have h2 : j.1 < s + 1 := Nat.lt_succ_of_lt h1
                  simp [h1, h2, hj]
                · have h2 : ¬ j.1 < s + 1 := by omega
                  simp [h1, h2, hj]
            simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            congr 1
            rw [dist_comm, dist_eq_norm]
          by_cases hv0 : v = 0
          · have h_eq_s : subSet (s + 1) = subSet s := by
              rw [h_set_eq, hv0, add_zero]
              exact insert_eq_of_mem ⟨T.parentFin k, Nat.lt_succ_iff.mp (T.parent k).isLt, rfl⟩
            have h_len_eq : subLen (s + 1) = subLen s := by rw [h_len_diff, hv0, norm_zero, add_zero]
            rw [h_eq_s, h_len_eq]
            exact h_ihs
          · obtain ⟨π, hπ_lip, h_vol_step⟩ := volume_convexHull_insert_le hn
              (convexHull ℝ (subSet s)) h_comp_s (convex_convexHull ℝ _) hw_mem hv0
            let T_proj : TreeData H :=
              { r := s
                pts := fun i => π (T.pts (Fin.castLE (Nat.succ_le_succ hs') i))
                parent := fun j => T.parent ⟨j.1, lt_of_lt_of_le j.isLt hs'⟩ }
            have h_range_proj : Set.range T_proj.pts = π '' (subSet s) := by
              ext y
              simp only [T_proj, mem_range, mem_image, subSet]
              constructor
              · rintro ⟨i, rfl⟩
                exact ⟨T.pts (Fin.castLE (Nat.succ_le_succ hs') i),
                  ⟨Fin.castLE (Nat.succ_le_succ hs') i, Nat.lt_succ_iff.mp i.isLt, rfl⟩, rfl⟩
              · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
                exact ⟨⟨i.1, Nat.lt_succ_of_le hi⟩, rfl⟩
            have h_edge_proj : T_proj.edgeSum ≤ subLen s := by
              have h_le_sub : T_proj.edgeSum ≤
                  ∑ j : Fin s, dist (T.pts (T.parentFin ⟨j.1, lt_of_lt_of_le j.isLt hs'⟩))
                    (T.pts (⟨j.1, lt_of_lt_of_le j.isLt hs'⟩ : Fin T.r).succ) := by
                rw [TreeData.edgeSum_eq_parentFin]
                refine Finset.sum_le_sum fun j _ => ?_
                exact hπ_lip _ _
              have h_sub_eq :
                  (∑ j : Fin s, dist (T.pts (T.parentFin ⟨j.1, lt_of_lt_of_le j.isLt hs'⟩))
                    (T.pts (⟨j.1, lt_of_lt_of_le j.isLt hs'⟩ : Fin T.r).succ)) = subLen s := by
                let f : Fin T.r → ℝ := fun j =>
                  dist (T.pts (T.parentFin j)) (T.pts j.succ)
                exact sum_fin_lt_eq f s hs'
              exact h_le_sub.trans_eq h_sub_eq
            have h_ih_proj := ih hn T_proj
            rw [h_range_proj] at h_ih_proj
            -- Wait: π.image_convexHull says π '' convexHull ℝ (subSet s) = convexHull ℝ (π '' subSet s),
            -- and h_vol_step has convexHull ℝ (π '' convexHull ℝ (subSet s))!
            have h_proj_hull : convexHull ℝ (π '' convexHull ℝ (subSet s)) = convexHull ℝ (π '' subSet s) := by
              rw [π.image_convexHull, (convex_convexHull ℝ _).convexHull_eq]
            have h_ih_sub : ((n.factorial : ℝ) ^ 2) * (volume (convexHull ℝ (π '' subSet s))).toReal ≤
                (subLen s) ^ n := by
              calc ((n.factorial : ℝ) ^ 2) * (volume (convexHull ℝ (π '' subSet s))).toReal
                  ≤ T_proj.edgeSum ^ n := h_ih_proj
                _ ≤ (subLen s) ^ n := pow_le_pow_left₀ T_proj.edgeSum_nonneg h_edge_proj n
            have h_fin_s1 : (subSet (s + 1)).Finite :=
              (Set.finite_range T.pts).subset fun x ⟨i, _, hi⟩ => ⟨i, hi⟩
            have h_vol_s_ne : volume (convexHull ℝ (subSet s)) ≠ ⊤ := h_comp_s.measure_lt_top.ne
            have h_vol_proj_ne : volume (convexHull ℝ (π '' convexHull ℝ (subSet s))) ≠ ⊤ := by
              rw [h_proj_hull]
              exact ((h_sub_fin.image π).isCompact_convexHull ℝ).measure_lt_top.ne
            have h_vol_s1_le : volume (convexHull ℝ (subSet (s + 1))) ≤
                volume (convexHull ℝ (subSet s)) +
                  ENNReal.ofReal (‖v‖ / (n + 1 : ℝ)) * volume (convexHull ℝ (π '' subSet s)) := by
              have h_sub_hull : convexHull ℝ (subSet (s + 1)) ⊆
                  convexHull ℝ (insert (w + v) (convexHull ℝ (subSet s))) := by
                rw [h_set_eq]
                exact convexHull_mono (insert_subset_insert (subset_convexHull ℝ _))
              refine (measure_mono h_sub_hull).trans ?_
              rwa [h_proj_hull] at h_vol_step
            have h_toReal_le : (volume (convexHull ℝ (subSet (s + 1)))).toReal ≤
                (volume (convexHull ℝ (subSet s))).toReal +
                  (‖v‖ / (n + 1 : ℝ)) * (volume (convexHull ℝ (π '' subSet s))).toReal := by
              have h_fin_rhs : volume (convexHull ℝ (subSet s)) +
                  ENNReal.ofReal (‖v‖ / (n + 1 : ℝ)) * volume (convexHull ℝ (π '' subSet s)) ≠ ⊤ := by
                refine ENNReal.add_ne_top.mpr ⟨h_vol_s_ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
                exact ((h_sub_fin.image π).isCompact_convexHull ℝ).measure_lt_top.ne
              have h1 := ENNReal.toReal_mono h_fin_rhs h_vol_s1_le
              rw [ENNReal.toReal_add h_vol_s_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                ((h_sub_fin.image π).isCompact_convexHull ℝ).measure_lt_top.ne),
                ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
              exact h1
            have h_fac_sq : (((n + 1).factorial : ℝ) ^ 2) = (n + 1 : ℝ) ^ 2 * ((n.factorial : ℝ) ^ 2) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              ring
            have h_subLen_nn : 0 ≤ subLen s :=
              Finset.sum_nonneg fun j _ => by split_ifs <;> first | exact dist_nonneg | exact le_rfl
            have h_step_alg : (((n + 1).factorial : ℝ) ^ 2) *
                ((volume (convexHull ℝ (subSet (s + 1)))).toReal -
                  (volume (convexHull ℝ (subSet s))).toReal) ≤
                (n + 1 : ℝ) * (subLen (s + 1) - subLen s) * (subLen s) ^ n := by
              have hdiff_le : (volume (convexHull ℝ (subSet (s + 1)))).toReal -
                  (volume (convexHull ℝ (subSet s))).toReal ≤
                  (‖v‖ / (n + 1 : ℝ)) * (volume (convexHull ℝ (π '' subSet s))).toReal := by
                linarith
              calc (((n + 1).factorial : ℝ) ^ 2) *
                    ((volume (convexHull ℝ (subSet (s + 1)))).toReal -
                      (volume (convexHull ℝ (subSet s))).toReal)
                  ≤ (((n + 1).factorial : ℝ) ^ 2) *
                      ((‖v‖ / (n + 1 : ℝ)) * (volume (convexHull ℝ (π '' subSet s))).toReal) :=
                    mul_le_mul_of_nonneg_left hdiff_le (by positivity)
                _ = (n + 1 : ℝ) * ‖v‖ * (((n.factorial : ℝ) ^ 2) *
                      (volume (convexHull ℝ (π '' subSet s))).toReal) := by
                    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
                    have h_div : ((n + 1 : ℝ) ^ 2) * (‖v‖ / (n + 1 : ℝ)) = (n + 1 : ℝ) * ‖v‖ := by
                      calc ((n + 1 : ℝ) ^ 2) * (‖v‖ / (n + 1 : ℝ))
                          = (n + 1 : ℝ) * ((‖v‖ / (n + 1 : ℝ)) * (n + 1 : ℝ)) := by ring
                        _ = (n + 1 : ℝ) * ‖v‖ := by rw [div_mul_cancel₀ _ hn1]
                    rw [h_fac_sq]
                    calc ((n + 1 : ℝ) ^ 2 * (n.factorial : ℝ) ^ 2) *
                          ((‖v‖ / (n + 1 : ℝ)) * (volume (convexHull ℝ (π '' subSet s))).toReal)
                        = ((n + 1 : ℝ) ^ 2 * (‖v‖ / (n + 1 : ℝ))) *
                            ((n.factorial : ℝ) ^ 2 * (volume (convexHull ℝ (π '' subSet s))).toReal) := by
                          ring
                      _ = (n + 1 : ℝ) * ‖v‖ * ((n.factorial : ℝ) ^ 2 *
                            (volume (convexHull ℝ (π '' subSet s))).toReal) := by
                          rw [h_div]
                _ ≤ (n + 1 : ℝ) * ‖v‖ * (subLen s) ^ n :=
                    mul_le_mul_of_nonneg_left h_ih_sub (by positivity)
                _ = (n + 1 : ℝ) * (subLen (s + 1) - subLen s) * (subLen s) ^ n := by
                    rw [h_len_diff]; ring_nf
            have h_len_le : subLen s ≤ subLen (s + 1) := by
              rw [h_len_diff]
              exact le_add_of_nonneg_right (norm_nonneg v)
            have h_pow_ineq := real_pow_sub_ge_mul h_subLen_nn h_len_le n
            linarith
      have h_final := h_sub T.r (le_refl _)
      have h_set_r : subSet T.r = Set.range T.pts := by
        ext x
        simp only [subSet, mem_ofPred_eq, mem_range]
        constructor
        · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨i, Nat.lt_succ_iff.mp i.isLt, rfl⟩
      have h_len_r : subLen T.r = T.edgeSum := by
        simp only [subLen, TreeData.edgeSum_eq_parentFin]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [j.isLt]
      rwa [h_set_r, h_len_r] at h_final

end OMA.P_mo_321556

theorem OMA.solution : type_of% @OMA.S_mo_321556.main := by
  intro n hn C hC_comp hC_conn
  rw [OMA.P_mo_321556.euclideanHausdorffMeasure_one_eq]
  rcases eq_or_ne (μH[1] C) ⊤ with htop | hne_top
  · rw [htop, ENNReal.top_pow (by omega)]
    exact le_top
  have hC_len : μH[1] C < ⊤ := lt_top_iff_ne_top.mpr hne_top
  rcases eq_or_ne (volume (convexHull ℝ C)) 0 with hvol0 | hvol_ne0
  · rw [hvol0, mul_zero]
    exact bot_le
  have hvol_pos : 0 < volume (convexHull ℝ C) := pos_iff_ne_zero.mpr hvol_ne0
  have hvol_lt_top : volume (convexHull ℝ C) < ⊤ := by
    obtain ⟨R, hR⟩ := hC_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have hsub : convexHull ℝ C ⊆ closedBall 0 R :=
      convexHull_min hR (convex_closedBall 0 R)
    exact lt_of_le_of_lt (measure_mono hsub) isBounded_closedBall.measure_lt_top
  have hspan_top : affineSpan ℝ (convexHull ℝ C) = ⊤ := by
    by_contra hne
    have hzero := Measure.addHaar_affineSubspace volume (affineSpan ℝ (convexHull ℝ C)) hne
    have hsub : convexHull ℝ C ⊆ (affineSpan ℝ (convexHull ℝ C) : Set (EuclideanSpace ℝ (Fin n))) :=
      subset_affineSpan ℝ (convexHull ℝ C)
    exact hvol_ne0 (measure_mono_null hsub hzero)
  have hint_ne : (interior (convexHull ℝ C)).Nonempty :=
    (convex_convexHull ℝ C).interior_nonempty_iff_affineSpan_eq_top.mpr hspan_top
  rcases hint_ne with ⟨c, hc⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_sub : closedBall c r₀ ⊆ convexHull ℝ C :=
    (closedBall_subset_ball (by dsimp [r₀]; linarith)).trans (hr_sub.trans interior_subset)
  -- Cross-polytope corners c ± r₀ • e_i and c
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let cornerPts : Finset (EuclideanSpace ℝ (Fin n)) :=
    insert c ((Finset.univ.image fun i : Fin n => c + r₀ • e i) ∪
      (Finset.univ.image fun i : Fin n => c - r₀ • e i))
  have hcorner_sub : ↑cornerPts ⊆ convexHull ℝ C := by
    intro q hq
    apply hr₀_sub
    simp only [cornerPts, Finset.coe_insert, Finset.coe_union, Finset.coe_image,
      Finset.coe_univ, image_univ, mem_insert_iff, mem_union, mem_range] at hq
    rcases hq with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact mem_closedBall_self hr₀_pos.le
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr₀_pos, e.orthonormal.1 i, mul_one]
    · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr₀_pos, e.orthonormal.1 i, mul_one]
  classical
  have hcorner_fin : ∀ q : cornerPts, ∃ Fq : Finset (EuclideanSpace ℝ (Fin n)),
      ↑Fq ⊆ C ∧ q.1 ∈ convexHull ℝ (↑Fq : Set (EuclideanSpace ℝ (Fin n))) := by
    intro q
    obtain ⟨ι, _, w, z, hw0, hw1, hzC, hsum⟩ :=
      mem_convexHull_iff_exists_fintype.mp (hcorner_sub q.2)
    refine ⟨Finset.univ.image z, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
      exact hzC i
    · exact mem_convexHull_of_exists_fintype w z hw0 hw1
        (fun i => Finset.mem_coe.mpr (Finset.mem_image_of_mem z (Finset.mem_univ i))) hsum
  choose Fq hFq_sub hFq_mem using hcorner_fin
  let F₀ : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.biUnion Fq
  have hF₀_sub : ↑F₀ ⊆ C := by
    intro x hx
    simp only [F₀, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, mem_iUnion,
      exists_true_left] at hx
    rcases hx with ⟨q, hxq⟩
    exact hFq_sub q hxq
  have hF₀_corners : ↑cornerPts ⊆ convexHull ℝ (↑F₀ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro q hq
    have hsub : (↑(Fq ⟨q, hq⟩) : Set (EuclideanSpace ℝ (Fin n))) ⊆ ↑F₀ := by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, hx⟩)
    exact convexHull_mono hsub (hFq_mem ⟨q, hq⟩)
  let r' : ℝ := r₀ / (n : ℝ)
  have hr'_pos : 0 < r' := by positivity
  have hF₀_ball : closedBall c r' ⊆ convexHull ℝ (↑F₀ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    let a : Fin n → ℝ := fun i => e.repr (x - c) i
    have ha_abs : ∀ i : Fin n, |a i| ≤ r' := fun i => by
      have h1 : |e.repr (x - c) i| ≤ ‖e.repr (x - c)‖ := by
        simpa [e] using PiLp.norm_apply_le (e.repr (x - c)) i
      have h2 : ‖e.repr (x - c)‖ = ‖x - c‖ := e.repr.norm_map _
      linarith
    have ha_sum : ∑ i : Fin n, |a i| ≤ r₀ := by
      calc ∑ i : Fin n, |a i| ≤ ∑ _i : Fin n, r' := Finset.sum_le_sum fun i _ => ha_abs i
        _ = (n : ℝ) * r' := by simp
        _ = r₀ := by
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            dsimp [r']
            rw [mul_comm, div_mul_cancel₀ _ hn_ne]
    let w_pos : Fin n → ℝ := fun i => max (a i) 0 / r₀
    let w_neg : Fin n → ℝ := fun i => max (-a i) 0 / r₀
    let w_c : ℝ := 1 - ∑ i : Fin n, (w_pos i + w_neg i)
    have h_pos_neg : ∀ i : Fin n, max (a i) 0 + max (-a i) 0 = |a i| := fun i => by
      rcases le_total (a i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    have hw_sum_le : ∑ i : Fin n, (w_pos i + w_neg i) ≤ 1 := by
      have heq : ∑ i : Fin n, (w_pos i + w_neg i) = (∑ i : Fin n, |a i|) / r₀ := by
        simp_rw [w_pos, w_neg, ← add_div, h_pos_neg, Finset.sum_div]
      rw [heq, div_le_one hr₀_pos]
      exact ha_sum
    let ι := Option (Fin n ⊕ Fin n)
    let w : ι → ℝ := fun
      | none => w_c
      | some (Sum.inl i) => w_pos i
      | some (Sum.inr i) => w_neg i
    let z : ι → EuclideanSpace ℝ (Fin n) := fun
      | none => c
      | some (Sum.inl i) => c + r₀ • e i
      | some (Sum.inr i) => c - r₀ • e i
    have hw0 : ∀ k : ι, 0 ≤ w k := by
      rintro (_ | (i | i))
      · dsimp [w, w_c]; linarith
      · dsimp [w, w_pos]; positivity
      · dsimp [w, w_neg]; positivity
    have hw1 : ∑ k : ι, w k = 1 := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      simp only [w, w_c]
      rw [← Finset.sum_add_distrib]
      ring
    have hz_mem : ∀ k : ι, z k ∈ convexHull ℝ (↑F₀ : Set (EuclideanSpace ℝ (Fin n))) := by
      rintro (_ | (i | i)) <;> apply hF₀_corners <;> simp [z, cornerPts]
    have hsum : ∑ k : ι, w k • z k = x := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      simp only [w, z]
      have h_lin : ∀ i : Fin n, w_pos i • (c + r₀ • e i) + w_neg i • (c - r₀ • e i) =
          (w_pos i + w_neg i) • c + a i • e i := by
        intro i
        have h_diff : max (a i) 0 - max (-a i) 0 = a i := by
          rcases le_total (a i) 0 with h | h
          · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
          · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
        calc w_pos i • (c + r₀ • e i) + w_neg i • (c - r₀ • e i)
            = (w_pos i + w_neg i) • c + (w_pos i * r₀ - w_neg i * r₀) • e i := by module
          _ = (w_pos i + w_neg i) • c + a i • e i := by
              congr 2
              simp only [w_pos, w_neg, div_mul_cancel₀ _ hr₀_pos.ne', h_diff]
      calc w_c • c + (∑ i : Fin n, w_pos i • (c + r₀ • e i) + ∑ i : Fin n, w_neg i • (c - r₀ • e i))
          = w_c • c + ∑ i : Fin n, (w_pos i • (c + r₀ • e i) + w_neg i • (c - r₀ • e i)) := by
            rw [Finset.sum_add_distrib]
        _ = w_c • c + ∑ i : Fin n, ((w_pos i + w_neg i) • c + a i • e i) := by
            congr 2; funext i; exact h_lin i
        _ = (w_c + ∑ i : Fin n, (w_pos i + w_neg i)) • c + ∑ i : Fin n, a i • e i := by
            rw [Finset.sum_add_distrib, ← Finset.sum_smul]; module
        _ = c + (x - c) := by
            have h1 : w_c + ∑ i : Fin n, (w_pos i + w_neg i) = 1 := by simp [w_c]
            have h2 : ∑ i : Fin n, a i • e i = x - c := by
              simpa [a] using e.sum_repr (x - c)
            rw [h1, one_smul, h2]
        _ = x := by abel
    rw [← (convex_convexHull ℝ (↑F₀ : Set (EuclideanSpace ℝ (Fin n)))).convexHull_eq]
    exact mem_convexHull_of_exists_fintype w z hw0 hw1 hz_mem hsum
  have h_eps_bound : ∀ ε : ℝ, 0 < ε →
      ((n.factorial : ℝ) ^ 2) * (volume (convexHull ℝ C)).toReal ≤
        ((1 + ε / r') ^ n) * (μH[1] C).toReal ^ n := by
    intro ε hε
    obtain ⟨F₁, hF₁_sub, hF₁_fin, hF₁_cov⟩ := hC_comp.elim_finite_subcover_image
      (c := fun x => ball x ε) (fun _ _ => isOpen_ball)
      (fun x hx => mem_biUnion hx (mem_ball_self hε))
    let F : Finset (EuclideanSpace ℝ (Fin n)) := F₀ ∪ hF₁_fin.toFinset
    have hF_ne : F.Nonempty := by
      rcases hC_conn.nonempty with ⟨x, hx⟩
      obtain ⟨y, hyF₁, _⟩ := mem_iUnion₂.mp (hF₁_cov hx)
      exact ⟨y, Finset.mem_union_right _ (hF₁_fin.mem_toFinset.mpr hyF₁)⟩
    have hF_sub : ↑F ⊆ C := by
      intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx₀ | hx₁
      · exact hF₀_sub hx₀
      · exact hF₁_sub (hF₁_fin.mem_toFinset.mp hx₁)
    obtain ⟨T, -, hT_cov, hT_edge⟩ :=
      OMA.P_mo_321556.exists_tree_approx hC_comp hC_conn hC_len F hF_ne hF_sub
    have hT_bound := OMA.P_mo_321556.tree_volume_bound n (by omega) T
    have hT_ball : closedBall c r' ⊆ convexHull ℝ (Set.range T.pts) :=
      hF₀_ball.trans (convexHull_mono ((Finset.coe_subset.mpr Finset.subset_union_left).trans hT_cov))
    let t : ℝ := 1 + ε / r'
    have ht_pos : 0 < t := by positivity
    have h_conv_cov : convexHull ℝ C ⊆
        AffineMap.homothety c t '' convexHull ℝ (Set.range T.pts) := by
      refine convexHull_min ?_ ((convex_convexHull ℝ _).affine_image _)
      intro x hxC
      obtain ⟨y, hyF₁, hxy⟩ := mem_iUnion₂.mp (hF₁_cov hxC)
      have hyT : y ∈ convexHull ℝ (Set.range T.pts) :=
        subset_convexHull ℝ _ (hT_cov (Finset.mem_coe.mpr (Finset.mem_union_right _
          (hF₁_fin.mem_toFinset.mpr hyF₁))))
      let e_vec : EuclideanSpace ℝ (Fin n) := x - y
      have he_norm : ‖e_vec‖ < ε := by simpa [e_vec, dist_eq_norm] using mem_ball.mp hxy
      let z : EuclideanSpace ℝ (Fin n) := c + (r' / ε) • e_vec
      have hz_ball : z ∈ closedBall c r' := by
        simp only [z, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hr'_pos hε)]
        calc (r' / ε) * ‖e_vec‖ ≤ (r' / ε) * ε := mul_le_mul_of_nonneg_left he_norm.le (by positivity)
          _ = r' := div_mul_cancel₀ _ hε.ne'
      have hzT : z ∈ convexHull ℝ (Set.range T.pts) := hT_ball hz_ball
      let y' : EuclideanSpace ℝ (Fin n) := (1 / t) • y + (1 - 1 / t) • z
      have hy'T : y' ∈ convexHull ℝ (Set.range T.pts) :=
        convex_convexHull ℝ _ hyT hzT (by positivity) (by
          rw [sub_nonneg, div_le_one ht_pos]
          dsimp [t]; linarith [div_pos hε hr'_pos]) (by ring)
      refine ⟨y', hy'T, ?_⟩
      dsimp only [y']
      have ts1 : t * (1 / t) = 1 := mul_one_div_cancel ht_pos.ne'
      have ts2 : t * (1 - 1 / t) = ε / r' := by
        have h1 : t * (1 - 1 / t) = t - 1 := by rw [mul_sub, mul_one, ts1]
        rw [h1]; dsimp [t]; ring
      have h_t_def : t = 1 + ε / r' := rfl
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      calc t • (((1 / t) • y + (1 - 1 / t) • z) - c) + c
          = (t * (1 / t)) • y + (t * (1 - 1 / t)) • z - t • c + c := by
            simp only [smul_sub, smul_add, smul_smul]
        _ = (1 : ℝ) • y + (ε / r') • (c + (r' / ε) • e_vec) - (1 + ε / r') • c + c := by
            rw [ts1, ts2, ← h_t_def]
        _ = y + ((ε / r') * (r' / ε)) • e_vec := by
            simp only [smul_add, smul_smul, add_smul, one_smul]; abel
        _ = y + (1 : ℝ) • e_vec := by
            rw [show (ε / r') * (r' / ε) = 1 by
              rw [div_mul_div_comm, mul_comm r' ε, div_self (mul_ne_zero hε.ne' hr'_pos.ne')]]
        _ = x := by simp [e_vec]
    have h_vol_ineq : volume (convexHull ℝ C) ≤
        ENNReal.ofReal (t ^ n) * volume (convexHull ℝ (Set.range T.pts)) := by
      calc volume (convexHull ℝ C)
          ≤ volume (AffineMap.homothety c t '' convexHull ℝ (Set.range T.pts)) :=
            measure_mono h_conv_cov
        _ = ENNReal.ofReal |t ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))| *
              volume (convexHull ℝ (Set.range T.pts)) :=
            Measure.addHaar_image_homothety volume c t _
        _ = ENNReal.ofReal (t ^ n) * volume (convexHull ℝ (Set.range T.pts)) := by
            rw [finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg ht_pos.le n)]
    have hT_vol_ne : volume (convexHull ℝ (Set.range T.pts)) ≠ ⊤ :=
      ((Set.finite_range T.pts).isCompact_convexHull ℝ).measure_lt_top.ne
    have h_toReal_vol : (volume (convexHull ℝ C)).toReal ≤
        t ^ n * (volume (convexHull ℝ (Set.range T.pts))).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_vol_ne) h_vol_ineq
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht_pos.le n)] at h1
    calc ((n.factorial : ℝ) ^ 2) * (volume (convexHull ℝ C)).toReal
        ≤ ((n.factorial : ℝ) ^ 2) * (t ^ n * (volume (convexHull ℝ (Set.range T.pts))).toReal) :=
          mul_le_mul_of_nonneg_left h_toReal_vol (by positivity)
      _ = t ^ n * (((n.factorial : ℝ) ^ 2) * (volume (convexHull ℝ (Set.range T.pts))).toReal) := by ring
      _ ≤ t ^ n * T.edgeSum ^ n := mul_le_mul_of_nonneg_left hT_bound (pow_nonneg ht_pos.le n)
      _ ≤ t ^ n * (μH[1] C).toReal ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T.edgeSum_nonneg hT_edge n) (pow_nonneg ht_pos.le n)
  have h_real_ineq : ((n.factorial : ℝ) ^ 2) * (volume (convexHull ℝ C)).toReal ≤ (μH[1] C).toReal ^ n := by
    have h_tend : Tendsto (fun ε : ℝ => ((1 + ε / r') ^ n) * (μH[1] C).toReal ^ n) (𝓝[>] 0)
        (𝓝 (((1 + 0 / r') ^ n) * (μH[1] C).toReal ^ n)) := by
      have hcont : Continuous (fun ε : ℝ => ((1 + ε / r') ^ n) * (μH[1] C).toReal ^ n) := by
        fun_prop
      exact Tendsto.mono_left (hcont.tendsto 0) nhdsWithin_le_nhds
    simp only [zero_div, add_zero, one_pow, one_mul] at h_tend
    exact ge_of_tendsto h_tend (eventually_nhdsWithin_of_forall fun ε hε => h_eps_bound ε hε)
  calc (n.factorial : ENNReal) ^ 2 * volume (convexHull ℝ C)
      = ENNReal.ofReal (((n.factorial : ℝ) ^ 2) * (volume (convexHull ℝ C)).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hvol_lt_top.ne]
        congr 1
        rw [ENNReal.ofReal_pow (Nat.cast_nonneg _) 2, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((μH[1] C).toReal ^ n) := ENNReal.ofReal_le_ofReal h_real_ineq
    _ = (μH[1] C) ^ n := by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne_top]
