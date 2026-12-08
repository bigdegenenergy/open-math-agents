import OMAStatements.S_mo_306582

open OMA.S_mo_306582

namespace OMA.P_mo_306582

open Classical

/-! ### Von Neumann natural numbers -/

noncomputable def zn (n : ℕ) : ZFSet.{0} :=
  ((n : Ordinal.{0}).toZFSet)

lemma zn_zero : zn 0 = ∅ := by
  simp [zn, Ordinal.toZFSet_zero]

lemma zn_injective : Function.Injective zn := by
  intro a b h
  have h1 : (a : Ordinal.{0}) = (b : Ordinal.{0}) := Ordinal.toZFSet_injective h
  exact Nat.cast_injective h1

lemma mem_zn_iff (n : ℕ) (x : ZFSet.{0}) :
    x ∈ zn n ↔ x ∈ (Finset.range n).image zn := by
  rw [zn, Ordinal.mem_toZFSet_iff]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (Ordinal.natCast_lt_omega0 n))
    refine ⟨k, ?_, rfl⟩
    exact Nat.cast_lt.mp ha
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(k : Ordinal.{0}), Nat.cast_lt.mpr hk, rfl⟩

noncomputable def repOfFn (f : ℕ → Finset (ℤ × ℤ)) (x : ZFSet.{0}) : Finset (ℤ × ℤ) :=
  letI := Classical.decPred (fun y => ∃ k : ℕ, zn k = y)
  if h : ∃ k : ℕ, zn k = x then f (Classical.choose h) else ∅

lemma repOfFn_zn (f : ℕ → Finset (ℤ × ℤ)) (k : ℕ) :
    repOfFn f (zn k) = f k := by
  unfold repOfFn
  have hex : ∃ m : ℕ, zn m = zn k := ⟨k, rfl⟩
  rw [dif_pos hex]
  have hchoose : Classical.choose hex = k := zn_injective (Classical.choose_spec hex)
  rw [hchoose]

lemma biUnion_zn_repOfFn (n : ℕ) (f : ℕ → Finset (ℤ × ℤ)) :
    ((Finset.range n).image zn).biUnion (repOfFn f) = (Finset.range n).biUnion f := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hp⟩
    rw [repOfFn_zn] at hp
    exact ⟨k, hk, hp⟩
  · rintro ⟨k, hk, hp⟩
    refine ⟨zn k, ⟨k, hk, rfl⟩, ?_⟩
    rw [repOfFn_zn]
    exact hp

lemma gapGraph_adj_zn {n : ℕ} {f : ℕ → Finset (ℤ × ℤ)} (i j : ℕ)
    (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (hp : ∃ p, p ∈ dilate1 (f i) ∧ p ∈ dilate1 (f j)) :
    (gapGraph ((Finset.range n).image zn) (repOfFn f)).Adj
      ⟨zn i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩
      ⟨zn j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩ := by
  refine ⟨?_, ?_⟩
  · intro heq
    exact hne (zn_injective (congrArg Subtype.val heq))
  · rcases hp with ⟨p, hpi, hpj⟩
    refine ⟨p, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · simpa [repOfFn_zn] using hpi
    · simpa [repOfFn_zn] using hpj

lemma isRep_zn_of_fn {n : ℕ} (hn : 0 < n) (f : ℕ → Finset (ℤ × ℤ))
    (U I F : Finset (ℤ × ℤ))
    (hU : (Finset.range n).biUnion f = U)
    (hI : dilate1 U = I)
    (hF : dilate1 I = F)
    (hrep : ∀ k < n, IsRep (zn k) (f k))
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (f i) (dilate1 (f j)))
    (hconn : (gapGraph ((Finset.range n).image zn) (repOfFn f)).Connected)
    (hwall : SimpleWall (F \ I))
    (hno2 : NoTwoByTwo (I \ U)) :
    IsRep (zn n) F := by
  have hbi : ((Finset.range n).image zn).biUnion (repOfFn f) = U := by
    rw [biUnion_zn_repOfFn, hU]
  have hmain := IsRep.nonempty (zn n) ((Finset.range n).image zn) (repOfFn f)
    (Finset.Nonempty.image (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)) zn)
    (mem_zn_iff n)
    (by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [repOfFn_zn]
      exact hrep k (Finset.mem_range.mp hk))
    (by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      rw [repOfFn_zn, repOfFn_zn]
      exact hdisj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
        (fun h => hxy (congrArg zn h)))
    hconn
    (by simpa only [hbi, hI, hF] using hwall)
    (by simpa only [hbi, hI] using hno2)
  simpa only [hbi, hI, hF] using hmain

/-! ### Rectangles and Chebyshev dilation -/

noncomputable def rect (x₁ x₂ y₁ y₂ : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico x₁ x₂ ×ˢ Finset.Ico y₁ y₂

@[simp] lemma mem_rect {x₁ x₂ y₁ y₂ : ℤ} {p : ℤ × ℤ} :
    p ∈ rect x₁ x₂ y₁ y₂ ↔ x₁ ≤ p.1 ∧ p.1 < x₂ ∧ y₁ ≤ p.2 ∧ p.2 < y₂ := by
  simp [rect, Finset.mem_product, Finset.mem_Ico, and_assoc]

lemma dilate1_union (A B : Finset (ℤ × ℤ)) :
    dilate1 (A ∪ B) = dilate1 A ∪ dilate1 B := by
  ext q
  simp only [dilate1, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p, hp | hp, hq⟩
    · exact Or.inl ⟨p, hp, hq⟩
    · exact Or.inr ⟨p, hp, hq⟩
  · rintro (⟨p, hp, hq⟩ | ⟨p, hp, hq⟩)
    · exact ⟨p, Or.inl hp, hq⟩
    · exact ⟨p, Or.inr hp, hq⟩

lemma dilate1_singleton (p : ℤ × ℤ) :
    dilate1 {p} = rect (p.1 - 1) (p.1 + 2) (p.2 - 1) (p.2 + 2) := by
  ext ⟨x, y⟩
  simp only [dilate1, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left,
    Finset.mem_product, Finset.mem_insert, mem_rect]
  omega

lemma dilate1_rect {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    dilate1 (rect x₁ x₂ y₁ y₂) = rect (x₁ - 1) (x₂ + 1) (y₁ - 1) (y₂ + 1) := by
  ext ⟨x, y⟩
  simp only [dilate1, Finset.mem_biUnion, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, mem_rect]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha1, ha2, hb1, hb2⟩, hx', hy'⟩
    omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨(min (max x x₁) (x₂ - 1), min (max y y₁) (y₂ - 1)), ?_, ?_, ?_⟩
    · constructor <;> [skip; constructor <;> [skip; constructor]] <;> omega
    · omega
    · omega

lemma dilate1_rect_eq {x₁ x₂ y₁ y₂ a₁ a₂ b₁ b₂ : ℤ}
    (hx : x₁ < x₂) (hy : y₁ < y₂)
    (ha1 : x₁ - 1 = a₁) (ha2 : x₂ + 1 = a₂) (hb1 : y₁ - 1 = b₁) (hb2 : y₂ + 1 = b₂) :
    dilate1 (rect x₁ x₂ y₁ y₂) = rect a₁ a₂ b₁ b₂ := by
  rw [dilate1_rect hx hy, ha1, ha2, hb1, hb2]

lemma isRep_zero (x y : ℤ) : IsRep (zn 0) (rect x (x + 3) y (y + 3)) := by
  rw [zn_zero]
  have h := IsRep.empty (x + 1, y + 1)
  have heq : dilate1 {(x + 1, y + 1)} = rect x (x + 3) y (y + 3) := by
    rw [dilate1_singleton]
    congr 1 <;> omega
  rwa [heq] at h

/-! ### SimpleWall infrastructure -/

lemma deg4_eq_sum (W : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    deg4 W p =
      (if (p.1 + 1, p.2) ∈ W then 1 else 0) +
      (if (p.1 - 1, p.2) ∈ W then 1 else 0) +
      (if (p.1, p.2 + 1) ∈ W then 1 else 0) +
      (if (p.1, p.2 - 1) ∈ W then 1 else 0) := by
  unfold deg4
  set N : Finset (ℤ × ℤ) :=
    {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}
  have hfilt : (W.filter fun q => (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1) =
      N.filter (· ∈ W) := by
    ext ⟨qx, qy⟩
    simp only [N, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hqW, hd⟩
      refine ⟨?_, hqW⟩
      omega
    · rintro ⟨hqN, hqW⟩
      refine ⟨hqW, ?_⟩
      rcases hqN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [hfilt]
  have h12 : (p.1 + 1, p.2) ≠ (p.1 - 1, p.2) := by intro h; simp at h; omega
  have h13 : (p.1 + 1, p.2) ≠ (p.1, p.2 + 1) := by intro h; simp at h
  have h14 : (p.1 + 1, p.2) ≠ (p.1, p.2 - 1) := by intro h; simp at h
  have h23 : (p.1 - 1, p.2) ≠ (p.1, p.2 + 1) := by intro h; simp at h
  have h24 : (p.1 - 1, p.2) ≠ (p.1, p.2 - 1) := by intro h; simp at h
  have h34 : (p.1, p.2 + 1) ≠ (p.1, p.2 - 1) := by intro h; simp at h; omega
  simp only [N, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp_all [Finset.card_insert_of_notMem] <;> omega

lemma wallGraph_adj_right {W : Finset (ℤ × ℤ)} {x y : ℤ}
    (h1 : (x, y) ∈ W) (h2 : (x + 1, y) ∈ W) :
    (wallGraph W).Adj ⟨(x, y), h1⟩ ⟨(x + 1, y), h2⟩ := by
  change ((x - (x + 1)).natAbs + (y - y).natAbs = 1)
  omega

lemma wallGraph_adj_up {W : Finset (ℤ × ℤ)} {x y : ℤ}
    (h1 : (x, y) ∈ W) (h2 : (x, y + 1) ∈ W) :
    (wallGraph W).Adj ⟨(x, y), h1⟩ ⟨(x, y + 1), h2⟩ := by
  change ((x - x).natAbs + (y - (y + 1)).natAbs = 1)
  omega

lemma wallGraph_hseg {W : Finset (ℤ × ℤ)} {x₁ x₂ y : ℤ}
    (hle : x₁ ≤ x₂) (hseg : ∀ x, x₁ ≤ x → x ≤ x₂ → (x, y) ∈ W) :
    (wallGraph W).Reachable ⟨(x₁, y), hseg x₁ le_rfl hle⟩ ⟨(x₂, y), hseg x₂ hle le_rfl⟩ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have hx₂ : x₂ = x₁ + (k : ℤ) := by omega
  subst hx₂
  induction k with
  | zero =>
    have : (⟨(x₁, y), hseg x₁ le_rfl hle⟩ : {w // w ∈ W}) = ⟨(x₁ + (0 : ℕ), y), hseg _ hle le_rfl⟩ := by
      ext <;> simp
    rw [this]
  | succ k ih =>
    have hle' : x₁ ≤ x₁ + (k : ℤ) := by omega
    have hseg' : ∀ x, x₁ ≤ x → x ≤ x₁ + (k : ℤ) → (x, y) ∈ W :=
      fun x hx1 hx2 => hseg x hx1 (by omega)
    have h1 := ih hle' hseg' (by omega)
    have hstep := SimpleGraph.Adj.reachable (wallGraph_adj_right
      (hseg (x₁ + (k : ℤ)) (by omega) (by omega))
      (hseg (x₁ + (k : ℤ) + 1) (by omega) (by omega)))
    have hcast : (⟨(x₁ + (k : ℤ) + 1, y), hseg (x₁ + (k : ℤ) + 1) (by omega) (by omega)⟩ : {w // w ∈ W}) =
        ⟨(x₁ + ((k + 1 : ℕ) : ℤ), y), hseg _ hle le_rfl⟩ := by
      ext <;> simp <;> omega
    exact h1.trans (hcast ▸ hstep)

lemma wallGraph_vseg {W : Finset (ℤ × ℤ)} {x y₁ y₂ : ℤ}
    (hle : y₁ ≤ y₂) (hseg : ∀ y, y₁ ≤ y → y ≤ y₂ → (x, y) ∈ W) :
    (wallGraph W).Reachable ⟨(x, y₁), hseg y₁ le_rfl hle⟩ ⟨(x, y₂), hseg y₂ hle le_rfl⟩ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have hy₂ : y₂ = y₁ + (k : ℤ) := by omega
  subst hy₂
  induction k with
  | zero =>
    have : (⟨(x, y₁), hseg y₁ le_rfl hle⟩ : {w // w ∈ W}) = ⟨(x, y₁ + (0 : ℕ)), hseg _ hle le_rfl⟩ := by
      ext <;> simp
    rw [this]
  | succ k ih =>
    have hle' : y₁ ≤ y₁ + (k : ℤ) := by omega
    have hseg' : ∀ y, y₁ ≤ y → y ≤ y₁ + (k : ℤ) → (x, y) ∈ W :=
      fun y hy1 hy2 => hseg y hy1 (by omega)
    have h1 := ih hle' hseg' (by omega)
    have hstep := SimpleGraph.Adj.reachable (wallGraph_adj_up
      (hseg (y₁ + (k : ℤ)) (by omega) (by omega))
      (hseg (y₁ + (k : ℤ) + 1) (by omega) (by omega)))
    have hcast : (⟨(x, y₁ + (k : ℤ) + 1), hseg (y₁ + (k : ℤ) + 1) (by omega) (by omega)⟩ : {w // w ∈ W}) =
        ⟨(x, y₁ + ((k + 1 : ℕ) : ℤ)), hseg _ hle le_rfl⟩ := by
      ext <;> simp <;> omega
    exact h1.trans (hcast ▸ hstep)

lemma wallGraph_connected_of_base {W : Finset (ℤ × ℤ)} (p₀ : ℤ × ℤ) (hp₀ : p₀ ∈ W)
    (hreach : ∀ u : {w // w ∈ W}, (wallGraph W).Reachable u ⟨p₀, hp₀⟩) :
    (wallGraph W).Connected := by
  haveI : Nonempty {w // w ∈ W} := ⟨⟨p₀, hp₀⟩⟩
  exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

/-! ### SimpleWall for rectangles, L-shapes, and Z-shape -/

lemma simpleWall_rect (a b c d : ℤ) (hab : a + 2 ≤ b) (hcd : c + 2 ≤ d) :
    SimpleWall (rect (a - 1) (b + 1) (c - 1) (d + 1) \ rect a b c d) := by
  set W := rect (a - 1) (b + 1) (c - 1) (d + 1) \ rect a b c d
  have hmem : ∀ x y : ℤ, (x, y) ∈ W ↔
      (a - 1 ≤ x ∧ x ≤ b ∧ c - 1 ≤ y ∧ y ≤ d) ∧
      ¬ (a ≤ x ∧ x < b ∧ c ≤ y ∧ y < d) := by
    intro x y
    simp only [W, Finset.mem_sdiff, mem_rect]
    omega
  constructor
  · have hp0 : (a - 1, c - 1) ∈ W := (hmem _ _).mpr (by omega)
    refine wallGraph_connected_of_base (a - 1, c - 1) hp0 (fun ⟨⟨x, y⟩, hxy⟩ => ?_)
    have h := (hmem x y).mp hxy
    have hbot : ∀ t, a - 1 ≤ t → t ≤ b → (t, c - 1) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have htop : ∀ t, a - 1 ≤ t → t ≤ b → (t, d) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hleft : ∀ t, c - 1 ≤ t → t ≤ d → (a - 1, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hright : ∀ t, c - 1 ≤ t → t ≤ d → (b, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    by_cases hy1 : y = c - 1
    · subst hy1
      exact (wallGraph_hseg (by omega) (fun t ht1 ht2 => hbot t ht1 (by omega))).symm
    · by_cases hx1 : x = a - 1
      · subst hx1
        exact (wallGraph_vseg (by omega) (fun t ht1 ht2 => hleft t ht1 (by omega))).symm
      · by_cases hx2 : x = b
        · subst hx2
          have r1 := (wallGraph_vseg (y₁ := c - 1) (y₂ := y) (by omega)
            (fun t ht1 ht2 => hright t ht1 (by omega))).symm
          have r2 := (wallGraph_hseg (by omega) hbot).symm
          exact r1.trans r2
        · have hy2 : y = d := by omega
          subst hy2
          have r1 := (wallGraph_hseg (x₁ := a - 1) (x₂ := x) (by omega)
            (fun t ht1 ht2 => htop t ht1 (by omega))).symm
          have r2 := (wallGraph_vseg (by omega) hleft).symm
          exact r1.trans r2
  · intro ⟨x, y⟩ hxy
    rw [deg4_eq_sum]
    have h := (hmem x y).mp hxy
    simp only [hmem]
    split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma simpleWall_L (a b₁ b₂ c d₁ d₂ : ℤ)
    (hb₁ : a + 2 ≤ b₁) (hb₂ : b₁ + 2 ≤ b₂) (hd₁ : c + 2 ≤ d₁) (hd₂ : d₁ + 2 ≤ d₂) :
    SimpleWall ((rect (a - 1) (b₂ + 1) (c - 1) (d₁ + 1) ∪ rect (a - 1) (b₁ + 1) (c - 1) (d₂ + 1)) \
      (rect a b₂ c d₁ ∪ rect a b₁ c d₂)) := by
  set W := (rect (a - 1) (b₂ + 1) (c - 1) (d₁ + 1) ∪ rect (a - 1) (b₁ + 1) (c - 1) (d₂ + 1)) \
    (rect a b₂ c d₁ ∪ rect a b₁ c d₂)
  have hmem : ∀ x y : ℤ, (x, y) ∈ W ↔
      ((a - 1 ≤ x ∧ x ≤ b₂ ∧ c - 1 ≤ y ∧ y ≤ d₁) ∨
       (a - 1 ≤ x ∧ x ≤ b₁ ∧ c - 1 ≤ y ∧ y ≤ d₂)) ∧
      ¬ ((a ≤ x ∧ x < b₂ ∧ c ≤ y ∧ y < d₁) ∨
         (a ≤ x ∧ x < b₁ ∧ c ≤ y ∧ y < d₂)) := by
    intro x y
    simp only [W, Finset.mem_sdiff, Finset.mem_union, mem_rect]
    omega
  constructor
  · have hp0 : (a - 1, c - 1) ∈ W := (hmem _ _).mpr (by omega)
    refine wallGraph_connected_of_base (a - 1, c - 1) hp0 (fun ⟨⟨x, y⟩, hxy⟩ => ?_)
    have h := (hmem x y).mp hxy
    have hbot : ∀ t, a - 1 ≤ t → t ≤ b₂ → (t, c - 1) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hleft : ∀ t, c - 1 ≤ t → t ≤ d₂ → (a - 1, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hright1 : ∀ t, c - 1 ≤ t → t ≤ d₁ → (b₂, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hmid : ∀ t, b₁ ≤ t → t ≤ b₂ → (t, d₁) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hright2 : ∀ t, d₁ ≤ t → t ≤ d₂ → (b₁, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have htop : ∀ t, a - 1 ≤ t → t ≤ b₁ → (t, d₂) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    by_cases hy1 : y = c - 1
    · subst hy1
      exact (wallGraph_hseg (by omega) (fun t ht1 ht2 => hbot t ht1 (by omega))).symm
    · by_cases hx1 : x = a - 1
      · subst hx1
        exact (wallGraph_vseg (by omega) (fun t ht1 ht2 => hleft t ht1 (by omega))).symm
      · by_cases hx2 : x = b₂
        · subst hx2
          exact (wallGraph_vseg (by omega) (fun t ht1 ht2 => hright1 t ht1 (by omega))).symm.trans
            (wallGraph_hseg (by omega) hbot).symm
        · by_cases hy2 : y = d₂
          · subst hy2
            exact (wallGraph_hseg (by omega) (fun t ht1 ht2 => htop t ht1 (by omega))).symm.trans
              (wallGraph_vseg (by omega) hleft).symm
          · by_cases hy3 : y = d₁
            · subst hy3
              have r1 := wallGraph_hseg (x₁ := x) (x₂ := b₂) (by omega)
                (fun t ht1 ht2 => hmid t (by omega) ht2)
              have r2 := (wallGraph_vseg (by omega) hright1).symm
              have r3 := (wallGraph_hseg (by omega) hbot).symm
              exact (r1.trans r2).trans r3
            · have hx3 : x = b₁ := by omega
              subst hx3
              have r1 := wallGraph_vseg (y₁ := y) (y₂ := d₂) (by omega)
                (fun t ht1 ht2 => hright2 t (by omega) ht2)
              have r2 := (wallGraph_hseg (by omega) htop).symm
              have r3 := (wallGraph_vseg (by omega) hleft).symm
              exact (r1.trans r2).trans r3
  · intro ⟨x, y⟩ hxy
    rw [deg4_eq_sum]
    have h := (hmem x y).mp hxy
    simp only [hmem]
    split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma simpleWall_L_BR (a b₁ b₂ c₁ c₂ d : ℤ)
    (hb₁ : a + 2 ≤ b₁) (hb₂ : b₁ + 2 ≤ b₂) (hc₁ : c₁ + 2 ≤ c₂) (hc₂ : c₂ + 2 ≤ d) :
    SimpleWall ((rect (a - 1) (b₂ + 1) (c₂ - 1) (d + 1) ∪ rect (a - 1) (b₁ + 1) (c₁ - 1) (d + 1)) \
      (rect a b₂ c₂ d ∪ rect a b₁ c₁ d)) := by
  set W := (rect (a - 1) (b₂ + 1) (c₂ - 1) (d + 1) ∪ rect (a - 1) (b₁ + 1) (c₁ - 1) (d + 1)) \
    (rect a b₂ c₂ d ∪ rect a b₁ c₁ d)
  have hmem : ∀ x y : ℤ, (x, y) ∈ W ↔
      ((a - 1 ≤ x ∧ x ≤ b₂ ∧ c₂ - 1 ≤ y ∧ y ≤ d) ∨
       (a - 1 ≤ x ∧ x ≤ b₁ ∧ c₁ - 1 ≤ y ∧ y ≤ d)) ∧
      ¬ ((a ≤ x ∧ x < b₂ ∧ c₂ ≤ y ∧ y < d) ∨
         (a ≤ x ∧ x < b₁ ∧ c₁ ≤ y ∧ y < d)) := by
    intro x y
    simp only [W, Finset.mem_sdiff, Finset.mem_union, mem_rect]
    omega
  constructor
  · have hp0 : (a - 1, d) ∈ W := (hmem _ _).mpr (by omega)
    refine wallGraph_connected_of_base (a - 1, d) hp0 (fun ⟨⟨x, y⟩, hxy⟩ => ?_)
    have h := (hmem x y).mp hxy
    have htop : ∀ t, a - 1 ≤ t → t ≤ b₂ → (t, d) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hleft : ∀ t, c₁ - 1 ≤ t → t ≤ d → (a - 1, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hbot1 : ∀ t, a - 1 ≤ t → t ≤ b₁ → (t, c₁ - 1) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hright1 : ∀ t, c₁ - 1 ≤ t → t ≤ c₂ - 1 → (b₁, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hmid : ∀ t, b₁ ≤ t → t ≤ b₂ → (t, c₂ - 1) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have hright2 : ∀ t, c₂ - 1 ≤ t → t ≤ d → (b₂, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    by_cases hy1 : y = d
    · subst hy1
      exact (wallGraph_hseg (by omega) (fun t ht1 ht2 => htop t ht1 (by omega))).symm
    · by_cases hx1 : x = a - 1
      · subst hx1
        exact wallGraph_vseg (by omega) (fun t ht1 ht2 => hleft t (by omega) ht2)
      · by_cases hx2 : x = b₂
        · subst hx2
          exact (wallGraph_vseg (by omega) (fun t ht1 ht2 => hright2 t (by omega) ht2)).trans
            (wallGraph_hseg (by omega) htop).symm
        · by_cases hy2 : y = c₁ - 1
          · subst hy2
            exact (wallGraph_hseg (by omega) (fun t ht1 ht2 => hbot1 t ht1 (by omega))).symm.trans
              (wallGraph_vseg (by omega) hleft)
          · by_cases hy3 : y = c₂ - 1
            · subst hy3
              have r1 := wallGraph_hseg (x₁ := x) (x₂ := b₂) (by omega)
                (fun t ht1 ht2 => hmid t (by omega) ht2)
              have r2 := wallGraph_vseg (by omega) hright2
              have r3 := (wallGraph_hseg (by omega) htop).symm
              exact (r1.trans r2).trans r3
            · have hx3 : x = b₁ := by omega
              subst hx3
              have r1 := (wallGraph_vseg (y₁ := c₁ - 1) (y₂ := y) (by omega)
                (fun t ht1 ht2 => hright1 t ht1 (by omega))).symm
              have r2 := (wallGraph_hseg (by omega) hbot1).symm
              have r3 := wallGraph_vseg (by omega) hleft
              exact (r1.trans r2).trans r3
  · intro ⟨x, y⟩ hxy
    rw [deg4_eq_sum]
    have h := (hmem x y).mp hxy
    simp only [hmem]
    split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma simpleWall_Z_53 :
    SimpleWall ((rect 24 39 12 31 ∪ rect 20 31 28 39) \
      (rect 25 38 13 30 ∪ rect 21 30 29 38)) := by
  set W := (rect 24 39 12 31 ∪ rect 20 31 28 39) \ (rect 25 38 13 30 ∪ rect 21 30 29 38)
  have hmem : ∀ x y : ℤ, (x, y) ∈ W ↔
      ((24 ≤ x ∧ x ≤ 38 ∧ 12 ≤ y ∧ y ≤ 30) ∨
       (20 ≤ x ∧ x ≤ 30 ∧ 28 ≤ y ∧ y ≤ 38)) ∧
      ¬ ((25 ≤ x ∧ x < 38 ∧ 13 ≤ y ∧ y < 30) ∨
         (21 ≤ x ∧ x < 30 ∧ 29 ≤ y ∧ y < 38)) := by
    intro x y
    simp only [W, Finset.mem_sdiff, Finset.mem_union, mem_rect]
    omega
  constructor
  · have hp0 : (24, 12) ∈ W := (hmem _ _).mpr (by omega)
    refine wallGraph_connected_of_base (24, 12) hp0 (fun ⟨⟨x, y⟩, hxy⟩ => ?_)
    have h := (hmem x y).mp hxy
    have h1 : ∀ t, 24 ≤ t → t ≤ 38 → (t, 12) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have h2 : ∀ t, 12 ≤ t → t ≤ 30 → (38, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have h3 : ∀ t, 30 ≤ t → t ≤ 38 → (t, 30) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have h4 : ∀ t, 30 ≤ t → t ≤ 38 → (30, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have h5 : ∀ t, 20 ≤ t → t ≤ 30 → (t, 38) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have h6 : ∀ t, 28 ≤ t → t ≤ 38 → (20, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have h7 : ∀ t, 20 ≤ t → t ≤ 24 → (t, 28) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have h8 : ∀ t, 12 ≤ t → t ≤ 28 → (24, t) ∈ W := fun t _ _ => (hmem _ _).mpr (by omega)
    have c_38_12 : (wallGraph W).Reachable ⟨(38, 12), h1 38 (by omega) le_rfl⟩ ⟨(24, 12), hp0⟩ :=
      (wallGraph_hseg (by omega) h1).symm
    have c_38_30 : (wallGraph W).Reachable ⟨(38, 30), h2 30 (by omega) le_rfl⟩ ⟨(24, 12), hp0⟩ :=
      (wallGraph_vseg (by omega) h2).symm.trans c_38_12
    have c_30_30 : (wallGraph W).Reachable ⟨(30, 30), h3 30 le_rfl (by omega)⟩ ⟨(24, 12), hp0⟩ :=
      (wallGraph_hseg (by omega) h3).trans c_38_30
    have c_24_28 : (wallGraph W).Reachable ⟨(24, 28), h8 28 (by omega) le_rfl⟩ ⟨(24, 12), hp0⟩ :=
      (wallGraph_vseg (by omega) h8).symm
    have c_20_28 : (wallGraph W).Reachable ⟨(20, 28), h7 20 le_rfl (by omega)⟩ ⟨(24, 12), hp0⟩ :=
      (wallGraph_hseg (by omega) h7).trans c_24_28
    have c_20_38 : (wallGraph W).Reachable ⟨(20, 38), h6 38 (by omega) le_rfl⟩ ⟨(24, 12), hp0⟩ :=
      (wallGraph_vseg (by omega) h6).symm.trans c_20_28
    by_cases hy1 : y = 12
    · subst hy1
      exact (wallGraph_hseg (by omega) (fun t ht1 ht2 => h1 t ht1 (by omega))).symm
    · by_cases hx2 : x = 38
      · subst hx2
        exact (wallGraph_vseg (by omega) (fun t ht1 ht2 => h2 t ht1 (by omega))).symm.trans c_38_12
      · by_cases hy5 : y = 38
        · subst hy5
          exact (wallGraph_hseg (by omega) (fun t ht1 ht2 => h5 t ht1 (by omega))).symm.trans c_20_38
        · by_cases hx6 : x = 20
          · subst hx6
            exact (wallGraph_vseg (by omega) (fun t ht1 ht2 => h6 t ht1 (by omega))).symm.trans c_20_28
          · by_cases hx8 : x = 24
            · subst hx8
              exact (wallGraph_vseg (by omega) (fun t ht1 ht2 => h8 t ht1 (by omega))).symm
            · by_cases hy3 : y = 30
              · subst hy3
                exact (wallGraph_hseg (by omega) (fun t ht1 ht2 => h3 t (by omega) ht2)).trans c_38_30
              · by_cases hx4 : x = 30
                · subst hx4
                  exact (wallGraph_vseg (by omega) (fun t ht1 ht2 => h4 t ht1 (by omega))).symm.trans c_30_30
                · have hy7 : y = 28 := by omega
                  subst hy7
                  exact (wallGraph_hseg (by omega) (fun t ht1 ht2 => h7 t (by omega) ht2)).trans c_24_28
  · intro ⟨x, y⟩ hxy
    rw [deg4_eq_sum]
    have h := (hmem x y).mp hxy
    simp only [hmem]
    split_ifs <;> omega

/-! ### Parametric representations for 1 and 2 -/

lemma isRep_one (x y : ℤ) : IsRep (zn 1) (rect x (x + 7) y (y + 7)) := by
  let f : ℕ → Finset (ℤ × ℤ) := fun _ => rect (x + 2) (x + 5) (y + 2) (y + 5)
  have hU : (Finset.range 1).biUnion f = rect (x + 2) (x + 5) (y + 2) (y + 5) := by
    simp [f]
  have hI : dilate1 (rect (x + 2) (x + 5) (y + 2) (y + 5)) =
      rect (x + 1) (x + 6) (y + 1) (y + 6) := by
    rw [dilate1_rect (by omega) (by omega)]
    congr 1 <;> omega
  have hF : dilate1 (rect (x + 1) (x + 6) (y + 1) (y + 6)) =
      rect x (x + 7) y (y + 7) := by
    rw [dilate1_rect (by omega) (by omega)]
    congr 1 <;> omega
  refine isRep_zn_of_fn (by omega) f _ _ _ hU hI hF
    (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [f, add_assoc] using isRep_zero (x + 2) (y + 2))
    (fun i hi j hj hij => by omega)
    ?_
    ?_
    ?_
  · haveI : Nonempty {v // v ∈ (Finset.range 1).image zn} :=
      ⟨⟨zn 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩⟩
    refine ⟨fun u v => ?_⟩
    rcases Finset.mem_image.mp u.2 with ⟨i, hi, hui⟩
    rcases Finset.mem_image.mp v.2 with ⟨j, hj, hvj⟩
    have hij : i = j := by
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      omega
    have huv : u = v := Subtype.ext (by rw [← hui, ← hvj, hij])
    rw [huv]
  · have hw := simpleWall_rect (x + 1) (x + 6) (y + 1) (y + 6) (by omega) (by omega)
    have h1 : rect (x + 1 - 1) (x + 6 + 1) (y + 1 - 1) (y + 6 + 1) = rect x (x + 7) y (y + 7) := by
      congr 1 <;> omega
    rwa [h1] at hw
  · intro ⟨px, py⟩
    simp only [Finset.mem_sdiff, mem_rect]
    omega

lemma isRep_two_TR (x y : ℤ) :
    IsRep (zn 2) (rect x (x + 15) y (y + 7) ∪ rect x (x + 11) y (y + 11)) := by
  let f0 := rect (x + 10) (x + 13) (y + 2) (y + 5)
  let f1 := rect (x + 2) (x + 9) (y + 2) (y + 9)
  let f : ℕ → Finset (ℤ × ℤ) := fun k => match k with | 0 => f0 | _ => f1
  have hU : (Finset.range 2).biUnion f = f0 ∪ f1 := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨k, hk, hp⟩
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp_all [f]
    · rintro (hp | hp)
      · exact ⟨0, by omega, by simpa [f] using hp⟩
      · exact ⟨1, by omega, by simpa [f] using hp⟩
  have hd0 : dilate1 f0 = rect (x + 9) (x + 14) (y + 1) (y + 6) := by
    dsimp only [f0]; rw [dilate1_rect (by omega) (by omega)]; congr 1 <;> omega
  have hd1 : dilate1 f1 = rect (x + 1) (x + 10) (y + 1) (y + 10) := by
    dsimp only [f1]; rw [dilate1_rect (by omega) (by omega)]; congr 1 <;> omega
  have hI : dilate1 (f0 ∪ f1) =
      rect (x + 1) (x + 14) (y + 1) (y + 6) ∪ rect (x + 1) (x + 10) (y + 1) (y + 10) := by
    rw [dilate1_union, hd0, hd1]
    ext ⟨px, py⟩; simp only [Finset.mem_union, mem_rect]; omega
  have hF : dilate1 (rect (x + 1) (x + 14) (y + 1) (y + 6) ∪ rect (x + 1) (x + 10) (y + 1) (y + 10)) =
      rect x (x + 15) y (y + 7) ∪ rect x (x + 11) y (y + 11) := by
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1 <;> (congr 1 <;> omega)
  refine isRep_zn_of_fn (by omega) f _ _ _ hU hI hF
    (fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · simpa [f, f0, add_assoc] using isRep_zero (x + 10) (y + 2)
      · simpa [f, f1, add_assoc] using isRep_one (x + 2) (y + 2))
    (fun i hi j hj hij => by
      have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Finset.disjoint_left]
        intro ⟨px, py⟩ hpi hpj
        simp only [f, hd1, f0, mem_rect] at hpi hpj
        omega
      · rw [Finset.disjoint_left]
        intro ⟨px, py⟩ hpi hpj
        simp only [f, hd0, f1, mem_rect] at hpi hpj
        omega)
    ?_
    ?_
    ?_
  · have h01 := gapGraph_adj_zn (n := 2) (f := f) 0 1 (by omega) (by omega) (by omega)
      ⟨(x + 9, y + 2), by simp only [f, hd0, mem_rect]; omega, by simp only [f, hd1, mem_rect]; omega⟩
    haveI : Nonempty {v // v ∈ (Finset.range 2).image zn} :=
      ⟨⟨zn 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩⟩
    refine ⟨fun u v => ?_⟩
    rcases Finset.mem_image.mp u.2 with ⟨i, hi, hui⟩
    rcases Finset.mem_image.mp v.2 with ⟨j, hj, hvj⟩
    have hi' : i = 0 ∨ i = 1 := by have := Finset.mem_range.mp hi; omega
    have hj' : j = 0 ∨ j = 1 := by have := Finset.mem_range.mp hj; omega
    have hu : ∀ k (hk : k < 2), u.1 = zn k →
        u = ⟨zn k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩ :=
      fun _ _ h => Subtype.ext h
    have hv : ∀ k (hk : k < 2), v.1 = zn k →
        v = ⟨zn k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩ :=
      fun _ _ h => Subtype.ext h
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rw [hu 0 (by omega) hui.symm, hv 0 (by omega) hvj.symm]
    · rw [hu 0 (by omega) hui.symm, hv 1 (by omega) hvj.symm]; exact h01.reachable
    · rw [hu 1 (by omega) hui.symm, hv 0 (by omega) hvj.symm]; exact h01.symm.reachable
    · rw [hu 1 (by omega) hui.symm, hv 1 (by omega) hvj.symm]
  · have hw := simpleWall_L (x + 1) (x + 10) (x + 14) (y + 1) (y + 6) (y + 10)
      (by omega) (by omega) (by omega) (by omega)
    have h1 : rect (x + 1 - 1) (x + 14 + 1) (y + 1 - 1) (y + 6 + 1) = rect x (x + 15) y (y + 7) := by
      congr 1 <;> omega
    have h2 : rect (x + 1 - 1) (x + 10 + 1) (y + 1 - 1) (y + 10 + 1) = rect x (x + 11) y (y + 11) := by
      congr 1 <;> omega
    rwa [h1, h2] at hw
  · intro ⟨px, py⟩
    simp only [Finset.mem_sdiff, Finset.mem_union, f0, f1, mem_rect]
    omega

lemma isRep_two_BR (x y : ℤ) :
    IsRep (zn 2) (rect x (x + 11) (y + 4) (y + 15) ∪ rect x (x + 7) y (y + 15)) := by
  let f0 := rect (x + 2) (x + 5) (y + 2) (y + 5)
  let f1 := rect (x + 2) (x + 9) (y + 6) (y + 13)
  let f : ℕ → Finset (ℤ × ℤ) := fun k => match k with | 0 => f0 | _ => f1
  have hU : (Finset.range 2).biUnion f = f0 ∪ f1 := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨k, hk, hp⟩
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp_all [f]
    · rintro (hp | hp)
      · exact ⟨0, by omega, by simpa [f] using hp⟩
      · exact ⟨1, by omega, by simpa [f] using hp⟩
  have hd0 : dilate1 f0 = rect (x + 1) (x + 6) (y + 1) (y + 6) := by
    dsimp only [f0]; rw [dilate1_rect (by omega) (by omega)]; congr 1 <;> omega
  have hd1 : dilate1 f1 = rect (x + 1) (x + 10) (y + 5) (y + 14) := by
    dsimp only [f1]; rw [dilate1_rect (by omega) (by omega)]; congr 1 <;> omega
  have hI : dilate1 (f0 ∪ f1) =
      rect (x + 1) (x + 10) (y + 5) (y + 14) ∪ rect (x + 1) (x + 6) (y + 1) (y + 14) := by
    rw [dilate1_union, hd0, hd1]
    ext ⟨px, py⟩; simp only [Finset.mem_union, mem_rect]; omega
  have hF : dilate1 (rect (x + 1) (x + 10) (y + 5) (y + 14) ∪ rect (x + 1) (x + 6) (y + 1) (y + 14)) =
      rect x (x + 11) (y + 4) (y + 15) ∪ rect x (x + 7) y (y + 15) := by
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1 <;> (congr 1 <;> omega)
  refine isRep_zn_of_fn (by omega) f _ _ _ hU hI hF
    (fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · simpa [f, f0, add_assoc] using isRep_zero (x + 2) (y + 2)
      · simpa [f, f1, add_assoc] using isRep_one (x + 2) (y + 6))
    (fun i hi j hj hij => by
      have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Finset.disjoint_left]
        intro ⟨px, py⟩ hpi hpj
        simp only [f, hd1, f0, mem_rect] at hpi hpj
        omega
      · rw [Finset.disjoint_left]
        intro ⟨px, py⟩ hpi hpj
        simp only [f, hd0, f1, mem_rect] at hpi hpj
        omega)
    ?_
    ?_
    ?_
  · have h01 := gapGraph_adj_zn (n := 2) (f := f) 0 1 (by omega) (by omega) (by omega)
      ⟨(x + 2, y + 5), by simp only [f, hd0, mem_rect]; omega, by simp only [f, hd1, mem_rect]; omega⟩
    haveI : Nonempty {v // v ∈ (Finset.range 2).image zn} :=
      ⟨⟨zn 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩⟩
    refine ⟨fun u v => ?_⟩
    rcases Finset.mem_image.mp u.2 with ⟨i, hi, hui⟩
    rcases Finset.mem_image.mp v.2 with ⟨j, hj, hvj⟩
    have hi' : i = 0 ∨ i = 1 := by have := Finset.mem_range.mp hi; omega
    have hj' : j = 0 ∨ j = 1 := by have := Finset.mem_range.mp hj; omega
    have hu : ∀ k (hk : k < 2), u.1 = zn k →
        u = ⟨zn k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩ :=
      fun _ _ h => Subtype.ext h
    have hv : ∀ k (hk : k < 2), v.1 = zn k →
        v = ⟨zn k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩ :=
      fun _ _ h => Subtype.ext h
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rw [hu 0 (by omega) hui.symm, hv 0 (by omega) hvj.symm]
    · rw [hu 0 (by omega) hui.symm, hv 1 (by omega) hvj.symm]; exact h01.reachable
    · rw [hu 1 (by omega) hui.symm, hv 0 (by omega) hvj.symm]; exact h01.symm.reachable
    · rw [hu 1 (by omega) hui.symm, hv 1 (by omega) hvj.symm]
  · have hw := simpleWall_L_BR (x + 1) (x + 6) (x + 10) (y + 1) (y + 5) (y + 14)
      (by omega) (by omega) (by omega) (by omega)
    have h1 : rect (x + 1 - 1) (x + 10 + 1) (y + 5 - 1) (y + 14 + 1) = rect x (x + 11) (y + 4) (y + 15) := by
      congr 1 <;> omega
    have h2 : rect (x + 1 - 1) (x + 6 + 1) (y + 1 - 1) (y + 14 + 1) = rect x (x + 7) y (y + 15) := by
      congr 1 <;> omega
    rwa [h1, h2] at hw
  · intro ⟨px, py⟩
    simp only [Finset.mem_sdiff, Finset.mem_union, f0, f1, mem_rect]
    omega

/-! ### Helper for gapGraph connectivity from a base vertex -/

lemma gapGraph_connected_of_base {n : ℕ} (hn : 0 < n) {f : ℕ → Finset (ℤ × ℤ)}
    (b : ℕ) (hb : b < n)
    (hreach : ∀ k (hk : k < n),
      (gapGraph ((Finset.range n).image zn) (repOfFn f)).Reachable
        ⟨zn k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩
        ⟨zn b, Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩⟩) :
    (gapGraph ((Finset.range n).image zn) (repOfFn f)).Connected := by
  haveI : Nonempty {v // v ∈ (Finset.range n).image zn} :=
    ⟨⟨zn b, Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩⟩⟩
  refine ⟨fun u v => ?_⟩
  rcases Finset.mem_image.mp u.2 with ⟨i, hi, hui⟩
  rcases Finset.mem_image.mp v.2 with ⟨j, hj, hvj⟩
  have hu : u = ⟨zn i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩ := Subtype.ext hui.symm
  have hv : v = ⟨zn j, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩ := Subtype.ext hvj.symm
  rw [hu, hv]
  exact (hreach i (Finset.mem_range.mp hi)).trans (hreach j (Finset.mem_range.mp hj)).symm

/-! ### Concrete representations for 5.4.3, 5.4, 5.3, and 5 -/

lemma isRep_three_543 :
    IsRep (zn 3) (rect 2 21 2 17 ∪ rect 2 13 2 25) := by
  let f0 := rect 16 19 12 15
  let f1 := rect 4 11 16 23
  let f2 := rect 4 19 4 11 ∪ rect 4 15 4 15
  let f : ℕ → Finset (ℤ × ℤ) := fun k => match k with | 0 => f0 | 1 => f1 | _ => f2
  have hU : (Finset.range 3).biUnion f = f0 ∪ f1 ∪ f2 := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨k, hk, hp⟩
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp_all [f]
    · rintro ((hp | hp) | hp)
      · exact ⟨0, by omega, by simpa [f] using hp⟩
      · exact ⟨1, by omega, by simpa [f] using hp⟩
      · exact ⟨2, by omega, by simpa [f] using hp⟩
  have hd0 : dilate1 f0 = rect 15 20 11 16 :=
    dilate1_rect_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd1 : dilate1 f1 = rect 3 12 15 24 :=
    dilate1_rect_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd2 : dilate1 f2 = rect 3 20 3 12 ∪ rect 3 16 3 16 := by
    dsimp only [f2]
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1 <;> (congr 1 <;> omega)
  have hI : dilate1 (f0 ∪ f1 ∪ f2) = rect 3 20 3 16 ∪ rect 3 12 3 24 := by
    rw [dilate1_union, dilate1_union, hd0, hd1, hd2]
    ext ⟨px, py⟩; simp only [Finset.mem_union, mem_rect]; omega
  have hF : dilate1 (rect 3 20 3 16 ∪ rect 3 12 3 24) = rect 2 21 2 17 ∪ rect 2 13 2 25 := by
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1 <;> (congr 1 <;> omega)
  refine isRep_zn_of_fn (by omega) f _ _ _ hU hI hF
    (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simpa [f, f0] using isRep_zero 16 12
      · simpa [f, f1] using isRep_one 4 16
      · simpa [f, f2] using isRep_two_TR 4 4)
    (fun i hi j hj hij => by
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rw [Finset.disjoint_left]
      intro ⟨px, py⟩ hpi hpj
      rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
      all_goals first
        | exact hij rfl
        | (simp only [f, hd0, hd1, hd2, f0, f1, f2, Finset.mem_union, mem_rect] at hpi hpj; omega))
    ?_
    ?_
    ?_
  · refine gapGraph_connected_of_base (by omega) 2 (by omega) (fun k hk => ?_)
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · exact (gapGraph_adj_zn (n := 3) (f := f) 0 2 (by omega) (by omega) (by omega)
        ⟨(15, 11), by simp [f, hd0, mem_rect], by simp [f, hd2, mem_rect]⟩).reachable
    · exact (gapGraph_adj_zn (n := 3) (f := f) 1 2 (by omega) (by omega) (by omega)
        ⟨(4, 15), by simp [f, hd1, mem_rect], by simp [f, hd2, mem_rect]⟩).reachable
    · exact SimpleGraph.Reachable.refl _
  · have hw := simpleWall_L 3 12 20 3 16 24 (by omega) (by omega) (by omega) (by omega)
    have h1 : rect (3 - 1) (20 + 1) (3 - 1) (16 + 1) = rect 2 21 2 17 := by congr 1
    have h2 : rect (3 - 1) (12 + 1) (3 - 1) (24 + 1) = rect 2 13 2 25 := by congr 1
    rwa [h1, h2] at hw
  · intro ⟨px, py⟩ ⟨h00, h10, h01, h11⟩
    have hcov1 : ∀ a b : ℤ, 4 ≤ a → a < 19 → a % 4 ≠ 3 → 4 ≤ b → b < 15 → b % 4 ≠ 3 →
        (a, b) ∈ f0 ∪ f1 ∪ f2 := by
      intro a b ha1 ha2 ha3 hb1 hb2 hb3
      simp only [Finset.mem_union, f0, f1, f2, mem_rect]; omega
    have hcov2 : ∀ a b : ℤ, 4 ≤ a → a < 11 → 16 ≤ b → b < 23 →
        (a, b) ∈ f0 ∪ f1 ∪ f2 := by
      intro a b ha1 ha2 hb1 hb2
      simp only [Finset.mem_union, f0, f1, f2, mem_rect]; omega
    rcases Finset.mem_sdiff.mp h00 with ⟨h00l, h00r⟩
    rcases Finset.mem_sdiff.mp h10 with ⟨h10l, h10r⟩
    rcases Finset.mem_sdiff.mp h01 with ⟨h01l, h01r⟩
    rcases Finset.mem_sdiff.mp h11 with ⟨h11l, h11r⟩
    simp only [Finset.mem_union, mem_rect] at h00l h10l h01l h11l
    by_cases hy : py ≥ 15
    · have hbox : 3 ≤ px ∧ px + 1 < 12 ∧ 15 ≤ py ∧ py + 1 < 24 := by omega
      have hx : (4 ≤ px ∧ px < 11) ∨ (4 ≤ px + 1 ∧ px + 1 < 11) := by omega
      have hy' : (16 ≤ py ∧ py < 23) ∨ (16 ≤ py + 1 ∧ py + 1 < 23) := by omega
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy' with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · exact h00r (hcov2 px py hx1 hx2 hy1 hy2)
      · exact h01r (hcov2 px (py + 1) hx1 hx2 hy1 hy2)
      · exact h10r (hcov2 (px + 1) py hx1 hx2 hy1 hy2)
      · exact h11r (hcov2 (px + 1) (py + 1) hx1 hx2 hy1 hy2)
    · have hbox : 3 ≤ px ∧ px + 1 < 20 ∧ 3 ≤ py ∧ py + 1 < 16 := by omega
      have hx : (4 ≤ px ∧ px < 19 ∧ px % 4 ≠ 3) ∨
          (4 ≤ px + 1 ∧ px + 1 < 19 ∧ (px + 1) % 4 ≠ 3) := by omega
      have hy' : (4 ≤ py ∧ py < 15 ∧ py % 4 ≠ 3) ∨
          (4 ≤ py + 1 ∧ py + 1 < 15 ∧ (py + 1) % 4 ≠ 3) := by omega
      rcases hx with ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩ <;>
        rcases hy' with ⟨hy1, hy2, hy3⟩ | ⟨hy1, hy2, hy3⟩
      · exact h00r (hcov1 px py hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h01r (hcov1 px (py + 1) hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h10r (hcov1 (px + 1) py hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h11r (hcov1 (px + 1) (py + 1) hx1 hx2 hx3 hy1 hy2 hy3)

lemma isRep_four_54 :
    IsRep (zn 4) (rect 0 23 0 27 ∪ rect 0 19 0 39) := by
  let f0 := rect 14 17 34 37
  let f1 := rect 14 21 18 25
  let f2 := rect 2 17 26 33 ∪ rect 2 13 26 37
  let f3 := rect 2 21 2 17 ∪ rect 2 13 2 25
  let f : ℕ → Finset (ℤ × ℤ) := fun k => match k with | 0 => f0 | 1 => f1 | 2 => f2 | _ => f3
  have hU : (Finset.range 4).biUnion f = f0 ∪ f1 ∪ f2 ∪ f3 := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨k, hk, hp⟩
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp_all [f]
    · rintro (((hp | hp) | hp) | hp)
      · exact ⟨0, by omega, by simpa [f] using hp⟩
      · exact ⟨1, by omega, by simpa [f] using hp⟩
      · exact ⟨2, by omega, by simpa [f] using hp⟩
      · exact ⟨3, by omega, by simpa [f] using hp⟩
  have hd0 : dilate1 f0 = rect 13 18 33 38 :=
    dilate1_rect_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd1 : dilate1 f1 = rect 13 22 17 26 :=
    dilate1_rect_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd2 : dilate1 f2 = rect 1 18 25 34 ∪ rect 1 14 25 38 := by
    dsimp only [f2]
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1
  have hd3 : dilate1 f3 = rect 1 22 1 18 ∪ rect 1 14 1 26 := by
    dsimp only [f3]
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1
  have hI : dilate1 (f0 ∪ f1 ∪ f2 ∪ f3) = rect 1 22 1 26 ∪ rect 1 18 1 38 := by
    rw [dilate1_union, dilate1_union, dilate1_union, hd0, hd1, hd2, hd3]
    ext ⟨px, py⟩; simp only [Finset.mem_union, mem_rect]; omega
  have hF : dilate1 (rect 1 22 1 26 ∪ rect 1 18 1 38) = rect 0 23 0 27 ∪ rect 0 19 0 39 := by
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1
  refine isRep_zn_of_fn (by omega) f _ _ _ hU hI hF
    (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simpa [f, f0] using isRep_zero 14 34
      · simpa [f, f1] using isRep_one 14 18
      · simpa [f, f2] using isRep_two_TR 2 26
      · simpa [f, f3] using isRep_three_543)
    (fun i hi j hj hij => by
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rw [Finset.disjoint_left]
      intro ⟨px, py⟩ hpi hpj
      rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl
      all_goals first
        | exact hij rfl
        | (simp only [f, hd0, hd1, hd2, hd3, f0, f1, f2, f3, Finset.mem_union, mem_rect] at hpi hpj; omega))
    ?_
    ?_
    ?_
  · have e02 := (gapGraph_adj_zn (n := 4) (f := f) 0 2 (by omega) (by omega) (by omega)
      ⟨(13, 33), by simp [f, hd0, mem_rect], by simp [f, hd2, mem_rect]⟩).reachable
    have e23 := (gapGraph_adj_zn (n := 4) (f := f) 2 3 (by omega) (by omega) (by omega)
      ⟨(2, 25), by simp [f, hd2, mem_rect], by simp [f, hd3, mem_rect]⟩).reachable
    have e13 := (gapGraph_adj_zn (n := 4) (f := f) 1 3 (by omega) (by omega) (by omega)
      ⟨(13, 17), by simp [f, hd1, mem_rect], by simp [f, hd3, mem_rect]⟩).reachable
    refine gapGraph_connected_of_base (by omega) 3 (by omega) (fun k hk => ?_)
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · exact e02.trans e23
    · exact e13
    · exact e23
    · exact SimpleGraph.Reachable.refl _
  · have hw := simpleWall_L 1 18 22 1 26 38 (by omega) (by omega) (by omega) (by omega)
    have h1 : rect (1 - 1) (22 + 1) (1 - 1) (26 + 1) = rect 0 23 0 27 := by congr 1
    have h2 : rect (1 - 1) (18 + 1) (1 - 1) (38 + 1) = rect 0 19 0 39 := by congr 1
    rwa [h1, h2] at hw
  · intro ⟨px, py⟩ ⟨h00, h10, h01, h11⟩
    have hcov1 : ∀ a b : ℤ, 2 ≤ a → a < 21 → a % 4 ≠ 1 → 2 ≤ b → b < 25 → b % 4 ≠ 1 →
        (a, b) ∈ f0 ∪ f1 ∪ f2 ∪ f3 := by
      intro a b ha1 ha2 ha3 hb1 hb2 hb3
      simp only [Finset.mem_union, f0, f1, f2, f3, mem_rect]; omega
    have hcov2 : ∀ a b : ℤ, 2 ≤ a → a < 17 → a % 4 ≠ 1 → 26 ≤ b → b < 37 → b % 4 ≠ 1 →
        (a, b) ∈ f0 ∪ f1 ∪ f2 ∪ f3 := by
      intro a b ha1 ha2 ha3 hb1 hb2 hb3
      simp only [Finset.mem_union, f0, f1, f2, f3, mem_rect]; omega
    rcases Finset.mem_sdiff.mp h00 with ⟨h00l, h00r⟩
    rcases Finset.mem_sdiff.mp h10 with ⟨h10l, h10r⟩
    rcases Finset.mem_sdiff.mp h01 with ⟨h01l, h01r⟩
    rcases Finset.mem_sdiff.mp h11 with ⟨h11l, h11r⟩
    simp only [Finset.mem_union, mem_rect] at h00l h10l h01l h11l
    by_cases hy : py ≥ 25
    · have hbox : 1 ≤ px ∧ px + 1 < 18 ∧ 25 ≤ py ∧ py + 1 < 38 := by omega
      have hx : (2 ≤ px ∧ px < 17 ∧ px % 4 ≠ 1) ∨
          (2 ≤ px + 1 ∧ px + 1 < 17 ∧ (px + 1) % 4 ≠ 1) := by omega
      have hy' : (26 ≤ py ∧ py < 37 ∧ py % 4 ≠ 1) ∨
          (26 ≤ py + 1 ∧ py + 1 < 37 ∧ (py + 1) % 4 ≠ 1) := by omega
      rcases hx with ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩ <;>
        rcases hy' with ⟨hy1, hy2, hy3⟩ | ⟨hy1, hy2, hy3⟩
      · exact h00r (hcov2 px py hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h01r (hcov2 px (py + 1) hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h10r (hcov2 (px + 1) py hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h11r (hcov2 (px + 1) (py + 1) hx1 hx2 hx3 hy1 hy2 hy3)
    · have hbox : 1 ≤ px ∧ px + 1 < 22 ∧ 1 ≤ py ∧ py + 1 < 26 := by omega
      have hx : (2 ≤ px ∧ px < 21 ∧ px % 4 ≠ 1) ∨
          (2 ≤ px + 1 ∧ px + 1 < 21 ∧ (px + 1) % 4 ≠ 1) := by omega
      have hy' : (2 ≤ py ∧ py < 25 ∧ py % 4 ≠ 1) ∨
          (2 ≤ py + 1 ∧ py + 1 < 25 ∧ (py + 1) % 4 ≠ 1) := by omega
      rcases hx with ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩ <;>
        rcases hy' with ⟨hy1, hy2, hy3⟩ | ⟨hy1, hy2, hy3⟩
      · exact h00r (hcov1 px py hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h01r (hcov1 px (py + 1) hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h10r (hcov1 (px + 1) py hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h11r (hcov1 (px + 1) (py + 1) hx1 hx2 hx3 hy1 hy2 hy3)

lemma isRep_three_53 :
    IsRep (zn 3) (rect 24 39 12 31 ∪ rect 20 31 28 39) := by
  let f0 := rect 34 37 14 17
  let f1 := rect 22 29 30 37
  let f2 := rect 26 37 18 29 ∪ rect 26 33 14 29
  let f : ℕ → Finset (ℤ × ℤ) := fun k => match k with | 0 => f0 | 1 => f1 | _ => f2
  have hU : (Finset.range 3).biUnion f = f0 ∪ f1 ∪ f2 := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨k, hk, hp⟩
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp_all [f]
    · rintro ((hp | hp) | hp)
      · exact ⟨0, by omega, by simpa [f] using hp⟩
      · exact ⟨1, by omega, by simpa [f] using hp⟩
      · exact ⟨2, by omega, by simpa [f] using hp⟩
  have hd0 : dilate1 f0 = rect 33 38 13 18 :=
    dilate1_rect_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd1 : dilate1 f1 = rect 21 30 29 38 :=
    dilate1_rect_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd2 : dilate1 f2 = rect 25 38 17 30 ∪ rect 25 34 13 30 := by
    dsimp only [f2]
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1
  have hI : dilate1 (f0 ∪ f1 ∪ f2) = rect 25 38 13 30 ∪ rect 21 30 29 38 := by
    rw [dilate1_union, dilate1_union, hd0, hd1, hd2]
    ext ⟨px, py⟩; simp only [Finset.mem_union, mem_rect]; omega
  have hF : dilate1 (rect 25 38 13 30 ∪ rect 21 30 29 38) =
      rect 24 39 12 31 ∪ rect 20 31 28 39 := by
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1
  refine isRep_zn_of_fn (by omega) f _ _ _ hU hI hF
    (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simpa [f, f0] using isRep_zero 34 14
      · simpa [f, f1] using isRep_one 22 30
      · simpa [f, f2] using isRep_two_BR 26 14)
    (fun i hi j hj hij => by
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rw [Finset.disjoint_left]
      intro ⟨px, py⟩ hpi hpj
      rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
      all_goals first
        | exact hij rfl
        | (simp only [f, hd0, hd1, hd2, f0, f1, f2, Finset.mem_union, mem_rect] at hpi hpj; omega))
    ?_
    simpleWall_Z_53
    ?_
  · refine gapGraph_connected_of_base (by omega) 2 (by omega) (fun k hk => ?_)
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · exact (gapGraph_adj_zn (n := 3) (f := f) 0 2 (by omega) (by omega) (by omega)
        ⟨(33, 17), by simp [f, hd0, mem_rect], by simp [f, hd2, mem_rect]⟩).reachable
    · exact (gapGraph_adj_zn (n := 3) (f := f) 1 2 (by omega) (by omega) (by omega)
        ⟨(26, 29), by simp [f, hd1, mem_rect], by simp [f, hd2, mem_rect]⟩).reachable
    · exact SimpleGraph.Reachable.refl _
  · intro ⟨px, py⟩ ⟨h00, h10, h01, h11⟩
    have hcov1 : ∀ a b : ℤ, 26 ≤ a → a < 37 → a % 4 ≠ 1 → 14 ≤ b → b < 29 → b % 4 ≠ 1 →
        (a, b) ∈ f0 ∪ f1 ∪ f2 := by
      intro a b ha1 ha2 ha3 hb1 hb2 hb3
      simp only [Finset.mem_union, f0, f1, f2, mem_rect]; omega
    have hcov2 : ∀ a b : ℤ, 22 ≤ a → a < 29 → 30 ≤ b → b < 37 →
        (a, b) ∈ f0 ∪ f1 ∪ f2 := by
      intro a b ha1 ha2 hb1 hb2
      simp only [Finset.mem_union, f0, f1, f2, mem_rect]; omega
    rcases Finset.mem_sdiff.mp h00 with ⟨h00l, h00r⟩
    rcases Finset.mem_sdiff.mp h10 with ⟨h10l, h10r⟩
    rcases Finset.mem_sdiff.mp h01 with ⟨h01l, h01r⟩
    rcases Finset.mem_sdiff.mp h11 with ⟨h11l, h11r⟩
    simp only [Finset.mem_union, mem_rect] at h00l h10l h01l h11l
    by_cases hy : py ≥ 29
    · have hbox : 21 ≤ px ∧ px + 1 < 30 ∧ 29 ≤ py ∧ py + 1 < 38 := by omega
      have hx : (22 ≤ px ∧ px < 29) ∨ (22 ≤ px + 1 ∧ px + 1 < 29) := by omega
      have hy' : (30 ≤ py ∧ py < 37) ∨ (30 ≤ py + 1 ∧ py + 1 < 37) := by omega
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy' with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · exact h00r (hcov2 px py hx1 hx2 hy1 hy2)
      · exact h01r (hcov2 px (py + 1) hx1 hx2 hy1 hy2)
      · exact h10r (hcov2 (px + 1) py hx1 hx2 hy1 hy2)
      · exact h11r (hcov2 (px + 1) (py + 1) hx1 hx2 hy1 hy2)
    · have hbox : 25 ≤ px ∧ px + 1 < 38 ∧ 13 ≤ py ∧ py + 1 < 30 := by omega
      have hx : (26 ≤ px ∧ px < 37 ∧ px % 4 ≠ 1) ∨
          (26 ≤ px + 1 ∧ px + 1 < 37 ∧ (px + 1) % 4 ≠ 1) := by omega
      have hy' : (14 ≤ py ∧ py < 29 ∧ py % 4 ≠ 1) ∨
          (14 ≤ py + 1 ∧ py + 1 < 29 ∧ (py + 1) % 4 ≠ 1) := by omega
      rcases hx with ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩ <;>
        rcases hy' with ⟨hy1, hy2, hy3⟩ | ⟨hy1, hy2, hy3⟩
      · exact h00r (hcov1 px py hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h01r (hcov1 px (py + 1) hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h10r (hcov1 (px + 1) py hx1 hx2 hx3 hy1 hy2 hy3)
      · exact h11r (hcov1 (px + 1) (py + 1) hx1 hx2 hx3 hy1 hy2 hy3)

lemma isRep_five :
    IsRep (zn 5) (rect (-2) 41 (-2) 41) := by
  let f0 := rect 36 39 8 11
  let f1 := rect 32 39 32 39
  let f2 := rect 24 39 0 7 ∪ rect 24 35 0 11
  let f3 := rect 24 39 12 31 ∪ rect 20 31 28 39
  let f4 := rect 0 23 0 27 ∪ rect 0 19 0 39
  let f : ℕ → Finset (ℤ × ℤ) :=
    fun k => match k with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | _ => f4
  have hU : (Finset.range 5).biUnion f = f0 ∪ f1 ∪ f2 ∪ f3 ∪ f4 := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨k, hk, hp⟩
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp_all [f]
    · rintro ((((hp | hp) | hp) | hp) | hp)
      · exact ⟨0, by omega, by simpa [f] using hp⟩
      · exact ⟨1, by omega, by simpa [f] using hp⟩
      · exact ⟨2, by omega, by simpa [f] using hp⟩
      · exact ⟨3, by omega, by simpa [f] using hp⟩
      · exact ⟨4, by omega, by simpa [f] using hp⟩
  have hd0 : dilate1 f0 = rect 35 40 7 12 :=
    dilate1_rect_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd1 : dilate1 f1 = rect 31 40 31 40 :=
    dilate1_rect_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd2 : dilate1 f2 = rect 23 40 (-1) 8 ∪ rect 23 36 (-1) 12 := by
    dsimp only [f2]
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1
  have hd3 : dilate1 f3 = rect 23 40 11 32 ∪ rect 19 32 27 40 := by
    dsimp only [f3]
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1
  have hd4 : dilate1 f4 = rect (-1) 24 (-1) 28 ∪ rect (-1) 20 (-1) 40 := by
    dsimp only [f4]
    rw [dilate1_union, dilate1_rect (by omega) (by omega), dilate1_rect (by omega) (by omega)]
    congr 1
  have hI : dilate1 (f0 ∪ f1 ∪ f2 ∪ f3 ∪ f4) = rect (-1) 40 (-1) 40 := by
    rw [dilate1_union, dilate1_union, dilate1_union, dilate1_union, hd0, hd1, hd2, hd3, hd4]
    ext ⟨px, py⟩; simp only [Finset.mem_union, mem_rect]; omega
  have hF : dilate1 (rect (-1) 40 (-1) 40) = rect (-2) 41 (-2) 41 :=
    dilate1_rect_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine isRep_zn_of_fn (by omega) f _ _ _ hU hI hF
    (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · simpa [f, f0] using isRep_zero 36 8
      · simpa [f, f1] using isRep_one 32 32
      · simpa [f, f2] using isRep_two_TR 24 0
      · simpa [f, f3] using isRep_three_53
      · simpa [f, f4] using isRep_four_54)
    (fun i hi j hj hij => by
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rw [Finset.disjoint_left]
      intro ⟨px, py⟩ hpi hpj
      rcases hi' with rfl | rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact hij rfl
        | (simp only [f, hd0, hd1, hd2, hd3, hd4, f0, f1, f2, f3, f4, Finset.mem_union, mem_rect] at hpi hpj; omega))
    ?_
    ?_
    ?_
  · have e02 := (gapGraph_adj_zn (n := 5) (f := f) 0 2 (by omega) (by omega) (by omega)
      ⟨(35, 8), by simp [f, hd0, mem_rect], by simp [f, hd2, mem_rect]⟩).reachable
    have e23 := (gapGraph_adj_zn (n := 5) (f := f) 2 3 (by omega) (by omega) (by omega)
      ⟨(25, 11), by simp [f, hd2, mem_rect], by simp [f, hd3, mem_rect]⟩).reachable
    have e13 := (gapGraph_adj_zn (n := 5) (f := f) 1 3 (by omega) (by omega) (by omega)
      ⟨(31, 31), by simp [f, hd1, mem_rect], by simp [f, hd3, mem_rect]⟩).reachable
    have e34 := (gapGraph_adj_zn (n := 5) (f := f) 3 4 (by omega) (by omega) (by omega)
      ⟨(19, 28), by simp [f, hd3, mem_rect], by simp [f, hd4, mem_rect]⟩).reachable
    refine gapGraph_connected_of_base (by omega) 3 (by omega) (fun k hk => ?_)
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl
    · exact e02.trans e23
    · exact e13
    · exact e23
    · exact SimpleGraph.Reachable.refl _
    · exact e34.symm
  · have hw := simpleWall_rect (-1) 40 (-1) 40 (by omega) (by omega)
    have h1 : rect (-1 - 1) (40 + 1) (-1 - 1) (40 + 1) = rect (-2) 41 (-2) 41 := by
      congr 1
    rwa [h1] at hw
  · intro ⟨px, py⟩ h
    have hcov : ∀ a b : ℤ, 0 ≤ a → a < 39 → a % 4 ≠ 3 → 0 ≤ b → b < 39 → b % 4 ≠ 3 →
        (a, b) ∈ f0 ∪ f1 ∪ f2 ∪ f3 ∪ f4 := by
      intro a b ha1 ha2 ha3 hb1 hb2 hb3
      simp only [Finset.mem_union, f0, f1, f2, f3, f4, mem_rect]
      omega
    rcases h with ⟨h00, h10, h01, h11⟩
    simp only [Finset.mem_sdiff, mem_rect] at h00 h10 h01 h11
    have hx : (0 ≤ px ∧ px < 39 ∧ px % 4 ≠ 3) ∨
        (0 ≤ px + 1 ∧ px + 1 < 39 ∧ (px + 1) % 4 ≠ 3) := by omega
    have hy : (0 ≤ py ∧ py < 39 ∧ py % 4 ≠ 3) ∨
        (0 ≤ py + 1 ∧ py + 1 < 39 ∧ (py + 1) % 4 ≠ 3) := by omega
    rcases hx with ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩ <;>
      rcases hy with ⟨hy1, hy2, hy3⟩ | ⟨hy1, hy2, hy3⟩
    · exact h00.2 (hcov px py hx1 hx2 hx3 hy1 hy2 hy3)
    · exact h01.2 (hcov px (py + 1) hx1 hx2 hx3 hy1 hy2 hy3)
    · exact h10.2 (hcov (px + 1) py hx1 hx2 hx3 hy1 hy2 hy3)
    · exact h11.2 (hcov (px + 1) (py + 1) hx1 hx2 hx3 hy1 hy2 hy3)

end OMA.P_mo_306582

theorem OMA.solution : type_of% @OMA.S_mo_306582.main := by
  refine ⟨5, by omega, Or.inl ⟨OMA.P_mo_306582.rect (-2) 41 (-2) 41, OMA.P_mo_306582.isRep_five, ?_⟩⟩
  refine ⟨-2, -2, 43, by omega, ?_⟩
  unfold OMA.P_mo_306582.rect
  congr 1
