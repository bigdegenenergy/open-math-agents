import OMAReductions.R_Erdos107_erdos_107_R1
import Mathlib

/-
# Erdős 107, lower bound `2 ^ (n - 2) + 1 ≤ f n` (step `Erdos107.erdos_107.R1.H2`)

`f n = sInf (cardSet n)`, so the bound needs two facts.

1. `cardSet n` is nonempty. The Erdős–Szekeres cups-and-caps theorem with `r = s = n - 2`
   gives a cup or a cap of `n` points among any `(2n-4 choose n-2) + 1` points in general
   position, and a cup or a cap is convex-independent.
2. Every set in `cardSet n` has more than `2 ^ (n - 2)` elements, because the Erdős–Szekeres
   construction gives `2 ^ (n - 2)` points in general position with no convex `n`-gon.

The case `n = 3` is `Erdos107.f_three_eq`.

Ported from merged Left to Solve work, Apache License 2.0:
- cups and caps: proof of `Erdos107.erdos_107.R1.H1.R2.H1` and the projective-coordinate
  lemmas of reduction `Erdos107.erdos_107.R2`;
- the construction: proof of `Erdos107.erdos_107.R2.H1` and `witness_of_H1` of reduction
  `Erdos107.erdos_107.R2`. Authors are credited in those merged files.
-/

section R2Chunk
open Finset
open scoped BigOperators Classical EuclideanGeometry

namespace Erdos107R1H2P.R2

def H1 : Prop :=
  ∀ r s : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∃ S : Finset (ℝ × ℝ),
    S.card = (r + s).choose r ∧
    (∀ p ∈ S, ∃ i : ℕ, i < (r + s).choose r ∧ p.1 = (i : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ B) ∧
    Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0) ∧
    ∀ (up : Bool) (T : Finset (ℝ × ℝ)), T ⊆ S →
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a.1 < b.1 → b.1 < c.1 →
        if up then 0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)
        else (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0) →
      T.card ≤ if up then s + 1 else r + 1

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ X : Finset (ℝ × ℝ),
    X.card = 2 ^ (n - 2) + 1 →
    Set.InjOn Prod.fst (X : Set (ℝ × ℝ)) →
    (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0) →
    ∃ Y ⊆ X, Y.card = n ∧ ∀ b ∈ Y,
      ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)))

section

private lemma finite_image_pullback {α β : Type*} [DecidableEq β] (L : α → β) (X : Finset α)
    (Z : Finset β) (hZ : Z ⊆ X.image L) (hL : Set.InjOn L (X : Set α)) :
    ∃ Y ⊆ X, Y.image L = Z ∧ Y.card = Z.card := by
  classical
  let Y := X.filter fun y => L y ∈ Z
  have hYX : Y ⊆ X := Finset.filter_subset _ _
  have hYZ : Y.image L = Z := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hy).2
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hZ hz)
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hz⟩, rfl⟩
  refine ⟨Y, hYX, hYZ, ?_⟩
  rw [← hYZ, Finset.card_image_of_injOn (hL.mono hYX)]

private lemma planar_coordinates (X : Finset ℝ²) :
    ∃ x y : ℝ² →ₗ[ℝ] ℝ, Set.InjOn x (X : Set ℝ²) ∧
      ∀ p q, x p = x q → y p = y q → p = q := by
  classical
  let bad := (X ×ˢ X).image fun uv : ℝ² × ℝ² =>
    (uv.2 0 - uv.1 0) / (uv.1 1 - uv.2 1)
  obtain ⟨t, ht⟩ := bad.exists_notMem
  let x : ℝ² →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + t • EuclideanSpace.projₗ 1
  let y : ℝ² →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
  have hjoint (p q : ℝ²) (hx : x p = x q) (hy : y p = y q) : p = q := by
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 = q 1 at hy
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = q 0
      rw [hy] at hx
      exact add_right_cancel hx
    · exact hy
  refine ⟨x, y, ?_, hjoint⟩
  intro p hp q hq hx
  by_cases hy : y p = y q
  · exact hjoint p q hx hy
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 ≠ q 1 at hy
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    nlinarith only [hx]

private lemma orient_ne_in_image (X : Finset ℝ²)
    (hX : EuclideanGeometry.NonTrilinear (X : Set ℝ²))
    (x y : ℝ² →ₗ[ℝ] ℝ) (hjoint : ∀ p q, x p = x q → y p = y q → p = q) :
    ∀ a ∈ X.image (x.prod y), ∀ b ∈ X.image (x.prod y), ∀ c ∈ X.image (x.prod y),
      a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0 := by
  intro u hu v hv w hw hab hbc he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hw
  change x a < x b at hab
  change x b < x c at hbc
  change (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b) = 0 at he
  have hnab : a ≠ b := fun h => hab.ne (congrArg x h)
  have hnbc : b ≠ c := fun h => hbc.ne (congrArg x h)
  have hnac : a ≠ c := fun h => (hab.trans hbc).ne (congrArg x h)
  apply hX ha hb hc hnab hnbc hnac
  let r := (x b - x a) / (x c - x b)
  have hden := sub_ne_zero.mpr hbc.ne'
  have hxb : x b - x a = r * (x c - x b) := by
    dsimp [r]
    rw [div_mul_cancel₀ _ hden]
  have hyb : y b - y a = r * (y c - y b) := by
    dsimp [r]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hden).2
    linarith only [he]
  have hdiff : b - a = r • (c - b) := by
    apply hjoint
    · simpa only [map_sub, map_smul, smul_eq_mul] using hxb
    · simpa only [map_sub, map_smul, smul_eq_mul] using hyb
  apply (collinear_iff_of_mem (show b ∈ ({a, b, c} : Set ℝ²) by simp)).mpr
  refine ⟨c - b, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨-r, ?_⟩
    change _ = (-r) • (c - b) + b
    rw [neg_smul, ← hdiff]
    abel
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private lemma convexIndep_of_no_opposite_chords (Y : Finset ℝ²)
    (x y : ℝ² →ₗ[ℝ] ℝ) (hinj : Set.InjOn x (Y : Set ℝ²))
    (hgen : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, x a < x b → x b < x c →
      (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b) ≠ 0)
    (hno : ∀ b ∈ Y,
      ¬ ((∃ p ∈ Y, ∃ q ∈ Y, x p < x b ∧ x b < x q ∧
            (x b - x p) * (y q - y b) - (y b - y p) * (x q - x b) < 0) ∧
         (∃ a ∈ Y, ∃ c ∈ Y, x a < x b ∧ x b < x c ∧
            0 < (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b)))) :
    EuclideanGeometry.ConvexIndep (Y : Set ℝ²) := by
  classical
  intro b hb hmem
  let F := Y.erase b
  have hF_coe : (F : Set ℝ²) = (Y : Set ℝ²) \ {b} := by simp [F]
  rw [← hF_coe, Finset.convexHull_eq] at hmem
  obtain ⟨w, hw0, hw1, hcm⟩ := hmem
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  have hsum_x : ∑ p ∈ F, w p * (x p - x b) = 0 := by
    have h1 : ∑ p ∈ F, w p * x p = x b := by
      have hmap := congrArg x hcm
      simp only [map_sum, map_smul, id_eq, smul_eq_mul] at hmap
      exact hmap
    calc
      ∑ p ∈ F, w p * (x p - x b)
          = ∑ p ∈ F, (w p * x p - w p * x b) := by
            refine Finset.sum_congr rfl fun p _ => by ring
      _ = (∑ p ∈ F, w p * x p) - (∑ p ∈ F, w p) * x b := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 0 := by rw [h1, hw1]; ring
  have hsum_y : ∑ p ∈ F, w p * (y p - y b) = 0 := by
    have h1 : ∑ p ∈ F, w p * y p = y b := by
      have hmap := congrArg y hcm
      simp only [map_sum, map_smul, id_eq, smul_eq_mul] at hmap
      exact hmap
    calc
      ∑ p ∈ F, w p * (y p - y b)
          = ∑ p ∈ F, (w p * y p - w p * y b) := by
            refine Finset.sum_congr rfl fun p _ => by ring
      _ = (∑ p ∈ F, w p * y p) - (∑ p ∈ F, w p) * y b := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 0 := by rw [h1, hw1]; ring
  let L := F.filter fun p => x p < x b
  let R := F.filter fun q => x b < x q
  have hLF : L ⊆ F := Finset.filter_subset _ _
  have hRF : R ⊆ F := Finset.filter_subset _ _
  have hFY : F ⊆ Y := Finset.erase_subset _ _
  have hdisj : Disjoint L R := by
    refine Finset.disjoint_left.2 fun p hpL hpR => ?_
    exact (lt_asymm (Finset.mem_filter.1 hpL).2 (Finset.mem_filter.1 hpR).2)
  have hunion : L ∪ R = F := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, L, R]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hne : x p ≠ x b := fun h => (Finset.mem_erase.1 hp).1 (hinj (hFY hp) hb h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  let M := ∑ p ∈ L, w p * (x b - x p)
  let N := ∑ p ∈ L, w p * (y b - y p)
  have hRM : ∑ q ∈ R, w q * (x q - x b) = M := by
    have hs : ∑ p ∈ L, w p * (x p - x b) + ∑ q ∈ R, w q * (x q - x b) = 0 := by
      rw [← Finset.sum_union hdisj, hunion, hsum_x]
    have hneg : ∑ p ∈ L, w p * (x p - x b) = -M := by
      dsimp [M]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hRN : ∑ q ∈ R, w q * (y q - y b) = N := by
    have hs : ∑ p ∈ L, w p * (y p - y b) + ∑ q ∈ R, w q * (y q - y b) = 0 := by
      rw [← Finset.sum_union hdisj, hunion, hsum_y]
    have hneg : ∑ p ∈ L, w p * (y p - y b) = -N := by
      dsimp [N]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hL_nn : ∀ p ∈ L, 0 ≤ w p * (x b - x p) := fun p hp =>
    mul_nonneg (hw0 p (hLF hp)) (sub_nonneg.2 (Finset.mem_filter.1 hp).2.le)
  have hR_nn : ∀ q ∈ R, 0 ≤ w q * (x q - x b) := fun q hq =>
    mul_nonneg (hw0 q (hRF hq)) (sub_nonneg.2 (Finset.mem_filter.1 hq).2.le)
  have hM_pos : 0 < M := by
    have hM0 : 0 ≤ M := Finset.sum_nonneg hL_nn
    by_contra hle
    have hM_eq : M = 0 := le_antisymm (le_of_not_gt hle) hM0
    have hwL : ∀ p ∈ L, w p = 0 := by
      intro p hp
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hL_nn).1 hM_eq p hp
      have hpos : 0 < x b - x p := sub_pos.2 (Finset.mem_filter.1 hp).2
      exact (mul_eq_zero.1 hz).resolve_right hpos.ne'
    have hwR : ∀ q ∈ R, w q = 0 := by
      intro q hq
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hR_nn).1 (hRM.trans hM_eq) q hq
      have hpos : 0 < x q - x b := sub_pos.2 (Finset.mem_filter.1 hq).2
      exact (mul_eq_zero.1 hz).resolve_right hpos.ne'
    have hzero : ∑ p ∈ F, w p = 0 := by
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_eq_zero hwL, Finset.sum_eq_zero hwR,
        add_zero]
    linarith
  have hp0 : ∃ p₀ ∈ L, 0 < w p₀ := by
    by_contra hall
    push Not at hall
    have hM_eq : M = 0 := Finset.sum_eq_zero fun p hp => by
      have hw_eq : w p = 0 := le_antisymm (hall p hp) (hw0 p (hLF hp))
      simp [hw_eq]
    linarith
  have hq0 : ∃ q₀ ∈ R, 0 < w q₀ := by
    by_contra hall
    push Not at hall
    have hM_eq : M = 0 := by
      rw [← hRM]
      exact Finset.sum_eq_zero fun q hq => by
        have hw_eq : w q = 0 := le_antisymm (hall q hq) (hw0 q (hRF hq))
        simp [hw_eq]
    linarith
  obtain ⟨p₀, hp₀L, hwp₀⟩ := hp0
  obtain ⟨q₀, hq₀R, hwq₀⟩ := hq0
  have hS2 :
      ∑ p ∈ L, ∑ q ∈ R,
        w p * w q * ((x b - x p) * (y q - y b) - (y b - y p) * (x q - x b)) = 0 := by
    have hterm : ∀ p ∈ L, ∀ q ∈ R,
        w p * w q * ((x b - x p) * (y q - y b) - (y b - y p) * (x q - x b)) =
          (w p * (x b - x p)) * (w q * (y q - y b)) -
            (w p * (y b - y p)) * (w q * (x q - x b)) := fun _ _ _ _ => by ring
    calc
      ∑ p ∈ L, ∑ q ∈ R,
          w p * w q * ((x b - x p) * (y q - y b) - (y b - y p) * (x q - x b))
          = ∑ p ∈ L, ∑ q ∈ R,
              ((w p * (x b - x p)) * (w q * (y q - y b)) -
                (w p * (y b - y p)) * (w q * (x q - x b))) := by
            refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hterm p hp q hq
      _ = (∑ p ∈ L, (w p * (x b - x p)) * (∑ q ∈ R, w q * (y q - y b))) -
            (∑ p ∈ L, (w p * (y b - y p)) * (∑ q ∈ R, w q * (x q - x b))) := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = M * N - N * M := by
            rw [hRN, hRM, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = 0 := by ring
  have hne0 : (x b - x p₀) * (y q₀ - y b) - (y b - y p₀) * (x q₀ - x b) ≠ 0 :=
    hgen p₀ (hFY (hLF hp₀L)) b hb q₀ (hFY (hRF hq₀R))
      (Finset.mem_filter.1 hp₀L).2 (Finset.mem_filter.1 hq₀R).2
  rcases lt_or_gt_of_ne hne0 with hneg0 | hpos0
  · have hex_pos : ∃ a ∈ L, ∃ c ∈ R,
        0 < (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b) := by
      by_contra hall
      push Not at hall
      have hnn : ∀ p ∈ L, ∀ q ∈ R,
          0 ≤ -(w p * w q * ((x b - x p) * (y q - y b) - (y b - y p) * (x q - x b))) := by
        intro p hp q hq
        have hmul : w p * w q * ((x b - x p) * (y q - y b) - (y b - y p) * (x q - x b)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw0 p (hLF hp)) (hw0 q (hRF hq))) (hall p hp q hq)
        linarith
      have hneg_sum :
          ∑ p ∈ L, ∑ q ∈ R,
            -(w p * w q * ((x b - x p) * (y q - y b) - (y b - y p) * (x q - x b))) = 0 := by
        simp only [Finset.sum_neg_distrib, hS2, neg_zero]
      have hrow0 : ∑ q ∈ R,
          -(w p₀ * w q * ((x b - x p₀) * (y q - y b) - (y b - y p₀) * (x q - x b))) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun p hp => Finset.sum_nonneg (hnn p hp)).1
          hneg_sum p₀ hp₀L
      have hcell0 := (Finset.sum_eq_zero_iff_of_nonneg (hnn p₀ hp₀L)).1 hrow0 q₀ hq₀R
      have hstrict : w p₀ * w q₀ * ((x b - x p₀) * (y q₀ - y b) - (y b - y p₀) * (x q₀ - x b)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hwp₀ hwq₀) hneg0
      linarith
    obtain ⟨a, haL, c, hcR, hpos⟩ := hex_pos
    exact hno b hb
      ⟨⟨p₀, hFY (hLF hp₀L), q₀, hFY (hRF hq₀R),
          (Finset.mem_filter.1 hp₀L).2, (Finset.mem_filter.1 hq₀R).2, hneg0⟩,
       ⟨a, hFY (hLF haL), c, hFY (hRF hcR),
          (Finset.mem_filter.1 haL).2, (Finset.mem_filter.1 hcR).2, hpos⟩⟩
  · have hex_neg : ∃ p ∈ L, ∃ q ∈ R,
        (x b - x p) * (y q - y b) - (y b - y p) * (x q - x b) < 0 := by
      by_contra hall
      push Not at hall
      have hnn : ∀ p ∈ L, ∀ q ∈ R,
          0 ≤ w p * w q * ((x b - x p) * (y q - y b) - (y b - y p) * (x q - x b)) := fun p hp q hq =>
        mul_nonneg (mul_nonneg (hw0 p (hLF hp)) (hw0 q (hRF hq))) (hall p hp q hq)
      have hrow0 : ∑ q ∈ R,
          w p₀ * w q * ((x b - x p₀) * (y q - y b) - (y b - y p₀) * (x q - x b)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun p hp => Finset.sum_nonneg (hnn p hp)).1 hS2 p₀ hp₀L
      have hcell0 := (Finset.sum_eq_zero_iff_of_nonneg (hnn p₀ hp₀L)).1 hrow0 q₀ hq₀R
      have hstrict : 0 < w p₀ * w q₀ * ((x b - x p₀) * (y q₀ - y b) - (y b - y p₀) * (x q₀ - x b)) :=
        mul_pos (mul_pos hwp₀ hwq₀) hpos0
      linarith
    obtain ⟨p, hpL, q, hqR, hneg⟩ := hex_neg
    exact hno b hb
      ⟨⟨p, hFY (hLF hpL), q, hFY (hRF hqR),
          (Finset.mem_filter.1 hpL).2, (Finset.mem_filter.1 hqR).2, hneg⟩,
       ⟨p₀, hFY (hLF hp₀L), q₀, hFY (hRF hq₀R),
          (Finset.mem_filter.1 hp₀L).2, (Finset.mem_filter.1 hq₀R).2, hpos0⟩⟩

private lemma chord {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {a b c : ℝ × ℝ}
    (ha : a ∈ K) (hc : c ∈ K) (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    ∃ p ∈ K, p.1 = b.1 ∧
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) = (c.1 - a.1) * (p.2 - b.2) := by
  have hden : 0 < c.1 - a.1 := by linarith
  let t := (b.1 - a.1) / (c.1 - a.1)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hab.le) hden.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have he : t * (c.1 - a.1) = b.1 - a.1 := div_mul_cancel₀ _ hden.ne'
  let p := (1 - t) • a + t • c
  refine ⟨p, hK ha hc (sub_nonneg.2 ht1) ht0 (by ring), ?_, ?_⟩
  · change (1 - t) * a.1 + t * c.1 = b.1
    linarith only [he]
  · change (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) =
      (c.1 - a.1) * ((1 - t) * a.2 + t * c.2 - b.2)
    linear_combination -(c.2 - a.2) * he

private lemma between_vertical {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {p b q : ℝ × ℝ}
    (hp : p ∈ K) (hq : q ∈ K) (hpx : p.1 = b.1) (hqx : q.1 = b.1)
    (hpy : p.2 < b.2) (hqy : b.2 < q.2) : b ∈ K := by
  have hden : 0 < q.2 - p.2 := by linarith
  let t := (b.2 - p.2) / (q.2 - p.2)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hpy.le) hden.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have he : t * (q.2 - p.2) = b.2 - p.2 := div_mul_cancel₀ _ hden.ne'
  have hm : (1 - t) • p + t • q ∈ K := hK hp hq (sub_nonneg.2 ht1) ht0 (by ring)
  have heq : (1 - t) • p + t • q = b := by
    apply Prod.ext
    · change (1 - t) * p.1 + t * q.1 = b.1
      rw [hpx, hqx]
      ring
    · change (1 - t) * p.2 + t * q.2 = b.2
      linarith only [he]
  exact heq ▸ hm

private lemma no_opposite_chords {T : Finset (ℝ × ℝ)}
    (hconv : ConvexIndependent ℝ ((↑) : ↥(T : Set (ℝ × ℝ)) → ℝ × ℝ))
    {a b c d e : ℝ × ℝ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (he : e ∈ T)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hdb : d.1 < b.1) (hbe : b.1 < e.1)
    (hneg : (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0)
    (hpos : 0 < (b.1 - d.1) * (e.2 - b.2) - (b.2 - d.2) * (e.1 - b.1)) : False := by
  let K := convexHull ℝ ((T : Set (ℝ × ℝ)) \ {b})
  have hK : Convex ℝ K := convex_convexHull _ _
  have hmem (u : ℝ × ℝ) (hu : u ∈ T) (hne : u.1 ≠ b.1) : u ∈ K :=
    subset_convexHull _ _ ⟨hu, fun heq => hne (congrArg Prod.fst heq)⟩
  obtain ⟨p, hp, hpx, hpo⟩ := chord hK (hmem a ha hab.ne) (hmem c hc hbc.ne') hab hbc
  obtain ⟨q, hq, hqx, hqo⟩ := chord hK (hmem d hd hdb.ne) (hmem e he hbe.ne') hdb hbe
  have hpy : p.2 < b.2 := by
    have hneg' : (c.1 - a.1) * (p.2 - b.2) < 0 := hpo ▸ hneg
    have hden : 0 < c.1 - a.1 := by linarith
    exact sub_neg.1 (neg_of_mul_neg_right hneg' hden.le)
  have hqy : b.2 < q.2 := by
    have hpos' : 0 < (e.1 - d.1) * (q.2 - b.2) := hqo ▸ hpos
    have hden : 0 < e.1 - d.1 := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right hpos' hden.le)
  exact (convexIndependent_set_iff_notMem_convexHull_sdiff.1 hconv) b hb
    (between_vertical hK hp hq hpx hqx hpy hqy)

private lemma collinear_orient {K : Set (ℝ × ℝ)} (h : Collinear ℝ K) {a b c : ℝ × ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem ha).1 h
  obtain ⟨s, hs⟩ := hv b hb
  obtain ⟨t, ht⟩ := hv c hc
  change b = s • v + a at hs
  change c = t • v + a at ht
  rw [hs, ht]
  change (s * v.1 + a.1 - a.1) * (t * v.2 + a.2 - (s * v.2 + a.2)) -
    (s * v.2 + a.2 - a.2) * (t * v.1 + a.1 - (s * v.1 + a.1)) = 0
  ring

private lemma not_collinear_of_sorted {S : Finset (ℝ × ℝ)}
    (hex : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)))
    (hdet : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0)
    {a b c : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  have habx : a.1 ≠ b.1 := fun h => hab (hex ha hb h)
  have hacx : a.1 ≠ c.1 := fun h => hac (hex ha hc h)
  have hbcx : b.1 ≠ c.1 := fun h => hbc (hex hb hc h)
  intro h
  have hbad {x y z : ℝ × ℝ} (hx : x ∈ ({a, b, c} : Set (ℝ × ℝ)))
      (hy : y ∈ ({a, b, c} : Set (ℝ × ℝ))) (hz : z ∈ ({a, b, c} : Set (ℝ × ℝ)))
      (hxy : x.1 < y.1) (hyz : y.1 < z.1) : False := by
    have hsub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ (S : Set (ℝ × ℝ)) := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    exact (hdet x (hsub hx) y (hsub hy) z (hsub hz) hxy hyz) (collinear_orient h hx hy hz)
  rcases lt_or_gt_of_ne habx with h1 | h1
  · rcases lt_or_gt_of_ne hbcx with h2 | h2
    · exact hbad (by simp) (by simp) (by simp) h1 h2
    rcases lt_or_gt_of_ne hacx with h3 | h3
    · exact hbad (by simp) (by simp) (by simp) h3 h2
    · exact hbad (by simp) (by simp) (by simp) h3 h1
  · rcases lt_or_gt_of_ne hacx with h3 | h3
    · exact hbad (by simp) (by simp) (by simp) h1 h3
    rcases lt_or_gt_of_ne hbcx with h2 | h2
    · exact hbad (by simp) (by simp) (by simp) h2 h3
    · exact hbad (by simp) (by simp) (by simp) h2 h1

private lemma orient_pos_of_slope {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hs : (b.2 - a.2) / (b.1 - a.1) < (c.2 - b.2) / (c.1 - b.1)) :
    0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) := by
  have heq : (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) =
      (b.1 - a.1) * (c.1 - b.1) * ((c.2 - b.2) / (c.1 - b.1) - (b.2 - a.2) / (b.1 - a.1)) := by
    field_simp [sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hbc.ne']
  rw [heq]
  exact mul_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hbc)) (sub_pos.2 hs)

private lemma orient_neg_of_slope {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hs : (c.2 - b.2) / (c.1 - b.1) < (b.2 - a.2) / (b.1 - a.1)) :
    (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0 := by
  have heq : (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) =
      (b.1 - a.1) * (c.1 - b.1) * ((c.2 - b.2) / (c.1 - b.1) - (b.2 - a.2) / (b.1 - a.1)) := by
    field_simp [sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hbc.ne']
  rw [heq]
  exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.2 hab) (sub_pos.2 hbc)) (sub_neg.2 hs)

private lemma cross_slope {m i j : ℕ} {d : ℝ} {a b : ℝ × ℝ}
    (hd0 : 0 < d) (hd : d ≤ 1 / 10) (hdelta : d * (10 * (2 * (m : ℝ) + 1)) = 1)
    (hij : i < j) (hjm : j ≤ m)
    (ha : (i : ℝ) ≤ a.1 ∧ a.1 ≤ (i : ℝ) + d ∧ -(i : ℝ) ^ 2 ≤ a.2 ∧ a.2 ≤ -(i : ℝ) ^ 2 + d)
    (hb : (j : ℝ) ≤ b.1 ∧ b.1 ≤ (j : ℝ) + d ∧ -(j : ℝ) ^ 2 ≤ b.2 ∧ b.2 ≤ -(j : ℝ) ^ 2 + d) :
    a.1 < b.1 ∧ -(i : ℝ) - (j : ℝ) - 1 / 4 < (b.2 - a.2) / (b.1 - a.1) ∧
      (b.2 - a.2) / (b.1 - a.1) < -(i : ℝ) - (j : ℝ) + 1 / 4 := by
  obtain ⟨hax₀, hax₁, hay₀, hay₁⟩ := ha
  obtain ⟨hbx₀, hbx₁, hby₀, hby₁⟩ := hb
  let τ := (i : ℝ) + (j : ℝ)
  have hgap : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have hix : (i : ℝ) ≤ m := by exact_mod_cast (hij.le.trans hjm)
  have hjx : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have ht₀ : 0 ≤ τ := by dsimp [τ]; positivity
  have ht₁ : τ ≤ 2 * (m : ℝ) := by dsimp [τ]; linarith
  have hdx : (9 : ℝ) / 10 ≤ b.1 - a.1 := by linarith
  have hdx0 : 0 < b.1 - a.1 := by linarith
  let ex := b.1 - (j : ℝ) - (a.1 - (i : ℝ))
  let ey := b.2 + (j : ℝ) ^ 2 - (a.2 + (i : ℝ) ^ 2)
  have hex : -d ≤ ex ∧ ex ≤ d := by dsimp [ex]; constructor <;> linarith
  have hey : -d ≤ ey ∧ ey ≤ d := by dsimp [ey]; constructor <;> linarith
  have heql : b.2 - a.2 + τ * (b.1 - a.1) = ey + τ * ex := by dsimp [τ, ey, ex]; ring
  have htd : τ * d ≤ (2 * (m : ℝ)) * d := mul_le_mul_of_nonneg_right ht₁ hd0.le
  have htExL := mul_le_mul_of_nonneg_left hex.1 ht₀
  have htExR := mul_le_mul_of_nonneg_left hex.2 ht₀
  have hErrL : -(1 : ℝ) / 10 ≤ b.2 - a.2 + τ * (b.1 - a.1) := by
    rw [heql]
    linarith only [hdelta, htd, hey.1, htExL]
  have hErrR : b.2 - a.2 + τ * (b.1 - a.1) ≤ (1 : ℝ) / 10 := by
    rw [heql]
    linarith only [hdelta, htd, hey.2, htExR]
  refine ⟨sub_pos.1 hdx0, ?_, ?_⟩
  · apply (lt_div_iff₀ hdx0).2
    dsimp [τ] at hErrL
    linarith only [hErrL, hdx]
  · apply (div_lt_iff₀ hdx0).2
    dsimp [τ] at hErrR
    linarith only [hErrR, hdx]

private lemma one_block_convex {m i : ℕ} (hi : i < m + 1) {Qi T : Finset (ℝ × ℝ)}
    (hnonzero : ∀ a ∈ Qi, ∀ b ∈ Qi, ∀ c ∈ Qi, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0)
    (hchain : ∀ (up : Bool) (U : Finset (ℝ × ℝ)), U ⊆ Qi →
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a.1 < b.1 → b.1 < c.1 →
        if up then 0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)
        else (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0) →
      U.card ≤ if up then m - i + 1 else i + 1)
    (hT : T ⊆ Qi) (hne : T.Nonempty)
    (hc : ConvexIndependent ℝ ((↑) : ↥(T : Set (ℝ × ℝ)) → ℝ × ℝ)) : T.card ≤ m + 1 := by
  classical
  let lowerAt : (ℝ × ℝ) → Prop := fun b =>
    ∀ a ∈ T, ∀ c ∈ T, a.1 < b.1 → b.1 < c.1 →
      0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)
  obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image T Prod.fst hne
  let A := T.filter lowerAt
  let D := T.filter fun p => ¬ lowerAt p
  let D' := insert z D
  have hA : A ⊆ T := Finset.filter_subset _ _
  have hD : D ⊆ T := Finset.filter_subset _ _
  have hD' : D' ⊆ T := Finset.insert_subset_iff.2 ⟨hz, hD⟩
  have hzlow : lowerAt z := by
    intro a ha c _ hab _
    exact ((hzmin a ha).not_gt hab).elim
  have hzD : z ∉ D := fun h => (Finset.mem_filter.1 h).2 hzlow
  have ha : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a.1 < b.1 → b.1 < c.1 →
      if true then 0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)
      else (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0 := by
    intro a ha b hb c hc' hab hbc
    exact (Finset.mem_filter.1 hb).2 a (hA ha) c (hA hc') hab hbc
  have hd : ∀ a ∈ D', ∀ b ∈ D', ∀ c ∈ D', a.1 < b.1 → b.1 < c.1 →
      if false then 0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)
      else (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0 := by
    intro a ha b hb c hcc hab hbc
    have hn : ¬ lowerAt b := by
      rcases Finset.mem_insert.1 hb with he | he
      · subst b
        exact ((hzmin a (hD' ha)).not_gt hab).elim
      · exact (Finset.mem_filter.1 he).2
    dsimp [lowerAt] at hn
    push Not at hn
    obtain ⟨x, hx, y, hy, hxb, hby, hxy⟩ := hn
    have hneg : (b.1 - x.1) * (y.2 - b.2) - (b.2 - x.2) * (y.1 - b.1) < 0 :=
      lt_of_le_of_ne hxy (hnonzero x (hT hx) b (hT (hD' hb)) y (hT hy) hxb hby)
    change (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0
    by_contra! hp
    have hp' := lt_of_le_of_ne hp
      (hnonzero a (hT (hD' ha)) b (hT (hD' hb)) c (hT (hD' hcc)) hab hbc).symm
    exact no_opposite_chords hc hx (hD' hb) hy (hD' ha) (hD' hcc) hxb hby hab hbc hneg hp'
  have hcA : A.card ≤ m - i + 1 := hchain true A (hA.trans hT) ha
  have hcD : D'.card ≤ i + 1 := hchain false D' (hD'.trans hT) hd
  have hsum : A.card + D.card = T.card := Finset.card_filter_add_card_filter_not lowerAt
  rw [show D'.card = D.card + 1 from Finset.card_insert_of_notMem hzD] at hcD
  omega

private lemma witness_of_H1 (h1 : H1) (m : ℕ) :
    ∃ X : Finset ℝ², X.card = 2 ^ m ∧ EuclideanGeometry.NonTrilinear (X : Set ℝ²) ∧
      ∀ Y ⊆ X, EuclideanGeometry.ConvexIndep (Y : Set ℝ²) → Y.card ≤ m + 1 := by
  classical
  have hex (i : Fin (m + 1)) := h1 i.val (m - i.val)
  choose B hB S hS using hex
  let d : ℝ := 1 / (10 * (2 * (m : ℝ) + 1))
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hdle : d ≤ 1 / 10 := by
    dsimp [d]
    apply (div_le_iff₀ (by positivity)).2
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdelta : d * (10 * (2 * (m : ℝ) + 1)) = 1 := by
    dsimp [d]
    exact div_mul_cancel₀ _ (by positivity)
  let W (i : Fin (m + 1)) : ℕ := (i.val + (m - i.val)).choose i.val
  let t (i : Fin (m + 1)) : ℝ := d / ((B i + 2) * ((W i : ℝ) + 2))
  have ht0 (i : Fin (m + 1)) : 0 < t i := by
    have hBi := hB i
    dsimp [t]
    exact div_pos hd0 (by positivity)
  let f (i : Fin (m + 1)) (p : ℝ × ℝ) : ℝ × ℝ :=
    ((i.val : ℝ) + t i * p.1, -(i.val : ℝ) ^ 2 + t i * (p.2 + (B i + 1) * p.1))
  let Q (i : Fin (m + 1)) : Finset (ℝ × ℝ) := (S i).image (f i)
  have hf_x_iff (i : Fin (m + 1)) (a b : ℝ × ℝ) : (f i a).1 < (f i b).1 ↔ a.1 < b.1 := by
    dsimp [f]
    rw [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left (ht0 i)]
  have hf_x_eq (i : Fin (m + 1)) {a b : ℝ × ℝ} (h : (f i a).1 = (f i b).1) : a.1 = b.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ((hf_x_iff i a b).2 hlt).ne h
    · exact ((hf_x_iff i b a).2 hlt).ne h.symm
  have hf_inj (i : Fin (m + 1)) : Function.Injective (f i) := by
    intro a b he
    have hx := hf_x_eq i (congrArg Prod.fst he)
    have hy := congrArg Prod.snd he
    dsimp [f] at hy
    rw [add_right_inj, mul_right_inj' (ht0 i).ne', hx, add_left_inj] at hy
    exact Prod.ext hx hy
  have hf_orient (i : Fin (m + 1)) (a b c : ℝ × ℝ) :
      ((f i b).1 - (f i a).1) * ((f i c).2 - (f i b).2) -
        ((f i b).2 - (f i a).2) * ((f i c).1 - (f i b).1) =
        (t i) ^ 2 * ((b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)) := by
    dsimp [f]
    ring
  have hQ_card (i : Fin (m + 1)) : (Q i).card = m.choose i.val := by
    dsimp [Q]
    have hi : i.val + (m - i.val) = m := by have := i.isLt; omega
    rw [Finset.card_image_of_injective _ (hf_inj i), (hS i).1, hi]
  have hQ_near (i : Fin (m + 1)) {p : ℝ × ℝ} (hp : p ∈ Q i) :
      (i.val : ℝ) ≤ p.1 ∧ p.1 ≤ (i.val : ℝ) + d ∧
        -(i.val : ℝ) ^ 2 ≤ p.2 ∧ p.2 ≤ -(i.val : ℝ) ^ 2 + d := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨k, hk, hax, hy0, hy1⟩ := (hS i).2.1 a ha
    have hx0 : 0 ≤ a.1 := hax ▸ Nat.cast_nonneg k
    have hx1 : a.1 < (W i : ℝ) := hax ▸ (by exact_mod_cast hk)
    have hW0 : (0 : ℝ) ≤ W i := Nat.cast_nonneg (W i)
    have hBi : 0 ≤ B i := hB i
    let denom := (B i + 2) * ((W i : ℝ) + 2)
    have hdenom : 0 < denom := by dsimp [denom]; positivity
    have htd : t i * denom = d := div_mul_cancel₀ _ hdenom.ne'
    have hxd : a.1 ≤ denom := by
      dsimp [denom]
      nlinarith only [hx1, hW0, hBi, mul_nonneg hBi hW0]
    have hyd : a.2 + (B i + 1) * a.1 ≤ denom := by
      have h := mul_le_mul_of_nonneg_left hx1.le (show 0 ≤ B i + 1 by positivity)
      dsimp [denom]
      linarith only [h, hy1, hBi, hW0]
    have hx_up := mul_le_mul_of_nonneg_left hxd (ht0 i).le
    have hy_up := mul_le_mul_of_nonneg_left hyd (ht0 i).le
    rw [htd] at hx_up hy_up
    have hx_lo : 0 ≤ t i * a.1 := mul_nonneg (ht0 i).le hx0
    have hy_lo : 0 ≤ t i * (a.2 + (B i + 1) * a.1) := by positivity
    dsimp [f]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hQ_inj (i : Fin (m + 1)) : Set.InjOn Prod.fst (Q i : Set (ℝ × ℝ)) := by
    intro a ha b hb he
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    exact congrArg (f i) ((hS i).2.2.1 ha' hb' (hf_x_eq i he))
  have hQ_nonzero (i : Fin (m + 1)) :
      ∀ a ∈ Q i, ∀ b ∈ Q i, ∀ c ∈ Q i, a.1 < b.1 → b.1 < c.1 →
        (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0 := by
    intro a ha b hb c hc hab hbc
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    rw [hf_orient]
    exact mul_ne_zero (pow_ne_zero _ (ht0 i).ne')
      ((hS i).2.2.2.1 a' ha' b' hb' c' hc' ((hf_x_iff i _ _).1 hab) ((hf_x_iff i _ _).1 hbc))
  have hQ_pos (i : Fin (m + 1)) {a b : ℝ × ℝ} (ha : a ∈ Q i) (hb : b ∈ Q i) (hab : a.1 < b.1) :
      0 < (b.2 - a.2) / (b.1 - a.1) := by
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    have hab' : a'.1 < b'.1 := (hf_x_iff i _ _).1 hab
    obtain ⟨ka, _, hka, _, hay1⟩ := (hS i).2.1 a' ha'
    obtain ⟨kb, _, hkb, hby0, _⟩ := (hS i).2.1 b' hb'
    have hkab : ka < kb := by rw [hka, hkb] at hab'; exact_mod_cast hab'
    have hdx1 : 1 ≤ b'.1 - a'.1 := by
      have h : (ka : ℝ) + 1 ≤ (kb : ℝ) := by exact_mod_cast (by omega : ka + 1 ≤ kb)
      linarith
    have hBi : 0 ≤ B i := hB i
    have hy : 0 < b'.2 - a'.2 + (B i + 1) * (b'.1 - a'.1) := by
      have h := mul_le_mul_of_nonneg_left hdx1 (show 0 ≤ B i + 1 by positivity)
      linarith
    have h := mul_pos (ht0 i) hy
    refine div_pos ?_ (sub_pos.2 hab)
    dsimp [f]
    linarith only [h]
  have hQ_chain (i : Fin (m + 1)) (up : Bool) (T : Finset (ℝ × ℝ)) (hT : T ⊆ Q i)
      (ht : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a.1 < b.1 → b.1 < c.1 →
        if up then 0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)
        else (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0) :
      T.card ≤ if up then m - i.val + 1 else i.val + 1 := by
    obtain ⟨Z, hZ, hZf, hZcard⟩ := finite_image_pullback (f i) (S i) T hT (hf_inj i).injOn
    rw [← hZcard]
    refine (hS i).2.2.2.2 up Z hZ ?_
    intro a ha b hb c hc hab hbc
    have hfa : f i a ∈ T := hZf ▸ Finset.mem_image.2 ⟨a, ha, rfl⟩
    have hfb : f i b ∈ T := hZf ▸ Finset.mem_image.2 ⟨b, hb, rfl⟩
    have hfc : f i c ∈ T := hZf ▸ Finset.mem_image.2 ⟨c, hc, rfl⟩
    have hh := ht _ hfa _ hfb _ hfc ((hf_x_iff i _ _).2 hab) ((hf_x_iff i _ _).2 hbc)
    rw [hf_orient] at hh
    have hk : 0 < (t i) ^ 2 := pow_pos (ht0 i) 2
    cases up
    · exact neg_of_mul_neg_right hh hk.le
    · exact (mul_pos_iff_of_pos_left hk).1 hh
  have across_x {i j : Fin (m + 1)} {a b : ℝ × ℝ} (hij : i < j) (ha : a ∈ Q i) (hb : b ∈ Q j) :
      a.1 < b.1 :=
    (cross_slope hd0 hdle hdelta hij (by have := j.isLt; omega) (hQ_near i ha) (hQ_near j hb)).1
  have across_slope {i j : Fin (m + 1)} {a b : ℝ × ℝ} (hij : i < j) (ha : a ∈ Q i) (hb : b ∈ Q j) :
      (b.2 - a.2) / (b.1 - a.1) < 0 := by
    have h := (cross_slope hd0 hdle hdelta hij (by have := j.isLt; omega)
      (hQ_near i ha) (hQ_near j hb)).2.2
    have hj : (1 : ℝ) ≤ j.val := by exact_mod_cast (show 1 ≤ j.val by have : i.val < j.val := hij; omega)
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg i.val
    linarith
  have across_three {i j k : Fin (m + 1)} {a b c : ℝ × ℝ}
      (hij : i < j) (hjk : j < k) (ha : a ∈ Q i) (hb : b ∈ Q j) (hc : c ∈ Q k) :
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0 := by
    obtain ⟨hab, hl, -⟩ := cross_slope hd0 hdle hdelta hij (by have := k.isLt; have : j.val < k.val := hjk; omega)
      (hQ_near i ha) (hQ_near j hb)
    obtain ⟨hbc, -, hh⟩ := cross_slope hd0 hdle hdelta hjk (by have := k.isLt; omega)
      (hQ_near j hb) (hQ_near k hc)
    have hik : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (hij.trans hjk)
    exact orient_neg_of_slope hab hbc (by linarith)
  have across_pos {i j : Fin (m + 1)} {a b c : ℝ × ℝ}
      (hij : i < j) (ha : a ∈ Q i) (hb : b ∈ Q j) (hc : c ∈ Q j) (hbc : b.1 < c.1) :
      0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) :=
    orient_pos_of_slope (across_x hij ha hb) hbc
      ((across_slope hij ha hb).trans (hQ_pos j hb hc hbc))
  have across_neg {i j : Fin (m + 1)} {a b c : ℝ × ℝ}
      (hij : i < j) (ha : a ∈ Q i) (hb : b ∈ Q i) (hc : c ∈ Q j) (hab : a.1 < b.1) :
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0 :=
    orient_neg_of_slope hab (across_x hij hb hc)
      ((across_slope hij hb hc).trans (hQ_pos i ha hb hab))
  let S_all : Finset (ℝ × ℝ) := Finset.univ.biUnion Q
  have hS_all_mem {p : ℝ × ℝ} : p ∈ S_all ↔ ∃ i, p ∈ Q i := by
    simp [S_all, Finset.mem_biUnion]
  have hS_all_card : S_all.card = 2 ^ m := by
    have hdis : (↑(Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint Q := by
      intro i _ j _ hij
      apply Finset.disjoint_left.2
      intro p hp hq
      rcases lt_or_gt_of_ne hij with h | h
      · exact (lt_irrefl _) (across_x h hp hq)
      · exact (lt_irrefl _) (across_x h hq hp)
    dsimp [S_all]
    rw [Finset.card_biUnion hdis]
    simp only [hQ_card]
    rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_choose]
  have hS_all_inj : Set.InjOn Prod.fst (S_all : Set (ℝ × ℝ)) := by
    intro a ha b hb he
    obtain ⟨i, hi⟩ := hS_all_mem.1 ha
    obtain ⟨j, hj⟩ := hS_all_mem.1 hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact ((across_x h hi hj).ne he).elim
    · exact hQ_inj i hi hj he
    · exact ((across_x h hj hi).ne he.symm).elim
  have hS_all_nonzero :
      ∀ a ∈ S_all, ∀ b ∈ S_all, ∀ c ∈ S_all, a.1 < b.1 → b.1 < c.1 →
        (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0 := by
    intro a ha b hb c hc hab hbc
    obtain ⟨i, hi⟩ := hS_all_mem.1 ha
    obtain ⟨j, hj⟩ := hS_all_mem.1 hb
    obtain ⟨k, hk⟩ := hS_all_mem.1 hc
    have hij : i ≤ j := le_of_not_gt fun h => (across_x h hj hi).not_gt hab
    have hjk : j ≤ k := le_of_not_gt fun h => (across_x h hk hj).not_gt hbc
    rcases eq_or_lt_of_le hij with rfl | h
    · rcases eq_or_lt_of_le hjk with rfl | h'
      · exact hQ_nonzero i a hi b hj c hk hab hbc
      · exact (across_neg h' hi hj hk hab).ne
    · rcases eq_or_lt_of_le hjk with rfl | h'
      · exact (across_pos h hi hj hk hbc).ne'
      · exact (across_three h h' hi hj hk).ne
  have hS_all_conv : ∀ T ⊆ S_all,
      ConvexIndependent ℝ ((↑) : ↥(T : Set (ℝ × ℝ)) → ℝ × ℝ) → T.card ≤ m + 1 := by
    intro T hT hconv
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    let Bk (i : Fin (m + 1)) := T ∩ Q i
    let I : Finset (Fin (m + 1)) := Finset.univ.filter fun i => (Bk i).Nonempty
    have hIn {i : Fin (m + 1)} (h : (Bk i).Nonempty) : i ∈ I :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    have hProp {i : Fin (m + 1)} (h : i ∈ I) : (Bk i).Nonempty := (Finset.mem_filter.1 h).2
    have hLoc {p : ℝ × ℝ} (hp : p ∈ T) : ∃ i ∈ I, p ∈ Bk i := by
      obtain ⟨i, hi⟩ := hS_all_mem.1 (hT hp)
      have hh : p ∈ Bk i := Finset.mem_inter.2 ⟨hp, hi⟩
      exact ⟨i, hIn ⟨p, hh⟩, hh⟩
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨i₀, hi₀, _⟩ := hLoc hp₀
    have hI : I.Nonempty := ⟨i₀, hi₀⟩
    let a := I.min' hI
    let b := I.max' hI
    have ha : a ∈ I := Finset.min'_mem I hI
    have hb : b ∈ I := Finset.max'_mem I hI
    have hlo {i : Fin (m + 1)} (hi : i ∈ I) : a ≤ i := Finset.min'_le I i hi
    have hhi {i : Fin (m + 1)} (hi : i ∈ I) : i ≤ b := Finset.le_max' I i hi
    rcases eq_or_lt_of_le (hlo hb) with he | hlt
    · have hs : T ⊆ Q a := by
        intro x hx
        obtain ⟨j, hj, hmem⟩ := hLoc hx
        have heq : j = a := le_antisymm ((hhi hj).trans he.ge) (hlo hj)
        subst j
        exact (Finset.mem_inter.1 hmem).2
      exact one_block_convex a.isLt (hQ_nonzero a) (hQ_chain a) hs ⟨p₀, hp₀⟩ hconv
    obtain ⟨p, hp⟩ := hProp ha
    obtain ⟨q, hq⟩ := hProp hb
    obtain ⟨hpT, hpQ⟩ := Finset.mem_inter.1 hp
    obtain ⟨hqT, hqQ⟩ := Finset.mem_inter.1 hq
    have hA : ∀ x ∈ Bk a, ∀ y ∈ Bk a, ∀ z ∈ Bk a, x.1 < y.1 → y.1 < z.1 →
        if false then 0 < (y.1 - x.1) * (z.2 - y.2) - (y.2 - x.2) * (z.1 - y.1)
        else (y.1 - x.1) * (z.2 - y.2) - (y.2 - x.2) * (z.1 - y.1) < 0 := by
      intro x hx y hy z hz hxy hyz
      obtain ⟨hxT, hxQ⟩ := Finset.mem_inter.1 hx
      obtain ⟨hyT, hyQ⟩ := Finset.mem_inter.1 hy
      obtain ⟨hzT, hzQ⟩ := Finset.mem_inter.1 hz
      change (y.1 - x.1) * (z.2 - y.2) - (y.2 - x.2) * (z.1 - y.1) < 0
      by_contra! h
      have hpos := lt_of_le_of_ne h (hQ_nonzero a x hxQ y hyQ z hzQ hxy hyz).symm
      exact no_opposite_chords hconv hxT hyT hqT hxT hzT hxy (across_x hlt hyQ hqQ)
        hxy hyz (across_neg hlt hxQ hyQ hqQ hxy) hpos
    have hB_ch : ∀ x ∈ Bk b, ∀ y ∈ Bk b, ∀ z ∈ Bk b, x.1 < y.1 → y.1 < z.1 →
        if true then 0 < (y.1 - x.1) * (z.2 - y.2) - (y.2 - x.2) * (z.1 - y.1)
        else (y.1 - x.1) * (z.2 - y.2) - (y.2 - x.2) * (z.1 - y.1) < 0 := by
      intro x hx y hy z hz hxy hyz
      obtain ⟨hxT, hxQ⟩ := Finset.mem_inter.1 hx
      obtain ⟨hyT, hyQ⟩ := Finset.mem_inter.1 hy
      obtain ⟨hzT, hzQ⟩ := Finset.mem_inter.1 hz
      change 0 < (y.1 - x.1) * (z.2 - y.2) - (y.2 - x.2) * (z.1 - y.1)
      by_contra! h
      have hneg := lt_of_le_of_ne h (hQ_nonzero b x hxQ y hyQ z hzQ hxy hyz)
      exact no_opposite_chords hconv hxT hyT hzT hpT hzT hxy hyz (across_x hlt hpQ hyQ)
        hyz hneg (across_pos hlt hpQ hyQ hzQ hyz)
    have hab_mid {i : Fin (m + 1)} (hai : a < i) (hib : i < b) : (Bk i).card ≤ 1 := by
      refine Finset.card_le_one_iff.2 fun {x y} hx hy => ?_
      obtain ⟨hxT, hxQ⟩ := Finset.mem_inter.1 hx
      obtain ⟨hyT, hyQ⟩ := Finset.mem_inter.1 hy
      by_contra hne'
      have hneq : x.1 ≠ y.1 := fun he => hne' (hQ_inj i hxQ hyQ he)
      have hbad {u v : ℝ × ℝ} (huT : u ∈ T) (hvT : v ∈ T) (huQ : u ∈ Q i) (hvQ : v ∈ Q i)
          (huv : u.1 < v.1) : False :=
        no_opposite_chords hconv hpT huT hqT hpT hvT (across_x hai hpQ huQ)
          (across_x hib huQ hqQ) (across_x hai hpQ huQ) huv
          (across_three hai hib hpQ huQ hqQ) (across_pos hai hpQ huQ hvQ huv)
      exact (lt_or_gt_of_ne hneq).elim (hbad hxT hyT hxQ hyQ) (hbad hyT hxT hyQ hxQ)
    let Mid := Finset.Ioo a b
    have hsub : T ⊆ (Bk a ∪ Bk b) ∪ Mid.biUnion Bk := by
      intro x hx
      obtain ⟨i, hi, hBi⟩ := hLoc hx
      rcases eq_or_lt_of_le (hlo hi) with rfl | hai
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hBi)
      rcases eq_or_lt_of_le (hhi hi) with rfl | hib
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hBi)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_Ioo.2 ⟨hai, hib⟩, hBi⟩)
    have hmid : (Mid.biUnion Bk).card ≤ Mid.card := by
      have h := Finset.card_biUnion_le_card_mul Mid Bk 1 (fun i hi =>
        hab_mid (Finset.mem_Ioo.1 hi).1 (Finset.mem_Ioo.1 hi).2)
      simpa using h
    have hM : Mid.card = b.val - a.val - 1 := Fin.card_Ioo a b
    have hAc : (Bk a).card ≤ a.val + 1 := hQ_chain a false (Bk a) Finset.inter_subset_right hA
    have hBc : (Bk b).card ≤ m - b.val + 1 := hQ_chain b true (Bk b) Finset.inter_subset_right hB_ch
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hh := Finset.card_union_le (Bk a) (Bk b)
    have hbval := b.isLt
    have habval : a.val < b.val := hlt
    omega
  let e : ℝ² ≃ₗ[ℝ] (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.piFinTwo ℝ (fun _ => ℝ))
  let X := S_all.image e.symm
  have hXcard : X.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ e.symm.injective, hS_all_card]
  have hInv {x : ℝ²} (hx : x ∈ X) : e x ∈ S_all := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    simpa using hp
  refine ⟨X, hXcard, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc hac
    have htri := not_collinear_of_sorted hS_all_inj hS_all_nonzero
      (hInv ha) (hInv hb) (hInv hc)
      (fun he => hab (e.injective he)) (fun he => hac (e.injective he))
      (fun he => hbc (e.injective he))
    apply affineIndependent_iff_not_collinear_set.1
    apply AffineIndependent.of_comp e.toAffineMap
    have hvec : (e : ℝ² → ℝ × ℝ) ∘ ![a, b, c] = ![e a, e b, e c] := by
      funext i
      fin_cases i <;> rfl
    change AffineIndependent ℝ ((e : ℝ² → ℝ × ℝ) ∘ ![a, b, c])
    rw [hvec]
    exact affineIndependent_iff_not_collinear_set.2 htri
  · intro Y hY hc
    let T := Y.image e
    have hT : T ⊆ S_all := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact hInv (hY hq)
    have hTc : ConvexIndependent ℝ ((↑) : ↥(T : Set (ℝ × ℝ)) → ℝ × ℝ) := by
      rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
      intro p hp hpHull
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      apply hc q hq
      have himage : e.symm '' ((T : Set (ℝ × ℝ)) \ {e q}) ⊆ (Y : Set ℝ²) \ {q} := by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu.1
        refine ⟨by simpa using hv, ?_⟩
        simpa using show e v ≠ e q from hu.2
      apply convexHull_mono himage
      change q ∈ convexHull ℝ (e.symm.toLinearMap '' ((T : Set (ℝ × ℝ)) \ {e q}))
      rw [← e.symm.toLinearMap.image_convexHull]
      exact ⟨e q, hpHull, e.symm_apply_apply q⟩
    have h := hS_all_conv T hT hTc
    change (Y.image e).card ≤ _ at h
    rwa [Finset.card_image_of_injective _ e.injective] at h

end

end Erdos107R1H2P.R2

end R2Chunk

section ConstrChunk
/-!
Construction of the Erdos-Szekeres cup and cap configurations on an integer grid box.
-/

open Finset
open scoped Classical

namespace Erdos107R1H2P.Constr

private abbrev Point := ℝ × ℝ

private def orient (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private def Chain (up : Bool) (S : Finset Point) : Prop :=
  ∀ ⦃a b c : Point⦄, a ∈ S → b ∈ S → c ∈ S → a.1 < b.1 → b.1 < c.1 →
    if up then 0 < orient a b c else orient a b c < 0

private lemma chain_mono {up : Bool} {T S : Finset Point} (h : Chain up S) (hT : T ⊆ S) :
    Chain up T := by
  intro a b c ha hb hc hab hbc
  exact h (hT ha) (hT hb) (hT hc) hab hbc

private def Box (W : ℕ) (B : ℝ) (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∃ i : ℕ, i < W ∧ p.1 = (i : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ B

private structure Config (r s : ℕ) (B : ℝ) (S : Finset Point) : Prop where
  card : S.card = (r + s).choose r
  box : Box ((r + s).choose r) B S
  inj : Set.InjOn Prod.fst (S : Set Point)
  nonzero : ∀ ⦃a b c : Point⦄, a ∈ S → b ∈ S → c ∈ S → a.1 < b.1 → b.1 < c.1 →
    orient a b c ≠ 0
  chain_card : ∀ (up : Bool) (T : Finset Point), T ⊆ S → Chain up T →
    T.card ≤ if up then s + 1 else r + 1

private def rise (W U : ℕ) (B : ℝ) : ℝ := ((W : ℝ) + (U : ℝ) + 2) * (B + 1)

private def shift (W U : ℕ) (B : ℝ) (p : Point) : Point := (p.1 + W, p.2 + rise W U B)

private lemma shift_injective (W U : ℕ) (B : ℝ) : Function.Injective (shift W U B) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)

private lemma orient_shift (W U : ℕ) (B : ℝ) (a b c : Point) :
    orient (shift W U B a) (shift W U B b) (shift W U B c) = orient a b c := by
  unfold orient shift
  dsimp only
  ring

private lemma shift_lt_iff {W U : ℕ} {B : ℝ} {a b : Point} :
    (shift W U B a).1 < (shift W U B b).1 ↔ a.1 < b.1 := by
  simp [shift]

private lemma box_bounds {W : ℕ} {B : ℝ} {S : Finset Point} (hbox : Box W B S)
    {p : Point} (hp : p ∈ S) :
    0 ≤ p.1 ∧ p.1 < (W : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ B := by
  obtain ⟨i, hi, he, hy₀, hy₁⟩ := hbox p hp
  exact ⟨he ▸ Nat.cast_nonneg i, he ▸ (by exact_mod_cast hi), hy₀, hy₁⟩

private lemma internal_gap {W : ℕ} {B : ℝ} {S : Finset Point} (hbox : Box W B S)
    {a b : Point} (ha : a ∈ S) (hb : b ∈ S) (hab : a.1 < b.1) :
    1 ≤ b.1 - a.1 ∧ b.2 - a.2 ≤ B := by
  obtain ⟨i, _, hi, ha₀, _⟩ := hbox a ha
  obtain ⟨j, _, hj, _, hb₁⟩ := hbox b hb
  have hij : i < j := by
    rw [hi, hj] at hab
    exact_mod_cast hab
  have h : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
  constructor <;> linarith

private lemma box_mono {W : ℕ} {B C : ℝ} {S : Finset Point} (hbox : Box W B S) (h : B ≤ C) :
    Box W C S := by
  intro p hp
  obtain ⟨i, hi, hx, hy, hB⟩ := hbox p hp
  exact ⟨i, hi, hx, hy, hB.trans h⟩

private lemma cross_gap {W U : ℕ} {B : ℝ} {L R : Finset Point}
    (hL : Box W B L) (hR : Box U B R) {a b : Point} (ha : a ∈ L) (hb : b ∈ R) :
    a.1 < (shift W U B b).1 ∧ (shift W U B b).1 - a.1 ≤ (W : ℝ) + (U : ℝ) ∧
      rise W U B - B ≤ (shift W U B b).2 - a.2 := by
  obtain ⟨ha₀, ha₁, -, ha₂⟩ := box_bounds hL ha
  obtain ⟨hb₀, hb₁, hb₂, -⟩ := box_bounds hR hb
  unfold shift
  dsimp only
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma tilt_gap (W U : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    B * ((W : ℝ) + (U : ℝ)) < rise W U B - B := by
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  dsimp [rise]
  linarith

private lemma cross_orient_positive {W U : ℕ} {B : ℝ} {L R : Finset Point}
    (hL : Box W B L) (hR : Box U B R) (hB : 0 ≤ B) {a b c : Point}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ R) (hab : a.1 < b.1) :
    0 < orient a b (shift W U B c) := by
  obtain ⟨hx, hy⟩ := internal_gap hL ha hb hab
  obtain ⟨hsep, hdx, hdy⟩ := cross_gap hL hR hb hc
  have hgap := tilt_gap W U hB
  have hprod : 0 ≤ B * ((W : ℝ) + (U : ℝ)) := mul_nonneg hB (by positivity)
  have hl := mul_le_mul hx hdy (hprod.trans hgap.le) (by linarith)
  have hr := mul_le_mul hy hdx (by linarith) hB
  unfold orient
  linarith

private lemma cross_orient_negative {W U : ℕ} {B : ℝ} {L R : Finset Point}
    (hL : Box W B L) (hR : Box U B R) (hB : 0 ≤ B) {a b c : Point}
    (ha : a ∈ L) (hb : b ∈ R) (hc : c ∈ R) (hbc : b.1 < c.1) :
    orient a (shift W U B b) (shift W U B c) < 0 := by
  obtain ⟨hx, hy⟩ := internal_gap hR hb hc hbc
  obtain ⟨hsep, hdx, hdy⟩ := cross_gap hL hR ha hb
  have hgap := tilt_gap W U hB
  have hprod : 0 ≤ B * ((W : ℝ) + (U : ℝ)) := mul_nonneg hB (by positivity)
  have hl := mul_le_mul hdy hx (by norm_num) (by linarith)
  have hr := mul_le_mul hy hdx (by linarith) hB
  change ((shift W U B b).1 - a.1) * ((shift W U B c).2 - (shift W U B b).2) -
    ((shift W U B b).2 - a.2) * ((shift W U B c).1 - (shift W U B b).1) < 0
  have hyShift : (shift W U B c).2 - (shift W U B b).2 = c.2 - b.2 := by unfold shift; simp
  have hxShift : (shift W U B c).1 - (shift W U B b).1 = c.1 - b.1 := by unfold shift; simp
  rw [hyShift, hxShift]
  linarith

private lemma image_invariant_chain {T S : Finset Point} {f : Point → Point}
    (hf : Function.Injective f) (hx : ∀ a b, (f a).1 < (f b).1 ↔ a.1 < b.1)
    (up : Bool)
    (ho : ∀ a b c,
      (if up then 0 < orient (f a) (f b) (f c) else orient (f a) (f b) (f c) < 0) →
      (if up then 0 < orient a b c else orient a b c < 0))
    (hT : T ⊆ S.image f) (ht : Chain up T) :
    ∃ A ⊆ S, A.card = T.card ∧ Chain up A := by
  classical
  let A := S.filter fun p => f p ∈ T
  have hA : A ⊆ S := Finset.filter_subset _ _
  have him : A.image f = T := by
    ext p
    constructor
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact (Finset.mem_filter.1 ha).2
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hT hp)
      exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, hp⟩, rfl⟩
  refine ⟨A, hA, ?_, ?_⟩
  · rw [← him, Finset.card_image_of_injective _ hf]
  · intro a b c ha hb hc hab hbc
    have hh := ht (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      (Finset.mem_filter.1 hc).2 ((hx _ _).2 hab) ((hx _ _).2 hbc)
    exact ho _ _ _ hh

private lemma card_succ_choose (r s : ℕ) :
    ((r + 1) + s).choose (r + 1) + (r + (s + 1)).choose r =
      ((r + 1) + (s + 1)).choose (r + 1) := by
  rw [show (r + 1) + (s + 1) = (r + s + 1) + 1 by omega,
    Nat.choose_succ_succ, show r + 1 + s = r + s + 1 by omega,
    show r + (s + 1) = r + s + 1 by omega, add_comm]

private lemma join_configs {r s : ℕ} {A B : ℝ} {L R : Finset Point}
    (hA : 0 ≤ A) (hL : Config (r + 1) s A L) (hR : Config r (s + 1) B R) :
    ∃ M ≥ (0 : ℝ), ∃ S, Config (r + 1) (s + 1) M S := by
  classical
  let W := ((r + 1) + s).choose (r + 1)
  let U := (r + (s + 1)).choose r
  let C := max A B
  let f := shift W U C
  let Q := L ∪ R.image f
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  have hRnonneg : 0 ≤ rise W U C := by unfold rise; positivity
  have hlbox : Box W C L := box_mono hL.box (le_max_left _ _)
  have hrbox : Box U C R := box_mono hR.box (le_max_right _ _)
  have hsep {x y : Point} (hx : x ∈ L) (hy : y ∈ R) : x.1 < (f y).1 :=
    (cross_gap hlbox hrbox hx hy).1
  have hMem {x : Point} (hx : x ∈ Q) : x ∈ L ∨ ∃ y ∈ R, f y = x :=
    (Finset.mem_union.1 hx).imp_right Finset.mem_image.1
  have hdisj : Disjoint L (R.image f) := by
    refine Finset.disjoint_left.2 fun a ha hb => ?_
    obtain ⟨b, hbR, rfl⟩ := Finset.mem_image.1 hb
    exact (lt_irrefl _) (hsep ha hbR)
  have hW : W + U = ((r + 1) + (s + 1)).choose (r + 1) := card_succ_choose r s
  refine ⟨C + rise W U C, add_nonneg hC hRnonneg, Q, ?_, ?_, ?_, ?_, ?_⟩
  · change (L ∪ R.image f).card = _
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (shift_injective _ _ _), hL.card, hR.card]
    exact hW
  · intro a ha
    rw [← hW]
    rcases hMem ha with haL | ⟨b, hbR, rfl⟩
    · obtain ⟨i, hi, hx, h₀, h₁⟩ := hlbox a haL
      exact ⟨i, by omega, hx, h₀, by linarith⟩
    · obtain ⟨i, hi, hx, h₀, h₁⟩ := hrbox b hbR
      exact ⟨i + W, by omega, by simp [f, shift, hx], add_nonneg h₀ hRnonneg,
        by change b.2 + rise W U C ≤ C + rise W U C; linarith⟩
  · intro a ha b hb hab
    rcases hMem ha with haL | ⟨a', haR, rfl⟩ <;> rcases hMem hb with hbL | ⟨b', hbR, rfl⟩
    · exact hL.inj haL hbL hab
    · exact ((hsep haL hbR).ne hab).elim
    · exact ((hsep hbL haR).ne hab.symm).elim
    · exact congrArg f (hR.inj haR hbR (add_right_cancel hab))
  · intro a b c ha hb hc hab hbc
    rcases hMem ha with haL | ⟨a', haR, rfl⟩ <;>
      rcases hMem hb with hbL | ⟨b', hbR, rfl⟩ <;>
      rcases hMem hc with hcL | ⟨c', hcR, rfl⟩
    · exact hL.nonzero haL hbL hcL hab hbc
    · exact (cross_orient_positive hlbox hrbox hC haL hbL hcR hab).ne'
    · exact ((hsep hcL hbR).not_gt hbc).elim
    · exact (cross_orient_negative hlbox hrbox hC haL hbR hcR (shift_lt_iff.1 hbc)).ne
    · exact ((hsep hbL haR).not_gt hab).elim
    · exact ((hsep hbL haR).not_gt hab).elim
    · exact ((hsep hcL hbR).not_gt hbc).elim
    · change orient (shift W U C a') (shift W U C b') (shift W U C c') ≠ 0
      rw [orient_shift]
      exact hR.nonzero haR hbR hcR (shift_lt_iff.1 hab) (shift_lt_iff.1 hbc)
  · intro up T hT ht
    let L' := T ∩ L
    let R' := T ∩ R.image f
    have hleft (p : Point) (hp : p ∈ L') : p ∈ T ∧ p ∈ L := Finset.mem_inter.1 hp
    have hright (p : Point) (hp : p ∈ R') : p ∈ T ∧ ∃ q ∈ R, f q = p :=
      ⟨(Finset.mem_inter.1 hp).1, Finset.mem_image.1 (Finset.mem_inter.1 hp).2⟩
    have hboth : T.card ≤ L'.card + R'.card := by
      have hh : T ⊆ L' ∪ R' := by
        intro x hx
        rcases Finset.mem_union.1 (hT hx) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, h⟩)
      exact (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
    have hlc : L'.card ≤ if up then s + 1 else r + 2 :=
      hL.chain_card up L' Finset.inter_subset_right (chain_mono ht Finset.inter_subset_left)
    obtain ⟨Z, hZ, hcZ, hChainZ⟩ :=
      image_invariant_chain (shift_injective W U C) (fun _ _ => shift_lt_iff)
        up (by simp only [orient_shift]; exact fun _ _ _ h => h)
        (show R' ⊆ R.image f from Finset.inter_subset_right)
        (chain_mono ht (show R' ⊆ T from Finset.inter_subset_left))
    have hrc : R'.card ≤ if up then s + 2 else r + 1 :=
      hcZ ▸ hR.chain_card up Z hZ hChainZ
    have hcup (hu : up = true) (hne : L'.Nonempty) : R'.card ≤ 1 := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨haT, haL⟩ := hleft a ha
      refine Finset.card_le_one_iff.2 fun {b c} hb hc => ?_
      obtain ⟨hbT, b', hbR, rfl⟩ := hright b hb
      obtain ⟨hcT, c', hcR, rfl⟩ := hright c hc
      by_contra hne'
      have hn : b'.1 ≠ c'.1 := fun he => hne' (congrArg f (hR.inj hbR hcR he))
      have hbad {p q : Point} (hp : p ∈ R) (hq : q ∈ R) (hpT : f p ∈ T)
          (hqT : f q ∈ T) (hpq : p.1 < q.1) : False := by
        have hlt := ht haT hpT hqT (hsep haL hp) (shift_lt_iff.2 hpq)
        rw [hu, if_pos rfl] at hlt
        exact (cross_orient_negative hlbox hrbox hC haL hp hq hpq).not_gt hlt
      exact (lt_or_gt_of_ne hn).elim (hbad hbR hcR hbT hcT) (hbad hcR hbR hcT hbT)
    have hcap (hu : up = false) (hne : R'.Nonempty) : L'.card ≤ 1 := by
      obtain ⟨c, hc⟩ := hne
      obtain ⟨hcT, c', hcR, rfl⟩ := hright c hc
      refine Finset.card_le_one_iff.2 fun {a b} ha hb => ?_
      obtain ⟨haT, haL⟩ := hleft a ha
      obtain ⟨hbT, hbL⟩ := hleft b hb
      by_contra hne'
      have hn : a.1 ≠ b.1 := fun h => hne' (hL.inj haL hbL h)
      have hbad {p q : Point} (hp : p ∈ L) (hq : q ∈ L) (hpT : p ∈ T)
          (hqT : q ∈ T) (hpq : p.1 < q.1) : False := by
        have hlt := ht hpT hqT hcT hpq (hsep hq hcR)
        simp only [hu, Bool.false_eq_true, if_false] at hlt
        exact (cross_orient_positive hlbox hrbox hC hp hq hcR hpq).not_gt hlt
      exact (lt_or_gt_of_ne hn).elim (hbad haL hbL haT hbT) (hbad hbL haL hbT haT)
    cases up
    · rcases R'.eq_empty_or_nonempty with he | hn
      · simp only [he, Finset.card_empty, add_zero] at hboth
        simp only [Bool.false_eq_true, if_false] at hlc ⊢
        omega
      · have := hcap rfl hn
        simp only [Bool.false_eq_true, if_false] at hrc ⊢
        omega
    · rcases L'.eq_empty_or_nonempty with he | hn
      · simp only [he, Finset.card_empty, zero_add] at hboth
        simp only [if_true] at hrc ⊢
        omega
      · have := hcup rfl hn
        simp only [if_true] at hlc ⊢
        omega

private lemma singleton_config (r s : ℕ) (hcard : (r + s).choose r = 1) :
    Config r s 0 ({0} : Finset Point) := by
  refine ⟨by simp [hcard], ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain rfl := Finset.mem_singleton.1 ha
    exact ⟨0, by simp [hcard], by norm_num, le_rfl, le_rfl⟩
  · intro a ha b hb _
    exact (Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm
  · intro a b c ha hb _ hab _
    obtain rfl := Finset.mem_singleton.1 ha
    obtain rfl := Finset.mem_singleton.1 hb
    exact False.elim ((lt_irrefl _) hab)
  · intro up T hT _
    have h : T.card ≤ 1 := by simpa using Finset.card_le_card hT
    split <;> omega

private lemma configurations (r s : ℕ) : ∃ B ≥ (0 : ℝ), ∃ S, Config r s B S := by
  induction r generalizing s with
  | zero => exact ⟨0, le_rfl, {0}, singleton_config 0 s (by simp)⟩
  | succ r ihr =>
    induction s with
    | zero => exact ⟨0, le_rfl, {0}, singleton_config (r + 1) 0 (by simp)⟩
    | succ s ihs =>
      obtain ⟨A, hA, L, hL⟩ := ihs
      obtain ⟨B, _, R, hR⟩ := ihr (s + 1)
      exact join_configs hA hL hR

end Erdos107R1H2P.Constr
theorem Erdos107R1H2P.construction : Erdos107R1H2P.R2.H1 := by
  intro r s
  obtain ⟨B, hB, S, hC⟩ := Erdos107R1H2P.Constr.configurations r s
  refine ⟨B, hB, S, hC.card, hC.box, hC.inj, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc
    exact hC.nonzero ha hb hc hab hbc
  · intro up T hT hch
    exact hC.chain_card up T hT fun _ _ _ ha hb hc hab hbc => hch _ ha _ hb _ hc hab hbc

end ConstrChunk

namespace Erdos107R1H2P

/-- The Erdős–Szekeres cups-and-caps theorem, as stated in step `Erdos107.erdos_107.R1.H1.R2.H1`. -/
def CupsCaps : Prop :=
  ∀ r s : ℕ, ∀ Q : Finset (ℝ × ℝ),
    Q.card = (r + s).choose r + 1 →
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) →
    (∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0) →
    (∃ C ⊆ Q, C.card = r + 2 ∧ ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 →
      0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)) ∨
    (∃ D ⊆ Q, D.card = s + 2 ∧ ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0)

end Erdos107R1H2P

section CCChunk

-- Erdos-Szekeres cups and caps: induction on r + s. Right endpoints E of (r+1)-cups; the rest has no
-- (r+1)-cup, so E is large and holds an (s+1)-cap; its leftmost point closes either a longer cup or a
-- longer cap, using two orientation identities for four x-sorted points.

namespace Erdos107R1H2P.CC

open Finset
open scoped Classical

def orient (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

def IsCup (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → 0 < orient a b c

def IsCap (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → orient a b c < 0

def GP (Q : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 → orient a b c ≠ 0

theorem gp_mono {Q Q' : Finset (ℝ × ℝ)} (h : Q' ⊆ Q) (hgp : GP Q) : GP Q' :=
  fun a ha b hb c hc => hgp a (h ha) b (h hb) c (h hc)

theorem id_abd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a b d = (d.1 - b.1) * orient a b c + (b.1 - a.1) * orient b c d := by
  unfold orient
  ring

theorem id_acd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a c d = (c.1 - a.1) * orient b c d + (d.1 - c.1) * orient a b c := by
  unfold orient
  ring

theorem pos_abd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) : 0 < orient a b d := by
  have hpos : 0 < (c.1 - b.1) * orient a b d := by
    rw [id_abd]
    have := mul_pos (show 0 < d.1 - b.1 by linarith) habc
    have := mul_pos (show 0 < b.1 - a.1 by linarith) hbcd
    linarith
  exact pos_of_mul_pos_right hpos (by linarith)

theorem pos_acd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) : 0 < orient a c d := by
  have hpos : 0 < (c.1 - b.1) * orient a c d := by
    rw [id_acd]
    have := mul_pos (show 0 < c.1 - a.1 by linarith) hbcd
    have := mul_pos (show 0 < d.1 - c.1 by linarith) habc
    linarith
  exact pos_of_mul_pos_right hpos (by linarith)

theorem neg_abd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : orient a b c < 0) (hbcd : orient b c d < 0) : orient a b d < 0 := by
  have hneg : (c.1 - b.1) * orient a b d < 0 := by
    rw [id_abd]
    have := mul_neg_of_pos_of_neg (show 0 < d.1 - b.1 by linarith) habc
    have := mul_neg_of_pos_of_neg (show 0 < b.1 - a.1 by linarith) hbcd
    linarith
  exact neg_of_mul_neg_right hneg (by linarith)

theorem neg_acd {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (habc : orient a b c < 0) (hbcd : orient b c d < 0) : orient a c d < 0 := by
  have hneg : (c.1 - b.1) * orient a c d < 0 := by
    rw [id_acd]
    have := mul_neg_of_pos_of_neg (show 0 < c.1 - a.1 by linarith) hbcd
    have := mul_neg_of_pos_of_neg (show 0 < d.1 - c.1 by linarith) habc
    linarith
  exact neg_of_mul_neg_right hneg (by linarith)

theorem small_cup (C : Finset (ℝ × ℝ)) (h : C.card ≤ 2) : IsCup C := by
  intro a ha b hb c hc hab hbc
  exfalso
  have : 2 < C.card := Finset.two_lt_card.mpr ⟨a, ha, b, hb, c, hc,
    fun e => by rw [e] at hab; exact lt_irrefl _ hab,
    fun e => by rw [e] at hab; linarith,
    fun e => by rw [e] at hbc; exact lt_irrefl _ hbc⟩
  omega

theorem small_cap (C : Finset (ℝ × ℝ)) (h : C.card ≤ 2) : IsCap C := by
  intro a ha b hb c hc hab hbc
  exfalso
  have : 2 < C.card := Finset.two_lt_card.mpr ⟨a, ha, b, hb, c, hc,
    fun e => by rw [e] at hab; exact lt_irrefl _ hab,
    fun e => by rw [e] at hab; linarith,
    fun e => by rw [e] at hbc; exact lt_irrefl _ hbc⟩
  omega

theorem es (m : ℕ) : ∀ r s : ℕ, r + s = m → ∀ Q : Finset (ℝ × ℝ), (r + s).choose r + 1 ≤ Q.card →
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) → GP Q →
    (∃ C ⊆ Q, C.card = r + 2 ∧ IsCup C) ∨ (∃ D ⊆ Q, D.card = s + 2 ∧ IsCap D) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro r s hrs Q hcard hinj hgp
  rcases r with _ | r
  · left
    have h2 : 2 ≤ Q.card := by simp at hcard; omega
    obtain ⟨C, hCQ, hC⟩ := Finset.exists_subset_card_eq h2
    exact ⟨C, hCQ, hC, small_cup C hC.le⟩
  rcases s with _ | s
  · right
    have h2 : 2 ≤ Q.card := by simp at hcard; omega
    obtain ⟨D, hDQ, hD⟩ := Finset.exists_subset_card_eq h2
    exact ⟨D, hDQ, hD, small_cap D hD.le⟩
  by_contra hno
  rw [not_or] at hno
  have hQne : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → u.1 ≠ v.1 := fun u hu v hv huv h => huv (hinj hu hv h)
  set E := Q.filter (fun p => ∃ C ⊆ Q, C.card = r + 2 ∧ IsCup C ∧ p ∈ C ∧ ∀ c ∈ C, c.1 ≤ p.1)
    with hE
  have hEQ : E ⊆ Q := filter_subset _ _
  have h1 : (Q \ E).card ≤ (r + (s + 1)).choose r := by
    by_contra hlt
    rcases ih (r + (s + 1)) (by omega) r (s + 1) rfl (Q \ E) (by omega)
      (hinj.mono (coe_subset.mpr sdiff_subset)) (gp_mono sdiff_subset hgp) with
      ⟨C, hCs, hCc, hCcup⟩ | ⟨D, hDs, hDc, hDcap⟩
    · have hCne : C.Nonempty := by rw [← card_pos]; omega
      obtain ⟨p, hpC, hpmax⟩ := exists_max_image C Prod.fst hCne
      have hpQ : p ∈ Q := (mem_sdiff.mp (hCs hpC)).1
      have hpE : p ∈ E := mem_filter.mpr ⟨hpQ, C, hCs.trans sdiff_subset, hCc, hCcup, hpC, hpmax⟩
      exact (mem_sdiff.mp (hCs hpC)).2 hpE
    · exact hno.2 ⟨D, hDs.trans sdiff_subset, hDc, hDcap⟩
  have hpascal : (r + 1 + (s + 1)).choose (r + 1) =
      (r + (s + 1)).choose r + (r + (s + 1)).choose (r + 1) := by
    rw [show r + 1 + (s + 1) = (r + (s + 1)) + 1 by ring, Nat.choose_succ_succ]
  have hsd : (Q \ E).card + E.card = Q.card := card_sdiff_add_card_eq_card hEQ
  have h2 : (r + 1 + s).choose (r + 1) + 1 ≤ E.card := by
    rw [show r + 1 + s = r + (s + 1) by ring]
    omega
  rcases ih (r + 1 + s) (by omega) (r + 1) s rfl E h2 (hinj.mono (coe_subset.mpr hEQ))
    (gp_mono hEQ hgp) with ⟨C, hCE, hCc, hCcup⟩ | ⟨D, hDE, hDc, hDcap⟩
  · exact hno.1 ⟨C, hCE.trans hEQ, hCc, hCcup⟩
  have hDQ : D ⊆ Q := hDE.trans hEQ
  have hDne : D.Nonempty := by rw [← card_pos]; omega
  obtain ⟨p, hpD, hpmin⟩ := exists_min_image D Prod.fst hDne
  have hD2 : (D.erase p).Nonempty := by rw [← card_pos, card_erase_of_mem hpD]; omega
  obtain ⟨d, hdD', hdmin⟩ := exists_min_image (D.erase p) Prod.fst hD2
  have hdD : d ∈ D := mem_of_mem_erase hdD'
  have hdp : d ≠ p := ne_of_mem_erase hdD'
  obtain ⟨-, C, hCQ, hCc, hCcup, hpC, hpmax⟩ := mem_filter.mp (hDE hpD)
  have hC2 : (C.erase p).Nonempty := by rw [← card_pos, card_erase_of_mem hpC]; omega
  obtain ⟨c', hc'C', hc'max⟩ := exists_max_image (C.erase p) Prod.fst hC2
  have hc'C : c' ∈ C := mem_of_mem_erase hc'C'
  have hc'p : c' ≠ p := ne_of_mem_erase hc'C'
  have hc'lt : c'.1 < p.1 := lt_of_le_of_ne (hpmax c' hc'C) (hQne c' (hCQ hc'C) p (hCQ hpC) hc'p)
  have hpd : p.1 < d.1 := lt_of_le_of_ne (hpmin d hdD) (hQne p (hDQ hpD) d (hDQ hdD) hdp.symm)
  have hne : orient c' p d ≠ 0 := hgp c' (hCQ hc'C) p (hCQ hpC) d (hDQ hdD) hc'lt hpd
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · apply hno.2
    have hc'D : c' ∉ D := fun h => by have := hpmin c' h; linarith
    refine ⟨insert c' D, insert_subset (hCQ hc'C) hDQ, by rw [card_insert_of_notMem hc'D, hDc], ?_⟩
    have sub : ∀ c ∈ D, p.1 < c.1 → orient c' p c < 0 := by
      intro c hc hpc
      by_cases hcd : c = d
      · rw [hcd]
        exact hneg
      · have hcD' : c ∈ D.erase p := mem_erase.mpr ⟨fun h => by rw [h] at hpc; linarith, hc⟩
        have hdc : d.1 < c.1 :=
          lt_of_le_of_ne (hdmin c hcD') (hQne d (hDQ hdD) c (hDQ hc) (Ne.symm hcd))
        exact neg_abd hc'lt hpd hdc hneg (hDcap p hpD d hdD c hc hpd hdc)
    intro a ha b hb c hc hab hbc
    rw [mem_insert] at ha hb hc
    rcases ha with ha | ha
    · rw [ha] at hab ⊢
      have hbD : b ∈ D := hb.resolve_left (fun h => by rw [h] at hab; linarith)
      have hcD : c ∈ D := hc.resolve_left (fun h => by rw [h] at hbc; linarith)
      by_cases hbp : b = p
      · rw [hbp] at hbc ⊢
        exact sub c hcD hbc
      · have hpb : p.1 < b.1 :=
          lt_of_le_of_ne (hpmin b hbD) (hQne p (hDQ hpD) b (hDQ hbD) (Ne.symm hbp))
        exact neg_acd hc'lt hpb hbc (sub b hbD hpb) (hDcap p hpD b hbD c hcD hpb hbc)
    · have hpa := hpmin a ha
      have hbD : b ∈ D := hb.resolve_left (fun h => by rw [h] at hab; linarith)
      have hcD : c ∈ D := hc.resolve_left (fun h => by rw [h] at hbc; linarith)
      exact hDcap a ha b hbD c hcD hab hbc
  · apply hno.1
    have hdC : d ∉ C := fun h => by have := hpmax d h; linarith
    refine ⟨insert d C, insert_subset (hDQ hdD) hCQ, by rw [card_insert_of_notMem hdC, hCc], ?_⟩
    have sub : ∀ b ∈ C, b.1 < p.1 → 0 < orient b p d := by
      intro b hb hbp
      by_cases hbc : b = c'
      · rw [hbc]
        exact hpos
      · have hbC' : b ∈ C.erase p := mem_erase.mpr ⟨fun h => by rw [h] at hbp; linarith, hb⟩
        have hbc' : b.1 < c'.1 :=
          lt_of_le_of_ne (hc'max b hbC') (hQne b (hCQ hb) c' (hCQ hc'C) hbc)
        exact pos_acd hbc' hc'lt hpd (hCcup b hb c' hc'C p hpC hbc' hc'lt) hpos
    intro a ha b hb c hc hab hbc
    rw [mem_insert] at ha hb hc
    rcases hc with hc | hc
    · rw [hc] at hbc ⊢
      have haC : a ∈ C := ha.resolve_left (fun h => by rw [h] at hab; linarith)
      have hbC : b ∈ C := hb.resolve_left (fun h => by rw [h] at hbc; exact lt_irrefl _ hbc)
      by_cases hbp : b = p
      · rw [hbp] at hab ⊢
        exact sub a haC hab
      · have hbp' : b.1 < p.1 :=
          lt_of_le_of_ne (hpmax b hbC) (hQne b (hCQ hbC) p (hCQ hpC) hbp)
        exact pos_abd hab hbp' hpd (hCcup a haC b hbC p hpC hab hbp') (sub b hbC hbp')
    · have hcp := hpmax c hc
      have hbC : b ∈ C := hb.resolve_left (fun h => by rw [h] at hbc; linarith)
      have haC : a ∈ C := ha.resolve_left (fun h => by rw [h] at hab; linarith)
      exact hCcup a haC b hbC c hc hab hbc

theorem h1 : Erdos107R1H2P.CupsCaps := by
  intro r s Q hQ hinj hgp
  exact es (r + s) r s rfl Q hQ.ge hinj hgp

end Erdos107R1H2P.CC
end CCChunk

namespace Erdos107R1H2P
open Finset
open scoped Classical EuclideanGeometry

theorem cups_caps : CupsCaps := Erdos107R1H2P.CC.h1

/-- `cardSet n` is nonempty for `n ≥ 4`: `(2(n-2) choose (n-2)) + 1` points always contain a
convex `n`-gon (a cup or a cap). -/
theorem mem_cardSet (n : ℕ) (hn : 4 ≤ n) :
    ((n - 2) + (n - 2)).choose (n - 2) + 1 ∈ Erdos107.cardSet n := by
  intro pts hpts hnontri
  obtain ⟨x, y, hx, hxy⟩ := R2.planar_coordinates pts
  let L := x.prod y
  have hL : Function.Injective L := fun a b h =>
    hxy a b (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hinj : Set.InjOn Prod.fst (↑(pts.image L) : Set (ℝ × ℝ)) := by
    intro u hu v hv he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    exact congrArg L (hx ha hb he)
  have hcard : (pts.image L).card = ((n - 2) + (n - 2)).choose (n - 2) + 1 := by
    rw [Finset.card_image_of_injective _ hL, hpts]
  have hgen := R2.orient_ne_in_image pts hnontri x y hxy
  have hn2 : n - 2 + 2 = n := by omega
  have key : ∀ (Z : Finset (ℝ × ℝ)), Z ⊆ pts.image L → Z.card = n →
      (∀ b ∈ Z, ¬ ((∃ p ∈ Z, ∃ q ∈ Z, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Z, ∃ c ∈ Z, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)))) →
      EuclideanGeometry.HasConvexNGon n (pts : Set ℝ²) := by
    intro Z hZsub hZcard hZno
    obtain ⟨Y, hYsub, hYL, hYcard⟩ := R2.finite_image_pullback L pts Z hZsub hL.injOn
    refine ⟨Y, hYcard.trans hZcard, hYsub, ?_⟩
    apply R2.convexIndep_of_no_opposite_chords Y x y (hx.mono hYsub)
    · intro a ha b hb c hc hab hbc
      exact hgen (L a) (Finset.mem_image.2 ⟨a, hYsub ha, rfl⟩)
        (L b) (Finset.mem_image.2 ⟨b, hYsub hb, rfl⟩)
        (L c) (Finset.mem_image.2 ⟨c, hYsub hc, rfl⟩) hab hbc
    · intro b hb
      have hLb : L b ∈ Z := hYL ▸ Finset.mem_image.2 ⟨b, hb, rfl⟩
      rintro ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, ⟨a, ha, c, hc, hab, hbc, hpos⟩⟩
      exact hZno (L b) hLb
        ⟨⟨L p, hYL ▸ Finset.mem_image.2 ⟨p, hp, rfl⟩,
          L q, hYL ▸ Finset.mem_image.2 ⟨q, hq, rfl⟩, hpb, hbq, hneg⟩,
         ⟨L a, hYL ▸ Finset.mem_image.2 ⟨a, ha, rfl⟩,
          L c, hYL ▸ Finset.mem_image.2 ⟨c, hc, rfl⟩, hab, hbc, hpos⟩⟩
  rcases cups_caps (n - 2) (n - 2) (pts.image L) hcard hinj hgen with
    ⟨C, hCsub, hCcard, hCup⟩ | ⟨D, hDsub, hDcard, hDcap⟩
  · refine key C hCsub (hCcard.trans hn2) ?_
    rintro b hb ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, _⟩
    exact absurd (hCup p hp b hb q hq hpb hbq) (not_lt.2 hneg.le)
  · refine key D hDsub (hDcard.trans hn2) ?_
    rintro b hb ⟨_, ⟨a, ha, c, hc, hab, hbc, hpos⟩⟩
    exact absurd (hDcap a ha b hb c hc hab hbc) (not_lt.2 hpos.le)

theorem lower (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n - 2) + 1 ≤ Erdos107.f n := by
  by_cases hn3 : n = 3
  · subst hn3
    simp [Erdos107.f_three_eq]
  have hn4 : 4 ≤ n := by omega
  have hf : Erdos107.f n ∈ Erdos107.cardSet n := Nat.sInf_mem ⟨_, mem_cardSet n hn4⟩
  by_contra! h
  obtain ⟨X, hXcard, hX, hXconv⟩ := R2.witness_of_H1 construction (n - 2)
  have hsmall : Erdos107.f n ≤ X.card := by omega
  obtain ⟨X', hSub, hCard⟩ := Finset.exists_subset_card_eq hsmall
  have hX' : EuclideanGeometry.NonTrilinear (X' : Set ℝ²) := Set.Triplewise.mono hSub hX
  obtain ⟨Y, hYn, hY, hconv⟩ := hf X' hCard hX'
  have hYS : Y ⊆ X := fun _ hy => hSub (hY hy)
  have hh := hXconv Y hYS hconv
  omega

end Erdos107R1H2P

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1.H2 := fun n hn => Erdos107R1H2P.lower n hn
