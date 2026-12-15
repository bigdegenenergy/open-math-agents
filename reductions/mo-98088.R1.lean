import OMAStatements.S_mo_98088
import Mathlib

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_98088_R1

open OMA.S_mo_98088
open scoped InnerProductSpace

/-- A feasible load bounds the absolute terminal work, for every placement. -/
def H1 : Prop :=
  ∀ {n s d : ℕ} (W : ℝ) (w : Fin n → ℝ) (T : Tree n s)
    (p z : Fin n → Point d) (y : Fin s → Point d) (a : Point d),
    feasible W w z T →
      |total (fun i => ⟪p i, z i⟫_ℝ) T - ⟪a, total z T⟫_ℝ| ≤ cost W w p y T a

/-- A Euclidean box admits a distance-nonincreasing retraction. -/
def H2 : Prop :=
  ∀ (d : ℕ) (a b : ℝ), a ≤ b →
    ∃ f : Point d → Point d, (∀ v, inBox a b (f v)) ∧
      (∀ v, inBox a b v → f v = v) ∧ ∀ v u, dist (f v) (f u) ≤ dist v u

/-- The number of leaves bounds the enumeration depth needed for any tree. -/
def H3 : Prop :=
  ∀ {n s : ℕ} (T : Tree n s) (h : ℕ), (labels T).length ≤ h → T ∈ trees n s h

/-- Every box has a finite net with centers in the box. -/
def H4 : Prop :=
  ∀ (d : ℕ) (a b δ : ℝ), a ≤ b → 0 < δ →
    ∃ grid : Finset (Point d), (∀ g ∈ grid, inBox a b g) ∧
      ∀ v, inBox a b v → ∃ g ∈ grid, dist g v < δ

section

private theorem compareCost {n s d : ℕ} (W : ℝ) (w : Fin n → ℝ)
    (p : Fin n → Point d) (u y : Fin s → Point d) (f : Point d → Point d)
    (δ : ℝ) (hδ : 0 ≤ δ) (hf : ∀ v v', dist (f v) (f v') ≤ dist v v')
    (hp : ∀ i, f (p i) = p i) (hy : ∀ j, dist (y j) (f (u j)) ≤ δ)
    (T : Tree n s) (x a : Point d) (hx : dist x (f a) ≤ δ) :
    cost W w p y T x ≤ cost W w p u T a + 2 * δ * priceSum W w T := by
  induction T generalizing x a with
  | tip i =>
    have h : dist x (p i) ≤ dist a (p i) + 2 * δ := by
      have h₁ := dist_triangle x (f a) (p i)
      have h₂ := hf a (p i)
      rw [hp i] at h₂
      linarith
    simp only [cost, priceSum]
    have hh := mul_le_mul_of_nonneg_left h
      (show 0 ≤ price W w (Tree.tip (s := s) i) from Real.sqrt_nonneg _)
    rw [mul_add] at hh
    linarith only [hh]
  | fork j l r il ir =>
    have h : dist x (y j) ≤ dist a (u j) + 2 * δ := by
      have h₁ := dist_triangle x (f a) (y j)
      have h₂ := dist_triangle (f a) (f (u j)) (y j)
      rw [dist_comm (f (u j)) (y j)] at h₂
      linarith [hf a (u j), hy j]
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ price W w (.fork j l r) from Real.sqrt_nonneg _)
    simp only [cost, priceSum]
    rw [mul_add] at hh
    linarith only [hh, il (y j) (u j) (hy j), ir (y j) (u j) (hy j)]

private theorem finiteSearch (hclip : H2) {n s d : ℕ} (W : ℝ) (w : Fin n → ℝ)
    (p : Fin n → Point d) (root : Point d) (family : Finset (Tree n s))
    (hn : family.Nonempty) (a b δ : ℝ) (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hr : inBox a b root) (hp : ∀ i, inBox a b (p i)) (grid : Finset (Point d))
    (hg : ∀ v, inBox a b v → ∃ g ∈ grid, dist g v ≤ δ) :
    ∃ T ∈ family, ∃ y : Fin s → Point d, (∀ j, y j ∈ grid) ∧
      ∀ U ∈ family, ∀ u : Fin s → Point d,
        cost W w p y T root ≤ cost W w p u U root + 2 * δ * priceSum W w U := by
  classical
  obtain ⟨f, hfbox, hfix, hf⟩ := hclip d a b hab
  obtain ⟨g, hgg, _⟩ := hg root hr
  let layouts : Finset (Fin s → Point d) := Fintype.piFinset (fun _ => grid)
  have hl (v : Fin s → Point d) : v ∈ layouts ↔ ∀ j, v j ∈ grid :=
    Fintype.mem_piFinset
  let candidates := family ×ˢ layouts
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image candidates
    (fun q => cost W w p q.2 q.1 root)
    (by obtain ⟨T, hT⟩ := hn; exact ⟨(T, fun _ => g), Finset.mem_product.mpr ⟨hT, (hl _).2 (fun _ => hgg)⟩⟩)
  obtain ⟨hT, hy⟩ := Finset.mem_product.mp hq
  refine ⟨q.1, hT, q.2, (hl _).1 hy, ?_⟩
  intro U hU u
  choose v hv hvdist using fun j => hg (f (u j)) (hfbox (u j))
  have hv' : (U, v) ∈ candidates := Finset.mem_product.mpr ⟨hU, (hl _).2 hv⟩
  exact (hmin _ hv').trans (compareCost W w p u v f δ hδ hf (fun i => hfix _ (hp i))
    hvdist U root root (by rw [hfix _ hr, dist_self]; exact hδ))

private theorem priceBound {n s : ℕ} (W : ℝ) (w : Fin n → ℝ) (hW : 0 ≤ W)
    (T : Tree n s) : price W w T ≤ W / 2 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by linarith, by nlinarith [sq_nonneg (total w T - W / 2)]⟩

private theorem priceSumBound {n s : ℕ} (W : ℝ) (w : Fin n → ℝ) (hW : 0 ≤ W)
    (T : Tree n s) : priceSum W w T ≤ (2 * ((labels T).length : ℝ) - 1) * (W / 2) := by
  induction T with
  | tip i =>
    simp only [priceSum, labels, List.length_singleton, Nat.cast_one]
    norm_num
    exact priceBound W w hW (Tree.tip (s := s) i)
  | fork j l r il ir =>
    simp only [priceSum, labels, List.length_append, Nat.cast_add]
    linarith only [priceBound W w hW (.fork j l r), il, ir]

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_98088.main := by
  intro hload hclip henum hnet n s d rootWeight w p root W
  have hen (T : Tree n s) : T ∈ fullTrees n s ↔ full T := by
    classical
    rw [fullTrees, Finset.mem_filter]
    refine ⟨And.right, fun ht => ⟨henum T n ?_, ht⟩⟩
    have h := ht.length_eq
    simpa using h.le
  refine ⟨?_, finiteSearch hclip W w p root, hen, ?_⟩
  · intro T z hz y
    exact (le_abs_self _).trans (hload W w T p z y root hz)
  · intro hW hex a b δ hab hδ hr hp
    obtain ⟨U, hU⟩ := hex
    obtain ⟨grid, _, hgrid⟩ := hnet d a b δ hab hδ
    have hg (v : Point d) (hv : inBox a b v) : ∃ g ∈ grid, dist g v ≤ δ := by
      obtain ⟨g, hgm, hgd⟩ := hgrid v hv
      exact ⟨g, hgm, hgd.le⟩
    obtain ⟨T, hT, y, hy, hmin⟩ := finiteSearch hclip W w p root (fullTrees n s)
      ⟨U, (hen U).2 hU⟩ a b δ hab hδ.le hr hp grid hg
    refine ⟨grid, T, hT, hg, y, hy, ?_⟩
    intro V hV u
    have hb := priceSumBound W w hW V
    have hlen := hV.length_eq
    rw [List.length_ofFn] at hlen
    rw [hlen] at hb
    have he := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * δ by positivity)
    refine (hmin V ((hen V).2 hV) u).trans (add_le_add_right (he.trans_eq ?_) _)
    ring

end OMA.R_mo_98088_R1
