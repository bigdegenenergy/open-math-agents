import FormalConjectures.Arxiv.«2001.02665».RingelConjecture
import Mathlib

/-!
# Star and non-star cases of the large Ringel decomposition

Credit: @bigdegenenergy
-/
namespace OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2

/-- Stars, with no lower bound on the number of edges. -/
def H1 : Prop :=
  ∀ (n : ℕ) {V : Type} [Finite V] (T : SimpleGraph V),
    T.IsTree → T.edgeSet.ncard = n →
    (∃ c : V, ∀ u v : V, T.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

/-- The eventual decomposition for the remaining trees, which have no star center. -/
def H2 : Prop :=
  ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
    T.IsTree → T.edgeSet.ncard = n →
    (¬ ∃ c : V, ∀ u v : V, T.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

/-- Addition by an offset on a cycle is equivalent to specifying the forward distance. -/
lemma offset_iff {m : ℕ} (x y k : Fin m) :
    x + k = y ↔ k.val = (if x.val ≤ y.val then y.val - x.val else m + y.val - x.val) := by
  rw [← Fin.val_inj, Fin.val_add_eq_ite]
  have hx := x.isLt
  have hy := y.isLt
  have hk := k.isLt
  split_ifs <;> omega

/-- Place the center at `i` and the leaves at offsets `1` through `n` from `i`.
The two forward distances between distinct vertices sum to `2 * n + 1`,
so exactly one of them gives a leaf of the star centered at the other vertex. -/
lemma stars_decompose : H1 := by
  classical
  intro n V inst T hT hedges
  rintro ⟨c, hc⟩
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  rw [Nat.card_coe_set_eq, hedges] at hcard
  let e₀ : V ≃ Fin (n + 1) := Finite.equivFinOfCardEq hcard.symm
  let e : V ≃ Fin (n + 1) := e₀.trans (Equiv.swap (e₀ c) 0)
  have he : e c = 0 := Equiv.swap_apply_left _ _
  let m := 2 * n + 1
  let b (k : Fin (n + 1)) : Fin m := k.castLE (by dsimp [m]; omega)
  let d (x y : Fin m) := if x.val ≤ y.val then y.val - x.val else m + y.val - x.val
  let R (x y : Fin m) : Prop := ∃ k : Fin (n + 1), k ≠ 0 ∧ x + b k = y
  have hR (x y : Fin m) : R x y ↔ 0 < d x y ∧ d x y ≤ n := by
    constructor
    · rintro ⟨k, hk, hxy⟩
      have hkval : k.val ≠ 0 := fun hz => hk (Fin.ext hz)
      have hdist : k.val = d x y := (offset_iff x y (b k)).mp hxy
      have hlt := k.isLt
      omega
    · rintro ⟨hpos, hle⟩
      let k : Fin (n + 1) := ⟨d x y, by omega⟩
      refine ⟨k, ?_, (offset_iff x y (b k)).mpr rfl⟩
      intro hz
      have hzero : d x y = 0 := congrArg Fin.val hz
      omega
  have d_self (x : Fin m) : d x x = 0 := by simp [d]
  have d_sum (x y : Fin m) (hne : x ≠ y) : d x y + d y x = 2 * n + 1 := by
    have hx : x.val < 2 * n + 1 := x.isLt
    have hy : y.val < 2 * n + 1 := y.isLt
    have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
    dsimp [d, m]
    split_ifs <;> omega
  have d_pos (x y : Fin m) (hne : x ≠ y) : 0 < d x y := by
    have hx : x.val < 2 * n + 1 := x.isLt
    have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
    dsimp [d, m]
    split_ifs <;> omega
  have orient (x y : Fin m) (hne : x ≠ y) : R x y ∨ R y x := by
    have hs := d_sum x y hne
    have hxy := d_pos x y hne
    have hyx := d_pos y x hne.symm
    rw [hR, hR]
    omega
  have orient_unique (x y : Fin m) (hxy : R x y) (hyx : R y x) : False := by
    have h₁ := (hR x y).mp hxy
    have h₂ := (hR y x).mp hyx
    have hne : x ≠ y := by
      rintro rfl
      rw [d_self] at h₁
      omega
    have hs := d_sum x y hne
    omega
  let f (i : Fin m) : V ↪ Fin m :=
    ⟨fun v => i + b (e v), by
      intro u v huv
      change i + b (e u) = i + b (e v) at huv
      apply e.injective
      apply Fin.ext
      have hu : (e u).val = d i (i + b (e v)) := (offset_iff _ _ _).mp huv
      have hv : (e v).val = d i (i + b (e v)) :=
        (offset_iff i (i + b (e v)) (b (e v))).mp rfl
      exact hu.trans hv.symm⟩
  have hf (i : Fin m) : f i c = i := by
    change i + b (e c) = i
    have hz : b (e c) = 0 := by rw [he]; apply Fin.ext; rfl
    rw [hz, add_zero]
  have adj (i x y : Fin m) : (T.map (f i)).Adj x y ↔
      (x = i ∧ R x y) ∨ (y = i ∧ R y x) := by
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨u, v, huv, rfl, rfl⟩
      rcases (hc u v).mp huv with ⟨hne, rfl | rfl⟩
      · left
        rw [hf]
        exact ⟨rfl, e v, fun h => hne (e.injective (he.trans h.symm)), rfl⟩
      · right
        rw [hf]
        exact ⟨rfl, e u, fun h => hne (e.injective (h.trans he.symm)), rfl⟩
    · rintro (⟨rfl, k, hk, h⟩ | ⟨rfl, k, hk, h⟩)
      · refine ⟨c, e.symm k, (hc _ _).mpr ⟨?_, Or.inl rfl⟩, hf _, ?_⟩
        · intro hz
          apply hk
          rw [hz] at he
          simpa using he
        · change _ + b (e (e.symm k)) = _
          simpa only [e.apply_symm_apply] using h
      · refine ⟨e.symm k, c, (hc _ _).mpr ⟨?_, Or.inr rfl⟩, ?_, hf _⟩
        · intro hz
          apply hk
          rw [← hz] at he
          simpa using he
        · change _ + b (e (e.symm k)) = _
          simpa only [e.apply_symm_apply] using h
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    refine Sym2.ind ?_
    intro x y
    simp only [SimpleGraph.mem_edgeSet, adj]
    rintro (⟨hxi, hxy⟩ | ⟨hyi, hyx⟩) (⟨hxj, hxy'⟩ | ⟨hyj, hyx'⟩)
    · exact hij (hxi.symm.trans hxj)
    · exact orient_unique x y hxy hyx'
    · exact orient_unique x y hxy' hyx
    · exact hij (hyi.symm.trans hyj)
  · apply le_antisymm le_top
    intro x y hxy
    rw [SimpleGraph.iSup_adj]
    rcases orient x y hxy.ne with h | h
    · exact ⟨x, (adj x x y).mpr (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨y, (adj y x y).mpr (Or.inr ⟨rfl, h⟩)⟩

/-- Use the eventual threshold from the non-star case; stars work at every size. -/
theorem main : H1 → H2 → type_of% @Arxiv.«2001.02665».ringel_conjecture_large := by
  classical
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  refine h₂.mono ?_
  intro n hn V inst T hT he
  by_cases hs : ∃ c : V, ∀ u v : V, T.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)
  · exact h₁ n T hT he hs
  · exact hn T hT he hs

end OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2
