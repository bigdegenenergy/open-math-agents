import OMAStatements.S_mo_361594
import Mathlib.Data.Finset.Max

open OMA.S_mo_361594

namespace OMA.P_mo_361594

lemma mem_up {n : ℕ} {A : Finset (Finset (Fin n))} {y : Finset (Fin n)} :
    y ∈ upClosure A ↔ ∃ x ∈ A, x ⊆ y := by
  simp [upClosure]

lemma mem_min {n : ℕ} {U : Finset (Finset (Fin n))} {x : Finset (Fin n)} :
    x ∈ minElts U ↔ x ∈ U ∧ ∀ y ∈ U, y ⊆ x → y = x :=
  Finset.mem_filter

lemma exists_min_below {n : ℕ} {U : Finset (Finset (Fin n))} {y : Finset (Fin n)}
    (hy : y ∈ U) : ∃ x ∈ minElts U, x ⊆ y := by
  classical
  let candidates := U.filter fun x => x ⊆ y
  have hn : candidates.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, fun _ h => h⟩⟩
  obtain ⟨x, hx, hcard⟩ := Finset.exists_min_image candidates Finset.card hn
  obtain ⟨hxU, hxy⟩ := Finset.mem_filter.mp hx
  refine ⟨x, mem_min.mpr ⟨hxU, ?_⟩, hxy⟩
  intro z hz hzx
  have hz' : z ∈ candidates :=
    Finset.mem_filter.mpr ⟨hz, fun _ ht => hxy (hzx ht)⟩
  exact Finset.eq_of_subset_of_card_le hzx (hcard z hz')

end OMA.P_mo_361594

open OMA.P_mo_361594

theorem OMA.solution : type_of% @OMA.S_mo_361594.main := by
  intro n
  constructor
  · intro A
    constructor
    · intro x hx y hxy
      obtain ⟨a, ha, hax⟩ := mem_up.mp hx
      exact mem_up.mpr ⟨a, ha, fun _ ht => hxy (hax ht)⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hxU, hmin⟩ := mem_min.mp hx
        obtain ⟨a, ha, hax⟩ := mem_up.mp hxU
        have hax' := hmin a (mem_up.mpr ⟨a, ha, fun _ ht => ht⟩) hax
        exact hax' ▸ ha
      · intro hx
        refine mem_min.mpr ⟨mem_up.mpr ⟨x, hx, fun _ ht => ht⟩, ?_⟩
        intro y hy hyx
        obtain ⟨a, ha, hay⟩ := mem_up.mp hy
        have hax := A.2 a ha x hx (fun _ ht => hyx (hay ht))
        exact Finset.Subset.antisymm hyx (hax ▸ hay)
  · intro U
    constructor
    · intro x hx y hy hxy
      exact (mem_min.mp hy).2 x (mem_min.mp hx).1 hxy
    · ext y
      constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := mem_up.mp hy
        exact U.2 x (mem_min.mp hx).1 y hxy
      · intro hy
        exact mem_up.mpr (exists_min_below hy)
