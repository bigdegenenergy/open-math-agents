import OMAReductions.R_mo_243358_R2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_243358
open scoped BigOperators

private theorem chooseLargerSides {α β : Type*} [Fintype α] [Fintype β]
    (c : α → β) (hc : Function.Surjective c) (side : α → Bool) :
    ∃ (b : β → Bool) (S : Finset α),
      (∀ e, e ∈ S ↔ side e = b (c e)) ∧
      (∀ i, ∃ e ∈ S, c e = i) ∧ Fintype.card α ≤ 2 * S.card := by
  classical
  let F (i : β) := Finset.univ.filter (fun e : α => c e = i)
  let L (i : β) := (F i).filter (fun e => side e = false)
  let R (i : β) := (F i).filter (fun e => side e = true)
  let b (i : β) := if (R i).card ≤ (L i).card then false else true
  let S := Finset.univ.filter (fun e : α => side e = b (c e))
  let K (i : β) := S.filter (fun e => c e = i)
  have hS (e : α) : e ∈ S ↔ side e = b (c e) := by simp [S]
  have hsplit (i : β) : (L i).card + (R i).card = (F i).card := by
    have hp : (F i).filter (fun e => ¬ side e = false) = R i := by
      ext e
      cases h : side e <;> simp [R, h]
    rw [← hp]
    exact Finset.card_filter_add_card_filter_not (s := F i) (fun e => side e = false)
  have hK (i : β) : K i = (F i).filter (fun e => side e = b i) := by
    ext e
    simp only [K, Finset.mem_filter, hS, F, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hi⟩
      exact ⟨hi, hi ▸ hs⟩
    · rintro ⟨hi, hs⟩
      exact ⟨hi.symm ▸ hs, hi⟩
  have hhalf (i : β) : (F i).card ≤ 2 * (K i).card := by
    have hs := hsplit i
    by_cases h : (R i).card ≤ (L i).card
    · have he : K i = L i := by rw [hK]; simp [b, h, L]
      rw [he]
      omega
    · have he : K i = R i := by rw [hK]; simp [b, h, R]
      rw [he]
      omega
  refine ⟨b, S, hS, ?_, ?_⟩
  · intro i
    obtain ⟨e, he⟩ := hc i
    have hp : 0 < (F i).card := Finset.card_pos.mpr ⟨e, by simp [F, he]⟩
    have hkp : 0 < (K i).card := by have := hhalf i; omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hkp
    exact ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩
  · have hFsum : Fintype.card α = ∑ i : β, (F i).card :=
      Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    have hKsum : S.card = ∑ i : β, (K i).card :=
      Finset.card_eq_sum_card_fiberwise (f := c) (s := S) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    rw [hFsum, hKsum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hhalf i)

theorem OMA.solution : OMA.R_mo_243358_R2.H1 := by
  classical
  intro n G color side hc hclass
  let : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨b, S, hS, hsurj, hsize⟩ := chooseLargerSides color hc side
  let E : Set (Sym2 (Fin n)) := {x | ∃ e ∈ S, e.val = x}
  let H := SimpleGraph.fromEdgeSet E
  have hsub : E ⊆ G.edgeSet := by
    rintro x ⟨e, _, rfl⟩
    exact e.property
  have hE : H.edgeSet = E := by
    change (SimpleGraph.fromEdgeSet E).edgeSet = E
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext x
    change x ∈ E ∧ x ∉ Sym2.diagSet ↔ x ∈ E
    exact ⟨And.left, fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (hsub he)⟩⟩
  have hle : H ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp (hE ▸ hsub)
  let incl (e : H.edgeSet) : G.edgeSet := ⟨e.val, SimpleGraph.edgeSet_mono hle e.property⟩
  let keep (e : G.edgeSet) (he : e ∈ S) : H.edgeSet := ⟨e.val, hE.symm ▸ ⟨e, he, rfl⟩⟩
  have hkeep (e : H.edgeSet) : incl e ∈ S := by
    have he : e.val ∈ E := (congrArg (fun s : Set _ => e.val ∈ s) hE).mp e.property
    obtain ⟨f, hf, hef⟩ := he
    have heq : incl e = f := Subtype.ext hef.symm
    exact heq.symm ▸ hf
  have hcard : Nat.card H.edgeSet = S.card := by
    let equiv : H.edgeSet ≃ ↥S :=
      { toFun := fun e => ⟨incl e, hkeep e⟩
        invFun := fun e => keep e.val e.property
        left_inv := fun e => Subtype.ext rfl
        right_inv := fun e => Subtype.ext (Subtype.ext rfl) }
    rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨H, hle, ?_, ?_⟩
  · refine ⟨fun e => color (incl e), ?_, ?_⟩
    · intro i
      obtain ⟨e, he, hi⟩ := hsurj i
      exact ⟨keep e he, hi⟩
    · intro e f hef hcolor
      change color (incl e) = color (incl f) at hcolor
      have hneq : incl e ≠ incl f := fun h =>
        hef (Subtype.ext (congrArg (fun x : G.edgeSet => x.val) h))
      obtain ⟨hdisj, hcross⟩ := hclass (incl e) (incl f) hneq hcolor
      have hs : side (incl e) = side (incl f) := by
        rw [(hS _).mp (hkeep e), (hS _).mp (hkeep f), hcolor]
      refine ⟨hdisj, ?_⟩
      have hempty : IsEmpty {xy : Fin n × Fin n //
          xy.1 ∈ e.val ∧ xy.2 ∈ f.val ∧ H.Adj xy.1 xy.2} :=
        ⟨fun ⟨⟨u, v⟩, hu, hv, huv⟩ => hcross hs u v hu hv (hle huv)⟩
      exact (Nat.card_eq_zero.mpr (Or.inl hempty)).le
  · rw [hcard, Nat.card_eq_fintype_card]
    exact hsize
