import OMAStatements.S_mo_234713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234713.main := by
  intro K hK p
  constructor
  · exact Polynomial.card_roots' p
  · intro s hs hp
    classical
    have hsubset : s ⊆ p.roots.toFinset := by
      intro x hx
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (hs x hx))
    have h1 : s.card ≤ p.roots.toFinset.card := Finset.card_le_card hsubset
    have h2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    have h3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
    exact le_trans h1 (le_trans h2 h3)
