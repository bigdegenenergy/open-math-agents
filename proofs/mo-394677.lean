import OMAStatements.S_mo_394677
import Mathlib.Data.Finsupp.Multiset

-- Credit: @bigdegenenergy

namespace OMA.Mo394677Proof

variable {α : Type} [DecidableEq α]

private noncomputable def pack (s : Multiset α) :
    Multiplicative (α →₀ ℕ) := Multiplicative.ofAdd (Multiset.toFinsupp s)

private theorem pack_injective : Function.Injective (pack (α := α)) := by
  intro s t h
  exact Multiset.toFinsupp.injective (congrArg Multiplicative.toAdd h)

private theorem pack_surjective : Function.Surjective (pack (α := α)) := by
  intro x
  obtain ⟨s, hs⟩ := Multiset.toFinsupp.surjective x.toAdd
  exact ⟨s, congrArg Multiplicative.ofAdd hs⟩

private theorem pack_zero : pack (0 : Multiset α) = 1 :=
  congrArg Multiplicative.ofAdd (map_zero (Multiset.toFinsupp (α := α)))

private theorem pack_add (s t : Multiset α) : pack (s + t) = pack s * pack t :=
  congrArg Multiplicative.ofAdd (map_add Multiset.toFinsupp s t)

private theorem pack_singleton (a : α) :
    pack ({a} : Multiset α) = Multiplicative.ofAdd (Finsupp.single a 1) :=
  congrArg Multiplicative.ofAdd (Multiset.toFinsupp_singleton a)

private theorem pack_prod (s : Multiset α) :
    pack s = (s.map fun a => Multiplicative.ofAdd (Finsupp.single a 1)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp only [pack_zero, Multiset.map_zero, Multiset.prod_zero]
  | cons a s ih =>
    rw [← Multiset.singleton_add a s, pack_add, pack_singleton, ih,
      Multiset.singleton_add, Multiset.map_cons, Multiset.prod_cons]

private theorem eq_one_of_isUnit {x : Multiplicative (α →₀ ℕ)}
    (hx : IsUnit x) : x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨s, hs⟩ := pack_surjective (↑u : Multiplicative (α →₀ ℕ))
  obtain ⟨t, ht⟩ := pack_surjective (↑(u⁻¹) : Multiplicative (α →₀ ℕ))
  have h : s + t = 0 := pack_injective (by rw [pack_add, hs, ht, pack_zero]; simp)
  have hc : s.card + t.card = 0 := by
    simpa only [Multiset.card_add, Multiset.card_zero] using congrArg Multiset.card h
  have he : s = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [he, pack_zero] at hs
  exact hs.symm

private theorem singleton_not_unit (a : α) : ¬ IsUnit (pack ({a} : Multiset α)) := by
  intro hu
  have h := pack_injective ((eq_one_of_isUnit hu).trans pack_zero.symm)
  simpa using congrArg Multiset.card h

private theorem singleton_irreducible (a : α) : Irreducible (pack ({a} : Multiset α)) := by
  refine ⟨singleton_not_unit a, ?_⟩
  intro x y h
  obtain ⟨s, rfl⟩ := pack_surjective x
  obtain ⟨t, rfl⟩ := pack_surjective y
  have he := pack_injective (h.trans (pack_add s t).symm)
  have hc : 1 = s.card + t.card := by
    simpa only [Multiset.card_singleton, Multiset.card_add] using congrArg Multiset.card he
  have hz : s.card = 0 ∨ t.card = 0 := by omega
  rcases hz with hs | ht
  · left
    rw [Multiset.card_eq_zero.mp hs, pack_zero]
    exact isUnit_one
  · right
    rw [Multiset.card_eq_zero.mp ht, pack_zero]
    exact isUnit_one

private theorem singleton_of_irreducible (s : Multiset α) :
    Irreducible (pack s) → ∃ a : α, pack s = Multiplicative.ofAdd (Finsupp.single a 1) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro h
    rw [pack_zero] at h
    exact (h.not_isUnit isUnit_one).elim
  | cons a s _ =>
    intro h
    rw [← Multiset.singleton_add a s] at h ⊢
    rcases h.isUnit_or_isUnit (pack_add {a} s) with ha | hs
    · exact (singleton_not_unit a ha).elim
    · have he := pack_injective ((eq_one_of_isUnit hs).trans pack_zero.symm)
      exact ⟨a, by rw [he, add_zero, pack_singleton]⟩

end OMA.Mo394677Proof

open OMA.Mo394677Proof in
theorem OMA.solution : type_of% @OMA.S_mo_394677.main := by
  classical
  intro α
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro u
    exact Units.val_injective (eq_one_of_isUnit u.isUnit)
  · intro x
    obtain ⟨s, rfl⟩ := pack_surjective x
    refine ⟨singleton_of_irreducible s, ?_⟩
    rintro ⟨a, ha⟩
    rw [ha, ← pack_singleton]
    exact singleton_irreducible a
  · intro x
    obtain ⟨s, rfl⟩ := pack_surjective x
    exact ⟨s, pack_prod s, fun t ht => pack_injective ((pack_prod t).trans ht.symm)⟩
