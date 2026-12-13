import OMAStatements.S_mo_186597
import Mathlib.Tactic.Tauto

open OMA.S_mo_186597

namespace OMA.P_mo_186597

variable {X : Type}

lemma lt_form {j : Set X → Set X} (h : IsLTOperator j) (S : Set X) :
    j S = S ∪ j ∅ := by
  classical
  ext x
  constructor
  · intro hx
    by_cases hs : x ∈ S
    · exact Or.inl hs
    · right
      have he : S ∩ ({x} : Set X) = ∅ := by
        ext y
        change (y ∈ S ∧ y = x) ↔ False
        exact ⟨fun ⟨hy, hyx⟩ => hs (hyx ▸ hy), False.elim⟩
      rw [← he, h.2.2]
      exact ⟨hx, h.1 _ (show x ∈ ({x} : Set X) from rfl)⟩
  · rintro (hx | hx)
    · exact h.1 S hx
    · have he : (∅ : Set X) ∩ S = ∅ := by simp
      have hm := h.2.2 ∅ S
      rw [he] at hm
      have hh : x ∈ j ∅ ∩ j S := hm ▸ hx
      exact hh.2

lemma lt_union (B : Set X) : IsLTOperator (fun S => S ∪ B) := by
  refine ⟨fun _ _ h => Or.inl h, ?_, ?_⟩
  · intro S
    ext x
    change ((x ∈ S ∨ x ∈ B) ∨ x ∈ B) ↔ (x ∈ S ∨ x ∈ B)
    tauto
  · intro S T
    ext x
    change ((x ∈ S ∧ x ∈ T) ∨ x ∈ B) ↔ ((x ∈ S ∨ x ∈ B) ∧ (x ∈ T ∨ x ∈ B))
    tauto

lemma int_mono {i : Set X → Set X} (h : IsInteriorOp i) : Monotone i := by
  intro S T hST
  exact Set.inter_eq_left.mp ((h.2.2.2 S T).symm.trans (congrArg i (Set.inter_eq_left.mpr hST)))

def opens (i : Set X → Set X) : Set (Set X) := {U | i U = U}

def fromOpens (O : Set (Set X)) (S : Set X) : Set X :=
  {x | ∃ U ∈ O, U ⊆ S ∧ x ∈ U}

lemma opens_topology {i : Set X → Set X} (h : IsInteriorOp i) : IsTopology (opens i) := by
  refine ⟨h.2.2.1, ?_, ?_⟩
  · intro U V hu hv
    change i U = U at hu
    change i V = V at hv
    change i (U ∩ V) = U ∩ V
    rw [h.2.2.2, hu, hv]
  · intro F hf
    let S : Set X := {x | ∃ U ∈ F, x ∈ U}
    change i S = S
    apply Set.Subset.antisymm (h.1 S)
    rintro x ⟨U, hUF, hx⟩
    have hu : i U = U := hf U hUF
    have hm := int_mono h (show U ⊆ S from fun _ hy => ⟨U, hUF, hy⟩)
    rw [hu] at hm
    exact hm hx

lemma from_open {O : Set (Set X)} (h : IsTopology O) (S : Set X) : fromOpens O S ∈ O :=
  h.2.2 {U | U ∈ O ∧ U ⊆ S} (fun _ hu => hu.1) |>
    fun hs => (show {x : X | ∃ U ∈ {U | U ∈ O ∧ U ⊆ S}, x ∈ U} = fromOpens O S by
      ext x
      exact ⟨fun ⟨U, hu, hx⟩ => ⟨U, hu.1, hu.2, hx⟩,
        fun ⟨U, hu, hs, hx⟩ => ⟨U, ⟨hu, hs⟩, hx⟩⟩) ▸ hs

lemma from_deflate (O : Set (Set X)) (S : Set X) : fromOpens O S ⊆ S :=
  fun _ ⟨_, _, hu, hx⟩ => hu hx

lemma from_fixed {O : Set (Set X)} (h : IsTopology O) {S : Set X} :
    fromOpens O S = S ↔ S ∈ O := by
  constructor
  · intro he
    rw [← he]
    exact from_open h S
  · intro hs
    exact Set.Subset.antisymm (from_deflate O S) (fun _ hx => ⟨S, hs, fun _ hy => hy, hx⟩)

lemma from_interior {O : Set (Set X)} (h : IsTopology O) : IsInteriorOp (fromOpens O) := by
  refine ⟨from_deflate O, fun S => (from_fixed h).mpr (from_open h S),
    (from_fixed h).mpr h.1, ?_⟩
  intro S T
  ext x
  constructor
  · rintro ⟨U, hu, hst, hx⟩
    exact ⟨⟨U, hu, fun _ hy => (hst hy).1, hx⟩, ⟨U, hu, fun _ hy => (hst hy).2, hx⟩⟩
  · rintro ⟨⟨U, hu, hs, hx⟩, ⟨V, hv, ht, hy⟩⟩
    exact ⟨U ∩ V, h.2.1 U V hu hv, fun _ hz => ⟨hs hz.1, ht hz.2⟩, ⟨hx, hy⟩⟩

lemma from_opens {i : Set X → Set X} (h : IsInteriorOp i) (S : Set X) :
    fromOpens (opens i) S = i S := by
  ext x
  constructor
  · rintro ⟨U, hu, hUS, hx⟩
    have hm := int_mono h hUS
    change i U = U at hu
    rw [hu] at hm
    exact hm hx
  · intro hx
    exact ⟨i S, h.2.1 S, h.1 S, hx⟩

lemma sier_interior (a : X) : IsInteriorOp (sierpinskiInt a) := by
  refine ⟨fun S x hx => ?_, fun S => ?_, ?_, fun S T => ?_⟩
  · rcases hx with h | ⟨rfl, h⟩
    · exact h x
    · exact h
  · ext x
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact h x
      · exact h
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl (fun y => Or.inl h)
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩
  · ext x
    exact ⟨fun _ => trivial, fun _ => Or.inl (fun _ => trivial)⟩
  · ext x
    constructor
    · rintro (h | ⟨rfl, hs, ht⟩)
      · exact ⟨Or.inl (fun y => (h y).1), Or.inl (fun y => (h y).2)⟩
      · exact ⟨Or.inr ⟨rfl, hs⟩, Or.inr ⟨rfl, ht⟩⟩
    · rintro ⟨hs, ht⟩
      rcases hs with hs | ⟨rfl, hs⟩ <;> rcases ht with ht | ⟨he, ht⟩
      · exact Or.inl (fun y => ⟨hs y, ht y⟩)
      · exact Or.inr ⟨he, hs a, ht⟩
      · exact Or.inr ⟨rfl, hs, ht _⟩
      · exact Or.inr ⟨rfl, hs, ht⟩

lemma sier_obstruction (a b : X) (hab : a ≠ b) :
    (∃ S T : Set X, sierpinskiInt a (S ∪ T) ≠ sierpinskiInt a S ∪ sierpinskiInt a T) ∧
    (∀ A : Set X, ∃ S : Set X, sierpinskiInt a S ≠ S ∩ A) := by
  classical
  have hn : b ∉ sierpinskiInt a ({b} : Set X) := by
    rintro (h | ⟨he, _⟩)
    · exact hab (h a)
    · exact hab he.symm
  refine ⟨⟨{b}, {b}ᶜ, ?_⟩, fun A => ?_⟩
  · intro he
    have hx : b ∈ sierpinskiInt a (({b} : Set X) ∪ {b}ᶜ) := Or.inl (fun y => Classical.em (y ∈ ({b} : Set X)))
    rw [he] at hx
    rcases hx with hx | hx
    · exact hn hx
    · exact (sier_interior a).1 _ hx (show b ∈ ({b} : Set X) from rfl)
  · by_cases hb : b ∈ A
    · exact ⟨{b}, fun he => hn (he.symm ▸ ⟨show b ∈ ({b} : Set X) from rfl, hb⟩)⟩
    · refine ⟨Set.univ, fun he => hb ?_⟩
      have hx : b ∈ sierpinskiInt a Set.univ := Or.inl (fun _ => trivial)
      rw [he] at hx
      exact hx.2

variable {i : Set X → Set X} (h : IsInteriorOp i)

lemma germ_unit (x : X) : Nonempty (GermCarrier i h (fun _ => Unit) x ≃ Unit) := by
  refine ⟨Equiv.ofBijective (fun _ => ()) ⟨?_, ?_⟩⟩
  · intro p q _
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        apply Quotient.sound
        exact ⟨p.1.1 ∩ q.1.1, by rw [h.2.2.2, p.1.2.1, q.1.2.1],
          ⟨p.1.2.2, q.1.2.2⟩, fun _ hy => hy.1, fun _ hy => hy.2,
          fun _ _ => Subsingleton.elim _ _⟩
  · intro u
    exact ⟨Quotient.mk _ ⟨⟨Set.univ, h.2.2.1, trivial⟩, fun _ _ => ()⟩,
      Subsingleton.elim _ _⟩

lemma germ_prod (F G : X → Type) (x : X) :
    Nonempty (GermCarrier i h (fun y => F y × G y) x ≃
      GermCarrier i h F x × GermCarrier i h G x) := by
  let f := germMap h (fun y (v : F y × G y) => v.1) x
  let g := germMap h (fun y (v : F y × G y) => v.2) x
  refine ⟨Equiv.ofBijective (fun p => (f p, g p)) ⟨?_, ?_⟩⟩
  · intro p q he
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        obtain ⟨U, hu, hxU, hUp, hUq, hU⟩ := Quotient.exact (congrArg Prod.fst he)
        obtain ⟨V, hv, hxV, hVp, hVq, hV⟩ := Quotient.exact (congrArg Prod.snd he)
        apply Quotient.sound
        refine ⟨U ∩ V, by rw [h.2.2.2, hu, hv], ⟨hxU, hxV⟩,
          fun _ hy => hUp hy.1, fun _ hy => hUq hy.1, fun y hy => ?_⟩
        exact Prod.ext (hU y hy.1) (hV y hy.2)
  · rintro ⟨p, q⟩
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        let W := p.1.1 ∩ q.1.1
        have hw : i W = W := by dsimp [W]; rw [h.2.2.2, p.1.2.1, q.1.2.1]
        have hx : x ∈ W := ⟨p.1.2.2, q.1.2.2⟩
        refine ⟨Quotient.mk _ ⟨⟨W, hw, hx⟩, fun y hy => (p.2 y hy.1, q.2 y hy.2)⟩, ?_⟩
        apply Prod.ext
        · exact Quotient.sound ⟨W, hw, hx, fun _ hy => hy, fun _ hy => hy.1, fun _ _ => rfl⟩
        · exact Quotient.sound ⟨W, hw, hx, fun _ hy => hy, fun _ hy => hy.2, fun _ _ => rfl⟩

lemma germ_subobject (S : Set X) :
    {x : X | Nonempty (GermCarrier i h (fun y => PLift (y ∈ S)) x)} = i S := by
  ext x
  constructor
  · rintro ⟨g⟩
    induction g using Quotient.inductionOn with
    | _ p =>
      have hm := int_mono h (show p.1.1 ⊆ S from fun y hy => (p.2 y hy).down)
      rw [p.1.2.1] at hm
      exact hm p.1.2.2
  · intro hx
    exact ⟨Quotient.mk _ ⟨⟨i S, h.2.1 S, hx⟩, fun _ hy => ⟨h.1 S hy⟩⟩⟩

end OMA.P_mo_186597

open OMA.P_mo_186597

theorem OMA.solution : type_of% @OMA.S_mo_186597.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨⟨⟨fun j => j.1 ∅, fun B => ⟨fun S => S ∪ B, lt_union B⟩, ?_, ?_⟩⟩, ?_⟩
    · intro j
      apply Subtype.ext
      exact funext (lt_form j.2) |>.symm
    · intro B
      exact Set.empty_union B
    · intro j h
      refine ⟨lt_form h, fun S T => ?_⟩
      rw [lt_form h (S ∪ T), lt_form h S, lt_form h T]
      ext x
      change ((x ∈ S ∨ x ∈ T) ∨ x ∈ j ∅) ↔ ((x ∈ S ∨ x ∈ j ∅) ∨ (x ∈ T ∨ x ∈ j ∅))
      tauto
  · intro X
    refine ⟨⟨fun i => ⟨opens i.1, opens_topology i.2⟩,
      fun O => ⟨fromOpens O.1, from_interior O.2⟩, ?_, ?_⟩⟩
    · intro i
      exact Subtype.ext (funext (from_opens i.2))
    · intro O
      apply Subtype.ext
      ext S
      exact from_fixed O.2
  · intro X a b hab
    exact ⟨sier_interior a, sier_obstruction a b hab⟩
  · intro X i h
    refine ⟨?_, germ_unit h, germ_prod h, germ_subobject h⟩
    intro F x g
    induction g using Quotient.inductionOn with
    | _ p => exact ⟨rfl, rfl, rfl⟩
