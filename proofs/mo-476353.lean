import OMAStatements.S_mo_476353
import Mathlib.Tactic.Abel
import Mathlib.Logic.Relation

open OMA.S_mo_476353

namespace OMA.P_mo_476353

abbrev grp {T : TopSpace} (D : DeRhamComplex T) (k : Nat) : AddCommGroup (D.Form k) :=
  letI : Zero (D.Form k) := ⟨D.zero k⟩
  letI : Add (D.Form k) := ⟨D.add k⟩
  letI : Neg (D.Form k) := ⟨D.neg k⟩
  { add_assoc := D.add_assoc k
    zero_add := D.zero_add k
    add_zero := fun a => (D.add_comm k a (D.zero k)).trans (D.zero_add k a)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => (D.add_comm k (D.neg k a) a).trans (D.add_neg_cancel k a)
    add_comm := D.add_comm k }

theorem neg_zero' {T : TopSpace} (D : DeRhamComplex T) (k : Nat) (a : D.Form k) :
    D.add k a (D.neg k (D.zero k)) = a := by
  letI := grp D k
  show a + -0 = a
  abel

theorem key1 {T : TopSpace} (D : DeRhamComplex T) (k : Nat) (a b : D.Form k) :
    D.neg k (D.add k a (D.neg k b)) = D.add k b (D.neg k a) := by
  letI := grp D k
  show -(a + -b) = b + -a
  abel

theorem key2 {T : TopSpace} (D : DeRhamComplex T) (k : Nat) (a b c : D.Form k) :
    D.add k (D.add k a (D.neg k b)) (D.add k b (D.neg k c)) = D.add k a (D.neg k c) := by
  letI := grp D k
  show (a + -b) + (b + -c) = a + -c
  abel

theorem vz {T : TopSpace} (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) :
    VanishesNearNbhd T D N k (D.zero k) :=
  ⟨fun _ => True, ⟨T.isOpen_univ, fun _ _ => trivial⟩, D.vanishes_zero k _⟩

theorem vadd {T : TopSpace} (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) (a b : D.Form k)
    (ha : VanishesNearNbhd T D N k a) (hb : VanishesNearNbhd T D N k b) :
    VanishesNearNbhd T D N k (D.add k a b) := by
  obtain ⟨U, ⟨hU, hNU⟩, hUa⟩ := ha
  obtain ⟨V, ⟨hV, hNV⟩, hVb⟩ := hb
  refine ⟨fun x => U x ∧ V x, ⟨T.isOpen_inter U V hU hV, fun x hx => ⟨hNU x hx, hNV x hx⟩⟩, ?_⟩
  exact D.vanishes_add k a b _ (D.vanishes_mono k a U _ (fun x hx => hx.1) hUa)
    (D.vanishes_mono k b V _ (fun x hx => hx.2) hVb)

theorem vneg {T : TopSpace} (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) (a : D.Form k)
    (ha : VanishesNearNbhd T D N k a) : VanishesNearNbhd T D N k (D.neg k a) := by
  obtain ⟨U, hU, hUa⟩ := ha
  exact ⟨U, hU, D.vanishes_neg k a U hUa⟩

theorem vd {T : TopSpace} (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) (a : D.Form k)
    (ha : VanishesNearNbhd T D N k a) : VanishesNearNbhd T D N (k + 1) (D.d k a) := by
  obtain ⟨U, hU, hUa⟩ := ha
  exact ⟨U, hU, D.vanishes_d k a U hU.1 hUa⟩

theorem equiv {T : TopSpace} (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) :
    Equivalence (GermRel T D N k) := by
  refine ⟨fun a => ?_, fun {a b} h => ?_, fun {a b c} h1 h2 => ?_⟩
  · unfold GermRel; rw [D.add_neg_cancel]; exact vz D N k
  · unfold GermRel at *; rw [← key1]; exact vneg D N k _ h
  · unfold GermRel at *; rw [← key2 D k a b c]; exact vadd D N k _ _ h1 h2

def witD : DeRhamComplex ⟨Bool, fun _ => True, trivial, fun _ _ _ _ => trivial⟩ where
  Form := fun _ => Bool → Int
  zero := fun _ _ => 0
  add := fun _ a b x => a x + b x
  neg := fun _ a x => - a x
  add_assoc := fun _ a b c => funext fun x => Int.add_assoc _ _ _
  add_comm := fun _ a b => funext fun x => Int.add_comm _ _
  zero_add := fun _ a => funext fun x => Int.zero_add _
  add_neg_cancel := fun _ a => funext fun x => Int.add_right_neg _
  d := fun _ _ _ => 0
  d_add := fun _ a b => funext fun x => rfl
  d_neg := fun _ a => funext fun x => rfl
  d_comp := fun _ a => rfl
  VanishesOn := fun _ a U => ∀ x, U x → a x = 0
  vanishes_zero := fun _ U x _ => rfl
  vanishes_add := fun _ a b U ha hb x hx => by
    show a x + b x = 0
    rw [ha x hx, hb x hx]; rfl
  vanishes_neg := fun _ a U ha x hx => by
    show - a x = 0
    rw [ha x hx]; rfl
  vanishes_mono := fun _ a U V hVU ha x hx => ha x (hVU x hx)
  vanishes_d := fun _ a U _ _ x _ => rfl

end OMA.P_mo_476353

open OMA.P_mo_476353 in
theorem OMA.solution : type_of% @OMA.S_mo_476353.main := by
  refine ⟨fun T D N k => ⟨vz D N k, vadd D N k, vneg D N k, vd D N k, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨fun m x => ⟨D.d m x.1, vd D N m x.1 x.2⟩, fun m x => rfl, fun m x => ?_⟩
    exact D.d_comp m x.1
  · refine ⟨Subtype.val_injective, fun c => ?_, fun b => ?_⟩
    · obtain ⟨b, rfl⟩ := Quot.exists_rep c
      exact ⟨b, rfl⟩
    · constructor
      · intro h
        have h2 := (equiv D N k).eqvGen_iff.mp (Quot.eqvGen_exact h)
        unfold GermRel at h2
        rw [neg_zero'] at h2
        exact ⟨⟨b, h2⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        apply Quot.sound
        unfold GermRel
        rw [neg_zero']
        exact x.2
  · refine ⟨fun m => Quot.lift (fun ω => Quot.mk (GermRel T D N (m + 1)) (D.d m ω)) ?_,
      fun m ω => rfl, fun m z => ?_⟩
    · intro a b h
      apply Quot.sound
      unfold GermRel at *
      rw [← D.d_neg, ← D.d_add]
      exact vd D N m _ h
    · obtain ⟨ω, rfl⟩ := Quot.exists_rep z
      show Quot.mk _ (D.d (m + 1) (D.d m ω)) = _
      rw [D.d_comp]
  · refine ⟨_, witD, fun x => x = true, ⟨⟨fun x => if x then 0 else 1, ?_⟩, ?_⟩,
      ⟨fun _ => 1, ?_⟩⟩
    · refine ⟨fun x => x = true, ⟨trivial, fun x hx => hx⟩, ?_⟩
      intro x hx
      subst hx
      rfl
    · intro h
      have := congrFun h false
      exact absurd this (by decide)
    · rintro ⟨U, ⟨_, hNU⟩, hU⟩
      have := hU true (hNU true rfl)
      exact absurd this (by decide)
