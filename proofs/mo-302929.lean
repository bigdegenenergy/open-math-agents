import OMAStatements.S_mo_302929

open OMA.S_mo_302929

namespace OMA.P_mo_302929

def code (a : Fin 10) : Nat := [0, 1, 2, 4, 8, 5, 6, 9, 10, 15].getD a.val 0

def dec (m : Nat) : Fin 10 :=
  if m = 0 then 0 else if m = 1 then 1 else if m = 2 then 2 else if m = 4 then 3
  else if m = 8 then 4 else if m = 5 then 5 else if m = 6 then 6 else if m = 9 then 7
  else if m = 10 then 8 else 9

def leb (a b : Fin 10) : Bool := Nat.land (code a) (code b) == code a

def sup' (a b : Fin 10) : Fin 10 := dec (Nat.lor (code a) (code b))

def inf' (a b : Fin 10) : Fin 10 := dec (Nat.land (code a) (code b))

def isAtom (j : Fin 10) : Bool := decide (1 ≤ j.val) && decide (j.val ≤ 4)

def isEdge (j : Fin 10) : Bool := decide (5 ≤ j.val) && decide (j.val ≤ 8)

theorem leR : ∀ a : Fin 10, leb a a = true := by decide

set_option maxRecDepth 100000 in
theorem leT : ∀ a b c : Fin 10, leb a b = true → leb b c = true → leb a c = true := by decide

theorem leA : ∀ a b : Fin 10, leb a b = true → leb b a = true → a = b := by decide

theorem sL : ∀ a b : Fin 10, leb a (sup' a b) = true := by decide

theorem sR : ∀ a b : Fin 10, leb b (sup' a b) = true := by decide

set_option maxRecDepth 100000 in
theorem sLe : ∀ a b c : Fin 10, leb a c = true → leb b c = true → leb (sup' a b) c = true := by
  decide

theorem iL : ∀ a b : Fin 10, leb (inf' a b) a = true := by decide

theorem iR : ∀ a b : Fin 10, leb (inf' a b) b = true := by decide

set_option maxRecDepth 100000 in
theorem iLe : ∀ a b c : Fin 10, leb a b = true → leb a c = true → leb a (inf' b c) = true := by
  decide

set_option maxRecDepth 100000 in
theorem SI' : ∀ j : Fin 10,
    (¬ (∀ b : Fin 10, leb b j = true → leb j b = true) ∧
      ∀ b c : Fin 10, sup' b c = j → b = j ∨ c = j) → isAtom j = true := by decide

set_option maxRecDepth 100000 in
theorem MI' : ∀ j : Fin 10,
    (¬ (∀ b : Fin 10, leb j b = true → leb b j = true) ∧
      ∀ b c : Fin 10, inf' b c = j → b = j ∨ c = j) → isEdge j = true := by decide

def forces (a b c : Fin 10) : Prop :=
  ∀ x : Fin 10, leb a x = true → leb b x = true → leb c x = true

instance (a b c : Fin 10) : Decidable (forces a b c) := by
  unfold forces
  infer_instance

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem A' : ∀ a b c : Fin 10, isAtom a = true → isAtom b = true → isAtom c = true →
    a ≠ b → a ≠ c → b ≠ c → forces a b c ∨ forces a c b ∨ forces b c a := by decide

theorem A (a b c : Fin 10) (ha : isAtom a = true) (hb : isAtom b = true) (hc : isAtom c = true)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ x : Fin 10, leb a x = true → leb b x = true → leb c x = true) ∨
    (∀ x : Fin 10, leb a x = true → leb c x = true → leb b x = true) ∨
    (∀ x : Fin 10, leb b x = true → leb c x = true → leb a x = true) :=
  A' a b c ha hb hc hab hac hbc

theorem cardAtom : Nat.card {j : Fin 10 // isAtom j = true} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem cardEdge : Nat.card {j : Fin 10 // isEdge j = true} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

def L : Type := Fin 10

instance : DecidableEq L := inferInstanceAs (DecidableEq (Fin 10))

instance : Fintype L := inferInstanceAs (Fintype (Fin 10))

instance : Nonempty L := ⟨(0 : Fin 10)⟩

instance : Lattice L where
  le a b := leb a b = true
  le_refl := leR
  le_trans := leT
  le_antisymm := leA
  sup := sup'
  le_sup_left := sL
  le_sup_right := sR
  sup_le := sLe
  inf := inf'
  inf_le_left := iL
  inf_le_right := iR
  le_inf := iLe

theorem SI (j : L) (h : SupIrred j) : isAtom j = true := SI' j h

theorem MI (j : L) (h : InfIrred j) : isEdge j = true := MI' j h

theorem vc : VCAtMost L 2 := by
  intro s hs
  by_contra hlt
  have h3 : 2 < s.card := by omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h3
  obtain ⟨hirr, hsh⟩ := hs
  have key := A a b c (SI a (hirr a ha)) (SI b (hirr b hb)) (SI c (hirr c hc)) hab hac hbc
  rcases key with k | k | k
  · obtain ⟨x, hx⟩ := hsh {a, b} (by simp [Finset.insert_subset_iff, ha, hb])
    have h1 : c ≤ x := k x ((hx a ha).mpr (by simp)) ((hx b hb).mpr (by simp))
    have h2 := (hx c hc).mp h1
    rw [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h | h
    · exact hac h.symm
    · exact hbc h.symm
  · obtain ⟨x, hx⟩ := hsh {a, c} (by simp [Finset.insert_subset_iff, ha, hc])
    have h1 : b ≤ x := k x ((hx a ha).mpr (by simp)) ((hx c hc).mpr (by simp))
    have h2 := (hx b hb).mp h1
    rw [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h | h
    · exact hab h.symm
    · exact hbc h
  · obtain ⟨x, hx⟩ := hsh {b, c} (by simp [Finset.insert_subset_iff, hb, hc])
    have h1 : a ≤ x := k x ((hx b hb).mpr (by simp)) ((hx c hc).mpr (by simp))
    have h2 := (hx a ha).mp h1
    rw [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h | h
    · exact hab h
    · exact hac h

theorem jc : JoinCount L ≤ 2 * 2 := by
  show Nat.card {j : L // SupIrred j} ≤ 4
  have h := Nat.card_le_card_of_injective
    (α := {j : L // SupIrred j}) (β := {j : Fin 10 // isAtom j = true})
    (fun j => ⟨j.1, SI j.1 j.2⟩) (fun a b h => Subtype.ext (Subtype.mk.inj h))
  rw [cardAtom] at h
  exact h

theorem mc : MeetCount L ≤ 2 * 2 := by
  show Nat.card {j : L // InfIrred j} ≤ 4
  have h := Nat.card_le_card_of_injective
    (α := {j : L // InfIrred j}) (β := {j : Fin 10 // isEdge j = true})
    (fun j => ⟨j.1, MI j.1 j.2⟩) (fun a b h => Subtype.ext (Subtype.mk.inj h))
  rw [cardEdge] at h
  exact h

theorem cardL : Nat.card L = 10 := by
  show Nat.card (Fin 10) = 10
  simp

theorem cardG : Nat.card (Grid 2 2) = 9 := by
  simp [Nat.card_eq_fintype_card]

end OMA.P_mo_302929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302929.main) := by
  intro h
  obtain ⟨-, h2⟩ := h 2 2 (by norm_num) (by norm_num)
  have h3 := h2 OMA.P_mo_302929.L
    ⟨OMA.P_mo_302929.vc, OMA.P_mo_302929.jc, OMA.P_mo_302929.mc⟩
  rw [OMA.P_mo_302929.cardL, OMA.P_mo_302929.cardG] at h3
  omega
