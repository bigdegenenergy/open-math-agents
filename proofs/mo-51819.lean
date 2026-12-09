import OMAStatements.S_mo_51819
import Mathlib

open OMA.S_mo_51819

namespace OMA.P_mo_51819

lemma le_join_eq {α : Type} (L : ClassicLattice α) (a b : α) :
    L.le a b ↔ L.join a b = b := by
  unfold ClassicLattice.le
  constructor
  · intro h
    calc
      L.join a b = L.join b (L.meet b a) := by rw [L.meet_comm b a, h, L.join_comm]
      _ = b := L.join_absorb_meet b a
  · intro h
    rw [← h]
    exact L.meet_absorb_join a b

def asLattice {α : Type} (L : ClassicLattice α) : Lattice α where
  le := L.le
  lt := L.lt
  le_refl := L.meet_idem
  le_trans := by
    intro a b c hab hbc
    change L.meet a b = a at hab
    change L.meet b c = b at hbc
    change L.meet a c = a
    rw [← hab, L.meet_assoc, hbc, hab]
  le_antisymm := by
    intro a b hab hba
    change L.meet a b = a at hab
    change L.meet b a = b at hba
    rw [L.meet_comm] at hba
    exact hab.symm.trans hba
  lt_iff_le_not_ge := by
    intro a b
    change (L.le a b ∧ a ≠ b) ↔ (L.le a b ∧ ¬ L.le b a)
    constructor
    · rintro ⟨h, hn⟩
      refine ⟨h, fun h' => hn ?_⟩
      exact h.symm.trans ((L.meet_comm a b).trans h')
    · rintro ⟨h, hn⟩
      refine ⟨h, fun he => hn ?_⟩
      rw [he]
      exact L.meet_idem b
  sup := L.join
  le_sup_left := L.meet_absorb_join
  le_sup_right := fun a b => by
    change L.meet b (L.join a b) = b
    rw [L.join_comm]
    exact L.meet_absorb_join b a
  sup_le := by
    intro a b c ha hb
    apply (le_join_eq L _ _).2
    rw [L.join_assoc, (le_join_eq L _ _).1 hb, (le_join_eq L _ _).1 ha]
  inf := L.meet
  inf_le_left := fun a b => by
    change L.meet (L.meet a b) a = L.meet a b
    rw [L.meet_comm (L.meet a b) a, ← L.meet_assoc, L.meet_idem]
  inf_le_right := fun a b => by
    change L.meet (L.meet a b) b = L.meet a b
    rw [L.meet_assoc, L.meet_idem]
  le_inf := fun a b c hab hac => by
    change L.meet a (L.meet b c) = a
    rw [← L.meet_assoc, show L.meet a b = a from hab, show L.meet a c = a from hac]

lemma joinAdj {α : Type} (L : ClassicLattice α) :
    L.HasJoinAdjoint ↔ ∀ a b : α, a = b := by
  letI := asLattice L
  constructor
  · rintro ⟨d, hd⟩ a b
    apply le_antisymm
    · have h : d a b ⊔ a ≤ b := (hd (d a b) a b).2 (L.meet_idem _)
      exact le_sup_right.trans h
    · have h : d b a ⊔ b ≤ a := (hd (d b a) b a).2 (L.meet_idem _)
      exact le_sup_right.trans h
  · intro h
    exact ⟨fun a _ => a, fun x y z => ⟨fun _ => h _ _, fun _ => h _ _⟩⟩

lemma strictAdj {α : Type} [Finite α] (L : ClassicLattice α) :
    L.HasStrictJoinAdjoint ↔ L.IsLinear := by
  classical
  letI := asLattice L
  change (∃ d : α → α → α, ∀ x y z, x ⊔ y < z ↔ x < d y z) ↔
    (∀ a b : α, a ≤ b ∨ b ≤ a)
  constructor
  · rintro ⟨d, hd⟩
    by_contra hn
    push_neg at hn
    obtain ⟨a, b, hab, hba⟩ := hn
    let S : Set α := {z | ∃ p q, ¬ p ≤ q ∧ ¬ q ≤ p ∧ p ⊔ q = z}
    obtain ⟨z, hz, hzmax⟩ := S.toFinite.exists_maximal ⟨a ⊔ b, a, b, hab, hba, rfl⟩
    obtain ⟨p, q, hpq, hqp, rfl⟩ := hz
    have hp : p < p ⊔ q := lt_of_le_not_ge le_sup_left (fun h => hqp (le_sup_right.trans h))
    let T : Set α := {x | x < p ⊔ q}
    obtain ⟨y, hpy, hy, hymax⟩ := T.toFinite.exists_le_maximal (show p ∈ T from hp)
    change y < p ⊔ q at hy
    have hyq : y ⊔ q = p ⊔ q :=
      le_antisymm (sup_le hy.le le_sup_right) (sup_le (hpy.trans le_sup_left) le_sup_right)
    let w := d y (p ⊔ q)
    have hyw : y < w := (hd y y (p ⊔ q)).1 (by simpa only [sup_idem] using hy)
    have hwz : ¬ w ≤ p ⊔ q := by
      intro h
      rcases lt_or_eq_of_le h with hlt | he
      · exact (not_le_of_gt hyw) (hymax (show w ∈ T from hlt) hyw.le)
      · have hq : q < p ⊔ q := lt_of_le_not_ge le_sup_right (fun h => hpq (le_sup_left.trans h))
        have hc := (hd q y (p ⊔ q)).2 (show q < w from he ▸ hq)
        rw [sup_comm, hyq] at hc
        exact lt_irrefl _ hc
    have hzw : ¬ p ⊔ q ≤ w := by
      intro h
      have hlt : p ⊔ q < w := lt_of_le_not_ge h hwz
      have hc := (hd (p ⊔ q) y (p ⊔ q)).2 hlt
      exact (not_le_of_gt hc) le_sup_left
    have hs : (p ⊔ q) ⊔ w ∈ S := ⟨_, _, hzw, hwz, rfl⟩
    exact hwz (le_sup_right.trans (hzmax hs le_sup_left))
  · intro h
    have hb : ∀ z : α, ∃ m : α, ∀ x : α, m ≤ x := by
      intro z
      obtain ⟨m, _, hm⟩ := (Set.univ : Set α).toFinite.exists_minimal ⟨z, trivial⟩
      exact ⟨m, fun x => (h m x).elim id (fun hx => hm trivial hx)⟩
    choose m hm using hb
    refine ⟨fun y z => if y < z then z else m z, ?_⟩
    intro x y z
    change x ⊔ y < z ↔ x < (if y < z then z else m z)
    by_cases hy : y < z
    · rw [if_pos hy]
      constructor
      · exact fun ht => lt_of_le_of_lt le_sup_left ht
      · intro hx
        rcases h x y with hxy | hyx
        · rwa [sup_eq_right.mpr hxy]
        · rwa [sup_eq_left.mpr hyx]
    · rw [if_neg hy]
      exact ⟨fun ht => (hy (lt_of_le_of_lt le_sup_right ht)).elim,
        fun ht => (not_le_of_gt ht (hm z x)).elim⟩

lemma meetAdj {α : Type} (L : ClassicLattice α) :
    L.HasMeetAdjoint → L.IsDistributive := by
  letI := asLattice L
  rintro ⟨d, hd⟩ a b c
  have gc : GaloisConnection (fun x : α => a ⊓ x) (d a) := by
    intro x z
    change a ⊓ x ≤ z ↔ x ≤ d a z
    rw [inf_comm]
    exact hd x a z
  exact gc.l_sup

def chain : ClassicLattice (Fin 2) where
  join := max
  meet := min
  join_comm := by decide
  join_assoc := by decide
  join_idem := by decide
  meet_comm := by decide
  meet_assoc := by decide
  meet_idem := by decide
  join_absorb_meet := by decide
  meet_absorb_join := by decide

def diamond : ClassicLattice (Fin 5) where
  join a b := if a = 0 then b else if b = 0 then a else if a = b then a else 4
  meet a b := if a = 4 then b else if b = 4 then a else if a = b then a else 0
  join_comm := by decide
  join_assoc := by decide
  join_idem := by decide
  meet_comm := by decide
  meet_assoc := by decide
  meet_idem := by decide
  join_absorb_meet := by decide
  meet_absorb_join := by decide

end OMA.P_mo_51819

open OMA.P_mo_51819

theorem OMA.solution : type_of% @OMA.S_mo_51819.main := by
  refine ⟨fun _ L => joinAdj L, fun _ L => strictAdj L,
    ⟨chain, (strictAdj chain).2 ?_⟩, fun _ L => meetAdj L, ⟨5, diamond, ?_⟩,
    ⟨chain, ?_⟩⟩
  · unfold ClassicLattice.IsLinear ClassicLattice.le
    decide
  · intro h
    have he := meetAdj diamond h 1 2 3
    exact (by decide : diamond.meet 1 (diamond.join 2 3) ≠
      diamond.join (diamond.meet 1 2) (diamond.meet 1 3)) he
  · refine ⟨fun y z => if y ≤ z then 1 else z, ?_⟩
    unfold ClassicLattice.le
    decide
