import OMAStatements.S_mo_254043
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_254043

namespace OMA.P_mo_254043

instance groupOf (G : AbGroup) : AddCommGroup G.Carrier := by
  letI : Add G.Carrier := ⟨G.add⟩
  letI : Zero G.Carrier := ⟨G.zero⟩
  letI : Neg G.Carrier := ⟨G.neg⟩
  exact { AddGroup.ofLeftAxioms G.add_assoc G.zero_add
      (fun a => (G.add_comm _ _).trans (G.add_neg a)) with add_comm := G.add_comm }

def subgroupOf {G : AbGroup} (D : OMA.S_mo_254043.Subgroup G) : AddSubgroup G.Carrier :=
  { carrier := D.mem, zero_mem' := D.zero_mem, add_mem' := D.add_mem, neg_mem' := D.neg_mem }

def congruence {A : Type} [AddCommGroup A] (H : AddSubgroup A) : AddCon A where
  r x y := x - y ∈ H
  iseqv := ⟨fun x => by simpa using H.zero_mem,
    fun {x y} h => by simpa only [neg_sub] using H.neg_mem h,
    fun {x y z} h k => by simpa only [sub_add_sub_cancel] using H.add_mem h k⟩
  add' := by
    intro a b c d h k
    change a + c - (b + d) ∈ H
    rw [add_sub_add_comm]
    exact H.add_mem h k

theorem class_eq {A : Type} [AddCommGroup A] (H : AddSubgroup A) (x y : A) :
    Quot.mk (fun a b => a - b ∈ H) x = Quot.mk _ y ↔ x - y ∈ H :=
  Quotient.eq (r := (congruence H).toSetoid)

variable {S : AdelicSystem} {D E : OMA.S_mo_254043.Subgroup S.A}

abbrev stepSub (D E : OMA.S_mo_254043.Subgroup S.A) :=
  (subgroupOf D).comap (subgroupOf E).subtype

instance h0Group : AddCommGroup (H0 S D) :=
  inferInstanceAs (AddCommGroup ↥(subgroupOf S.K ⊓ subgroupOf D))

instance stepGroup : AddCommGroup (DivQuot S D E) :=
  (congruence (stepSub D E)).addCommGroup

instance h1Group : AddCommGroup (H1 S D) :=
  (congruence (subgroupOf (sumSubgroup S.K D))).addCommGroup

variable (h : ∀ x, D.mem x → E.mem x)

def firstHom : H0 S D →+ H0 S E := ⟨⟨mapH0 h, rfl⟩, fun _ _ => rfl⟩
def secondHom : H0 S E →+ DivQuot S D E := ⟨⟨mapH0ToQuot D E, rfl⟩, fun _ _ => rfl⟩
def thirdHom : DivQuot S D E →+ H1 S D where
  toFun := connectingMap D E
  map_zero' := rfl
  map_add' := by rintro ⟨a⟩ ⟨b⟩; rfl

def fourthHom : H1 S D →+ H1 S E where
  toFun := mapH1 h
  map_zero' := rfl
  map_add' := by rintro ⟨a⟩ ⟨b⟩; rfl

theorem first_inj : Function.Injective (mapH0 (S := S) h) :=
  fun _ _ he => Subtype.ext (congrArg (fun z : H0 S E => z.val) he)

theorem second_exact (x : H0 S E) :
    mapH0ToQuot D E x = 0 ↔ ∃ y : H0 S D, mapH0 h y = x := by
  change Quot.mk (fun a b : ↥(subgroupOf E) => a - b ∈ stepSub D E)
    ⟨x.val, x.property.2⟩ = Quot.mk _ 0 ↔ _
  rw [class_eq (stepSub D E), sub_zero]
  exact ⟨fun hx => ⟨⟨x.val, x.property.1, hx⟩, Subtype.ext rfl⟩,
    fun ⟨y, he⟩ => by
      change D.mem x.val
      have hv : y.val = x.val := congrArg (fun z : H0 S E => z.val) he
      rw [← hv]
      exact y.property.2⟩

theorem third_exact (h : ∀ x, D.mem x → E.mem x) (q : DivQuot S D E) :
    connectingMap D E q = 0 ↔ ∃ x : H0 S E, mapH0ToQuot D E x = q := by
  induction q using Quot.ind with
  | mk a =>
    change Quot.mk (fun x y : S.A.Carrier => x - y ∈ subgroupOf (sumSubgroup S.K D))
      a.val = Quot.mk _ 0 ↔ _
    rw [class_eq (subgroupOf (sumSubgroup S.K D)), sub_zero]
    constructor
    · rintro ⟨k, d, hk, hd, he⟩
      change a.val = k + d at he
      have hd' : d ∈ subgroupOf E := h d hd
      have hk' : k - a.val = -d := by rw [he]; abel
      have hke : k ∈ subgroupOf E := by
        have he' : k = a.val - d := by rw [he]; abel
        rw [he']
        exact (subgroupOf E).sub_mem a.property hd'
      exact ⟨⟨k, hk, hke⟩, Quot.sound (show D.mem (k - a.val) by rw [hk']; exact D.neg_mem hd)⟩
    · rintro ⟨x, he⟩
      have hx := (class_eq (stepSub D E) ⟨x.val, x.property.2⟩ a).mp he
      change D.mem (x.val - a.val) at hx
      refine ⟨x.val, a.val - x.val, x.property.1, ?_, by change a.val = x.val + (a.val - x.val); abel⟩
      change a.val - x.val ∈ subgroupOf D
      simpa only [neg_sub] using (subgroupOf D).neg_mem hx

theorem fourth_exact (c : H1 S D) :
    mapH1 h c = 0 ↔ ∃ q : DivQuot S D E, connectingMap D E q = c := by
  induction c using Quot.ind with
  | mk a =>
    change Quot.mk (fun x y : S.A.Carrier => x - y ∈ subgroupOf (sumSubgroup S.K E))
      a = Quot.mk _ 0 ↔ _
    rw [class_eq (subgroupOf (sumSubgroup S.K E)), sub_zero]
    constructor
    · rintro ⟨k, d, hk, hd, he⟩
      refine ⟨Quot.mk _ ⟨d, hd⟩, Quot.sound ⟨-k, 0, S.K.neg_mem hk, D.zero_mem, ?_⟩⟩
      change d - a = -k + 0
      change a = k + d at he
      rw [he]
      abel
    · rintro ⟨q, hq⟩
      induction q using Quot.ind with
      | mk d =>
        rcases (class_eq (subgroupOf (sumSubgroup S.K D)) d.val a).mp hq with ⟨k, b, hk, hb, he⟩
        refine ⟨-k, d.val - b, S.K.neg_mem hk, (subgroupOf E).sub_mem d.property (h b hb), ?_⟩
        change d.val - a = k + b at he
        have hh := congrArg (fun z => d.val - z) he
        calc a = d.val - (d.val - a) := by abel
          _ = d.val - (k + b) := hh
          _ = -k + (d.val - b) := by abel

theorem fourth_surj : Function.Surjective (mapH1 (S := S) h) := by
  rintro ⟨a⟩
  exact ⟨Quot.mk _ a, rfl⟩

theorem card_hom {A B : Type} [AddGroup A] [AddGroup B] (f : A →+ B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

theorem has_card {A : Type} {n : Nat} (w : HasCard A n) : Nat.card A = n := by
  rcases w with ⟨f, g, hf, hg⟩
  exact Nat.card_eq_of_equiv_fin ⟨f, g, hf, hg⟩

theorem card_witness {A : Type} {n : Nat} (hc : Nat.card A = n) (hn : 0 < n) :
    HasCard A n := by
  haveI := (Nat.card_pos_iff.mp (hc ▸ hn)).2
  letI := Fintype.ofFinite A
  let e := Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α := A)).symm.trans hc)
  exact ⟨e, e.symm, e.left_inv, e.right_inv⟩

theorem card_law (h : ∀ x, D.mem x → E.mem x) :
    Nat.card (H0 S E) * Nat.card (H1 S D) =
      Nat.card (H0 S D) * Nat.card (DivQuot S D E) * Nat.card (H1 S E) := by
  have e₁ : (firstHom h).range = (secondHom (S := S) (D := D) (E := E)).ker :=
    AddSubgroup.ext fun x => (second_exact h x).symm
  have e₂ : (secondHom (S := S) (D := D) (E := E)).range = (thirdHom (S := S) (D := D) (E := E)).ker :=
    AddSubgroup.ext fun q => (third_exact h q).symm
  have e₃ : (thirdHom (S := S) (D := D) (E := E)).range = (fourthHom h).ker :=
    AddSubgroup.ext fun c => (fourth_exact h c).symm
  have a := Nat.card_congr (Equiv.ofInjective (mapH0 h) (first_inj h))
  change Nat.card (H0 S D) = Nat.card (firstHom h).range at a
  have b := card_hom (secondHom (S := S) (D := D) (E := E))
  have c := card_hom (thirdHom (S := S) (D := D) (E := E))
  have d := card_hom (fourthHom h)
  rw [AddMonoidHom.range_eq_top.mpr (fourth_surj h), AddSubgroup.card_top] at d
  rw [← e₁, ← a, e₂] at b
  rw [e₃] at c
  rw [b, c, d]
  ac_rfl

theorem example_system :
    ∃ (S : AdelicSystem) (D E : OMA.S_mo_254043.Subgroup S.A),
      (∀ x, D.mem x → E.mem x) ∧ HasCard (H1 S D) 2 ∧ HasCard (H1 S E) 1 := by
  let G : AbGroup := ⟨ZMod 2, 0, (· + ·), Neg.neg, add_comm, add_assoc, zero_add, add_neg_cancel⟩
  let L : OMA.S_mo_254043.Subgroup G :=
    ⟨fun x => x = G.zero, rfl, by rintro _ _ rfl rfl; exact G.zero_add _, by
      rintro _ rfl
      change -(0 : ZMod 2) = 0
      exact neg_zero⟩
  let U : OMA.S_mo_254043.Subgroup G := ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩
  let S : AdelicSystem := ⟨G, L⟩
  refine ⟨S, L, U, fun _ _ => trivial, ?_, ?_⟩
  · have rel : ∀ a b, cosetRel G (sumSubgroup L L) a b → a = b := by
      rintro a b ⟨k, d, hk, hd, he⟩
      change k = G.zero at hk
      change d = G.zero at hd
      rw [hk, hd, G.zero_add] at he
      change (a : ZMod 2) + -b = 0 at he
      exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using he)
    let e : H1 S L ≃ ZMod 2 :=
      ⟨Quot.lift id rel, Quot.mk _, by intro q; induction q using Quot.ind; rfl, fun _ => rfl⟩
    apply card_witness _ (by decide)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  · apply card_witness _ (by decide)
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨Quot.mk _ G.zero, ?_⟩
    rintro ⟨a⟩
    exact Quot.sound ⟨G.zero, _, rfl, trivial, (G.zero_add _).symm⟩

end OMA.P_mo_254043

open OMA.P_mo_254043

theorem OMA.solution : type_of% @OMA.S_mo_254043.main := by
  refine ⟨?_, ?_, example_system⟩
  · intro S D E h
    exact ⟨first_inj h, second_exact h, third_exact h, fourth_exact h, fourth_surj h⟩
  · intro S D E h a b c d e ha hb hc hd he
    simpa only [has_card ha, has_card hb, has_card hc, has_card hd, has_card he] using card_law h
