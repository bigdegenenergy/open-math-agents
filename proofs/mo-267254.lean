import OMAStatements.S_mo_267254
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.SplitIfs

open OMA.S_mo_267254

namespace OMA.P_mo_267254

section
variable {n : Nat} {A M : Type} [CommRing A] [CommRing M]
  {gA : GradedRing n A} {gM : GradedRing n M} (Φ : GradedHom gA gM)

theorem kernel_of_inj (a : A)
    (h : Quotient.mk (idealSetoid Φ) a = Quotient.mk (idealSetoid Φ) 0) :
    quiverIdeal Φ a := by
  have hr : quiverIdeal Φ (a - 0) := Quotient.exact h
  rwa [sub_zero] at hr

theorem sub_kernel {a b : A} (h : Φ.toFun a = Φ.toFun b) :
    Φ.toFun (a - b) = 0 := by
  have hs : Φ.toFun (a - b) + Φ.toFun b = 0 + Φ.toFun b := by
    rw [← Φ.map_add, sub_add_cancel, zero_add, h]
  exact add_right_cancel hs

theorem piece_iff (χ : Fin n → Nat) :
    PieceInjective Φ χ ↔ ∀ a : A, gA.grade χ a → Φ.toFun a = 0 → quiverIdeal Φ a := by
  constructor
  · intro h a ha hz
    apply kernel_of_inj Φ a
    apply h _ _ ⟨a, ha, rfl⟩ ⟨0, gA.zero_mem χ, rfl⟩
    change Φ.toFun a = Φ.toFun 0
    rw [hz, Φ.map_zero]
  · rintro h _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ he
    change Φ.toFun a = Φ.toFun b at he
    apply Quotient.sound
    refine h (a - b) ?_ (sub_kernel Φ he)
    rw [sub_eq_add_neg]
    exact gA.add_mem χ ha (gA.neg_mem χ hb)

theorem global_iff :
    (∀ q1 q2 : QuiverQuot Φ, inducedMap Φ q1 = inducedMap Φ q2 → q1 = q2) ↔
      ∀ a : A, Φ.toFun a = 0 → quiverIdeal Φ a := by
  constructor
  · intro h a hz
    apply kernel_of_inj Φ a
    apply h
    change Φ.toFun a = Φ.toFun 0
    rw [hz, Φ.map_zero]
  · intro h q1 q2
    refine Quotient.inductionOn₂ q1 q2 (fun a b he => ?_)
    change Φ.toFun a = Φ.toFun b at he
    exact Quotient.sound (h (a - b) (sub_kernel Φ he))
end

def allGrades : GradedRing 1 Int where
  grade := fun _ _ => True
  zero_mem := fun _ => trivial
  add_mem := fun _ {_ _} _ _ => trivial
  neg_mem := fun _ {_} _ => trivial
  mul_mem := fun _ _ {_ _} _ _ => trivial

def pairGrades : GradedRing 1 (Int × Int) where
  grade := fun χ x => χ 0 = 1 → x.2 = 0
  zero_mem := fun _ _ => rfl
  add_mem := fun _ {a b} ha hb h => by
    change _ + _ = (0 : Int)
    rw [ha h, hb h, add_zero]
  neg_mem := fun _ {a} ha h => by
    change -_ = (0 : Int)
    rw [ha h, neg_zero]
  mul_mem := fun χ ψ {a b} ha hb h => by
    change χ 0 + ψ 0 = 1 at h
    change _ * _ = (0 : Int)
    have hd : χ 0 = 1 ∨ ψ 0 = 1 := by omega
    rcases hd with hd | hd
    · rw [ha hd, zero_mul]
    · rw [hb hd, mul_zero]

def projection : GradedHom pairGrades allGrades where
  toFun := Prod.fst
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_grade := fun _ {_} _ => trivial

def identity : GradedHom allGrades allGrades where
  toFun := id
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_grade := fun _ {_} _ => trivial

theorem projection_ideal_zero {x : Int × Int} (h : quiverIdeal projection x) : x = 0 := by
  induction h with
  | zero => rfl
  | gen h =>
    obtain ⟨hfirst, i, j, hij, hj, hg⟩ := h
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    subst i
    subst j
    exact Prod.ext hfirst (hg rfl)
  | add _ _ ha hb => rw [ha, hb, zero_add]
  | mul r _ ha => rw [ha, mul_zero]

end OMA.P_mo_267254

open OMA.P_mo_267254

theorem OMA.solution : type_of% @OMA.S_mo_267254.main := by
  refine ⟨?_, fun n A M _ _ gA gM Φ χ => piece_iff Φ χ,
    fun n A M _ _ gA gM Φ => global_iff Φ, ?_, ?_, ?_⟩
  · intro n i m j him hmj k
    unfold addChar intervalChar
    split_ifs <;> omega
  · intro n A M _ _ gA gM Φ i j hij hj
    have hp := (piece_iff Φ (intervalChar n i j)).2
      (fun a ha hz => IdealGen.gen ⟨hz, i, j, hij, hj, ha⟩)
    refine ⟨hp, ?_⟩
    intro hs y hy
    obtain ⟨a, ha, he⟩ := hs y hy
    refine ⟨Quotient.mk (idealSetoid Φ) a, ⟨a, ha, rfl⟩, he, ?_⟩
    intro q hq hqy
    exact hp _ _ hq ⟨a, ha, rfl⟩ (hqy.trans he.symm)
  · refine ⟨Int × Int, Int, inferInstance, inferInstance, pairGrades, allGrades, projection,
      ⟨(1, 0), fun _ => rfl, by decide⟩, ?_, ?_⟩
    · apply (piece_iff projection _).2
      intro a ha hz
      have he : a = 0 := Prod.ext hz (ha rfl)
      rw [he]
      exact IdealGen.zero
    · intro hp
      have h := (piece_iff projection _).1 hp (0, 1) (by intro h; cases h) rfl
      have hz := congrArg Prod.snd (projection_ideal_zero h)
      exact (by decide : (1 : Int) ≠ 0) hz
  · refine ⟨Int, Int, inferInstance, inferInstance, allGrades, allGrades, identity,
      ⟨1, trivial, by decide⟩, ⟨1, trivial, by decide⟩, ?_⟩
    intro χ
    apply (piece_iff identity χ).2
    intro a _ ha
    change a = 0 at ha
    rw [ha]
    exact IdealGen.zero
