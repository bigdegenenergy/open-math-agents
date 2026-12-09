import OMAStatements.S_mo_429520

open OMA.S_mo_429520
open NumberField

namespace OMA.P_mo_429520

lemma field_eq : fieldS ℤ ℚ ∅ = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  apply sSup_le
  intro L hL
  change admissible ℤ ℚ ∅ L at hL
  letI : FiniteDimensional ℚ L := hL.1
  letI : NumberField L := ⟨⟩
  have h : Module.finrank ℚ L = 1 := by
    by_contra hn
    obtain ⟨p, hp, hr⟩ := NumberField.exists_not_isUnramifiedIn
      (K := L) (𝒪 := integralClosure ℤ L) hn
    have hprime := Nat.prime_iff_prime_int.mp hp
    exact hr (@hL.2 (Ring.toIntAlgebra L) (fun x => by simp)
      (Ideal.span {(p : ℤ)}) (by simpa using hprime.ne_zero)
      ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime) (by simp))
  exact (IntermediateField.finrank_eq_one_iff.mp h).le

lemma group_sub : Subsingleton (GroupS ℤ ℚ ∅) := by
  change Subsingleton (fieldS ℤ ℚ ∅ ≃ₐ[ℚ] fieldS ℤ ℚ ∅)
  rw [field_eq]
  constructor
  intro f g
  apply AlgEquiv.ext
  intro x
  obtain ⟨a, rfl⟩ := (IntermediateField.botEquiv ℚ ℂ).symm.surjective x
  rw [IntermediateField.botEquiv_symm]
  exact (f.commutes a).trans (g.commutes a).symm

lemma quot_sub {α : Type*} [Subsingleton α] (r : α → α → Prop) :
    Subsingleton (Quot r) := by
  constructor
  intro a b
  induction a using Quot.ind with
  | mk a =>
    induction b using Quot.ind with
    | mk b => rw [Subsingleton.elim a b]

end OMA.P_mo_429520

open OMA.P_mo_429520

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429520.main) := by
  classical
  intro h
  let G := GroupS ℤ ℚ ∅
  let M := ZMod 2
  let ρ : G →* Module.End ℤ M := 1
  haveI : Subsingleton G := group_sub
  have hρ (g : G) (m : M) : ρ g m = m := by rfl
  let e : InfinitePlace ℚ → (fieldS ℤ ℚ ∅ →+* ℂ) :=
    fun _ => (fieldS ℤ ℚ ∅).val.toRingHom
  have he (v : InfinitePlace ℚ) :
      InfinitePlace.mk ((e v).comp (algebraMap ℚ (fieldS ℤ ℚ ∅))) = v :=
    Subsingleton.elim _ _
  haveI : Subsingleton (ZOne ρ) := by
    constructor
    intro a b
    apply Subtype.ext
    funext g
    rw [Subsingleton.elim g 1, a.property.2.1, b.property.2.1]
  haveI : Subsingleton (ZTwo ρ) := by
    constructor
    intro a b
    apply Subtype.ext
    funext g
    rcases g with ⟨x,y⟩
    rw [Subsingleton.elim x 1, a.property.2.1, b.property.2.1]
  haveI : Nonempty (ZOne ρ) :=
    ⟨⟨fun _ => 0, continuous_const, rfl, fun _ _ => by simp [hρ]⟩⟩
  haveI : Nonempty (ZTwo ρ) :=
    ⟨⟨fun _ => 0, continuous_const, fun _ => rfl, fun _ => rfl,
      fun _ _ _ => by simp [hρ]⟩⟩
  haveI : Subsingleton (HOne ρ) := quot_sub _
  haveI : Subsingleton (HTwo ρ) := quot_sub _
  haveI : Nonempty (HOne ρ) := ⟨Quot.mk _ (Classical.choice inferInstance : ZOne ρ)⟩
  haveI : Nonempty (HTwo ρ) := ⟨Quot.mk _ (Classical.choice inferInstance : ZTwo ρ)⟩
  let iEquiv : Inv ρ ≃ M := Equiv.subtypeUnivEquiv (fun m g => hρ g m)
  let lEquiv (v : InfinitePlace ℚ) : LocalInv ρ (e v) ≃ M :=
    Equiv.subtypeUnivEquiv (fun m g _ => hρ g m)
  haveI : Finite (Inv ρ) := Finite.of_injective iEquiv iEquiv.injective
  have hi : Nat.card (Inv ρ) = 2 := (Nat.card_congr iEquiv).trans (Nat.card_zmod 2)
  have hl (v : InfinitePlace ℚ) : Nat.card (LocalInv ρ (e v)) = 2 :=
    (Nat.card_congr (lEquiv v)).trans (Nat.card_zmod 2)
  have hh := h ℚ ℤ ∅ (by simp) M ρ
    (fun m => by convert continuous_const (y := m) using 1; funext g; exact hρ g m)
    e he inferInstance inferInstance inferInstance
  rw [hi, Nat.card_unique (α := HTwo ρ), Nat.card_unique (α := HOne ρ),
    show Nat.card M = 2 from Nat.card_zmod 2,
    Module.finrank_self] at hh
  simp [hl] at hh
