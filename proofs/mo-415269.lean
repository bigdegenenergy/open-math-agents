import OMAStatements.S_mo_415269
import Mathlib.LinearAlgebra.Dual.Basis

open OMA.S_mo_415269
open scoped BigOperators

namespace OMA.P_mo_415269

variable {G : Type} [Group G] (H : Subgroup G)

def translate (g : G) : Equiv.Perm (Quotient (rightCosetSetoid G H)) where
  toFun := Quotient.lift (fun x => Quotient.mk _ (x * g)) (by
    intro x y h
    obtain ⟨a, ha⟩ := h
    exact Quotient.sound ⟨a, by rw [← mul_assoc, ha]⟩)
  invFun := Quotient.lift (fun x => Quotient.mk _ (x * g⁻¹)) (by
    intro x y h
    obtain ⟨a, ha⟩ := h
    exact Quotient.sound ⟨a, by rw [← mul_assoc, ha]⟩)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk _ (x * g * g⁻¹) = Quotient.mk _ x
      rw [mul_assoc, mul_inv_cancel, mul_one]
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk _ (x * g⁻¹ * g) = Quotient.mk _ x
      rw [mul_assoc, inv_mul_cancel, mul_one]

end OMA.P_mo_415269

open OMA.P_mo_415269

theorem OMA.solution : type_of% @OMA.S_mo_415269.main := by
  classical
  intro G _ H _ k _ χ hquad
  let Q := Quotient (rightCosetSetoid G H)
  let V := IndRep G H k χ
  let cls : G → Q := Quotient.mk _
  let rep : Q → G := Quotient.out
  have hrep (q : Q) : cls (rep q) = q := Quotient.out_eq q
  have hcls (h : H) (x : G) : cls ((h : G) * x) = cls x :=
    (Quotient.sound (s := rightCosetSetoid G H) ⟨h, rfl⟩).symm
  have hex (x : G) : ∃ d : H, (d : G) * rep (cls x) = x :=
    Quotient.exact (hrep (cls x))
  choose d hd using hex
  let ev : V →ₗ[k] (Q → k) :=
    { toFun := fun f q => f.1 (rep q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Bijective ev := by
    constructor
    · intro f₁ f₂ hf
      apply Subtype.ext
      funext x
      have hh := congrFun hf (cls x)
      change f₁.1 (rep (cls x)) = f₂.1 (rep (cls x)) at hh
      have hval (f : V) : f.1 x = χ (d x) * f.1 (rep (cls x)) :=
        (congrArg f.1 (hd x).symm).trans (f.2 (d x) (rep (cls x)))
      rw [hval f₁, hval f₂, hh]
    · intro u
      refine ⟨⟨fun x => χ (d x) * u (cls x), ?_⟩, ?_⟩
      · intro h x
        change χ (d ((h : G) * x)) * u (cls ((h : G) * x)) =
          χ h * (χ (d x) * u (cls x))
        have hc := hcls h x
        have hmul : d ((h : G) * x) = h * d x := by
          apply Subtype.ext
          apply mul_right_cancel (b := rep (cls x))
          have hh := hd ((h : G) * x)
          rw [hc] at hh
          rw [hh, Subgroup.coe_mul, mul_assoc, hd]
        rw [hc, hmul, map_mul, mul_assoc]
      · funext q
        change χ (d (rep q)) * u (cls (rep q)) = u q
        have hh := hd (rep q)
        rw [hrep] at hh
        have hone : d (rep q) = 1 := by
          apply Subtype.ext
          apply mul_right_cancel (b := rep q)
          simpa using hh
        rw [hrep, hone, map_one, one_mul]
  let e₀ := LinearEquiv.ofBijective ev hev
  let b := Module.Basis.ofEquivFun e₀
  have hb (f : V) (q : Q) : b.repr f q = f.1 (rep q) :=
    Module.Basis.ofEquivFun_repr_apply e₀ f q
  have hsum (f₁ f₂ : V) :
      b.toDualEquiv f₁ f₂ = ∑ q : Q, f₁.1 (rep q) * f₂.1 (rep q) := by
    rw [Module.Basis.toDualEquiv_apply]
    calc
      b.toDual f₁ f₂ = b.toDual f₁ (∑ q : Q, b.repr f₂ q • b q) :=
        congrArg (b.toDual f₁) (b.sum_repr f₂).symm
      _ = ∑ q : Q, f₁.1 (rep q) * f₂.1 (rep q) := by
        simp_rw [map_sum, map_smul, Module.Basis.toDual_apply_left, hb, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨b.toDualEquiv, ?_⟩
  intro g f₁ f₂
  rw [hsum, hsum]
  let F : Q → k := Quotient.lift
    (fun x => f₁.1 x * f₂.1 (x * g⁻¹)) (by
      intro x y h
      obtain ⟨a, ha⟩ := h
      rw [← ha, mul_assoc, f₁.2 a x, f₂.2 a (x * g⁻¹)]
      rw [mul_mul_mul_comm, hquad, one_mul])
  calc
    (∑ q : Q, (rightAct g f₁).1 (rep q) * f₂.1 (rep q)) =
        ∑ q : Q, F (translate H g q) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [← hrep q]
      change f₁.1 (rep (cls (rep q)) * g) * f₂.1 (rep (cls (rep q))) =
        f₁.1 (rep q * g) * f₂.1 (rep q * g * g⁻¹)
      rw [hrep, mul_assoc, mul_inv_cancel, mul_one]
    _ = ∑ q : Q, F q := Equiv.sum_comp (translate H g) F
    _ = ∑ q : Q, f₁.1 (rep q) * (rightAct g⁻¹ f₂).1 (rep q) := by
      apply Finset.sum_congr rfl
      intro q _
      conv_lhs => rw [← hrep q]
      rfl
