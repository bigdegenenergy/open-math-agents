import OMAStatements.S_mo_255626
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.LinearAlgebra.Isomorphisms

open OMA.S_mo_255626
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace OMA.P_mo_255626

variable {k A B D : Type} [Field k]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  [Module k A] [Module k B] [Module k D]
  {f : A →ₗ[k] B} {g : B →ₗ[k] D}

lemma finite_middle (h : g.ker = f.range) [Module.Finite k A] [Module.Finite k D] :
    Module.Finite k B := by
  let inst19 : Module.Finite k g.ker := h.symm ▸ (inferInstance : Module.Finite k f.range)
  let inst20 : Module.Finite k g.range := inferInstance
  let inst21 : Module.Finite k (B ⧸ g.ker) :=
    Module.Finite.of_surjective g.quotKerEquivRange.symm.toLinearMap
      g.quotKerEquivRange.symm.surjective
  exact Module.Finite.of_submodule_quotient g.ker

lemma subsingleton_middle (h : g.ker = f.range) (ha : Subsingleton A)
    (hd : Subsingleton D) : Subsingleton B := by
  refine ⟨fun x y => ?_⟩
  have vanish (b : B) : b = 0 := by
    have hb : b ∈ g.ker := LinearMap.mem_ker.mpr (hd.elim _ _)
    rw [h] at hb
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hb
    rw [ha.elim a 0, map_zero]
  exact (vanish x).trans (vanish y).symm

end OMA.P_mo_255626

open OMA.P_mo_255626

theorem OMA.solution : type_of% @OMA.S_mo_255626.main := by
  intro C k _ _ _ _ _ _ _ H S E hS hE hcl
  apply hE
  clear hE
  induction hcl with
  | zero =>
    constructor
    · refine Set.finite_empty.subset ?_
      intro n hn
      exact False.elim ((not_nontrivial_iff_subsingleton.mpr (H.zero_subsingleton n)) hn)
    · intro n
      let groupZero := H.addCommGroup 0 n
      let moduleZero := H.module 0 n
      let subsingletonZero := H.zero_subsingleton n
      infer_instance
  | gen => exact hS
  | @iso X Y hi _ ih =>
    obtain ⟨e⟩ := hi
    constructor
    · refine ih.1.subset ?_
      intro n hn
      let groupX := H.addCommGroup X n
      let groupY := H.addCommGroup Y n
      let moduleX := H.module X n
      let moduleY := H.module Y n
      exact (H.iso_equiv e n).toEquiv.nontrivial_congr.mpr hn
    · intro n
      let groupX := H.addCommGroup X n
      let groupY := H.addCommGroup Y n
      let moduleX := H.module X n
      let moduleY := H.module Y n
      let finiteX := ih.2 n
      exact Module.Finite.of_surjective (H.iso_equiv e n).toLinearMap
        (H.iso_equiv e n).surjective
  | @shift X m _ ih =>
    have fin : ((fun n : ℤ => n - m) ⁻¹' {n : ℤ | Nontrivial (H.obj X n)}).Finite :=
      ih.1.preimage (fun a _ b _ hab => by omega)
    constructor
    · refine fin.subset ?_
      intro n hn
      let groupShift := H.addCommGroup ((shiftFunctor C m).obj X) n
      let groupX := H.addCommGroup X (n - m)
      let moduleShift := H.module ((shiftFunctor C m).obj X) n
      let moduleX := H.module X (n - m)
      exact (H.shift_equiv X m n).toEquiv.nontrivial_congr.mp hn
    · intro n
      let groupShift := H.addCommGroup ((shiftFunctor C m).obj X) n
      let groupX := H.addCommGroup X (n - m)
      let moduleShift := H.module ((shiftFunctor C m).obj X) n
      let moduleX := H.module X (n - m)
      let finiteX := ih.2 (n - m)
      exact Module.Finite.of_surjective (H.shift_equiv X m n).symm.toLinearMap
        (H.shift_equiv X m n).symm.surjective
  | cofiber T hT _ _ ih₁ ih₂ =>
    have fin₁ : ((fun n : ℤ => n - 1) ⁻¹' {n : ℤ | Nontrivial (H.obj T.obj₁ n)}).Finite :=
      ih₁.1.preimage (fun a _ b _ hab => by omega)
    constructor
    · refine (ih₂.1.union fin₁).subset ?_
      intro n hn
      by_contra h
      have h₂ : ¬ Nontrivial (H.obj T.obj₂ n) := fun ht => h (Or.inl ht)
      have h₁ : ¬ Nontrivial (H.obj T.obj₁ (n - 1)) := fun ht => h (Or.inr ht)
      let group₂ := H.addCommGroup T.obj₂ n
      let group₃ := H.addCommGroup T.obj₃ n
      let group₁ := H.addCommGroup T.obj₁ (n - 1)
      let module₂ := H.module T.obj₂ n
      let module₃ := H.module T.obj₃ n
      let module₁ := H.module T.obj₁ (n - 1)
      obtain ⟨f, g, he⟩ := H.triangle_exact T hT n
      exact (not_nontrivial_iff_subsingleton.mpr
        (subsingleton_middle he (not_nontrivial_iff_subsingleton.mp h₂)
          (not_nontrivial_iff_subsingleton.mp h₁))) hn
    · intro n
      let group₂ := H.addCommGroup T.obj₂ n
      let group₃ := H.addCommGroup T.obj₃ n
      let group₁ := H.addCommGroup T.obj₁ (n - 1)
      let module₂ := H.module T.obj₂ n
      let module₃ := H.module T.obj₃ n
      let module₁ := H.module T.obj₁ (n - 1)
      let finite₂ := ih₂.2 n
      let finite₁ := ih₁.2 (n - 1)
      obtain ⟨f, g, he⟩ := H.triangle_exact T hT n
      exact finite_middle he
