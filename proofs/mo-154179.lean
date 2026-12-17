import OMAStatements.S_mo_154179
import Mathlib.Algebra.Module.Torsion.Free

open OMA.S_mo_154179 MvPolynomial Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_154179.main := by
  classical
  intro k A _ _ _ n x hx hx0 V graph ideal
  let P := MvPolynomial (Option (Fin (n + 1))) k
  have heval (a : V) (p : MvPolynomial (Fin (n + 1)) k) :
      aeval (R := k) (graph a) (rename some p) = aeval (R := k) x p := by
    rw [aeval_rename]
    rfl
  have hinj : Function.Injective ideal := by
    intro a b hab
    obtain ⟨p, hp⟩ := hx (a : A)
    have hmem : (X none - rename some p : P) ∈ ideal a := by
      change (X none - rename some p : P) ∈ RingHom.ker (aeval (R := k) (graph a))
      rw [RingHom.mem_ker, map_sub, aeval_X, heval, hp]
      exact sub_self _
    rw [hab] at hmem
    change (X none - rename some p : P) ∈ RingHom.ker (aeval (R := k) (graph b)) at hmem
    rw [RingHom.mem_ker, map_sub, aeval_X, heval, hp] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem).symm
  refine ⟨?_, hinj, ?_⟩
  · intro a
    have hspan : Submodule.span k (Set.range (graph a)) = V := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        cases i with
        | none => exact a.property
        | some i => exact Submodule.subset_span ⟨i, rfl⟩
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨some i, rfl⟩
    constructor
    · intro y
      obtain ⟨p, hp⟩ := hx y
      exact ⟨rename some p, (heval a p).trans hp⟩
    · intro d
      exact ⟨congrArg (fun W : Submodule k A => W ^ d) hspan,
        congrArg (fun W : Submodule k A => Module.finrank k ↥(W ^ d)) hspan⟩
  · intro hk S hS
    haveI : Infinite k := hk
    obtain ⟨j, hj⟩ := hx0
    let v : V := ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩
    let f (c : k) : S := ⟨ideal (c • v), hS ⟨c • v, rfl⟩⟩
    have hlower : #k ≤ #S := by
      apply mk_le_of_injective (f := f)
      intro c d hcd
      have hsmul : c • x j = d • x j :=
        congrArg Subtype.val (hinj (congrArg Subtype.val hcd))
      have hzero : (c - d) • x j = 0 := by rw [sub_smul, hsmul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hj)
    have hgen : Function.Surjective (fun s : Finset P => Ideal.span (s : Set P)) := by
      intro I
      exact IsNoetherian.noetherian I
    have hP : #P ≤ #k := by
      apply MvPolynomial.cardinalMk_le_max.trans
      exact sup_le (sup_le le_rfl ((lt_aleph0_of_finite _).le.trans (aleph0_le_mk k)))
        (aleph0_le_mk k)
    exact le_antisymm
      ((mk_le_of_injective (f := Subtype.val) Subtype.val_injective).trans
        ((mk_le_of_surjective hgen).trans ((mk_finset_of_infinite P).le.trans hP)))
      hlower
