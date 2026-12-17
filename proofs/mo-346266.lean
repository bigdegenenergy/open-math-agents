import OMAStatements.S_mo_346266

open OMA.S_mo_346266

namespace OMA.P_mo_346266

private def oneVertex : QuiverData 1 := fun _ _ => 0

private theorem oneVertex_acyclic : Acyclic oneVertex := by
  intro i h
  obtain ⟨j, hij, _⟩ := Relation.TransGen.head'_iff.mp h
  exact (Nat.not_lt_zero 0) hij

variable {K : Type} [Field K]

private def constantRep (d : ℕ) : Rep K oneVertex where
  dim := fun _ => d
  arrow := fun a => Fin.elim0 a

private def zeroHom (X Y : Rep K oneVertex) : Hom X Y where
  vertex := fun _ => 0
  comm := fun a => Fin.elim0 a

private def identityHom (X : Rep K oneVertex) : Hom X X where
  vertex := fun _ => LinearMap.id
  comm := fun a => Fin.elim0 a

private theorem hom_ext {X Y : Rep K oneVertex} {f g : Hom X Y}
    (h : f.vertex = g.vertex) : f = g := by
  cases f
  cases g
  cases h
  rfl

private def zeroFunctional (X Y : Rep K oneVertex) : ExtFunctional X Y :=
  ⟨0, fun _ => rfl⟩

private theorem functional_vanishes {X Y : Rep K oneVertex}
    (ℓ : ExtFunctional X Y) (e : ArrowMaps X Y) : ℓ.val e = 0 := by
  have he : e = 0 := by
    funext i j a
    exact Fin.elim0 a
  rw [he, map_zero]

private theorem preprojective_oneVertex (X : Rep K oneVertex) : Preprojective X := by
  let Y : Rep K oneVertex := constantRep 0
  refine ⟨1, Y, ⟨X, rfl, ?_⟩, ?_⟩
  · refine ⟨zeroFunctional X Y, ?_⟩
    intro Z ℓ
    refine ⟨zeroHom Z Y, ?_, ?_⟩
    · intro e
      exact (functional_vanishes (zeroFunctional X Y) _).trans (functional_vanishes ℓ e).symm
    · intro f _
      apply hom_ext
      funext i
      apply LinearMap.ext
      intro x
      funext j
      exact Fin.elim0 j
  · intro i
    exact ⟨fun x y => funext (fun j => Fin.elim0 j)⟩

private theorem invTau_oneVertex {X Y : Rep K oneVertex} (h : InvTau X Y) (i : Fin 1) :
    Subsingleton (Y.space i) := by
  obtain ⟨ℓ, hℓ⟩ := h
  obtain ⟨g, _, hg⟩ := hℓ Y (zeroFunctional Y X)
  have allEqual (f : Hom Y Y) : f = g := by
    apply hg
    intro e
    exact (functional_vanishes ℓ _).trans (functional_vanishes (zeroFunctional Y X) e).symm
  have hmaps : identityHom Y = zeroHom Y Y :=
    (allEqual (identityHom Y)).trans (allEqual (zeroHom Y Y)).symm
  have hzero (x : Y.space i) : x = 0 := by
    simpa [identityHom, zeroHom] using congrArg (fun f : Hom Y Y => f.vertex i x) hmaps
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

theorem counterexample : ¬ (type_of% @OMA.S_mo_346266.main) := by
  intro h
  let P : Rep ℂ oneVertex := constantRep 1
  obtain ⟨s, P', Y, hs, _, hiter, f, hf⟩ :=
    h ℂ 1 oneVertex oneVertex_acyclic P (preprojective_oneVertex P) 1
  have hY : Subsingleton (Y.space 0) := by
    cases s with
    | zero => omega
    | succ s =>
        obtain ⟨Z, _, hZY⟩ := hiter
        exact invTau_oneVertex hZY 0
  let x : P.space 0 := 0
  let y : P.space 0 := fun _ => 1
  have he : x = y := hf 0 (hY.elim _ _)
  have hz : (0 : ℂ) = 1 := congrFun he (0 : Fin 1)
  exact zero_ne_one hz

end OMA.P_mo_346266

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346266.main) :=
  OMA.P_mo_346266.counterexample
