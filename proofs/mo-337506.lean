import OMAStatements.S_mo_337506

namespace OMA.P_mo_337506

open OMA.S_mo_337506
open unitInterval

private theorem uncurry_homotopic {X : Type*} [TopologicalSpace X]
    {f g : C(X, FredholmLoops)} (h : f.Homotopic g) : f.uncurry.Homotopic g.uncurry := by
  obtain ⟨H⟩ := h
  let assoc := (Homeomorph.prodAssoc I X Circle).symm
  exact ⟨{
    toContinuousMap := H.toContinuousMap.uncurry.comp ⟨assoc, assoc.continuous⟩
    map_zero_left := fun p =>
      congrArg (fun loop : FredholmLoops => loop p.2) (H.apply_zero p.1)
    map_one_left := fun p =>
      congrArg (fun loop : FredholmLoops => loop p.2) (H.apply_one p.1) }⟩

private theorem curry_homotopic {X : Type*} [TopologicalSpace X]
    {f g : C(X × Circle, Fredholm)} (h : f.Homotopic g) : f.curry.Homotopic g.curry := by
  obtain ⟨H⟩ := h
  let assoc := Homeomorph.prodAssoc I X Circle
  refine ⟨{
    toContinuousMap := (H.toContinuousMap.comp ⟨assoc, assoc.continuous⟩).curry
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    exact ContinuousMap.ext fun z => H.apply_zero (x, z)
  · intro x
    exact ContinuousMap.ext fun z => H.apply_one (x, z)

private noncomputable def uncurryClasses (X : Type*) [TopologicalSpace X] :
    HomotopyClasses X FredholmLoops ≃ HomotopyClasses (X × Circle) Fredholm where
  toFun := Quot.lift (fun f => homotopyClass f.uncurry)
    (fun _ _ h => Quot.sound (uncurry_homotopic h))
  invFun := Quot.lift (fun f => homotopyClass f.curry)
    (fun _ _ h => Quot.sound (curry_homotopic h))
  left_inv := by
    intro b
    induction b using Quot.inductionOn with
    | _ f =>
      exact congrArg homotopyClass (ContinuousMap.ext fun x => ContinuousMap.ext fun z => rfl)
  right_inv := by
    intro b
    induction b using Quot.inductionOn with
    | _ f =>
      exact congrArg homotopyClass (ContinuousMap.ext fun p => rfl)

private theorem uncurryClasses_eval {X : Type*} [TopologicalSpace X]
    (b : HomotopyClasses X FredholmLoops) :
    precompose (circleSlice X) (uncurryClasses X b) =
      postcompose evaluateLoop b := by
  induction b using Quot.inductionOn with
  | _ f =>
    exact congrArg homotopyClass (ContinuousMap.ext fun x => rfl)

theorem loop_index (aj : AtiyahJanich) (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    ∃ e : FredholmLoopClasses X ≃ KOne X,
      ∀ (f : C(X, FredholmLoops))
        (hf : (evaluateLoop.comp f).Homotopic
          (ContinuousMap.const X identityOperator)),
        (e ⟨homotopyClass f, Quot.sound hf⟩).val =
          aj.index (X × Circle) (homotopyClass f.uncurry) := by
  let full := (uncurryClasses X).trans (aj.index (X × Circle))
  let identityClass := homotopyClass (ContinuousMap.const X identityOperator)
  have h (b : HomotopyClasses X FredholmLoops) :
      postcompose evaluateLoop b = identityClass ↔
        PullsBack (circleSlice X) (full b) (zeroClass X) := by
    change _ ↔ PullsBack (circleSlice X)
      (aj.index (X × Circle) (uncurryClasses X b)) (zeroClass X)
    rw [aj.index_pullback, uncurryClasses_eval, ← aj.index_identity X]
    exact (aj.index X).injective.eq_iff.symm
  exact ⟨full.subtypeEquiv h, fun _ _ => rfl⟩

end OMA.P_mo_337506

theorem OMA.solution : type_of% @OMA.S_mo_337506.main :=
  OMA.P_mo_337506.loop_index
