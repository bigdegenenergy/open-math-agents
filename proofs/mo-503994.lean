import OMAStatements.S_mo_503994
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

open OMA.S_mo_503994

namespace OMA.P_mo_503994

variable {Q : Quiver} {R : Type} [CommRing R]

def edge (a : Q.A) : Path Q (Q.src a) (Q.tgt a) := .cons a (.nil _)

@[simp] theorem comp_nil {u v} (p : Path Q u v) : p.comp (.nil u) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [Path.comp, ih]

theorem comp_assoc {u v w z} (r : Path Q w z) (q : Path Q v w) (p : Path Q u v) :
    (r.comp q).comp p = r.comp (q.comp p) := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [Path.comp, ih]

@[simp] theorem rev_edge (a : Q.A) : (edge a).rev = edge (Q := Q.op) a := by
  simp [edge, Path.rev, Path.comp]

theorem rev_comp {u v w} (q : Path Q v w) (p : Path Q u v) :
    (q.comp p).rev = p.rev.comp q.rev := by
  induction q with
  | nil => simp [Path.comp, Path.rev]
  | cons a q ih => simp [Path.comp, Path.rev, ih, comp_assoc]

variable [DecidableEq Q.V] [DecidableEq Q.A]

theorem term_rev (x y : R × AnyPath Q) :
    opPathLin (mulTerm x y) =
      mulTerm (Q := Q.op) (y.1, opAnyPath y.2) (x.1, opAnyPath x.2) := by
  obtain ⟨r, u, v, p⟩ := x
  obtain ⟨s, w, z, q⟩ := y
  by_cases h : z = u
  · subst z
    simp [mulTerm, opPathLin, opAnyPath, rev_comp, mul_comm]
  · simp [mulTerm, opPathLin, opAnyPath, h, Ne.symm h]

theorem flat_swap {A B D : Type} (xs : List A) (ys : List B) (f : A → B → List D) :
    List.Perm (xs.flatMap fun x => ys.flatMap (f x))
      (ys.flatMap fun y => xs.flatMap fun x => f x y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (List.flatMap_append_perm _ _ _)

theorem mul_rev (x y : PathLin Q R) :
    List.Perm (opPathLin (mulPathLin x y)) (mulPathLin (opPathLin y) (opPathLin x)) := by
  simp only [opPathLin, mulPathLin, List.map_flatMap, List.flatMap_map]
  have h := flat_swap x y (fun t s => mulTerm (Q := Q.op) (s.1, opAnyPath s.2) (t.1, opAnyPath t.2))
  have ht (t s : R × AnyPath Q) :=
    term_rev t s
  simp only [opPathLin] at ht
  simp only [ht]
  exact h

theorem deriv_comp (r : R) (a : Q.A) {u v w} (q : Path Q v w) (p : Path Q u v)
    (s : Path Q w u) :
    cyclicDerivAux r a (q.comp p) s =
      cyclicDerivAux r a q (p.comp s) ++ cyclicDerivAux r a p (s.comp q) := by
  induction q with
  | nil => simp [Path.comp, cyclicDerivAux]
  | cons b q ih =>
    simp only [Path.comp, cyclicDerivAux, ih, comp_assoc]
    split <;> simp_all [Path.comp, comp_assoc]

theorem deriv_rev (r : R) (a : Q.A) {u v} (p : Path Q u v) (s : Path Q v u) :
    List.Perm (opPathLin (cyclicDerivAux r a p s))
      (cyclicDerivAux (Q := Q.op) r a p.rev s.rev) := by
  induction p with
  | nil => simp [Path.rev, cyclicDerivAux, opPathLin]
  | cons b p ih =>
    simp only [Path.rev]
    change List.Perm _ (cyclicDerivAux (Q := Q.op) r a (p.rev.comp (edge (Q := Q.op) b)) s.rev)
    rw [deriv_comp]
    have h := ih (s.comp (edge b))
    rw [rev_comp, rev_edge] at h
    simp only [edge, cyclicDerivAux, Path.comp, comp_nil] at h ⊢
    by_cases hb : b = a
    · simp only [hb, if_true, opPathLin, List.map_cons, opAnyPath, rev_comp] at h ⊢
      exact (List.Perm.cons _ h).trans (@List.perm_append_comm _ [_] _)
    · simpa only [hb, if_false, List.append_nil] using h

theorem pot_rev (W : Potential Q R) (a : Q.A) :
    List.Perm (opPathLin (cyclicDerivPot a W)) (cyclicDerivPot (Q := Q.op) a (opPotential W)) := by
  simp only [cyclicDerivPot, opPotential, opPathLin, List.map_flatMap, List.flatMap_map]
  refine List.Perm.flatMap_left _ fun ⟨r, v, p⟩ _ => ?_
  simpa only [Path.rev, opPathLin] using deriv_rev r a p (.nil v)

theorem sum_eq (l : List R) : sumR l = l.sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [sumR, ih]

theorem coeff_perm {l m : PathLin Q R} (h : List.Perm l m) (p : AnyPath Q) :
    evalCoeff l p = evalCoeff m p := by
  simp only [evalCoeff, sum_eq]
  exact (h.map _).sum_eq

theorem eval_comp {S : Q.V → RMod R} (N : Rep Q R S) {u v w} (q : Path Q v w)
    (p : Path Q u v) (x : (S u).carrier) :
    N.evalPath (q.comp p) x = N.evalPath q (N.evalPath p x) := by
  induction q with
  | nil => simp [Path.comp, Rep.evalPath]
  | cons a q ih => simp [Path.comp, Rep.evalPath, ih]

theorem eval_linear {S : Q.V → RMod R} (N : Rep Q R S) {u v} (p : Path Q u v) :
    (∀ x y, N.evalPath p ((S u).add x y) = (S v).add (N.evalPath p x) (N.evalPath p y)) ∧
    (∀ r x, N.evalPath p ((S u).smul r x) = (S v).smul r (N.evalPath p x)) := by
  induction p with
  | nil => exact ⟨fun _ _ => by simp [Rep.evalPath], fun _ _ => by simp [Rep.evalPath]⟩
  | cons a p ih => exact ⟨fun _ _ => by simp [Rep.evalPath, ih.1, N.arrMap_add],
      fun _ _ => by simp [Rep.evalPath, ih.2, N.arrMap_smul]⟩

def backFold {S : Q.V → RMod R} (act : ∀ {u v}, Path Q u v → (S v).carrier → (S u).carrier)
    (u v : Q.V) (l : PathLin Q R) (x : (S v).carrier) : (S u).carrier :=
  l.foldr (fun t acc => if h₁ : t.2.1 = u then if h₂ : t.2.2.1 = v then
      (S u).add ((S u).smul t.1 (h₁ ▸ act t.2.2.2 (h₂ ▸ x))) acc else acc else acc) (S u).zero

theorem eval_reverse {S : Q.V → RMod R} (N : Rep Q.op R S) (u v : Q.V)
    (l : PathLin Q R) (x : (S v).carrier) :
    N.evalLinAt v u (opPathLin l) x = backFold (opRepActR N) u v l x := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨r, a, b, p⟩ := t
    by_cases ha : a = u <;> by_cases hb : b = v
    · subst a; subst b
      simp [Rep.evalLinAt, opPathLin, opAnyPath, backFold, opRepActR] at ih ⊢
      rw [ih]
    all_goals simp [Rep.evalLinAt, opPathLin, opAnyPath, backFold, ha, hb] at ih ⊢; exact ih

theorem eval_perm {S : Q.V → RMod R} (N : Rep Q R S) (u v : Q.V)
    {l m : PathLin Q R} (h : List.Perm l m) (x : (S u).carrier) :
    N.evalLinAt u v l x = N.evalLinAt u v m x := by
  unfold Rep.evalLinAt
  refine @List.Perm.foldr_eq _ _ _ _ _ ⟨?_⟩ h _
  intro a b c
  by_cases ha : a.2.1 = u <;> by_cases hb : b.2.1 = u <;>
    by_cases ha' : a.2.2.1 = v <;> by_cases hb' : b.2.2.1 = v <;>
    simp only [ha, hb, ha', hb', dite_true, dite_false, ← (S v).add_assoc]
  congr 1
  exact (S v).add_comm _ _

theorem eval_to {W : Potential Q R} {S : Q.V → RMod R} (M : RightJacMod Q R W S)
    {u v} (p : Path Q u v) (x : (S v).carrier) :
    opRepActR (rightJacModToOpRep M) p x = M.actR p x := by
  induction p with
  | nil => simp [opRepActR, Path.rev, Rep.evalPath, M.actR_nil]
  | cons a p ih =>
    have hc : Path.cons a p = (edge a).comp p := by simp [edge, Path.comp]
    rw [hc, M.actR_comp]
    simpa [opRepActR, rev_comp, rev_edge, eval_comp, edge, Path.rev, Path.comp, Rep.evalPath, rightJacModToOpRep] using
      ih (M.actR (edge a) x)

def toOp {W : Potential Q R} {S : Q.V → RMod R} (M : RightJacMod Q R W S) :
    JacRep Q.op R (opPotential W) S where
  toRep := rightJacModToOpRep M
  jac_zero a x := by
    rw [← eval_perm _ _ _ (pot_rev W a), eval_reverse]
    have h : @opRepActR Q R _ S (rightJacModToOpRep M) = @M.actR := by
      funext u v p y
      exact eval_to M p y
    rw [h]
    exact M.jac_zero a x

def ofOp {W : Potential Q R} {S : Q.V → RMod R} (N : JacRep Q.op R (opPotential W) S) :
    RightJacMod Q R W S where
  actR := opRepActR N.toRep
  actR_add p := (eval_linear N.toRep p.rev).1
  actR_smul p := (eval_linear N.toRep p.rev).2
  actR_nil _ _ := by simp [opRepActR, Path.rev, Rep.evalPath]
  actR_comp q p x := by simp only [opRepActR, rev_comp, eval_comp]
  jac_zero a x := by
    change backFold (opRepActR N.toRep) _ _ _ x = _
    rw [← eval_reverse, eval_perm _ _ _ (pot_rev W a)]
    exact N.jac_zero a x

theorem equivalence (W : Potential Q R) (S : Q.V → RMod R) :
    ∃ (f : RightJacMod Q R W S → JacRep Q.op R (opPotential W) S)
      (g : JacRep Q.op R (opPotential W) S → RightJacMod Q R W S),
      (∀ M, (f M).toRep = rightJacModToOpRep M) ∧
      (∀ N u v (p : Path Q u v) x, (g N).actR p x = opRepActR N.toRep p x) ∧
      (∀ M, g (f M) = M) ∧ (∀ N, f (g N) = N) := by
  refine ⟨toOp, ofOp, fun _ => rfl, fun _ _ _ _ _ => by simp only [ofOp], ?_, ?_⟩
  · intro M
    have h : @(ofOp (toOp M)).actR = @M.actR := by
      funext u v p x
      exact eval_to M p x
    generalize ofOp (toOp M) = K at h ⊢
    cases K; cases M; cases h; rfl
  · intro N
    have h : (toOp (ofOp N)).toRep.arrMap = N.toRep.arrMap := by
      funext a x
      simp [toOp, ofOp, opRepActR, rightJacModToOpRep, Path.rev, Path.comp, Rep.evalPath]
    generalize toOp (ofOp N) = K at h ⊢
    rcases K with ⟨⟨_, _, _⟩, _⟩
    rcases N with ⟨⟨_, _, _⟩, _⟩
    cases h
    rfl

theorem pre_comp (C : LinCat R) (T : Q.V → C.Obj) (phi : ∀ a,
    (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier) {u v w X}
    (q : Path Q v w) (p : Path Q u v) (g : (C.Hom (T w) X).carrier) :
    C.comp g (evalEndPath C T phi (q.comp p)) =
      C.comp (C.comp g (evalEndPath C T phi q)) (evalEndPath C T phi p) := by
  induction q with
  | nil => simp [Path.comp, evalEndPath, C.comp_id]
  | cons a q ih =>
    simp only [Path.comp, evalEndPath, C.comp_assoc]
    exact ih (C.comp g (phi a))

theorem add_self_zero (M : RMod R) (x : M.carrier) (h : x = M.add x x) : x = M.zero := by
  have hh := congrArg (M.add (M.neg x)) h
  simpa only [← M.add_assoc, M.neg_add_cancel, M.zero_add] using hh.symm

theorem pre_zero (C : LinCat R) {U V X} (g : (C.Hom V X).carrier) :
    C.comp g (C.Hom U V).zero = (C.Hom U X).zero := by
  apply add_self_zero
  rw [← C.comp_add_right, (C.Hom U V).zero_add]

theorem pre_lin (C : LinCat R) (T : Q.V → C.Obj) (phi : ∀ a,
    (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier) (u v : Q.V)
    (l : PathLin Q R) {ltsX : C.Obj} (g : (C.Hom (T v) ltsX).carrier) :
    backFold (S := fun t => C.Hom (T t) ltsX)
      (fun p y => C.comp y (evalEndPath C T phi p)) u v l g =
        C.comp g (evalEndLin C T phi u v l) := by
  induction l with
  | nil => exact (pre_zero C g).symm
  | cons t l ih =>
    obtain ⟨r, a, b, p⟩ := t
    by_cases ha : a = u <;> by_cases hb : b = v
    · subst a; subst b
      simpa [backFold, evalEndLin, C.comp_add_right, C.comp_smul_right] using
        congrArg ((C.Hom (T u) ltsX).add ((C.Hom (T u) ltsX).smul r
          (C.comp g (evalEndPath C T phi p)))) ih
    all_goals simpa [backFold, evalEndLin, ha, hb] using ih

def preMod (W : Potential Q R) (C : LinCat R) (T : Q.V → C.Obj) (phi : ∀ a,
    (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier)
    (h : ∀ a, evalEndLin C T phi (Q.tgt a) (Q.src a) (cyclicDerivPot a W) =
      (C.Hom (T (Q.tgt a)) (T (Q.src a))).zero) (X : C.Obj) :
    RightJacMod Q R W (fun v => C.Hom (T v) X) where
  actR p g := C.comp g (evalEndPath C T phi p)
  actR_add p x y := C.comp_add_left x y _
  actR_smul p r x := C.comp_smul_left r x _
  actR_nil _ x := by simp [evalEndPath, C.comp_id]
  actR_comp q p x := pre_comp C T phi q p x
  jac_zero a x := by
    change backFold (S := fun t => C.Hom (T t) X)
      (fun p g => C.comp g (evalEndPath C T phi p)) _ _ _ x = _
    rw [pre_lin, h]
    exact pre_zero C x

def rep3 (R : Type) [CommRing R] : Rep quiver3.op R (space3 R) where
  arrMap
    | .alpha => fun x => x
    | .beta => fun _ => (0 : R)
    | .gamma => fun _ => PUnit.unit
  arrMap_add a x y := by
    cases a
    · rfl
    · exact (zero_add (0 : R)).symm
    · rfl
  arrMap_smul a r x := by
    cases a
    · rfl
    · exact (mul_zero r).symm
    · rfl

def jac3 (R : Type) [CommRing R] : JacRep quiver3.op R (opPotential (pot3 R)) (space3 R) where
  toRep := rep3 R
  jac_zero a x := by
    cases a
    all_goals simp [cyclicDerivPot, cyclicDerivAux, opPotential, pot3, cycle3, Path.rev,
      Path.comp, Rep.evalLinAt, Rep.evalPath, rep3, space3, regRMod, zeroRMod]

end OMA.P_mo_503994

open OMA.P_mo_503994

theorem OMA.solution : type_of% @OMA.S_mo_503994.main := by
  refine ⟨fun Q R _ _ _ x y p => coeff_perm (mul_rev x y) p,
    fun Q R _ _ _ W a p => coeff_perm (pot_rev W a) p,
    fun Q R _ _ _ W S => equivalence W S, ?_, ?_⟩
  · intro Q R _ _ _ W C T phi h X
    refine ⟨preMod W C T phi h X, fun a g => ?_⟩
    simp [preMod, rightJacModToOpRep, evalEndPath, C.comp_id]
  · intro R _
    refine ⟨?_, ?_, ?_, jac3 R, fun _ => rfl⟩
    all_goals simp [cyclicDerivPot, cyclicDerivAux, pot3, cycle3, Path.comp,
      pathGammaBeta, pathAlphaGamma, pathBetaAlpha]
