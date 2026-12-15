import OMAStatements.S_mo_364205
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

open OMA.S_mo_364205

namespace OMA.P_mo_364205

def group {G : Type} (A : AbGroup G) : AddCommGroup G where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero x := (A.add_comm x A.zero).trans (A.zero_add x)
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := @nsmulRec G ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec G ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec G ⟨A.zero⟩ ⟨A.add⟩)

theorem mapSub {G H : Type} {A : AbGroup G} {B : AbGroup H} (f : AbHom A B)
    (x y : G) : f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  letI := group A
  letI := group B
  let g : G →+ H :=
    { toFun := f.toFun
      map_add' := f.map_add
      map_zero' := by
        have h : f.toFun ((0 : G) + 0) = f.toFun 0 + f.toFun 0 := f.map_add 0 0
        rw [add_zero] at h
        apply add_left_cancel (a := f.toFun 0)
        rw [add_zero, ← h] }
  exact g.map_sub x y

theorem sumList {V G : Type} [DecidableEq V] (A : AbGroup G)
    (f : V → G) (L : List V) (h : L.Nodup) :
    letI := group A
    listSum A L f = ∑ v ∈ L.toFinset, f v := by
  letI := group A
  induction L with
  | nil => exact (Finset.sum_empty (f := f)).symm
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha)]
    exact congrArg (A.add (f a)) (ih hL)

theorem sumSame {V G : Type} [DecidableEq V] [AddCommGroup G] (f : V → G)
    (s t : Finset V) (hs : ∀ v ∉ s, f v = 0) (ht : ∀ v ∉ t, f v = 0) :
    (∑ v ∈ s, f v) = ∑ v ∈ t, f v :=
  (Finset.sum_subset Finset.subset_union_left fun v _ hv => hs v hv).trans
    (Finset.sum_subset Finset.subset_union_right fun v _ hv => ht v hv).symm

def value {D : BrauerReciprocityData} {S : BrauerManinSystem D}
    (P : AdelicPt D S) (A : S.BrVt) (v : D.Place) :=
  (D.inv v).toFun (S.eval v A (P.1 v))

theorem orthIff {D : BrauerReciprocityData} {S : BrauerManinSystem D}
    (P : AdelicPt D S) (A : S.BrVt) (s : Finset D.Place)
    (hs : ∀ v ∉ s, value P A v = D.QmodZ.zero) :
    letI := group D.QmodZ
    BrauerOrthogonal D S A P ↔ (∑ v ∈ s, value P A v) = 0 := by
  classical
  letI := group D.QmodZ
  constructor
  · intro h
    have hz := h s.toList s.nodup_toList (fun v hv => hs v (by simpa using hv))
    change listSum D.QmodZ s.toList (value P A) = 0 at hz
    rwa [sumList _ _ _ s.nodup_toList, Finset.toList_toFinset] at hz
  · intro h L hL hzero
    change listSum D.QmodZ L (value P A) = 0
    rw [sumList _ _ _ hL, sumSame (value P A) L.toFinset s (fun v hv => hzero v (by simpa using hv)) hs, h]

theorem orthReciprocity {D : BrauerReciprocityData} {S : BrauerManinSystem D}
    (P : AdelicPt D S) (A : S.BrVt) (α : D.BrKt)
    (h : ∀ v, S.eval v A (P.1 v) = (D.loc v).toFun α) : BrauerOrthogonal D S A P := by
  classical
  obtain ⟨L, hL, hs, hz⟩ := D.global_reciprocity α
  have he : value P A = fun v => (D.inv v).toFun ((D.loc v).toFun α) :=
    funext fun v => congrArg (D.inv v).toFun (h v)
  apply (orthIff P A L.toFinset (by simpa [he] using hs)).2
  rw [he, ← sumList _ _ _ hL]
  exact hz

theorem fundamentals : part1_brauer_manin_fundamentals := by
  intro D S
  classical
  letI := group D.QmodZ
  have rat (P : S.RatPt) (A : S.BrVt) : BrauerOrthogonal D S A (diagAdelic D S P) := by
    obtain ⟨α, h⟩ := S.eval_rat A P
    exact orthReciprocity _ _ α h
  have konst (P : AdelicPt D S) (A : S.BrVt) :
      IsConstantBrauer D S A → BrauerOrthogonal D S A P := by
    rintro ⟨α, rfl⟩
    exact orthReciprocity _ _ α (fun v => S.eval_const v α (P.1 v))
  refine ⟨rat, fun h P => h _ (rat P), konst, ?_, fun h P A => konst P A (h A)⟩
  intro P A B hc
  obtain ⟨L, _, hL⟩ := S.eval_fin_supp A P
  obtain ⟨M, _, hM⟩ := S.eval_fin_supp B P
  let s := L.toFinset ∪ M.toFinset
  have ha : ∀ v ∉ s, value P A v = 0 := fun v hv =>
    hL v (fun hvL => hv (Finset.subset_union_left (List.mem_toFinset.mpr hvL)))
  have hb : ∀ v ∉ s, value P B v = 0 := fun v hv =>
    hM v (fun hvM => hv (Finset.subset_union_right (List.mem_toFinset.mpr hvM)))
  have hv (v : D.Place) : value P (S.BrV.sub A B) v = value P A v - value P B v := by
    let ev : AbHom S.BrV (D.BrKvGrp v) := ⟨fun C => S.eval v C (P.1 v),
      fun C E => S.eval_add v C E (P.1 v)⟩
    change (D.inv v).toFun (ev.toFun (S.BrV.sub A B)) = _
    rw [mapSub ev, mapSub (D.inv v)]
    rfl
  have hd : ∀ v ∉ s, value P (S.BrV.sub A B) v = 0 := by
    intro v h
    rw [hv, ha v h, hb v h, sub_zero]
  have h := (orthIff P _ s hd).1 (konst P _ hc)
  simp_rw [hv] at h
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h
  rw [orthIff P A s ha, orthIff P B s hb, h]

theorem strict : part2_strict_inclusion_vs_rational := by
  intro D S hall hc v w P Q hvw hinj hsep
  classical
  let f (u : D.Place) := if u = w then S.embed u Q else S.embed u P
  refine ⟨⟨f, hall f⟩, (fundamentals D S).2.2.2.2 hc _, ?_⟩
  intro T h
  have atV := congrArg (fun R : AdelicPt D S => R.1 v) h
  change S.embed v T = f v at atV
  have ht := hinj T P (by simpa [f, hvw] using atV)
  have atW := congrArg (fun R : AdelicPt D S => R.1 w) h
  change S.embed w T = f w at atW
  exact hsep (by simpa [ht, f] using atW)

def modelGroup : AbGroup (ZMod 2) :=
  ⟨0, (· + ·), (- ·), add_assoc, zero_add, neg_add_cancel, add_comm⟩

def zeroHom : AbHom modelGroup modelGroup :=
  ⟨fun _ => 0, by intros; rfl⟩

def idHom : AbHom modelGroup modelGroup :=
  ⟨id, fun _ _ => rfl⟩

abbrev dataModel : BrauerReciprocityData where
  Place := Bool
  decPlace := inferInstance
  BrKt := ZMod 2
  BrK := modelGroup
  BrKv := fun _ => ZMod 2
  BrKvGrp := fun _ => modelGroup
  QZt := ZMod 2
  QmodZ := modelGroup
  loc := fun _ => zeroHom
  inv := fun _ => idHom
  global_reciprocity := fun _ => ⟨[], List.nodup_nil, fun _ _ => rfl, rfl⟩

abbrev trivialSystem (X : Type) : BrauerManinSystem dataModel where
  RatPt := X
  LocPt := fun _ => X
  embed := fun _ => id
  isAdelic := fun _ => True
  diag_adelic := fun _ => trivial
  BrVt := ZMod 2
  BrV := modelGroup
  constMap := idHom
  eval := fun _ _ _ => 0
  eval_add := by intros; rfl
  eval_const := by intros; rfl
  eval_rat := fun _ _ => ⟨0, fun _ => rfl⟩
  eval_fin_supp := fun _ _ => ⟨[], List.nodup_nil, fun _ _ => rfl⟩

def coords (p : PythagoreanTriple) : ℚ × ℚ :=
  ((p.x : ℚ) / p.z, (p.y : ℚ) / p.z)

def conic := Set.range coords

def point (p : PythagoreanTriple) : conic := ⟨coords p, ⟨p, rfl⟩⟩

theorem pointEq (p q : PythagoreanTriple) :
    point p = point q ↔ p.x * q.z = q.x * p.z ∧ p.y * q.z = q.y * p.z := by
  have hp : (p.z : ℚ) ≠ 0 := by exact_mod_cast p.z_ne_zero
  have hq : (q.z : ℚ) ≠ 0 := by exact_mod_cast q.z_ne_zero
  rw [Subtype.ext_iff, Prod.ext_iff]
  change ((p.x : ℚ) / p.z = (q.x : ℚ) / q.z ∧
    (p.y : ℚ) / p.z = (q.y : ℚ) / q.z) ↔ _
  rw [div_eq_div_iff hp hq, div_eq_div_iff hp hq]
  norm_cast

theorem concrete : part3_concrete_quadric := by
  let S := trivialSystem conic
  have hc : ∀ A : S.BrVt, IsConstantBrauer dataModel S A := fun A => ⟨A, rfl⟩
  refine ⟨dataModel, S, point, pointEq, ?_, ⟨1, one_ne_zero⟩, hc,
    (fundamentals dataModel S).2.2.2.2 hc, ?_⟩
  · rintro ⟨_, p, rfl⟩
    exact ⟨p, rfl⟩
  · let p : PythagoreanTriple := ⟨1, 0, 1, by decide, by decide⟩
    let q : PythagoreanTriple := ⟨0, 1, 1, by decide, by decide⟩
    apply strict dataModel S (fun _ => trivial) hc false true (point p) (point q)
    · decide
    · exact fun _ _ h => h
    · intro h
      have hn := ((pointEq p q).mp h).1
      change (1 : Int) = 0 at hn
      exact one_ne_zero hn

abbrev obstructionSystem : BrauerManinSystem dataModel where
  RatPt := Empty
  LocPt := fun _ => Unit
  embed := fun _ p => p.elim
  isAdelic := fun _ => True
  diag_adelic := fun _ => trivial
  BrVt := ZMod 2
  BrV := modelGroup
  constMap := zeroHom
  eval := fun v A _ => if v then A else 0
  eval_add := by intro v; cases v <;> intros <;> rfl
  eval_const := by intro v; cases v <;> intros <;> rfl
  eval_rat := fun _ p => p.elim
  eval_fin_supp := by
    intro A P
    refine ⟨[true], by simp, ?_⟩
    intro v hv
    cases v
    · rfl
    · exact (hv (by simp)).elim

theorem obstruction : part4_nontrivial_brauer_obstruction := by
  refine ⟨dataModel, obstructionSystem, ⟨⟨fun _ => (), trivial⟩⟩, ⟨1, ?_⟩, ?_, Empty.elim⟩
  · rintro ⟨_, h⟩
    exact zero_ne_one h
  · intro P h
    have hz := h 1 [true] (by simp) (by
      intro v hv
      cases v
      · rfl
      · exact (hv (by simp)).elim)
    change (1 : ZMod 2) + 0 = 0 at hz
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using hz)

end OMA.P_mo_364205

theorem OMA.solution : type_of% @OMA.S_mo_364205.main :=
  ⟨OMA.P_mo_364205.fundamentals, OMA.P_mo_364205.strict,
    OMA.P_mo_364205.concrete, OMA.P_mo_364205.obstruction⟩
