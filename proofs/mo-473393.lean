import OMAStatements.S_mo_473393
import Mathlib

open OMA.S_mo_473393

namespace OMA.P_mo_473393

abbrev Ctx := Nat × Type
abbrev Ty (G : Ctx) := G.2 → Type
abbrev Tm (G : Ctx) (A : Ty G) := (x : G.2) → A x
abbrev Sub (G D : Ctx) := G.2 → D.2
def ext (G : Ctx) (A : Ty G) : Ctx := (G.1 + 1, Sigma A)
def idFiber {X : Type} (n : Nat) (a b : X) : Type :=
  match n with
  | 0 => Subtype (fun _ : Bool => a = b)
  | _ + 1 => PLift (a = b)

def ids {G : Ctx} (A : Ty G) (a b : Tm G A) : Ty G :=
  fun x => idFiber G.1 (a x) (b x)

def reflPath {X : Type} (n : Nat) (a : X) : idFiber n a a :=
  match n with
  | 0 => ⟨false, rfl⟩
  | _ + 1 => ⟨rfl⟩

theorem substitutions_eq {G : Ctx} {A : Ty G} {a b : Tm G A}
    (r s : Sub G (ext (ext G A) (fun y => idFiber (G.1 + 1) (a y.1) y.2)))
    (hr : (fun x => (r x).1) = (fun x => (⟨x, a x⟩ : Sigma A)))
    (hs : (fun x => (s x).1) = (fun x => (⟨x, b x⟩ : Sigma A)))
    (p : Tm G (ids A a b)) : r = s := by
  have same (x : G.2) : a x = b x := by
    have q := p x
    change idFiber G.1 (a x) (b x) at q
    cases hn : G.1 with
    | zero => rw [hn] at q; exact q.2
    | succ n => rw [hn] at q; exact q.down
  funext x
  have eqFirst : (r x).1 = (s x).1 := by
    rw [congrFun hr x, congrFun hs x, same x]
  cases rr : r x with
  | mk y u =>
    cases ss : s x with
    | mk z v =>
      rw [rr, ss] at eqFirst
      cases eqFirst
      congr
      cases u
      cases v
      rfl

abbrev terminal : Ctx := (0, Unit)

def swapBy (b x : Bool) : Bool := if b then !x else x

theorem swapBy_self (b x : Bool) : swapBy b (swapBy b x) = x := by
  cases b <;> cases x <;> rfl

def boolAut (b : Bool) : Bijection (Unit → Bool) (Unit → Bool) where
  toFun f _ := swapBy b (f ())
  invFun f _ := swapBy b (f ())
  left_inv f := by funext x; cases x; exact swapBy_self _ _
  right_inv f := by funext x; cases x; exact swapBy_self _ _

theorem boolAut_eq (f : Bijection (Unit → Bool) (Unit → Bool)) :
    boolAut (f.toFun (fun _ => false) ()) = f := by
  have inj : Function.Injective f.toFun := fun x y h => by
    simpa only [f.left_inv] using congrArg f.invFun h
  have ne : f.toFun (fun _ => false) () ≠ f.toFun (fun _ => true) () := by
    intro h
    have eq := inj (funext (fun x => by cases x; exact h))
    exact Bool.noConfusion (congrFun eq ())
  have forward : (boolAut (f.toFun (fun _ => false) ())).toFun = f.toFun := by
    funext g x
    cases x
    have hg : g = fun _ => g () := by funext x; cases x; rfl
    rw [hg]
    generalize he : g () = b
    cases b <;> cases hf : f.toFun (fun _ => false) () <;>
      cases ht : f.toFun (fun _ => true) () <;> simp_all [boolAut, swapBy]
  have backward : (boolAut (f.toFun (fun _ => false) ())).invFun = f.invFun := by
    funext g
    apply inj
    calc
      f.toFun ((boolAut _).invFun g) =
          (boolAut _).toFun ((boolAut _).invFun g) := (congrFun forward _).symm
      _ = g := (boolAut _).right_inv g
      _ = f.toFun (f.invFun g) := (f.right_inv g).symm
  generalize boolAut (f.toFun (fun _ => false) ()) = g at forward backward ⊢
  cases f
  cases g
  cases forward
  cases backward
  rfl

abbrev model (pick : ∀ G : Ctx, G.2 ⊕ PLift (∀ x : G.2, False)) :
    UnivalentHoTTModel where
  Con := Ctx
  Sub := Sub
  idSub _ x := x
  compSub f g x := g (f x)
  id_compSub _ := rfl
  compSub_id _ := rfl
  compSub_assoc _ _ _ := rfl
  emptyCon := terminal
  toEmpty _ _ := ()
  toEmpty_uniq _ := by funext x; exact Subsingleton.elim _ _
  Ty := Ty
  Tm := Tm
  subTy A f x := A (f x)
  subTm a f x := a (f x)
  subTy_id _ := rfl
  subTy_comp _ _ _ := rfl
  subTm_id _ := HEq.rfl
  subTm_comp _ _ _ := HEq.rfl
  ext := ext
  proj _ := Sigma.fst
  var _ := Sigma.snd
  pairSub f a x := ⟨f x, a x⟩
  proj_pairSub _ _ := rfl
  var_pairSub _ _ := HEq.rfl
  pairSub_eta _ := by funext x; cases x; rfl
  pairSub_comp _ _ _ := rfl
  Pi A B x := (a : A x) → B ⟨x, a⟩
  lam b x a := b ⟨x, a⟩
  unlam f x := f x.1 x.2
  Pi_beta _ := by funext x; cases x; rfl
  Pi_eta _ := rfl
  Sigma A B x := (a : A x) × B ⟨x, a⟩
  mkPair a b x := ⟨a x, b x⟩
  fst p x := (p x).1
  snd p x := (p x).2
  Sigma_beta1 _ _ := rfl
  Sigma_beta2 _ _ := HEq.rfl
  Sigma_eta p := by
    funext x
    change (⟨(p x).1, (p x).2⟩ : Sigma _) = p x
    cases p x
    rfl
  IdTy := ids
  reflTm := fun {G} _ a x => reflPath G.1 (a x)
  J_elim a C r hr _ d b s hs p _ :=
    cast (congrArg (fun k => (x : _) → C (k x)) (substitutions_eq r s hr hs p)) d
  J_beta _ _ _ _ _ _ := rfl
  NatTy _ _ := Nat
  zeroTm _ _ := 0
  succTm n x := (n x).succ
  natRec {G} _ z s n :=
    match pick G with
    | .inl x => Nat.rec z (fun _ v => s v) (n x)
    | .inr _ => z
  natRec_zero {G} _ _ _ := by cases pick G <;> rfl
  natRec_succ {G} _ _ _ _ := by
    cases he : pick G with
    | inl x => rfl
    | inr h => funext x; exact (h.down x).elim
  BoolTy _ _ := Bool
  trueTm _ _ := true
  falseTm _ _ := false
  true_ne_false h := Bool.noConfusion (congrFun h ())
  UTy _ _ := Unit
  ElTy _ _ := Bool
  codeBool _ _ := ()
  El_codeBool := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  univalence a b :=
    { toFun := fun p => boolAut (p ()).1
      invFun := fun f x => ⟨f.toFun (fun _ => false) (), Subsingleton.elim (a x) (b x)⟩
      left_inv := by
        intro p
        funext x
        cases x
        apply Subtype.ext
        change swapBy (p ()).1 false = (p ()).1
        cases (p ()).1 <;> rfl
      right_inv := boolAut_eq }
  not_uip := ⟨fun _ => ⟨false, rfl⟩, fun _ => ⟨true, rfl⟩,
    by
      intro h
      have eq : false = true :=
        congrArg (fun (p : Subtype (fun _ : Bool => () = ())) => p.val) (congrFun h ())
      cases eq⟩

end OMA.P_mo_473393

open OMA.P_mo_473393

theorem OMA.solution : type_of% @OMA.S_mo_473393.main := by
  classical
  let pick (G : Ctx) : G.2 ⊕ PLift (∀ x : G.2, False) :=
    if h : Nonempty G.2 then .inl (Classical.choice h) else .inr ⟨fun x => h ⟨x⟩⟩
  let encode {a b : Unit → Unit} (p : (x : Unit) → Subtype (fun _ : Bool => a x = b x)) :=
    (p ()).1.toNat
  let M : ComputableHoTTModel :=
    { toUnivalentHoTTModel := model pick
      decNat := Classical.decEq _
      decBool := Classical.decEq _
      decU := Classical.decEq _
      decIdU := fun _ _ => Classical.decEq _
      encU := fun _ => 0
      encU_inj := by
        intro a b _
        change (a : Unit → Unit) = b
        funext x
        exact Subsingleton.elim _ _
      encIdU := fun p => encode p
      encIdU_inj := by
        intro a b p q h
        change encode p = encode q at h
        change (p : (x : Unit) → Subtype (fun _ : Bool => a x = b x)) = q
        funext x
        cases x
        apply Subtype.ext
        change (p ()).1.toNat = (q ()).1.toNat at h
        cases hp : (p ()).1 <;> cases hq : (q ()).1 <;> simp_all }
  have undec (E : StepEval) (T : RosserSystem E) (e : Nat) :
      ¬ DecidesIn E e T.Provable (fun φ => T.Provable (T.neg φ)) := by
    rintro ⟨total, pos, neg⟩
    obtain ⟨φ, ht, hf⟩ := T.rosser_diag e
    obtain ⟨b, hb⟩ := total φ
    cases b with
    | false =>
      have hp := hf hb
      exact T.consistent φ ⟨hp, ht (pos φ hp)⟩
    | true =>
      have hn := ht hb
      exact T.consistent φ ⟨hf (neg φ hn), hn⟩
  refine ⟨⟨M⟩, undec, ?_⟩
  intro E
  let label : Nat → Bool
    | 0 => true
    | 1 => false
    | e + 2 => if E.HaltsWith e (e + 2) false then true else false
  let flip (x : Nat) := if label x then 1 else 0
  have opp (x : Nat) : label (flip x) = !label x := by
    unfold flip
    cases label x <;> rfl
  let T : RosserSystem E :=
    { proofCheck := fun _ => label
      neg := flip
      consistent := by
        rintro x ⟨⟨_, h⟩, ⟨_, k⟩⟩
        change label x = true at h
        change label (flip x) = true at k
        rw [opp, h] at k
        contradiction
      rosser_diag := by
        intro e
        refine ⟨e + 2, ?_, ?_⟩
        · rintro ⟨t, ht⟩
          have hn : ¬ E.HaltsWith e (e + 2) false := by
            rintro ⟨s, hs⟩
            have h1 := E.mono e (e + 2) t (max t s) true (Nat.le_max_left _ _) ht
            have h2 := E.mono e (e + 2) s (max t s) false (Nat.le_max_right _ _) hs
            rw [h1] at h2
            contradiction
          refine ⟨0, ?_⟩
          change label (flip (e + 2)) = true
          exact (opp (e + 2)).trans (by simp [label, hn])
        · intro h
          exact ⟨0, if_pos h⟩ }
  let readNat (f : Unit → Nat) : Nat := f ()
  have numeral (n : Nat) : readNat (M.numeral n) = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  refine ⟨M, fun n => label (readNat n) = true, T, ?_, ?_, undec E T⟩
  · intro x
    change ¬ (label (readNat (M.numeral x)) = true ∧ label (readNat (M.numeral (flip x))) = true)
    rw [numeral, numeral, opp]
    cases label x <;> simp
  · rintro x ⟨_, hx⟩
    change label (readNat (M.numeral x)) = true
    rwa [numeral]
