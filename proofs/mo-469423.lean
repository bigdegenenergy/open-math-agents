import OMAStatements.S_mo_469423
import Mathlib

open OMA.S_mo_469423

namespace OMA.P_mo_469423

private theorem xor_init {n : Nat} (v : Fin (n + 1) → Bool) (k : Nat) (h : k ≤ n) :
    xorBitsAux k (n + 1) (Nat.le_trans h (Nat.le_succ n)) v =
      xorBitsAux k n h (Fin.init v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorBitsAux]
    exact congrArg (fun b => xor b (v ⟨k, Nat.le_trans h (Nat.le_succ n)⟩))
      (ih (Nat.le_of_succ_le h))

private theorem xor_last {n : Nat} (v : Fin (n + 1) → Bool) :
    xorBits v = xor (xorBits (Fin.init v)) (v (Fin.last n)) := by
  exact congrArg (fun b => xor b (v (Fin.last n))) (xor_init v n (Nat.le_refl n))

private noncomputable def evenEquiv (r : Nat) : EvenBits r ≃ Fin (realPlaceBound r) := by
  cases r with
  | zero =>
    exact {
      toFun := fun _ => ⟨0, by decide⟩
      invFun := fun _ => ⟨Fin.elim0, rfl⟩
      left_inv := fun x => Subtype.ext (funext fun i => Fin.elim0 i)
      right_inv := fun y => Fin.ext (by
        change 0 = y.val
        have h := y.isLt
        change y.val < 1 at h
        omega) }
  | succ n =>
    let e : EvenBits (n + 1) ≃ (Fin n → Bool) :=
      { toFun := fun x => Fin.init x.val
        invFun := fun v => ⟨Fin.snoc v (xorBits v), by rw [xor_last]; simp⟩
        left_inv := fun x => by
          have h := x.property
          rw [xor_last] at h
          have xor_eq (a b : Bool) : xor a b = false → a = b := by
            cases a <;> cases b <;> decide
          have hl := xor_eq _ _ h
          apply Subtype.ext
          change Fin.snoc (Fin.init x.val) (xorBits (Fin.init x.val)) = x.val
          rw [hl, Fin.snoc_init_self]
        right_inv := fun v => Fin.init_snoc _ _ }
    exact e.trans (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_pi_const, Fintype.card_bool]
      rfl))

private theorem componentBound (D : ABHNIntegralData) :
    IsFiniteBound D.BrO.G (realPlaceBound D.r1) := by
  refine ⟨fun x => evenEquiv D.r1 ⟨_, D.abhn_sum_zero x⟩, ?_⟩
  intro x y h
  exact D.incl_inj x y (D.abhn_unramified_inj x y
    (congrArg Subtype.val ((evenEquiv D.r1).injective h)))

private theorem prod_aux {n : Nat} (f : Fin n → Nat) (k : Nat) (h : k ≤ n) :
    prodFinAux k n h f = ∏ i : Fin k, f ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ := by
  induction k with
  | zero => simp [prodFinAux]
  | succ k ih =>
    rw [prodFinAux, Fin.prod_univ_castSucc]
    exact congrArg (fun x => x * f ⟨k, h⟩) (ih (Nat.le_of_succ_le h))

private theorem piBound {n : Nat} {A : Fin n → Type} (b : Fin n → Nat)
    (h : ∀ i, IsFiniteBound (A i) (b i)) : IsFiniteBound (∀ i, A i) (prodFin b) := by
  classical
  choose f hf using h
  let e : (∀ i, Fin (b i)) ≃ Fin (prodFin b) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_pi]; simp [prodFin, prod_aux])
  exact ⟨fun x => e (fun i => f i (x i)), fun x y he =>
    funext fun i => hf i _ _ (congrFun (e.injective he) i)⟩

private def asGroup (A : AbGroup) : AddGroup A.G := by
  letI : Add A.G := ⟨A.add⟩
  letI : Zero A.G := ⟨A.zero⟩
  letI : Neg A.G := ⟨A.neg⟩
  exact AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg

private theorem exactBound {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C)
    (he : IsExact f g) {m n : Nat}
    (ha : IsFiniteBound A.G m) (hc : IsFiniteBound C.G n) : IsFiniteBound B.G (m * n) := by
  classical
  letI := asGroup A
  letI := asGroup B
  letI := asGroup C
  let g' : B.G →+ C.G := AddMonoidHom.mk' g.toFun g.map_add
  obtain ⟨a, hainj⟩ := ha
  obtain ⟨c, hcinj⟩ := hc
  let rep (q : C.G) : B.G := if h : ∃ y, g' y = q then h.choose else 0
  have hrep (x : B.G) : g' (rep (g' x)) = g' x := by
    have h : ∃ y, g' y = g' x := ⟨x, rfl⟩
    simpa only [rep, dif_pos h] using h.choose_spec
  have hw (x : B.G) : ∃ z, f.toFun z = x - rep (g' x) := by
    apply he.2
    change g' (x - rep (g' x)) = 0
    rw [map_sub, hrep, sub_self]
  let e : Fin m × Fin n ≃ Fin (m * n) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun x => e (a (hw x).choose, c (g' x)), ?_⟩
  intro x y h
  have hp := e.injective h
  have hq := hcinj _ _ (congrArg Prod.snd hp)
  have hz := hainj _ _ (congrArg Prod.fst hp)
  have hd := congrArg f.toFun hz
  rw [(hw x).choose_spec, (hw y).choose_spec, hq] at hd
  exact sub_left_injective hd

private theorem schemeBound (S : ProperOneDimZSchemeBrauerData) :
    CardLe S.BrX.G
      (prodFin S.stalkBound * prodFin (fun j => realPlaceBound (S.comp j).r1)) := by
  classical
  obtain ⟨a, ha⟩ := piBound S.stalkBound S.stalkFin
  obtain ⟨c, hc⟩ := piBound _ (fun j => componentBound (S.comp j))
  obtain ⟨b, hb⟩ := exactBound S.delta S.pullback S.norm_exact
    ⟨fun x => a (S.h1Decomp x), fun x y h => S.h1Decomp_inj x y (ha _ _ h)⟩
    ⟨fun x => c (S.normDecomp x), fun x y h => S.normDecomp_inj x y (hc _ _ h)⟩
  intro φ
  by_contra! h
  have hinj : Function.Injective (fun i => b (S.redMap.toFun (φ i))) := by
    intro i j he
    by_contra hne
    exact h i j hne (S.red_inj _ _ (hb _ _ he))
  have := Fin.le_of_injective _ hinj
  omega

end OMA.P_mo_469423

open OMA.P_mo_469423

theorem OMA.solution : type_of% @OMA.S_mo_469423.main := by
  refine ⟨fun r => ⟨evenEquiv r, (evenEquiv r).symm, (evenEquiv r).left_inv,
    (evenEquiv r).right_inv⟩, componentBound, ?_, ?_, schemeBound⟩
  · intro D hd x
    obtain ⟨f, hf⟩ := componentBound D
    apply hf
    apply Fin.ext
    have hx := (f x).isLt
    have hz := (f D.BrO.zero).isLt
    have hb : realPlaceBound D.r1 = 1 := by rw [hd]; rfl
    omega
  · intro D hd
    simpa [hd, realPlaceBound] using componentBound D
