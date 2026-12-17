import OMAStatements.S_mo_363844
import Mathlib.Tactic.SplitIfs

open OMA.S_mo_363844

namespace OMA.P_mo_363844

theorem face_comm (A B : E1Algebra) (n : Nat) (i : Fin (n + 2))
    (x : CycBar (tensorAlg A B) (n + 1)) :
    cycPhi A B (face (tensorAlg A B) i x) =
      (face A i (cycPhi A B x).1, face B i (cycPhi A B x).2) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
  · simp only [cycPhi, face]
    split_ifs <;> rfl

theorem degen_comm (A B : E1Algebra) (n : Nat) (i : Fin (n + 1))
    (x : CycBar (tensorAlg A B) n) :
    cycPhi A B (degen (tensorAlg A B) i x) =
      (degen A i (cycPhi A B x).1, degen B i (cycPhi A B x).2) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
  · simp only [cycPhi, degen]
    split_ifs <;> rfl

theorem cyc_comm (A B : E1Algebra) (n : Nat) (x : CycBar (tensorAlg A B) n) :
    cycPhi A B (cyclicOp (tensorAlg A B) x) =
      (cyclicOp A (cycPhi A B x).1, cyclicOp B (cycPhi A B x).2) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
  · simp only [cycPhi, cyclicOp]
    split_ifs <;> rfl

theorem cycPow_formula (A : E1Algebra) (n : Nat) (x : CycBar A n) :
    ∀ (k : Nat) (j : Fin (n + 1)),
      cyclicPow A k x j = x ⟨(j.val + n * k) % (n + 1), Nat.mod_lt _ (by omega)⟩ := by
  intro k
  induction k with
  | zero =>
    intro j
    show x j = _
    congr 1
    apply Fin.ext
    simp only [Nat.mul_zero, Nat.add_zero]
    exact (Nat.mod_eq_of_lt j.isLt).symm
  | succ k ih =>
    intro j
    show cyclicOp A (cyclicPow A k x) j = _
    simp only [cyclicOp]
    split_ifs with h
    · rw [ih]
      congr 1
      apply Fin.ext
      simp only [h, Nat.zero_add, Nat.mul_succ]
      rw [Nat.add_comm (n * k) n]
    · rw [ih]
      congr 1
      apply Fin.ext
      simp only
      have hj : j.val = (j.val - 1) + 1 := by omega
      have : j.val + n * (k + 1) = (j.val - 1 + n * k) + (n + 1) := by
        rw [Nat.mul_succ]; omega
      rw [this, Nat.add_mod_right]

theorem cycPow_id (A : E1Algebra) (n : Nat) (x : CycBar A n) :
    cyclicPow A (n + 1) x = x := by
  funext j
  rw [cycPow_formula]
  congr 1
  apply Fin.ext
  simp only
  rw [Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt j.isLt

theorem relProj (A B : E1Algebra) (x y : (tensorAlg A B).Carrier)
    (h : HH0Rel (tensorAlg A B) x y) :
    ((Quot.mk (HH0Rel A) x.1, Quot.mk (HH0Rel B) x.2) : HH0 A × HH0 B) =
      (Quot.mk (HH0Rel A) y.1, Quot.mk (HH0Rel B) y.2) := by
  obtain ⟨u, v, hx, hy⟩ := h
  subst hx; subst hy
  exact Prod.ext (Quot.sound ⟨u.1, v.1, rfl, rfl⟩) (Quot.sound ⟨u.2, v.2, rfl, rfl⟩)

def fwd (A B : E1Algebra) : HH0 (tensorAlg A B) → HH0 A × HH0 B :=
  Quot.lift (fun p => (Quot.mk (HH0Rel A) p.1, Quot.mk (HH0Rel B) p.2)) (relProj A B)

theorem hb (A B : E1Algebra) (a : A.Carrier) (b1 b2 : B.Carrier) (h : HH0Rel B b1 b2) :
    (Quot.mk (HH0Rel (tensorAlg A B)) (a, b1) : HH0 (tensorAlg A B)) =
      Quot.mk (HH0Rel (tensorAlg A B)) (a, b2) := by
  obtain ⟨u, v, hx, hy⟩ := h
  subst hx; subst hy
  apply Quot.sound
  refine ⟨(a, u), (A.one, v), ?_, ?_⟩
  · show (a, B.mul u v) = (A.mul a A.one, B.mul u v)
    rw [A.mul_one]
  · show (a, B.mul v u) = (A.mul A.one a, B.mul v u)
    rw [A.one_mul]

def inner (A B : E1Algebra) (a : A.Carrier) : HH0 B → HH0 (tensorAlg A B) :=
  Quot.lift (fun b => Quot.mk (HH0Rel (tensorAlg A B)) (a, b)) (hb A B a)

theorem ha (A B : E1Algebra) (a1 a2 : A.Carrier) (h : HH0Rel A a1 a2) :
    inner A B a1 = inner A B a2 := by
  funext q
  induction q using Quot.ind with
  | mk b =>
    obtain ⟨u, v, hx, hy⟩ := h
    subst hx; subst hy
    apply Quot.sound
    refine ⟨(u, b), (v, B.one), ?_, ?_⟩
    · show (A.mul u v, b) = (A.mul u v, B.mul b B.one)
      rw [B.mul_one]
    · show (A.mul v u, b) = (A.mul v u, B.mul B.one b)
      rw [B.one_mul]

def bwd (A B : E1Algebra) (p : HH0 A × HH0 B) : HH0 (tensorAlg A B) :=
  Quot.lift (inner A B) (ha A B) p.1 p.2

theorem kunneth (A B : E1Algebra) :
    ∃ f : HH0 (tensorAlg A B) → HH0 A × HH0 B,
      IsBijection f ∧
      ∀ (a : A.Carrier) (b : B.Carrier),
        f (Quot.mk (HH0Rel (tensorAlg A B)) (a, b)) =
          (Quot.mk (HH0Rel A) a, Quot.mk (HH0Rel B) b) := by
  refine ⟨fwd A B, ⟨bwd A B, ?_, ?_⟩, fun a b => rfl⟩
  · intro x
    induction x using Quot.ind with
    | mk p => rfl
  · intro y
    obtain ⟨qa, qb⟩ := y
    induction qa using Quot.ind with
    | mk a =>
      induction qb using Quot.ind with
      | mk b => rfl

def funAlg : E1Algebra where
  Carrier := Bool → Bool
  one := id
  mul := fun f g => f ∘ g
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl

theorem funAlg_nc : IsNoncommutative funAlg := by
  refine ⟨fun _ => true, not, ?_⟩
  intro h
  have h2 := congrFun h true
  exact Bool.noConfusion h2

end OMA.P_mo_363844

theorem OMA.solution : type_of% @OMA.S_mo_363844.main := by
  refine ⟨fun A B n => ⟨fun x => rfl, fun p => rfl, OMA.P_mo_363844.face_comm A B n,
    OMA.P_mo_363844.degen_comm A B n, OMA.P_mo_363844.cyc_comm A B n,
    OMA.P_mo_363844.cycPow_id A n⟩, OMA.P_mo_363844.kunneth,
    ⟨OMA.P_mo_363844.funAlg, OMA.P_mo_363844.funAlg_nc⟩⟩
