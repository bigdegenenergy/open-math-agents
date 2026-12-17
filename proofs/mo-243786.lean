import OMAStatements.S_mo_243786
import Mathlib

open OMA.S_mo_243786
namespace OMA.P_mo_243786

section P1
variable {C : Cat}

theorem ra {W X Y Y' Z : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y} {h : C.Hom Y' Z} {k : C.Hom X Y'}
    (e : C.comp f g = C.comp h k) (r : C.Hom W X) :
    C.comp f (C.comp g r) = C.comp h (C.comp k r) := by
  rw [← C.assoc, e, C.assoc]

theorem ra1 {W X Y Z : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y} {h : C.Hom X Z}
    (e : C.comp f g = h) (r : C.Hom W X) : C.comp f (C.comp g r) = C.comp h r := by
  rw [← C.assoc, e]

variable {A M : S_mo_243786.Monad C} (L : DistLaw A M)

abbrev AM : S_mo_243786.Monad C where
  F := { obj := fun X => A.F.obj (M.F.obj X)
         map := fun f => A.F.map (M.F.map f)
         map_id := fun X => by simp only [M.F.map_id, A.F.map_id]
         map_comp := fun g f => by simp only [M.F.map_comp, A.F.map_comp] }
  eta := fun X => C.comp (A.eta (M.F.obj X)) (M.eta X)
  mu := fun X => C.comp (A.F.map (M.mu X))
    (C.comp (A.mu (M.F.obj (M.F.obj X))) (A.F.map (L.lam (M.F.obj X))))
  eta_nat := fun f => by
    dsimp only
    rw [ra (A.eta_nat _), M.eta_nat, C.assoc]
  mu_nat := fun f => by
    dsimp only
    simp only [C.assoc]
    rw [ra1 (A.F.map_comp _ _).symm, M.mu_nat, A.F.map_comp, C.assoc, ra (A.mu_nat _),
      ← A.F.map_comp, L.lam_nat, A.F.map_comp]
  left_unit := fun X => by
    dsimp only
    simp only [C.assoc]
    rw [ra (A.eta_nat _), ra1 (A.left_unit _), C.id_comp, L.unit_mul, ← A.F.map_comp,
      M.left_unit, A.F.map_id]
  right_unit := fun X => by
    dsimp only
    simp only [C.assoc, M.F.map_comp, A.F.map_comp]
    rw [ra1 (A.F.map_comp _ _).symm, L.unit_add, ra1 (A.right_unit _), C.id_comp,
      ← A.F.map_comp, M.right_unit, A.F.map_id]
  assoc := fun X => by
    dsimp only
    have e2 : ∀ {W : C.Obj}
        (r : C.Hom W (A.F.obj (M.F.obj (A.F.obj (A.F.obj (M.F.obj (M.F.obj X))))))),
        C.comp (A.F.map (A.mu (M.F.obj (M.F.obj (M.F.obj X)))))
          (C.comp (A.F.map (A.F.map (L.lam (M.F.obj (M.F.obj X)))))
            (C.comp (A.F.map (L.lam (A.F.obj (M.F.obj (M.F.obj X))))) r)) =
        C.comp (A.F.map (L.lam (M.F.obj (M.F.obj X))))
          (C.comp (A.F.map (M.F.map (A.mu (M.F.obj (M.F.obj X))))) r) := by
      intro W r
      rw [← C.assoc (A.F.map (A.F.map _)), ← A.F.map_comp, ← C.assoc, ← A.F.map_comp,
        ← L.mult_add, A.F.map_comp, C.assoc]
    simp only [C.assoc, M.F.map_comp, A.F.map_comp]
    conv_lhs =>
      rw [ra1 (A.F.map_comp _ _).symm, L.mult_mul, A.F.map_comp, A.F.map_comp]
    simp only [C.assoc]
    conv_lhs =>
      rw [← ra (A.mu_nat _), ra1 (A.F.map_comp _ _).symm, M.assoc, A.F.map_comp]
    simp only [C.assoc]
    conv_lhs =>
      rw [ra (A.mu_nat (M.F.map (L.lam (M.F.obj X)))),
        ra (A.mu_nat (L.lam (M.F.obj (M.F.obj X)))), ra (A.assoc _),
        ← A.F.map_comp (A.F.map (M.F.map (L.lam (M.F.obj X))))
          (L.lam (M.F.obj (A.F.obj (M.F.obj X)))),
        L.lam_nat (L.lam (M.F.obj X)), A.F.map_comp, e2]
    conv_rhs =>
      rw [ra1 (A.F.map_comp _ _).symm, ← L.lam_nat, A.F.map_comp]
    simp only [C.assoc]
    conv_rhs =>
      rw [← ra (A.mu_nat _)]

section TB
theorem hμr (c : C.Obj) (act : C.Hom (A.F.obj (M.F.obj c)) c)
    (hμ : C.comp act (C.comp (A.F.map (M.mu c)) (C.comp (A.mu (M.F.obj (M.F.obj c)))
      (A.F.map (L.lam (M.F.obj c))))) = C.comp act (A.F.map (M.F.map act)))
    {W : C.Obj} (r : C.Hom W (A.F.obj (M.F.obj (A.F.obj (M.F.obj c))))) :
    C.comp act (C.comp (A.F.map (M.F.map act)) r) =
      C.comp act (C.comp (A.F.map (M.mu c)) (C.comp (A.mu (M.F.obj (M.F.obj c)))
        (C.comp (A.F.map (L.lam (M.F.obj c))) r))) := by
  rw [← C.assoc act, ← hμ]; simp only [C.assoc]

theorem tb_add_eta (c : C.Obj) (act : C.Hom (A.F.obj (M.F.obj c)) c)
    (hη : C.comp act (C.comp (A.eta (M.F.obj c)) (M.eta c)) = C.id c) : C.comp (C.comp act (A.F.map (M.eta c))) (A.eta c) = C.id c := by
  rw [C.assoc, A.eta_nat]; exact hη

theorem tb_mul_eta (c : C.Obj) (act : C.Hom (A.F.obj (M.F.obj c)) c)
    (hη : C.comp act (C.comp (A.eta (M.F.obj c)) (M.eta c)) = C.id c) : C.comp (C.comp act (A.eta (M.F.obj c))) (M.eta c) = C.id c := by
  rw [C.assoc]; exact hη

theorem tb_add_mu (c : C.Obj) (act : C.Hom (A.F.obj (M.F.obj c)) c)
    (hμ : C.comp act (C.comp (A.F.map (M.mu c)) (C.comp (A.mu (M.F.obj (M.F.obj c)))
      (A.F.map (L.lam (M.F.obj c))))) = C.comp act (A.F.map (M.F.map act))) : C.comp (C.comp act (A.F.map (M.eta c))) (A.mu c) =
    C.comp (C.comp act (A.F.map (M.eta c))) (A.F.map (C.comp act (A.F.map (M.eta c)))) := by
  simp only [C.assoc]
  conv_rhs =>
    rw [← A.F.map_comp, ra (M.eta_nat (X := A.F.obj (M.F.obj c)) act).symm, A.F.map_comp,
      A.F.map_comp, hμr L c act hμ, ra1 (A.F.map_comp _ _).symm, L.unit_mul, ← ra (A.mu_nat _),
      ra1 (A.F.map_comp _ _).symm, M.left_unit, A.F.map_id, C.id_comp, ← A.mu_nat]

theorem tb_mul_mu (c : C.Obj) (act : C.Hom (A.F.obj (M.F.obj c)) c)
    (hμ : C.comp act (C.comp (A.F.map (M.mu c)) (C.comp (A.mu (M.F.obj (M.F.obj c)))
      (A.F.map (L.lam (M.F.obj c))))) = C.comp act (A.F.map (M.F.map act))) : C.comp (C.comp act (A.eta (M.F.obj c))) (M.mu c) =
    C.comp (C.comp act (A.eta (M.F.obj c))) (M.F.map (C.comp act (A.eta (M.F.obj c)))) := by
  simp only [C.assoc]
  conv_rhs =>
    rw [M.F.map_comp, ← ra (A.eta_nat _), hμr L c act hμ, ra (A.eta_nat _), ra1 (A.left_unit _), C.id_comp,
      L.unit_add, A.eta_nat]

theorem tb_distrib (c : C.Obj) (act : C.Hom (A.F.obj (M.F.obj c)) c)
    (hμ : C.comp act (C.comp (A.F.map (M.mu c)) (C.comp (A.mu (M.F.obj (M.F.obj c)))
      (A.F.map (L.lam (M.F.obj c))))) = C.comp act (A.F.map (M.F.map act))) : C.comp (C.comp act (A.eta (M.F.obj c))) (M.F.map (C.comp act (A.F.map (M.eta c)))) =
    C.comp (C.comp act (A.F.map (M.eta c)))
      (C.comp (A.F.map (C.comp act (A.eta (M.F.obj c)))) (L.lam c)) := by
  trans C.comp act (L.lam c)
  · simp only [C.assoc]
    rw [← A.eta_nat, M.F.map_comp, A.F.map_comp, C.assoc, hμr L c act hμ, ra1 (A.F.map_comp _ _).symm,
      ← L.lam_nat, A.F.map_comp, C.assoc, A.eta_nat (L.lam c), ← ra (A.mu_nat _),
      ra1 (A.left_unit _), C.id_comp, ra1 (A.F.map_comp _ _).symm, M.right_unit, A.F.map_id,
      C.id_comp]
  · simp only [C.assoc]
    rw [ra1 (A.F.map_comp _ _).symm, ra (M.eta_nat (X := A.F.obj (M.F.obj c)) act).symm,
      A.F.map_comp, A.F.map_comp]
    simp only [C.assoc]
    rw [hμr L c act hμ, ra1 (A.F.map_comp _ _).symm, L.unit_mul, ← ra (A.mu_nat _),
      ra1 (A.F.map_comp _ _).symm, M.left_unit, A.F.map_id, C.id_comp, ra1 (A.right_unit _),
      C.id_comp]

theorem rt1 (c : C.Obj) (act : C.Hom (A.F.obj (M.F.obj c)) c)
    (hμ : C.comp act (C.comp (A.F.map (M.mu c)) (C.comp (A.mu (M.F.obj (M.F.obj c)))
      (A.F.map (L.lam (M.F.obj c))))) = C.comp act (A.F.map (M.F.map act))) : C.comp (C.comp act (A.F.map (M.eta c))) (A.F.map (C.comp act (A.eta (M.F.obj c)))) =
    act := by
  simp only [C.assoc]
  rw [← A.F.map_comp, ra (M.eta_nat (X := A.F.obj (M.F.obj c)) act).symm, A.F.map_comp,
    A.F.map_comp, hμr L c act hμ, ra1 (A.F.map_comp _ _).symm, L.unit_mul, ← ra (A.mu_nat _),
    ra1 (A.F.map_comp _ _).symm, M.left_unit, A.F.map_id, C.id_comp, A.right_unit, C.comp_id]
end TB

section FB
theorem fb_eta (c : C.Obj) (ad : C.Hom (A.F.obj c) c) (ml : C.Hom (M.F.obj c) c)
    (h_ae : C.comp ad (A.eta c) = C.id c) (h_me : C.comp ml (M.eta c) = C.id c) : C.comp (C.comp ad (A.F.map ml)) (C.comp (A.eta (M.F.obj c)) (M.eta c)) = C.id c := by
  simp only [C.assoc]
  rw [ra (A.eta_nat ml), ra1 h_ae, C.id_comp, h_me]

theorem fb_mu (c : C.Obj) (ad : C.Hom (A.F.obj c) c) (ml : C.Hom (M.F.obj c) c)
    (h_am : C.comp ad (A.mu c) = C.comp ad (A.F.map ad)) (h_mm : C.comp ml (M.mu c) = C.comp ml (M.F.map ml))
    (h_d : C.comp ml (M.F.map ad) = C.comp ad (C.comp (A.F.map ml) (L.lam c))) : C.comp (C.comp ad (A.F.map ml)) (C.comp (A.F.map (M.mu c))
      (C.comp (A.mu (M.F.obj (M.F.obj c))) (A.F.map (L.lam (M.F.obj c))))) =
    C.comp (C.comp ad (A.F.map ml)) (A.F.map (M.F.map (C.comp ad (A.F.map ml)))) := by
  have hd' : ∀ {W : C.Obj} (r : C.Hom W (M.F.obj (A.F.obj c))),
      C.comp ad (C.comp (A.F.map ml) (C.comp (L.lam c) r)) = C.comp ml (C.comp (M.F.map ad) r) := by
    intro W r
    rw [← C.assoc (A.F.map ml), ← C.assoc ad, ← h_d, C.assoc]
  simp only [C.assoc]
  conv_lhs =>
    rw [ra1 (A.F.map_comp _ _).symm, h_mm, A.F.map_comp, C.assoc, ra (A.mu_nat _),
      ra (A.mu_nat _), ra h_am, ra1 (A.F.map_comp _ _).symm, ra1 (A.F.map_comp _ _).symm,
      ← A.F.map_comp]
  simp only [C.assoc]
  conv_lhs => rw [L.lam_nat, hd']
  conv_rhs => rw [M.F.map_comp, ← A.F.map_comp]

theorem rt2a (c : C.Obj) (ad : C.Hom (A.F.obj c) c) (ml : C.Hom (M.F.obj c) c) (h_me : C.comp ml (M.eta c) = C.id c) : C.comp (C.comp ad (A.F.map ml)) (A.F.map (M.eta c)) = ad := by
  rw [C.assoc, ← A.F.map_comp, h_me, A.F.map_id, C.comp_id]

theorem rt2b (c : C.Obj) (ad : C.Hom (A.F.obj c) c) (ml : C.Hom (M.F.obj c) c) (h_ae : C.comp ad (A.eta c) = C.id c) : C.comp (C.comp ad (A.F.map ml)) (A.eta (M.F.obj c)) = ml := by
  rw [C.assoc, A.eta_nat, ← C.assoc, h_ae, C.id_comp]
end FB

def toB (a : MonadAlg (AM L)) : DistBialg L where
  carrier := a.carrier
  addAct := C.comp a.act (A.F.map (M.eta a.carrier))
  mulAct := C.comp a.act (A.eta (M.F.obj a.carrier))
  add_eta := tb_add_eta a.carrier a.act a.act_eta
  add_mu := tb_add_mu L a.carrier a.act a.act_mu
  mul_eta := tb_mul_eta a.carrier a.act a.act_eta
  mul_mu := tb_mul_mu L a.carrier a.act a.act_mu
  distrib := tb_distrib L a.carrier a.act a.act_mu

def fromB (b : DistBialg L) : MonadAlg (AM L) where
  carrier := b.carrier
  act := C.comp b.addAct (A.F.map b.mulAct)
  act_eta := fb_eta b.carrier b.addAct b.mulAct b.add_eta b.mul_eta
  act_mu := fb_mu L b.carrier b.addAct b.mulAct b.add_mu b.mul_mu b.distrib

theorem part1 : ∀ (C : Cat) (A M : S_mo_243786.Monad C) (L : DistLaw A M),
      ∃ (AM : S_mo_243786.Monad C),
        (∀ X, AM.F.obj X = A.F.obj (M.F.obj X)) ∧
        (∃ (toBialg : MonadAlg AM → DistBialg L)
           (fromBialg : DistBialg L → MonadAlg AM),
          (∀ a, fromBialg (toBialg a) = a) ∧
          (∀ b, toBialg (fromBialg b) = b)) := by
  intro C A M L
  refine ⟨AM L, fun _ => rfl, toB L, fromB L, ?_, ?_⟩
  · intro a
    obtain ⟨c, act, p, q⟩ := a
    have h : C.comp (C.comp act (A.F.map (M.eta c))) (A.F.map (C.comp act (A.eta (M.F.obj c)))) = act :=
      rt1 L c act q
    unfold fromB toB
    dsimp only
    congr
  · intro b
    obtain ⟨c, ad, ml, p1, p2, p3, p4, p5⟩ := b
    have h1 := rt2a c ad ml p3
    have h2 := rt2b c ad ml p1
    unfold fromB toB
    dsimp only
    congr
end P1
theorem fss_castAdd {X : Type} {k : Nat} (js : Fin (k+1) → Nat) (xs : ∀ i : Fin (k+1), Fin (js i) → X)
    (i : Fin (finSum (fun j : Fin k => js j.castSucc))) :
    finSumSplit js xs (Fin.castAdd (js (Fin.last k)) i : Fin (finSum js)) =
      finSumSplit (fun j : Fin k => js j.castSucc) (fun j => xs j.castSucc) i := by
  simp only [finSumSplit, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta]

theorem fss_natAdd {X : Type} {k : Nat} (js : Fin (k+1) → Nat) (xs : ∀ i : Fin (k+1), Fin (js i) → X)
    (j : Fin (js (Fin.last k))) :
    finSumSplit js xs (Fin.natAdd (finSum (fun j : Fin k => js j.castSucc)) j : Fin (finSum js)) =
      xs (Fin.last k) j := by
  simp only [finSumSplit, Fin.val_natAdd]
  rw [dif_neg (by omega)]
  congr 1
  ext
  simp

theorem fpi_cs {k : Nat} (js : Fin (k+1) → Nat) (idx : Fin (finProd js)) (i : Fin k) :
    finProdIndex js idx i.castSucc =
      finProdIndex (fun j : Fin k => js j.castSucc)
        ⟨idx.val / js (Fin.last k), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩ i := by
  simp only [finProdIndex, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
  rfl

theorem fpi_last {k : Nat} (js : Fin (k+1) → Nat) (idx : Fin (finProd js)) :
    (finProdIndex js idx (Fin.last k)).val = idx.val % js (Fin.last k) := by
  simp only [finProdIndex, Fin.val_last, lt_irrefl, ↓reduceDIte]
  rfl


section P2
variable {X : Type}

def CS (R : CommSemiringOn X) : CommSemiring X where
  add := R.add
  zero := R.zero
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := fun a => (R.add_comm a R.zero).trans (R.zero_add a)
  add_comm := R.add_comm
  nsmul := fun n a => @nsmulRec X ⟨R.zero⟩ ⟨R.add⟩ n a
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun a => (R.mul_comm a R.one).trans (R.one_mul a)
  zero_mul := R.zero_mul
  mul_zero := fun a => (R.mul_comm a R.zero).trans (R.zero_mul a)
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  mul_comm := R.mul_comm
  npow := fun n a => @npowRec X ⟨R.one⟩ ⟨R.mul⟩ n a

structure UC (X : Type) where
  ev : ∀ n, (Fin n → X) → X
  ev_id : ∀ x, ev 1 (fun _ => x) = x
  ev_sym : ∀ n (σ : FinPerm n) (xs : Fin n → X), ev n xs = ev n (fun i => xs (σ.toFun i))
  ev_comp : ∀ k (js : Fin k → Nat) (xs : ∀ i : Fin k, Fin (js i) → X),
    ev (finSum js) (finSumSplit js xs) = ev k (fun i => ev (js i) (xs i))

def swap2 : FinPerm 2 := ⟨![1, 0], ![1, 0], by decide, by decide⟩
def cyc3 : FinPerm 3 := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

namespace UC
variable (U : UC X)

theorem congr' {n m : Nat} (h : n = m) (xs : Fin n → X) (ys : Fin m → X)
    (H : ∀ i, xs i = ys (Fin.cast h i)) : U.ev n xs = U.ev m ys := by
  subst h; congr 1; funext i; exact H i

theorem ev0 (xs ys : Fin 0 → X) : U.ev 0 xs = U.ev 0 ys := by
  congr 1; funext i; exact i.elim0

theorem ev1 (xs : Fin 1 → X) : U.ev 1 xs = xs 0 := by
  calc U.ev 1 xs = U.ev 1 (fun _ => xs 0) := by congr 1; funext i; rw [Subsingleton.elim i 0]
    _ = xs 0 := U.ev_id _

theorem snoc (n : Nat) (xs : Fin (n+1) → X) :
    U.ev (n+1) xs = U.ev 2 ![U.ev n (fun i => xs i.castSucc), xs (Fin.last n)] := by
  let ys : ∀ i : Fin 2, Fin ((![n, 1] : Fin 2 → Nat) i) → X :=
    fun i j => xs ⟨min (i.val * n + j.val) n, by omega⟩
  have h1 := U.ev_comp 2 ![n, 1] ys
  have hs : n + 1 = finSum (![n, 1] : Fin 2 → Nat) := by simp [finSum]
  have hA : ∀ j : Fin (finSum (![n, 1] : Fin 2 → Nat)), ∀ hj : j.val < n + 1,
      finSumSplit ![n, 1] ys j = xs ⟨j.val, hj⟩ := by
    intro j hj
    have e0 : (![n, 1] : Fin 2 → ℕ) (Fin.castSucc ⟨0, Nat.zero_lt_one⟩) = n := rfl
    simp only [ys, finSumSplit, finSum, e0, Nat.zero_add, Nat.not_lt_zero, ↓reduceDIte]
    split
    · congr 1; apply Fin.ext; simp only [Fin.val_mk, Fin.val_castSucc]
      (first | omega | (simp; done) | (simp; omega))
    · congr 1; apply Fin.ext; simp only [Fin.val_mk, Fin.val_castSucc]
      (first | omega | (simp; done) | (simp; omega))
  have hA' : ∀ j : Fin (finSum (![n, 1] : Fin 2 → Nat)),
      finSumSplit ![n, 1] ys j = xs (Fin.cast hs.symm j) := by
    intro j
    have hj : j.val < n + 1 := by have := j.isLt; simp [finSum] at this; omega
    exact hA j hj
  have hB : (fun i : Fin 2 => U.ev ((![n, 1] : Fin 2 → Nat) i) (ys i)) =
      ![U.ev n (fun i => xs i.castSucc), xs (Fin.last n)] := by
    funext i
    fin_cases i
    · show U.ev n (fun j : Fin n => xs ⟨min (0 * n + j.val) n, _⟩) = U.ev n (fun i => xs i.castSucc)
      congr 1; funext j; congr 1; apply Fin.ext; have := j.isLt
      (first | omega | (simp; done) | (simp; omega))
    · show U.ev 1 (fun j : Fin 1 => xs ⟨min (1 * n + j.val) n, _⟩) = xs (Fin.last n)
      rw [U.ev1]; congr 1; apply Fin.ext
      (first | omega | (simp; done) | (simp; omega))
  exact (U.congr' hs.symm _ xs hA').symm.trans (h1.trans (congrArg (U.ev 2) hB))

theorem comm2 (a b : X) : U.ev 2 ![a, b] = U.ev 2 ![b, a] := by
  rw [U.ev_sym 2 swap2 ![a, b]]; congr 1; funext i; fin_cases i <;> rfl

theorem zero_add2 (a : X) : U.ev 2 ![U.ev 0 Fin.elim0, a] = a := by
  have h := U.snoc 0 (fun _ => a)
  rw [U.ev_id] at h
  rw [U.ev0 Fin.elim0 (fun _ => a)]
  exact h.symm

theorem assoc2 (a b c : X) : U.ev 2 ![U.ev 2 ![a, b], c] = U.ev 2 ![a, U.ev 2 ![b, c]] := by
  have e1 : (fun i : Fin 2 => (![a, b, c] : Fin 3 → X) i.castSucc) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i : Fin 2 => (![b, c, a] : Fin 3 → X) i.castSucc) = ![b, c] := by
    funext i; fin_cases i <;> rfl
  have e3 : (fun i => (![a, b, c] : Fin 3 → X) (cyc3.toFun i)) = ![b, c, a] := by
    funext i; fin_cases i <;> rfl
  have h1 := U.snoc 2 ![a, b, c]
  have h2 := U.snoc 2 ![b, c, a]
  have h3 := U.ev_sym 3 cyc3 ![a, b, c]
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  rw [U.comm2 a (U.ev 2 ![b, c])]
  exact h1.symm.trans (h3.trans h2)
end UC

def addU (A : OperadPairAlgOn comComPair X) : UC X where
  ev := fun n xs => A.evalAdd (n := n) () xs
  ev_id := A.evalAdd_id
  ev_sym := fun _ σ xs => A.evalAdd_sym σ () xs
  ev_comp := fun _ js xs => A.evalAdd_comp js () (fun _ => ()) xs

def mulU (A : OperadPairAlgOn comComPair X) : UC X where
  ev := fun n xs => A.evalMul (n := n) () xs
  ev_id := A.evalMul_id
  ev_sym := fun _ σ xs => A.evalMul_sym σ () xs
  ev_comp := fun _ js xs => A.evalMul_comp js () (fun _ => ()) xs

theorem zero_mul' (A : OperadPairAlgOn comComPair X) (a : X) :
    A.evalMul (n := 2) () ![A.evalAdd (n := 0) () Fin.elim0, a] = A.evalAdd (n := 0) () Fin.elim0 := by
  have h := A.distrib (k := 2) ![0, 1] () (fun _ => ()) (fun _ _ => a)
  have e : (fun i : Fin 2 => A.evalAdd (n := (![0, 1] : Fin 2 → Nat) i) () (fun _ => a)) =
      ![A.evalAdd (n := 0) () Fin.elim0, a] := by
    funext i; fin_cases i
    · exact (addU A).ev0 _ _
    · exact A.evalAdd_id a
  have hp : finProd (![0, 1] : Fin 2 → Nat) = 0 := rfl
  calc A.evalMul (n := 2) () ![A.evalAdd (n := 0) () Fin.elim0, a]
      = A.evalMul (n := 2) () (fun i : Fin 2 => A.evalAdd (n := (![0, 1] : Fin 2 → Nat) i) () (fun _ => a)) :=
        (congrArg (A.evalMul (n := 2) ()) e).symm
    _ = _ := h
    _ = _ := (addU A).congr' hp _ _ (fun i => (Fin.cast hp i).elim0)

theorem left_distrib' (A : OperadPairAlgOn comComPair X) (a b c : X) :
    A.evalMul (n := 2) () ![a, A.evalAdd (n := 2) () ![b, c]] =
      A.evalAdd (n := 2) () ![A.evalMul (n := 2) () ![a, b], A.evalMul (n := 2) () ![a, c]] := by
  let xs : ∀ i : Fin 2, Fin ((![1, 2] : Fin 2 → Nat) i) → X :=
    fun i j => if i.val = 0 then a else if j.val = 0 then b else c
  have h := A.distrib (k := 2) ![1, 2] () (fun _ => ()) xs
  have e : (fun i : Fin 2 => A.evalAdd (n := (![1, 2] : Fin 2 → Nat) i) () (xs i)) =
      ![a, A.evalAdd (n := 2) () ![b, c]] := by
    funext i; fin_cases i
    · exact (addU A).ev1 _
    · show A.evalAdd (n := 2) () _ = A.evalAdd (n := 2) () _
      congr 1; funext j; fin_cases j <;> rfl
  have hp : finProd (![1, 2] : Fin 2 → Nat) = 2 := rfl
  calc A.evalMul (n := 2) () ![a, A.evalAdd (n := 2) () ![b, c]]
      = A.evalMul (n := 2) () (fun i : Fin 2 => A.evalAdd (n := (![1, 2] : Fin 2 → Nat) i) () (xs i)) :=
        (congrArg (A.evalMul (n := 2) ()) e).symm
    _ = _ := h
    _ = _ := by
      refine (addU A).congr' hp _ _ (fun idx => ?_)
      obtain ⟨v, hv⟩ := idx
      have hv2 : v < 2 := hv
      interval_cases v
      · show A.evalMul (n := 2) () _ = A.evalMul (n := 2) () _
        congr 1; funext i; fin_cases i <;> rfl
      · show A.evalMul (n := 2) () _ = A.evalMul (n := 2) () _
        congr 1; funext i; fin_cases i <;> rfl

def toRig (A : OperadPairAlgOn comComPair X) : CommSemiringOn X where
  zero := A.evalAdd (n := 0) () Fin.elim0
  one := A.evalMul (n := 0) () Fin.elim0
  add := fun a b => A.evalAdd (n := 2) () ![a, b]
  mul := fun a b => A.evalMul (n := 2) () ![a, b]
  add_assoc := (addU A).assoc2
  zero_add := (addU A).zero_add2
  add_comm := (addU A).comm2
  mul_assoc := (mulU A).assoc2
  one_mul := (mulU A).zero_add2
  mul_comm := (mulU A).comm2
  zero_mul := zero_mul' A
  left_distrib := left_distrib' A

theorem prod_split {M : Type} [CommMonoid M] : ∀ {k : Nat} (js : Fin k → Nat)
    (xs : ∀ i : Fin k, Fin (js i) → M), ∏ idx, finSumSplit js xs idx = ∏ i, ∏ j, xs i j
  | 0, js, xs => by
    exact (Fin.prod_univ_zero (fun idx : Fin 0 => finSumSplit js xs idx)).trans
      (Fin.prod_univ_zero _).symm
  | k+1, js, xs => by
    rw [Fin.prod_univ_castSucc]
    refine (Fin.prod_univ_add (a := finSum (fun i : Fin k => js i.castSucc)) (b := js (Fin.last k))
      (fun idx => finSumSplit js xs idx)).trans ?_
    simp only [fss_castAdd, fss_natAdd]
    rw [prod_split (fun i : Fin k => js i.castSucc) (fun i => xs i.castSucc)]

theorem sum_split {M : Type} [AddCommMonoid M] : ∀ {k : Nat} (js : Fin k → Nat)
    (xs : ∀ i : Fin k, Fin (js i) → M), ∑ idx, finSumSplit js xs idx = ∑ i, ∑ j, xs i j
  | 0, js, xs => by
    exact (Fin.sum_univ_zero (fun idx : Fin 0 => finSumSplit js xs idx)).trans
      (Fin.sum_univ_zero _).symm
  | k+1, js, xs => by
    rw [Fin.sum_univ_castSucc]
    refine (Fin.sum_univ_add (a := finSum (fun i : Fin k => js i.castSucc)) (b := js (Fin.last k))
      (fun idx => finSumSplit js xs idx)).trans ?_
    simp only [fss_castAdd, fss_natAdd]
    rw [sum_split (fun i : Fin k => js i.castSucc) (fun i => xs i.castSucc)]

theorem dist_lemma {S : Type} [CommSemiring S] : ∀ {k : Nat} (js : Fin k → Nat)
    (xs : ∀ i : Fin k, Fin (js i) → S),
    ∏ i, ∑ j, xs i j = ∑ idx : Fin (finProd js), ∏ i, xs i (finProdIndex js idx i)
  | 0, js, xs => by
    show _ = ∑ idx : Fin 1, _
    simp
  | k+1, js, xs => by
    rw [Fin.prod_univ_castSucc, dist_lemma (fun i : Fin k => js i.castSucc) (fun i => xs i.castSucc),
      Finset.sum_mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp finProdFinEquiv
      (fun idx : Fin (finProd (fun i : Fin k => js i.castSucc) * js (Fin.last k)) =>
        ∏ i, xs i (finProdIndex js idx i)))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hm : 0 < js (Fin.last k) := b.pos
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      refine congrArg (xs i.castSucc) (Eq.trans ?_ (fpi_cs js (finProdFinEquiv (a, b)) i).symm)
      congr 1
      apply Fin.ext
      show a.val = (b.val + js (Fin.last k) * a.val) / js (Fin.last k)
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
    · congr 1
      apply Fin.ext
      refine Eq.trans ?_ (fpi_last js (finProdFinEquiv (a, b))).symm
      show b.val = (b.val + js (Fin.last k) * a.val) % js (Fin.last k)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]

def fromRig (R : CommSemiringOn X) : OperadPairAlgOn comComPair X :=
  letI := CS R
  { evalAdd := fun {n} _ xs => ∑ i : Fin n, xs i
    evalAdd_id := fun x => by simp
    evalAdd_sym := fun σ _ xs =>
      (Equiv.sum_comp ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩ xs).symm
    evalAdd_comp := fun js _ _ xs => sum_split js xs
    evalMul := fun {n} _ xs => ∏ i : Fin n, xs i
    evalMul_id := fun x => by simp
    evalMul_sym := fun σ _ xs =>
      (Equiv.prod_comp ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩ xs).symm
    evalMul_comp := fun js _ _ xs => prod_split js xs
    distrib := fun js _ _ xs => dist_lemma js xs }

theorem csr_ext {R S : CommSemiringOn X} (h0 : R.zero = S.zero) (h1 : R.one = S.one)
    (ha : R.add = S.add) (hm : R.mul = S.mul) : R = S := by
  obtain ⟨z, o, a, m, _, _, _, _, _, _, _, _⟩ := R
  obtain ⟨z', o', a', m', _, _, _, _, _, _, _, _⟩ := S
  dsimp only at h0 h1 ha hm
  subst h0 h1 ha hm
  rfl

theorem rt_rig (R : CommSemiringOn X) : toRig (fromRig R) = R := by
  letI := CS R
  apply csr_ext
  · exact Fin.sum_univ_zero (fun i : Fin 0 => (Fin.elim0 i : X))
  · exact Fin.prod_univ_zero (fun i : Fin 0 => (Fin.elim0 i : X))
  · funext a b; exact Fin.sum_univ_two (![a, b] : Fin 2 → X)
  · funext a b; exact Fin.prod_univ_two (![a, b] : Fin 2 → X)

theorem sum_eq (A : OperadPairAlgOn comComPair X) : ∀ n (xs : Fin n → X),
    (letI := CS (toRig A); ∑ i, xs i) = A.evalAdd (n := n) () xs
  | 0, xs => by
    letI := CS (toRig A)
    exact (Fin.sum_univ_zero xs).trans ((addU A).ev0 Fin.elim0 xs)
  | n+1, xs => by
    letI := CS (toRig A)
    have ih := sum_eq A n (fun i => xs i.castSucc)
    exact (Fin.sum_univ_castSucc xs).trans
      ((congrArg (fun s => (toRig A).add s (xs (Fin.last n))) ih).trans ((addU A).snoc n xs).symm)

theorem prod_eq (A : OperadPairAlgOn comComPair X) : ∀ n (xs : Fin n → X),
    (letI := CS (toRig A); ∏ i, xs i) = A.evalMul (n := n) () xs
  | 0, xs => by
    letI := CS (toRig A)
    exact (Fin.prod_univ_zero xs).trans ((mulU A).ev0 Fin.elim0 xs)
  | n+1, xs => by
    letI := CS (toRig A)
    have ih := prod_eq A n (fun i => xs i.castSucc)
    exact (Fin.prod_univ_castSucc xs).trans
      ((congrArg (fun s => (toRig A).mul s (xs (Fin.last n))) ih).trans ((mulU A).snoc n xs).symm)

theorem op_ext {P Q : OperadPairAlgOn comComPair X}
    (ha : ∀ n (xs : Fin n → X), P.evalAdd (n := n) () xs = Q.evalAdd () xs)
    (hm : ∀ n (xs : Fin n → X), P.evalMul (n := n) () xs = Q.evalMul () xs) : P = Q := by
  cases P; cases Q
  congr
  · funext n c xs; exact ha n xs
  · funext n c xs; exact hm n xs

theorem rt_op (A : OperadPairAlgOn comComPair X) : fromRig (toRig A) = A :=
  op_ext (fun n xs => sum_eq A n xs) (fun n xs => prod_eq A n xs)

theorem part2 : ∀ (X : Type),
      ∃ (toRig : OperadPairAlgOn comComPair X → CommSemiringOn X)
        (fromRig : CommSemiringOn X → OperadPairAlgOn comComPair X),
        (∀ A, fromRig (toRig A) = A) ∧
        (∀ R, toRig (fromRig R) = R) :=
  fun _ => ⟨toRig, fromRig, rt_op, rt_rig⟩
end P2

section P34

def ofCR (K : Type) [CommRing K] : CommRingOn K where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  zero_mul := zero_mul
  left_distrib := mul_add
  neg := Neg.neg
  add_left_neg := neg_add_cancel

def CR {Y : Type} (S : CommRingOn Y) : CommRing Y :=
  { CS S.toCommSemiringOn with
    neg := S.neg
    zsmul := fun n a => @zsmulRec Y ⟨S.zero⟩ ⟨S.add⟩ ⟨S.neg⟩
      (fun n a => @nsmulRec Y ⟨S.zero⟩ ⟨S.add⟩ n a) n a
    neg_add_cancel := S.add_left_neg }

theorem sh_ext {X Y : Type} {R : CommSemiringOn X} {S : CommSemiringOn Y} {f g : SemiringHom R S}
    (h : f.toFun = g.toFun) : f = g := by
  obtain ⟨f1, _, _, _, _⟩ := f
  obtain ⟨g1, _, _, _, _⟩ := g
  dsimp only at h
  subst h
  rfl

theorem part4a (X : Type) (R : CommSemiringOn X) :
    ∃ f : SemiringHom natRig R, ∀ f' : SemiringHom natRig R, f' = f := by
  letI := CS R
  refine ⟨⟨fun n => (n : X), Nat.cast_zero, Nat.cast_one, fun a b => Nat.cast_add a b,
    fun a b => Nat.cast_mul a b⟩, fun f' => ?_⟩
  apply sh_ext
  funext n
  induction n with
  | zero => exact f'.map_zero
  | succ n ih =>
    show f'.toFun (natRig.add n natRig.one) = ((n + 1 : ℕ) : X)
    rw [f'.map_add, ih, f'.map_one]
    exact (Nat.cast_succ n).symm

theorem part4b (Y : Type) (S : CommRingOn Y) :
    ∃ f : SemiringHom intRing.toCommSemiringOn S.toCommSemiringOn,
      ∀ f' : SemiringHom intRing.toCommSemiringOn S.toCommSemiringOn, f' = f := by
  letI := CR S
  refine ⟨⟨fun n => (n : Y), Int.cast_zero, Int.cast_one, fun a b => Int.cast_add a b,
    fun a b => Int.cast_mul a b⟩, fun f' => ?_⟩
  apply sh_ext
  funext n
  let φ : ℤ →+* Y :=
    { toFun := f'.toFun, map_one' := f'.map_one, map_mul' := f'.map_mul,
      map_zero' := f'.map_zero, map_add' := f'.map_add }
  exact eq_intCast φ n

theorem part3 (X : Type) (R : CommSemiringOn X) :
    ∃ (K : Type) (KR : CommRingOn K) (ι : SemiringHom R KR.toCommSemiringOn),
        ∀ (Y : Type) (S : CommRingOn Y) (f : SemiringHom R S.toCommSemiringOn),
          ∃ (g : SemiringHom KR.toCommSemiringOn S.toCommSemiringOn),
            (∀ x : X, g.toFun (ι.toFun x) = f.toFun x) ∧
            (∀ g' : SemiringHom KR.toCommSemiringOn S.toCommSemiringOn,
              (∀ x : X, g'.toFun (ι.toFun x) = f.toFun x) → g' = g) := by
  let G : Set (FreeCommRing X) :=
    {z | (∃ a b, z = FreeCommRing.of (R.add a b) - (FreeCommRing.of a + FreeCommRing.of b)) ∨
      (∃ a b, z = FreeCommRing.of (R.mul a b) - FreeCommRing.of a * FreeCommRing.of b) ∨
      z = FreeCommRing.of R.zero ∨ z = FreeCommRing.of R.one - 1}
  let I : Ideal (FreeCommRing X) := Ideal.span G
  have hmk : ∀ z ∈ G, Ideal.Quotient.mk I z = 0 :=
    fun z hz => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hz)
  refine ⟨FreeCommRing X ⧸ I, ofCR _, ⟨fun x => Ideal.Quotient.mk I (FreeCommRing.of x), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hmk _ (Or.inr (Or.inr (Or.inl rfl)))
  · have h := hmk _ (Or.inr (Or.inr (Or.inr rfl)))
    rw [map_sub, map_one, sub_eq_zero] at h
    exact h
  · intro a b
    have h := hmk _ (Or.inl ⟨a, b, rfl⟩)
    rw [map_sub, sub_eq_zero, map_add] at h
    exact h
  · intro a b
    have h := hmk _ (Or.inr (Or.inl ⟨a, b, rfl⟩))
    rw [map_sub, sub_eq_zero, map_mul] at h
    exact h
  · intro Y S f
    letI := CR S
    let φ : FreeCommRing X →+* Y := FreeCommRing.lift f.toFun
    have hI : I ≤ RingHom.ker φ := by
      refine Ideal.span_le.2 (fun z hz => ?_)
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hz with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | rfl | rfl
      · simp only [φ, map_sub, map_add, FreeCommRing.lift_of]
        rw [f.map_add]; exact sub_self _
      · simp only [φ, map_sub, map_mul, FreeCommRing.lift_of]
        rw [f.map_mul]; exact sub_self _
      · simp only [φ, FreeCommRing.lift_of]
        exact f.map_zero
      · simp only [φ, map_sub, map_one, FreeCommRing.lift_of]
        rw [f.map_one]; exact sub_self _
    let ψ := Ideal.Quotient.lift I φ (fun z hz => RingHom.mem_ker.1 (hI hz))
    refine ⟨⟨ψ, map_zero ψ, map_one ψ, map_add ψ, map_mul ψ⟩, fun x => ?_, fun g' hg' => ?_⟩
    · show ψ (Ideal.Quotient.mk I (FreeCommRing.of x)) = f.toFun x
      rw [Ideal.Quotient.lift_mk]
      exact FreeCommRing.lift_of _ _
    · let ρ : (FreeCommRing X ⧸ I) →+* Y :=
        { toFun := g'.toFun, map_one' := g'.map_one, map_mul' := g'.map_mul,
          map_zero' := g'.map_zero, map_add' := g'.map_add }
      have hρ : ρ = ψ := by
        apply Ideal.Quotient.ringHom_ext
        apply FreeCommRing.hom_ext
        intro x
        refine (hg' x).trans ?_
        rw [RingHom.comp_apply, Ideal.Quotient.lift_mk]
        exact (FreeCommRing.lift_of _ _).symm
      apply sh_ext
      funext z
      exact DFunLike.congr_fun hρ z
end P34
end OMA.P_mo_243786

theorem OMA.solution : type_of% @OMA.S_mo_243786.main :=
  ⟨OMA.P_mo_243786.part1, OMA.P_mo_243786.part2, OMA.P_mo_243786.part3,
    OMA.P_mo_243786.part4a, OMA.P_mo_243786.part4b⟩
