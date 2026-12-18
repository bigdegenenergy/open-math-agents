import OMAStatements.S_mo_219313
import Mathlib

open OMA.S_mo_219313

namespace OMA.P_mo_219313

structure Point (m : Nat) where
  val : Fin m

def pointEquiv (m : Nat) : Fin m ≃ Point m :=
  ⟨Point.mk, Point.val, fun _ => rfl, fun _ => rfl⟩

abbrev asGroup {m : Nat} (A : FinAbGroup m) : Group (Point m) :=
  letI : One (Point m) := ⟨⟨A.one⟩⟩
  letI : Mul (Point m) := ⟨fun a b => ⟨A.mul a.val b.val⟩⟩
  letI : Inv (Point m) := ⟨fun a => ⟨A.inv a.val⟩⟩
  Group.ofLeftAxioms
    (fun a b c => congrArg Point.mk (A.mul_assoc a.val b.val c.val))
    (fun a => congrArg Point.mk (A.one_mul a.val))
    (fun a => congrArg Point.mk (A.mul_left_inv a.val))

theorem lens (p : Nat) (hp : 2 ≤ p) (m : Nat) (A : FinAbGroup m) :
    ¬ IsDoubleIso (zmodGroup p (by omega)) A := by
  rintro ⟨f, g, hgf, hfg, hm⟩
  have hc := Fintype.card_congr (⟨f, g, hgf, hfg⟩ : Fin p ≃ Fin m × Fin m)
  simp only [Fintype.card_fin, Fintype.card_prod] at hc
  have hmp : m < p := by nlinarith
  haveI : NeZero p := ⟨by omega⟩
  letI : Group (Point m) := asGroup A
  letI : Fintype (Point m) := Fintype.ofEquiv (Fin m) (pointEquiv m)
  have hcard : Fintype.card (Point m) = m := by
    rw [← Fintype.card_congr (pointEquiv m), Fintype.card_fin]
  let j (a : Multiplicative (ZMod p)) : Fin p := ⟨a.toAdd.val, ZMod.val_lt _⟩
  let E : Fin m × Fin m ≃ Point m × Point m := Equiv.prodCongr (pointEquiv m) (pointEquiv m)
  let F : Multiplicative (ZMod p) →* Point m × Point m :=
    MonoidHom.mk' (fun a => E (f (j a))) (fun a b => by
      change E (f (j (a * b))) = E (A.mul (f (j a)).1 (f (j b)).1, A.mul (f (j a)).2 (f (j b)).2)
      rw [← hm]
      congr 2
      exact Fin.ext (ZMod.val_add a.toAdd b.toAdd))
  have hF : Function.Injective F := by
    intro a b h
    exact ZMod.val_injective p (congrArg Fin.val (Function.LeftInverse.injective hgf (E.injective h)))
  let a := Multiplicative.ofAdd (1 : ZMod p)
  have hpow : F a ^ m = 1 := by
    apply Prod.ext
    · change (F a).1 ^ m = 1
      simpa only [hcard] using (pow_card_eq_one (x := (F a).1))
    · change (F a).2 ^ m = 1
      simpa only [hcard] using (pow_card_eq_one (x := (F a).2))
  have hzero : a ^ m = 1 := hF (by rw [map_pow, hpow, map_one])
  have hz : (m : ZMod p) = 0 := by
    simpa [a, toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd hzero
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hmp, ZMod.val_zero] at hv
  simp [hv] at hc
  omega

theorem dicEq {n : Nat} {x y : Dic n} (hr : x.r.val = y.r.val) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  cases Fin.ext hr
  cases hb
  rfl

def rot {n : Nat} (x : Dic n) : ZMod (2 * n) := x.r.val

theorem rotMul {n : Nat} (hn : 0 < n) (x y : Dic n) :
    rot (dicMul n hn x y) =
      if x.b then rot x - rot y + (if y.b then (n : ZMod (2 * n)) else 0)
      else rot x + rot y := by
  rcases x with ⟨r, b⟩
  rcases y with ⟨s, c⟩
  have hs : s.val ≤ 2 * n := Nat.le_of_lt s.isLt
  cases b <;> cases c <;>
    simp [rot, dicMul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hs, ZMod.natCast_self, sub_eq_add_neg]

theorem boolMul {n : Nat} (hn : 0 < n) (x y : Dic n) :
    (dicMul n hn x y).b = (if x.b then !y.b else y.b) := by
  cases x with | mk r b => cases b <;> rfl

theorem assoc {n : Nat} (hn : 0 < n) (x y z : Dic n) :
    dicMul n hn (dicMul n hn x y) z = dicMul n hn x (dicMul n hn y z) := by
  have hmod : (n : ZMod (2 * n)) + n = 0 := by
    simpa only [Nat.cast_add, two_mul] using ZMod.natCast_self (2 * n)
  have hv : rot (dicMul n hn (dicMul n hn x y) z) =
      rot (dicMul n hn x (dicMul n hn y z)) := by
    cases x <;> cases y <;> cases z
    rename_i r b s c t d
    cases b <;> cases c <;> cases d <;>
      simp only [rotMul, boolMul, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] <;>
      ring_nf <;> grind
  apply dicEq
  · apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp at hv
    rwa [Nat.mod_eq_of_lt (dicMul n hn (dicMul n hn x y) z).r.isLt,
      Nat.mod_eq_of_lt (dicMul n hn x (dicMul n hn y z)).r.isLt] at hv
  · cases x <;> cases y <;> cases z
    rename_i r b s c t d
    cases b <;> cases c <;> cases d <;> rfl

def pairEquiv (n : Nat) : Dic n ≃ Fin (2 * n) × Bool :=
  ⟨fun x => (x.r, x.b), fun x => ⟨x.1, x.2⟩, fun x => by cases x; rfl, fun x => by cases x; rfl⟩

instance {n : Nat} : DecidableEq (Dic n) := fun x y =>
  decidable_of_iff (x.r.val = y.r.val ∧ x.b = y.b)
    ⟨fun h => dicEq h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

theorem kill {n m : Nat} (hn : 0 < n) (G : FinAbGroup m) (f : Dic n → Fin m)
    (hf : IsDicHom hn G f) (x : Dic n) (hx : inDicComm x) : f x = G.one := by
  rcases x with ⟨r, b⟩
  obtain ⟨hb, hr⟩ := hx
  change b = false at hb
  subst b
  change r.val % 2 = 0 at hr
  let s : Fin (2 * n) := ⟨r.val / 2, by have := r.isLt; omega⟩
  let u : Dic n := ⟨s, false⟩
  let v : Dic n := ⟨s, true⟩
  let t : Dic n := ⟨⟨0, by omega⟩, true⟩
  have h₁ : dicMul n hn u v = dicMul n hn ⟨r, false⟩ t := by
    refine dicEq ?_ rfl
    change (r.val / 2 + r.val / 2) % (2 * n) = (r.val + 0) % (2 * n)
    congr 1
    omega
  have h₂ : dicMul n hn v u = t := by
    refine dicEq ?_ rfl
    change (s.val + (2 * n - s.val) + 0) % (2 * n) = 0
    rw [Nat.add_zero, show s.val + (2 * n - s.val) = 2 * n by have := s.isLt; omega, Nat.mod_self]
  have h := (hf u v).trans ((G.mul_comm _ _).trans (hf v u).symm)
  rw [h₁, h₂, hf] at h
  have hi := congrArg (fun a => G.mul a (G.inv (f t))) h
  change G.mul (G.mul (f ⟨r, false⟩) (f t)) (G.inv (f t)) = G.mul (f t) (G.inv (f t)) at hi
  rw [G.mul_assoc, G.mul_comm (f t), G.mul_left_inv, G.mul_comm _ G.one, G.one_mul] at hi
  exact hi

theorem parity (n a : Nat) : a % (2 * n) % 2 = a % 2 :=
  Nat.mod_mod_of_dvd a (dvd_mul_right 2 n)

end OMA.P_mo_219313

open OMA.P_mo_219313

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_219313.main := by
  refine ⟨lens, ?_, ?_, ?_, fun n hn m => kill hn, ?_, ?_⟩
  · intro n hn
    refine ⟨assoc hn, ?_, ?_⟩
    · intro x
      refine dicEq ?_ rfl
      change (0 + x.r.val) % (2 * n) = x.r.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt x.r.isLt]
    · rintro ⟨r, b⟩
      have hr := r.isLt
      cases b
      · refine dicEq ?_ rfl
        change ((2 * n - r.val) % (2 * n) + r.val) % (2 * n) = 0
        rw [Nat.mod_add_mod, show 2 * n - r.val + r.val = 2 * n by omega, Nat.mod_self]
      · refine dicEq ?_ rfl
        change ((r.val + n) % (2 * n) + (2 * n - r.val) + n) % (2 * n) = 0
        rw [Nat.add_assoc, Nat.mod_add_mod, show r.val + n + (2 * n - r.val + n) =
          (2 * n) * 2 by omega, Nat.mul_mod_right]
  · rintro n k _ _ h ⟨f, g, hgf, hfg⟩
    have hc := Fintype.card_congr
      ((pairEquiv n).symm.trans ((⟨f, g, hgf, hfg⟩ : Dic n ≃ Dic k).trans (pairEquiv k)))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
    omega
  · refine ⟨⟨2, false⟩, ⟨1, false⟩, ⟨0, true⟩, ⟨1, true⟩, by decide, rfl, rfl, rfl, rfl, ?_⟩
    rintro ⟨r, b⟩
    fin_cases r <;> cases b <;> decide
  · intro n hn he
    let f (x : Dic n) : Fin 2 × Fin 2 := (⟨x.r.val % 2, by omega⟩, if x.b then 1 else 0)
    refine ⟨f, ?_, ?_, ?_⟩
    · rintro ⟨r, b⟩ ⟨s, c⟩
      have hs := s.isLt
      cases b <;> cases c <;> apply Prod.ext <;> apply Fin.ext <;>
        simp [f, dicMul, zmodGroup, parity] <;> omega
    · rintro ⟨u, v⟩
      refine ⟨⟨⟨u.val, by have := u.isLt; omega⟩, decide (v.val = 1)⟩, ?_⟩
      apply Prod.ext <;> apply Fin.ext
      · exact Nat.mod_eq_of_lt u.isLt
      · fin_cases v <;> rfl
    · rintro ⟨r, b⟩
      cases b <;> simp [f, zmodGroup, inDicComm, Prod.mk.injEq, Fin.ext_iff]
  · intro n hn ho
    let f (x : Dic n) : Fin 4 := ⟨(2 * (x.r.val % 2) + if x.b then 1 else 0) % 4, by omega⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · rintro ⟨r, b⟩ ⟨s, c⟩
      have hs := s.isLt
      cases b <;> cases c <;> apply Fin.ext <;>
        simp [f, dicMul, zmodGroup, parity] <;> omega
    · intro y
      refine ⟨⟨⟨y.val / 2, by have := y.isLt; omega⟩, decide (y.val % 2 = 1)⟩, ?_⟩
      fin_cases y <;> rfl
    · rintro ⟨r, b⟩
      cases b <;> simp [f, zmodGroup, inDicComm, Fin.ext_iff] <;> omega
