import OMAStatements.S_mo_310634
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

open OMA.S_mo_310634

namespace OMA.P_mo_310634

theorem cancelZero (M : AbGroup) {a b : M.Carrier}
    (h : M.add a b = b) : a = M.zero := by
  have hb : M.add b (M.neg b) = M.zero := by rw [M.add_comm, M.add_left_neg]
  have e := congrArg (fun c => M.add c (M.neg b)) h
  simpa only [M.add_assoc, hb, M.add_zero] using e

theorem mapZero {M N : AbGroup} (f : AbHom M N) : f.toFun M.zero = N.zero :=
  cancelZero N (b := f.toFun M.zero) (by rw [← f.map_add, M.zero_add])

theorem mapN {M N : AbGroup} (f : AbHom M N) (n : Nat) (x : M.Carrier) :
    f.toFun (nsmul M n x) = nsmul N n (f.toFun x) := by
  induction n with
  | zero => exact mapZero f
  | succ n ih => simp only [nsmul, f.map_add, ih]

theorem smulAdd (M : AbGroup) (n : Nat) (x y : M.Carrier) :
    nsmul M n (M.add x y) = M.add (nsmul M n x) (nsmul M n y) := by
  induction n with
  | zero => exact (M.zero_add _).symm
  | succ n ih =>
    simp only [nsmul, ih, M.add_assoc]
    rw [← M.add_assoc (nsmul M n y) x y, M.add_comm (nsmul M n y) x, M.add_assoc]

theorem liftTorsion {A B C : AbGroup} (e : ShortExactSeq A B C) {n : Nat}
    (hA : IsNDivisible A n) (y : C.Carrier) (hy : IsNTorsion C n y) :
    ∃ x, IsNTorsion B n x ∧ e.surj.toFun x = y := by
  obtain ⟨b, hb⟩ := e.surj_surjective y
  obtain ⟨a, ha⟩ := (e.exact_im_eq_ker _).mp (by rw [mapN, hb]; exact hy)
  obtain ⟨a', ha'⟩ := hA (A.neg a)
  refine ⟨B.add (e.inj.toFun a') b, ?_, ?_⟩
  · unfold IsNTorsion
    rw [smulAdd, ← mapN, ha', ← ha, ← e.inj.map_add, A.add_left_neg, mapZero]
  · rw [e.surj.map_add, (e.exact_im_eq_ker _).mpr ⟨a', rfl⟩, C.zero_add, hb]

theorem cyclicVal (n : Nat) (hn : 1 ≤ n) (k : Nat) (x : Fin n) :
    (nsmul (zmodAbGroup n hn) k x).val = (k * x.val) % n := by
  induction k with
  | zero => simp [nsmul, zmodAbGroup]
  | succ k ih =>
    change ((nsmul (zmodAbGroup n hn) k x).val + x.val) % n = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

theorem modPowEq (p a k : Nat) : modPow p a k = a ^ k % p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [modPow, ih, pow_succ, Nat.mod_mul_mod]

theorem modIdentity (p k t : Nat) :
    (t : Int) * kummerDerivEval p (k + 1) t -
      ((k + 1 : Nat) : Int) * kummerPolyEval p (k + 1) t ≡
      ((k + 1 : Nat) : Int) [ZMOD (p : Int)] := by
  have hpow : (modPow p t (k + 1) : Int) ≡
      (modPow p t k : Int) * (t : Int) [ZMOD (p : Int)] := by
    rw [modPow, Int.natCast_mod, Nat.cast_mul]
    exact Int.mod_modEq _ _
  unfold kummerDerivEval kummerPolyEval
  dsimp only
  refine (((Int.mod_modEq _ _).mul_left (t : Int)).sub
    (((Int.mod_modEq _ _).trans (hpow.sub_right 1)).mul_left _)).trans ?_
  convert Int.ModEq.refl (((k + 1 : Nat) : Int)) using 1 <;> ring

end OMA.P_mo_310634

open OMA.P_mo_310634

theorem OMA.solution : type_of% @OMA.S_mo_310634.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B C e n hA
    refine ⟨?_, liftTorsion e hA, ?_⟩
    · intro x hx h
      obtain ⟨a, rfl⟩ := (e.exact_im_eq_ker x).mp h
      exact ⟨a, e.inj_injective _ _ (by rw [mapN, mapZero]; exact hx), rfl⟩
    · intro hB y hy
      obtain ⟨x, hx, rfl⟩ := liftTorsion e hA y hy
      rw [hB x hx, mapZero]
  · intro G A B C e n hn hG hA K y hy
    obtain ⟨x, hx, rfl⟩ := liftTorsion e hA y hy
    obtain ⟨f, hf⟩ := K x hx
    rw [hf ?_, mapZero]
    intro g
    obtain ⟨a, rfl⟩ := hG g
    rw [mapN]
    apply Fin.ext
    exact (cyclicVal n hn n (f.toFun a)).trans (by
      change (n * (f.toFun a : Fin n).val) % n = 0
      simp)
  · intro b s d hd
    have val (ψ : Fin s → Int) (i : Fin s) :
        ((ext1ModMap s d hd ψ i).val : Int) = ψ i % (d i : Int) := by
      change (((ψ i % (d i : Int)).toNat : Nat) : Int) = _
      have h := hd i
      have hn := Int.emod_nonneg (ψ i) (by omega : (d i : Int) ≠ 0)
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro r
      refine ⟨fun i => (r i).val, funext fun i => Fin.ext (by
        have h := val (fun j => (r j).val) i
        rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (r i).isLt)] at h
        exact_mod_cast h)⟩
    · intro ψ χ
      constructor
      · rintro ⟨φ, hφ⟩
        funext i
        apply Fin.ext
        apply Int.ofNat_inj.mp
        rw [val, val, Int.emod_eq_emod_iff_emod_sub_eq_zero, hφ]
        simp [dualDiagMap]
      · intro h
        have equal i : ψ i % (d i : Int) = χ i % (d i : Int) := by
          rw [← val, ← val, h]
        have divisible i : ∃ q : Int, ψ i - χ i = (d i : Int) * q :=
          (Int.modEq_iff_dvd.mp ((equal i : Int.ModEq (d i : Int) (ψ i) (χ i)).symm))
        let f : Fin s → Fin (b + s) := fun i => ⟨b + i.val, by omega⟩
        have hf : Function.Injective f := fun i j h => Fin.ext (by
          have h' := congrArg Fin.val h
          dsimp [f] at h'
          omega)
        choose q hq using divisible
        refine ⟨Function.extend f q (fun _ => 0), fun i => ?_⟩
        change ψ i - χ i = (d i : Int) * Function.extend f q (fun _ => 0) (f i)
        rw [hf.extend_apply, ← hq]
    · intro ψ χ i
      apply Int.ofNat_inj.mp
      push_cast
      rw [val, val, val]
      exact Int.add_emod _ _ _
  · intro b d ψ χ
    exact ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  · intro A B f hf hB n hn a ha
    apply hf
    rw [mapZero]
    apply hB n hn
    unfold IsNTorsion
    rw [← mapN, ha, mapZero]
  · intro p n hp hn hg
    have hp' := hp.1
    have hpos : 0 < (p : Int) := by omega
    let u := ((Nat.gcdA n p) % (p : Int)).toNat
    have hu : (u : Int) = (Nat.gcdA n p) % (p : Int) := by
      have := Int.emod_nonneg (Nat.gcdA n p) (ne_of_gt hpos)
      omega
    have hinv : (u : Int) * (n : Int) ≡ 1 [ZMOD (p : Int)] := by
      rw [hu, mul_comm]
      exact ((Int.mod_modEq _ _).mul_left _).trans (by simpa [hg] using Int.gcd_a_modEq n p)
    refine ⟨u, by have := Int.emod_lt_of_pos (Nat.gcdA n p) hpos; omega, ?_, ?_⟩
    · have h := Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_mul, Nat.cast_one] using hinv :
          ((u * n : Nat) : Int) ≡ ((1 : Nat) : Int) [ZMOD (p : Int)])
      change (u * n) % p = 1 % p at h
      rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h
      exact h
    · intro t
      cases n with
      | zero => omega
      | succ k =>
        exact (((modIdentity p k t).mul_left (u : Int)).trans hinv).eq.trans
          (Int.emod_eq_of_lt (by omega) (by omega))
  · intro p hp
    have hp' : Nat.Prime p := Nat.prime_def.mpr hp
    constructor
    · intro t
      cases p with
      | zero => exact (hp'.ne_zero rfl).elim
      | succ k => simp [kummerDerivEval]
    · intro a
      rw [modPowEq]
      have h := Int.ModEq.pow_prime_eq_self hp' (a : Int)
      have h' : a ^ p ≡ a [MOD p] :=
        Int.natCast_modEq_iff.mp (by exact_mod_cast h)
      rw [show a ^ p % p = a % p from h']
  · refine ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ?_, ?_⟩
    · refine ⟨Prod.fst, ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
      intro φ ⟨hz, ho, ha, hm⟩
      have he := hm dualF2Eps dualF2Eps
      change φ dualF2Zero = (φ dualF2Eps && φ dualF2Eps) at he
      have he' : φ dualF2Eps = false := by simpa [hz] using he.symm
      have ht := ha dualF2One dualF2Eps
      change φ dualF2T = xor (φ dualF2One) (φ dualF2Eps) at ht
      rw [ho, he'] at ht
      funext x
      rcases x with ⟨a, b⟩
      cases a <;> cases b
      exacts [hz, he', ho, ht]
    · refine ⟨⟨⟨fun _ => (zmodAbGroup 2 (by decide)).zero, fun _ _ => rfl⟩,
          ⟨id, fun _ _ => rfl⟩, fun a b _ => by cases a; cases b; rfl, fun b => ⟨b, rfl⟩, ?_⟩, ?_, ?_⟩
      · intro b
        exact ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
      · intro f g
        cases g
        exact mapZero f
      · intro h
        have e := h (⟨1, by decide⟩ : Fin 2) (by unfold IsNTorsion; rfl)
        exact (by decide : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩) e
