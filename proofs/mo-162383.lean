import OMAStatements.S_mo_162383
import Mathlib

open OMA.S_mo_162383

namespace OMA.P_mo_162383

theorem squareZero {G A : Type} [Group G] [AddCommGroup A]
    (β : G → G → A) (w x y z : G) : d3 (d2 β) w x y z = 0 := by
  simp only [d3, d2, mul_assoc]
  abel

theorem asAddHom {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : AbHom A B) :
    ∀ x, φ.toFun (-x) = -φ.toFun x := by
  let f : A →+ B := { toFun := φ.toFun, map_zero' := φ.map_zero, map_add' := φ.map_add }
  exact map_neg f

theorem rec_eq {A : Type} [AddCommGroup A] (n : Nat) (a : A) : OMA.S_mo_162383.nsmulRec n a = n • a := by
  induction n with
  | zero => simp [OMA.S_mo_162383.nsmulRec]
  | succ n ih => rw [OMA.S_mo_162383.nsmulRec, ih, succ_nsmul]

theorem torsion (A : Type) [AddCommGroup A] (m : Nat) (hm : 0 < m) :
    (∀ a : A, OMA.S_mo_162383.nsmulRec m a = 0 → ∃ f : Fin m → A,
      f ⟨0, hm⟩ = 0 ∧ (∀ x y, f (addMod m hm x y) = f x + f y) ∧
      (∀ h1 : 1 < m, f ⟨1, h1⟩ = a)) ∧
    (∀ f : Fin m → A, f ⟨0, hm⟩ = 0 →
      (∀ x y, f (addMod m hm x y) = f x + f y) →
      ∀ h1 : 1 < m, OMA.S_mo_162383.nsmulRec m (f ⟨1, h1⟩) = 0) := by
  simp only [rec_eq]
  constructor
  · intro a ha
    refine ⟨fun x => x.val • a, zero_nsmul _, ?_, fun _ => one_nsmul _⟩
    intro x y
    let n := x.val + y.val
    change (n % m) • a = x.val • a + y.val • a
    rw [← add_nsmul]
    calc
      (n % m) • a = (n % m + m * (n / m)) • a := by
        rw [add_nsmul, mul_nsmul, ha, smul_zero, add_zero]
      _ = n • a := by rw [Nat.mod_add_div]
  · intro f hz hf h1
    let g (n : Nat) := f ⟨n % m, Nat.mod_lt _ hm⟩
    have hg (n : Nat) : g n = n • f ⟨1, h1⟩ := by
      induction n with
      | zero => simpa [g] using hz
      | succ n ih =>
        have hs : g (n + 1) = g n + f ⟨1, h1⟩ := by
          simpa [g, addMod, Nat.mod_add_mod] using
            hf ⟨n % m, Nat.mod_lt _ hm⟩ ⟨1, h1⟩
        rw [hs, ih, succ_nsmul]
    simpa [g, hz] using (hg m).symm

theorem splitCarry {m : Nat} (hm : 0 < m) (x y : Fin m) :
    ((addMod m hm x y).val : Int) + (m : Int) * carryBit m x y =
      (x.val : Int) + y.val := by
  simp only [addMod, carryBit]
  exact_mod_cast Nat.mod_add_div (x.val + y.val) m

theorem carryAssoc {m : Nat} (hm : 0 < m) (x y z : Fin m) :
    carryBit m x y + carryBit m (addMod m hm x y) z =
      carryBit m y z + carryBit m x (addMod m hm y z) := by
  have h : addMod m hm (addMod m hm x y) z = addMod m hm x (addMod m hm y z) := by
    apply Fin.ext
    simp only [addMod, Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
  have hz : (m : Int) * (carryBit m x y + carryBit m (addMod m hm x y) z -
      (carryBit m y z + carryBit m x (addMod m hm y z))) = 0 := by
    linear_combination splitCarry hm x y + splitCarry hm (addMod m hm x y) z -
      splitCarry hm y z - splitCarry hm x (addMod m hm y z) -
      congrArg (fun t : Fin m => (t.val : Int)) h
  rcases mul_eq_zero.mp hz with hz | hz
  · omega
  · omega

theorem carryClosed (m : Nat) (hm : 0 < m) (w x y z : Fin m) :
    d3Cyc m hm (cyclicCocycle m) w x y z % (m : Int) = 0 := by
  apply Int.emod_eq_zero_of_dvd
  refine ⟨carryBit m w x * carryBit m y z, ?_⟩
  simp only [d3Cyc, cyclicCocycle]
  linear_combination -carryBit m y z * splitCarry hm w x + (w.val : Int) * carryAssoc hm x y z

theorem diagonal (m : Nat) (hm : 2 ≤ m) (β : Fin m → Fin m → Int) (r : Int) :
    intSum (fun k => if hk : k < m then
      r * cyclicCocycle m ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩ -
        d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩ else 0) m = r := by
  let t : Fin m := ⟨1, by omega⟩
  let g (k : Nat) := β ⟨k % m, Nat.mod_lt _ (by omega)⟩ t -
    β t ⟨k % m, Nat.mod_lt _ (by omega)⟩
  let f (k : Nat) := if hk : k < m then
    r * cyclicCocycle m t ⟨k, hk⟩ t - d2Cyc m (by omega) β t ⟨k, hk⟩ t else 0
  have hf (k : Nat) (hk : k < m) : f k = r * (((k + 1) / m : Nat) : Int) + g (k + 1) - g k := by
    simp only [f, dif_pos hk, cyclicCocycle, t, carryBit, Int.natCast_one, one_mul,
      d2Cyc, addMod, g, Nat.mod_eq_of_lt hk, Nat.add_comm 1 k]
    ring
  have hs (n : Nat) (hn : n ≤ m) : intSum f n = r * ((n / m : Nat) : Int) + g n - g 0 := by
    induction n with
    | zero => simp [intSum]
    | succ n ih =>
      rw [intSum, ih (by omega), hf n (by omega), Nat.div_eq_of_lt (show n < m by omega)]
      push_cast
      ring
  simpa [f, g, Nat.div_self (show 0 < m by omega)] using hs m (le_refl m)

theorem sumMod (f : Nat → Int) (m : Int) (h : ∀ k, f k % m = 0) (n : Nat) :
    intSum f n % m = 0 := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, Int.add_emod, ih, h]; simp

theorem exactOrder (m : Nat) (hm : 2 ≤ m) (r : Int) (hr : 1 ≤ r) (hlt : r < (m : Int)) :
    ¬ ∃ β : Fin m → Fin m → Int, ∀ x y z : Fin m,
      (r * cyclicCocycle m x y z - d2Cyc m (by omega) β x y z) % (m : Int) = 0 := by
  rintro ⟨β, hβ⟩
  let f (k : Nat) := if hk : k < m then
    r * cyclicCocycle m ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩ -
      d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩ else 0
  have hf (k : Nat) : f k % (m : Int) = 0 := by
    unfold f
    split
    · exact hβ _ _ _
    · simp
  have h := sumMod f (m : Int) hf m
  change intSum (fun k => if hk : k < m then
    r * cyclicCocycle m ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩ -
      d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩ else 0) m % (m : Int) = 0 at h
  rw [diagonal m hm β r, Int.emod_eq_of_lt (by omega) hlt] at h
  omega

end OMA.P_mo_162383

open OMA.P_mo_162383

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_162383.main := by
  refine ⟨?_, ?_, ⟨by decide +kernel, by decide +kernel, by decide +kernel, torsion⟩,
    carryClosed, ?_, exactOrder, exactOrder 12 (by decide)⟩
  · intro G A B _ _ _ φ
    refine ⟨squareZero, ?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      exact ⟨fun _ _ => 0, by simp [d2]⟩
    · rintro ω₁ ω₂ ⟨β, hβ⟩
      refine ⟨fun x y => -β x y, fun x y z => ?_⟩
      calc
        _ = -(ω₁ x y z + -(ω₂ x y z)) := by abel
        _ = -(d2 β x y z) := congrArg Neg.neg (hβ x y z)
        _ = _ := by simp only [d2]; abel
    · rintro ω₁ ω₂ ω₃ ⟨β, hβ⟩ ⟨γ, hγ⟩
      refine ⟨fun x y => β x y + γ x y, fun x y z => ?_⟩
      calc
        _ = (ω₁ x y z + -(ω₂ x y z)) + (ω₂ x y z + -(ω₃ x y z)) := by abel
        _ = d2 β x y z + d2 γ x y z := by rw [hβ, hγ]
        _ = _ := by simp only [d2]; abel
    · intro ω h w x y z
      have hh := congrArg φ.toFun (h w x y z)
      simpa only [d3, φ.map_add, asAddHom φ, φ.map_zero] using hh
    · rintro ω ⟨β, hβ⟩
      refine ⟨fun x y => φ.toFun (β x y), fun x y z => ?_⟩
      simpa only [d2, φ.map_add, asAddHom φ] using congrArg φ.toFun (hβ x y z)
  · intro G E Q _ _ _ π s hs
    constructor
    · intro ω h w x y z
      simpa only [d3, π.map_add, asAddHom π, hs] using h w x y z
    · intro β
      let b (x y : G) := s (β x y)
      have hb (x y z : G) : π.toFun (d2 b x y z) = d2 β x y z := by
        simp only [b, d2, π.map_add, asAddHom π, hs]
      refine ⟨fun x y z => s (d2 β x y z) + -(d2 b x y z), ?_, ?_⟩
      · intro x y z
        rw [π.map_add, asAddHom π, hs, hb, add_neg_cancel]
      · intro w x y z
        calc
          _ = d3 (fun a b' c => s (d2 β a b' c) + -(d2 b a b' c)) w x y z +
              d3 (d2 b) w x y z := by simp only [d3]; abel
          _ = _ := by rw [squareZero, add_zero]
  · intro m hm β
    have h := diagonal m hm β 0
    simp only [zero_mul, zero_sub] at h
    have hn (n : Nat) :
        intSum (fun k => if hk : k < m then
          -(d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩) else 0) n =
        -intSum (fun k => if hk : k < m then
          d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩ else 0) n := by
      induction n with
      | zero => simp [intSum]
      | succ n ih =>
        rw [intSum, intSum, ih]
        split <;> simp_all [neg_add, add_comm]
    simpa [hn] using h
