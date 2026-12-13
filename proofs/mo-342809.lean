import OMAStatements.S_mo_342809
import Mathlib

open OMA.S_mo_342809
open scoped BigOperators

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_342809.main := by
  intro k W _ _ _ h6 ρ
  dsimp only
  classical
  let G := Equiv.Perm (Fin 3)
  let E := Module.End k W
  let c : G → k := fun g => ((Equiv.Perm.sign g : ℤ) : k)
  let d : G → k := fun _ => 1
  let s : G := Equiv.swap 0 1
  have h2 : (2 : k) ≠ 0 := by
    intro h
    apply h6
    calc
      (6 : k) = 2 * 3 := by norm_num
      _ = 0 := by rw [h, zero_mul]
  have cm (g j : G) : c (g * j) = c g * c j := by
    simp [c, Equiv.Perm.sign_mul]
  have csq (g : G) : c g * c g = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [c, h]
  have cs : c s = -1 := by
    change ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : k) = -1
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    simp
  have cardG : Fintype.card G = 6 := by
    change Fintype.card (Equiv.Perm (Fin 3)) = 6
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  let avg (f : G → k) : E := (6 : k)⁻¹ • ∑ g : G, f g • ρ g
  have eigen (f : G → k) (fm : ∀ g j, f (g * j) = f g * f j)
      (fsq : ∀ g, f g * f g = 1) (g : G) :
      ρ g * avg f = f g • avg f ∧ avg f * ρ g = f g • avg f := by
    have leftSum : ∑ j : G, f j • ρ (g * j) = ∑ j : G, (f g * f j) • ρ j := by
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun j => ?_
      change f j • ρ (g * j) = (f g * f (g * j)) • ρ (g * j)
      rw [fm, ← mul_assoc, fsq, one_mul]
    have rightSum : ∑ j : G, f j • ρ (j * g) = ∑ j : G, (f g * f j) • ρ j := by
      refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun j => ?_
      change f j • ρ (j * g) = (f g * f (j * g)) • ρ (j * g)
      rw [fm, mul_comm (f j) (f g), ← mul_assoc, fsq, one_mul]
    constructor
    · simp only [avg, mul_smul_comm, Finset.mul_sum, ← map_mul, leftSum]
      rw [smul_comm (f g)]
      simp only [Finset.smul_sum, smul_smul]
    · change ((6 : k)⁻¹ • ∑ j : G, f j • ρ j) * ρ g =
        f g • ((6 : k)⁻¹ • ∑ j : G, f j • ρ j)
      rw [smul_mul_assoc, Finset.sum_mul]
      simp_rw [smul_mul_assoc, ← map_mul]
      rw [rightSum, smul_comm (f g)]
      simp only [Finset.smul_sum, smul_smul]
  have ed := eigen d (fun _ _ => (one_mul (1 : k)).symm) (fun _ => one_mul (1 : k))
  have ec := eigen c cm csq
  have zeroC : ∑ g : G, c g = 0 := by
    have h : ∑ g : G, c g = ∑ g : G, -c g := by
      refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun g => ?_
      change c g = -c (s * g)
      rw [cm, cs, neg_one_mul, neg_neg]
    rw [Finset.sum_neg_distrib] at h
    have hh : (2 : k) * (∑ g : G, c g) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hh).resolve_left h2
  have constSum : ∑ _ : G, (1 : k) = 6 := by
    simp [cardG]
  have product (f j : G → k) (hj : ∀ g, ρ g * avg j = j g • avg j) :
      avg f * avg j = ((6 : k)⁻¹ * ∑ g : G, f g * j g) • avg j := by
    change ((6 : k)⁻¹ • ∑ g : G, f g • ρ g) * avg j = _
    rw [← smul_smul, Finset.sum_smul]
    simp only [smul_mul_assoc, Finset.sum_mul, hj, smul_smul]
  let a := avg d
  let b := avg c
  let m := (1 : E) - a - b
  have aa : a * a = a := by
    rw [product d d (fun g => (ed g).1)]
    simp [d, a, constSum, h6]
  have bb : b * b = b := by
    change avg c * avg c = avg c
    rw [product c c (fun g => (ec g).1)]
    simp [csq, constSum, h6]
  have ab : a * b = 0 := by
    rw [product d c (fun g => (ec g).1)]
    simp [d, zeroC]
  have ba : b * a = 0 := by
    rw [product c d (fun g => (ed g).1)]
    simp [d, zeroC]
  have mm : m * m = m := by
    dsimp [m]
    simp only [sub_mul, mul_sub, one_mul, mul_one, aa, bb, ab, ba]
    abel
  have mc (g : G) : m * ρ g = ρ g * m := by
    simp only [m, sub_mul, mul_sub, one_mul, mul_one, (ed g).1, (ed g).2,
      (ec g).1, (ec g).2, a, b]
  let t := ρ s
  have tt : t * t = 1 := by
    dsimp [t]
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have plusComm : m * (1 + t) = (1 + t) * m := by
    rw [mul_add, add_mul, mul_one, one_mul, mc s]
  have minusComm : m * (1 - t) = (1 - t) * m := by
    rw [mul_sub, sub_mul (1 : E) t, mul_one, one_mul, mc s]
  let half := (2 : k)⁻¹
  let p := half • ((1 + t) * m)
  let q := half • ((1 - t) * m)
  have halfTwo : half * 2 = 1 := inv_mul_cancel₀ h2
  have splitProduct (x y : E) (hy : m * y = y * m) :
      (half • (x * m)) * (half • (y * m)) = half • (half • ((x * y) * m)) := by
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc x m, ← mul_assoc m y, hy,
      mul_assoc y m, mm, ← mul_assoc x y]
  have double (x : E) : half • (half • ((x + x) * m)) = half • (x * m) := by
    rw [add_mul, ← two_smul k, smul_smul half (2 : k), halfTwo, one_smul]
  have pp : p * p = p := by
    rw [splitProduct _ _ plusComm, show (1 + t) * (1 + t) = (1 + t) + (1 + t) by
      simp only [add_mul, mul_add, one_mul, mul_one, tt]
      abel, double]
  have qq : q * q = q := by
    rw [splitProduct _ _ minusComm, show (1 - t) * (1 - t) = (1 - t) + (1 - t) by
      simp only [sub_mul, mul_sub, one_mul, mul_one, tt]
      abel, double]
  have pq : p * q = 0 := by
    rw [splitProduct _ _ minusComm, show (1 + t) * (1 - t) = 0 by
      simp only [mul_sub, add_mul, one_mul, mul_one, tt]
      abel]
    simp
  have qp : q * p = 0 := by
    rw [splitProduct _ _ plusComm, show (1 - t) * (1 + t) = 0 by
      simp only [mul_add, sub_mul, one_mul, mul_one, tt]
      abel]
    simp
  have pqs : p + q = m := by
    change half • ((1 + t) * m) + half • ((1 - t) * m) = m
    rw [← smul_add, ← add_mul, show (1 + t) + (1 - t) = 1 + 1 by abel,
      add_mul, one_mul, ← two_smul k, smul_smul, halfTwo, one_smul]
  have am : a * m = 0 := by simp [m, mul_sub, aa, ab]
  have ma : m * a = 0 := by simp [m, sub_mul, aa, ba]
  have bm : b * m = 0 := by simp [m, mul_sub, ba, bb]
  have mb : m * b = 0 := by simp [m, sub_mul, ab, bb]
  have total : a + b + m = 1 := by dsimp [m]; abel
  have ha : a = (6 : k)⁻¹ • ∑ g : G, ρ g := by
    simp only [a, avg, d, one_smul]
  rw [← ha]
  exact ⟨aa, bb, mm, ab, ba, am, ma, bm, mb, total, mc, pqs, pp, qq, pq, qp⟩
