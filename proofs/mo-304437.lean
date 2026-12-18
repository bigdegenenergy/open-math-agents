import OMAStatements.S_mo_304437
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

open OMA.S_mo_304437

namespace OMA.P_mo_304437

open PowerSeries

noncomputable def cut (n : Nat) (f : PowerSeries Int) : ChowPn n := fun k => coeff k.val f

def lift {n : Nat} (f : ChowPn n) : PowerSeries Int := mk (coeffOrZero f)

@[simp] theorem cut_lift {n : Nat} (f : ChowPn n) : cut n (lift f) = f := by
  funext k
  simp [cut, lift, coeff_mk, coeffOrZero, Nat.le_of_lt_succ k.isLt]

theorem range_sum (m : Nat) (f : Nat → Int) :
    sumRange m f = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => rw [sumRange, Finset.sum_range_succ, ih]

theorem below_range (m : Nat) (f : Nat → Int) :
    sumBelow m (fun j _ => f j) = sumRange m f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumBelow, sumRange, ih]

theorem cut_mul (n : Nat) (f g : PowerSeries Int) :
    cut n (f * g) = chowMul (cut n f) (cut n g) := by
  funext k
  simp only [cut, coeff_mul, chowMul, range_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hk := k.isLt
  simp [cut, coeffOrZero, show i ≤ n by omega, show k.val - i ≤ n by omega]

theorem cut_one (n : Nat) : cut n 1 = chowOne n := by
  funext k
  simp [cut, chowOne]

theorem cmul_comm {n : Nat} (f g : ChowPn n) : chowMul f g = chowMul g f := by
  simpa only [cut_mul, cut_lift] using congrArg (cut n) (mul_comm (lift f) (lift g))

theorem cmul_assoc {n : Nat} (f g h : ChowPn n) :
    chowMul (chowMul f g) h = chowMul f (chowMul g h) := by
  simpa only [cut_mul, cut_lift] using congrArg (cut n) (mul_assoc (lift f) (lift g) (lift h))

theorem cmul_one {n : Nat} (f : ChowPn n) : chowMul f (chowOne n) = f := by
  simpa only [cut_mul, cut_one, cut_lift] using congrArg (cut n) (mul_one (lift f))

theorem cmul_unit {n : Nat} (f g : ChowPn n) (hf : IsUnitChern f) (hg : IsUnitChern g) :
    IsUnitChern (chowMul f g) := by
  unfold IsUnitChern at *
  change f 0 = 1 at hf
  change g 0 = 1 at hg
  simp [chowMul, sumRange, coeffOrZero, hf, hg]

theorem cinv_unit {n : Nat} (f : ChowPn n) : IsUnitChern (chowInv n f) := by
  simp [IsUnitChern, chowInv, chowInvCoeff]

theorem cmul_inv {n : Nat} (c : ChowPn n) (hc : IsUnitChern c) :
    chowMul c (chowInv n c) = chowOne n := by
  rw [cmul_comm]
  funext k
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => simpa [IsUnitChern, chowOne] using cmul_unit _ _ (cinv_unit c) hc
  | succ k =>
    change sumRange (k + 1 + 1) (fun j =>
      coeffOrZero (chowInv n c) j * coeffOrZero c (k + 1 - j)) = _
    rw [sumRange]
    have hsum : sumRange (k + 1) (fun j =>
        coeffOrZero (chowInv n c) j * coeffOrZero c (k + 1 - j)) =
        sumBelow (k + 1) (fun j _ => coeffOrZero c (k + 1 - j) * chowInvCoeff n c j) := by
      rw [below_range, range_sum, range_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      simp [coeffOrZero, chowInv, show j ≤ n by omega, mul_comm]
    change c 0 = 1 at hc
    rw [hsum]
    simp [coeffOrZero, chowInv, show k + 1 ≤ n by omega, hc, chowInvCoeff,
      chowOne, Nat.succ_ne_zero]

theorem divide {n : Nat} (a b : ChowPn n) (ha : IsUnitChern a) :
    chowMul (chowMul a b) (chowInv n a) = b := by
  rw [cmul_comm a b, cmul_assoc, cmul_inv a ha, cmul_one]

theorem inv_unique {n : Nat} (a b : ChowPn n) (ha : IsUnitChern a)
    (h : chowMul a b = chowOne n) : b = chowInv n a := by
  rw [← divide a b ha, h, cmul_comm, cmul_one]

theorem res_value {n : Nat} {S : Type} {E : S → S → S → Prop} {L : S → Prop}
    (c : S → ChowPn n) (u : ∀ f, IsUnitChern (c f))
    (w : ∀ a b d, E a b d → c b = chowMul (c a) (c d))
    (f : S) (r : List S) (hr : HasRes E L f r) : c f = altChern c r := by
  induction hr with
  | single h =>
    simp only [altChern]
    rw [← cmul_one (chowInv n (chowOne n)), cmul_comm (chowInv n (chowOne n)),
      cmul_inv _ (by simp [IsUnitChern, chowOne]), cmul_one]
  | step he hx hr ih =>
    rw [altChern, ← ih, w _ _ _ hx, divide _ _ (u _)]

theorem res_unique {n : Nat} {S : Type} {E : S → S → S → Prop} {L : S → Prop}
    (c d : S → ChowPn n) (u : ∀ f, IsUnitChern (c f)) (v : ∀ f, IsUnitChern (d f))
    (w : ∀ a b z, E a b z → c b = chowMul (c a) (c z))
    (x : ∀ a b z, E a b z → d b = chowMul (d a) (d z))
    (h : ∀ f, L f → c f = d f)
    (f : S) (r : List S) (hr : HasRes E L f r) : c f = d f := by
  rw [res_value c u w f r hr, res_value d v x f r hr]
  induction hr with
  | single he => simp [altChern, h _ he]
  | step he hx hr ih => simp [altChern, h _ he, ih]

theorem line_value {n : Nat} {S : Type} {E : S → S → S → Prop} {l : Int → S}
    (c : S → ChowPn n)
    (w : ∀ a b z, E a b z → c b = chowMul (c a) (c z))
    (h : ∀ d, c (l d) = chowLine n d)
    (f : S) (r : List Int) (hr : IsLineSum E l f r) : c f = prodLine n r := by
  induction hr with
  | single d => simp [prodLine, h, cmul_one]
  | cons hx hr ih => rw [prodLine, w _ _ _ hx, h, ih]

noncomputable def lineSeries (d : Int) : PowerSeries Int := 1 + C d * X

theorem cut_line (n : Nat) (d : Int) : cut n (lineSeries d) = chowLine n d := by
  funext k
  simp only [cut, lineSeries, map_add, coeff_one, coeff_C_mul, coeff_X, chowLine]
  split_ifs <;> simp_all

theorem line_mul_zero (d : Int) (f : PowerSeries Int) :
    coeff 0 (lineSeries d * f) = coeff 0 f := by
  simp [lineSeries, add_mul, mul_assoc]

theorem line_mul_succ (d : Int) (f : PowerSeries Int) (k : Nat) :
    coeff (k + 1) (lineSeries d * f) = coeff (k + 1) f + d * coeff k f := by
  simp only [lineSeries, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul]

def koszul : PowerSeries Int := mk fun k =>
  if k = 0 then 1 else if k = 1 then 0 else (2 : Int) ^ (k - 2)

theorem koszul_mul : lineSeries (-2) * koszul = lineSeries (-1) * lineSeries (-1) := by
  ext k
  have hl (j : Nat) : coeff j (lineSeries (-1)) =
      (if j = 0 then 1 else if j = 1 then -1 else 0) := by
    simp only [lineSeries, map_add, coeff_one, coeff_C_mul, coeff_X]
    split_ifs <;> simp_all
  rcases k with _ | _ | _ | k
  · simp [line_mul_zero, koszul, coeff_mk, hl]
  · norm_num [line_mul_succ, koszul, coeff_mk, hl]
  · norm_num [line_mul_succ, koszul, coeff_mk, hl]
  · rw [line_mul_succ, line_mul_succ]
    simp [koszul, coeff_mk, hl, Nat.succ_ne_zero, pow_succ, mul_comm]

end OMA.P_mo_304437

open OMA.P_mo_304437

theorem OMA.solution : type_of% @OMA.S_mo_304437.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨cmul_comm, cmul_assoc, cmul_one, cmul_unit,
      fun c h => ⟨cinv_unit c, cmul_inv c h, fun d => inv_unique c d h⟩⟩
  · intro n S E L
    exact ⟨res_value, res_unique, fun c u w f r s hr hs =>
      (res_value c u w f r hr).symm.trans (res_value c u w f s hs)⟩
  · intro n S E l c u w h
    refine ⟨line_value c w h, fun d v x hd => res_unique c d u v w x ?_⟩
    rintro f ⟨r, hr⟩
    exact (line_value c w h f r hr).trans (line_value d x hd f r hr).symm
  · intro n
    have he := congrArg (cut n) koszul_mul
    rw [cut_mul, cut_mul, cut_line, cut_line] at he
    dsimp only
    rw [← he, divide _ _ (by simp [IsUnitChern, chowLine])]
    intro k
    refine ⟨?_, ?_, ?_⟩
    · intro hk
      simp [cut, koszul, PowerSeries.coeff_mk, hk]
    · intro hk
      simp [cut, koszul, PowerSeries.coeff_mk, hk]
    · intro hk
      simp [cut, koszul, PowerSeries.coeff_mk, show k.val ≠ 0 by omega,
        show k.val ≠ 1 by omega, Int.natCast_pow]
