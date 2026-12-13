import OMAStatements.S_mo_188097
import Mathlib.Data.Fin.Tuple.Basic

open OMA.S_mo_188097

namespace OMA.P_mo_188097

theorem independent (g : ℕ) (s : Fin g → ℝ) (w : Fin g → ℤ)
    (h : ∀ j, s j - (w j : ℝ) / 2 ≠ 1 / 2)
    (c : (Fin g → Bool) → ℝ)
    (hc : ∀ y : Fin g → ℝ, (∀ i, 0 < y i) →
      ∑ b, c b * eigenFn s w b y = 0) :
    ∀ b, c b = 0 := by
  induction g with
  | zero =>
    intro b
    have H : c (@default (Fin 0 → Bool) Unique.instInhabited) = 0 := by
      simpa only [eigenFn, Fin.prod_univ_zero, mul_one, Fintype.sum_unique] using
        hc (fun _ => 1) (fun _ => zero_lt_one)
    exact (congrArg c (Subsingleton.elim b (@default (Fin 0 → Bool) Unique.instInhabited))).trans H
  | succ n ih =>
    let A (d : Bool) (y : Fin n → ℝ) :=
      ∑ b, c (Fin.cons d b) * eigenFn (fun i => s i.succ) (fun i => w i.succ) b y
    let m := s 0 - (w 0 : ℝ) / 2
    have heval (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) (t : ℝ) (ht : 0 < t) :
        A true y * t ^ m + A false y * t ^ (1 - m) = 0 := by
      have H := hc (Fin.cons t y) (Fin.cases (by simpa using ht) (by simpa using hy))
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
      have he := Fintype.sum_equiv e
        (fun a => c (e a) * eigenFn s w (e a) (Fin.cons t y))
        (fun b => c b * eigenFn s w b (Fin.cons t y)) (fun _ => rfl)
      rw [← he, Fintype.sum_prod_type, Fintype.sum_bool] at H
      have hfactor (d : Bool) (b : Fin n → Bool) :
          eigenFn s w (Fin.cons d b) (Fin.cons t y) =
            t ^ (if d then m else 1 - m) *
              eigenFn (fun i => s i.succ) (fun i => w i.succ) b y := by
        simp [eigenFn, Fin.prod_univ_succ, eigenExp, m]
      change (∑ b, c (Fin.cons true b) * eigenFn s w (Fin.cons true b) (Fin.cons t y)) +
        (∑ b, c (Fin.cons false b) * eigenFn s w (Fin.cons false b) (Fin.cons t y)) = 0 at H
      have htrue (b : Fin n → Bool) :
          eigenFn s w (Fin.cons true b) (Fin.cons t y) =
            t ^ m * eigenFn (fun i => s i.succ) (fun i => w i.succ) b y := by
        simpa only [if_true] using hfactor true b
      have hfalse (b : Fin n → Bool) :
          eigenFn s w (Fin.cons false b) (Fin.cons t y) =
            t ^ (1 - m) * eigenFn (fun i => s i.succ) (fun i => w i.succ) b y := by
        simpa only [Bool.false_eq_true, if_false] using hfactor false b
      simp only [htrue, hfalse] at H
      simp only [A, Finset.sum_mul]
      simpa only [mul_left_comm, mul_comm, mul_assoc] using H
    have hne : (2 : ℝ) ^ m ≠ (2 : ℝ) ^ (1 - m) := by
      intro H
      have hm := (Real.strictMono_rpow_of_base_gt_one (show (1 : ℝ) < 2 by norm_num)).injective H
      apply h 0
      change m = 1 / 2
      linarith
    have hA (d : Bool) (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) : A d y = 0 := by
      have h1 : A true y + A false y = 0 := by
        simpa using heval y hy 1 zero_lt_one
      have h2 := heval y hy 2 (by norm_num)
      have hm : A true y * ((2 : ℝ) ^ m - (2 : ℝ) ^ (1 - m)) = 0 := by
        calc
          _ = (A true y * (2 : ℝ) ^ m + A false y * (2 : ℝ) ^ (1 - m)) -
              (A true y + A false y) * (2 : ℝ) ^ (1 - m) := by ring
          _ = 0 := by rw [h2, h1, zero_mul, sub_zero]
      have hz := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hne)
      cases d <;> linarith
    intro b
    rw [← Fin.cons_self_tail b]
    exact ih (fun i => s i.succ) (fun i => w i.succ) (fun i => h i.succ)
      (fun a => c (Fin.cons (b 0) a)) (hA (b 0)) (Fin.tail b)

end OMA.P_mo_188097

theorem OMA.solution : type_of% @OMA.S_mo_188097.main := by
  intro g s w h
  refine ⟨?_, OMA.P_mo_188097.independent g s w h⟩
  intro b j y hy
  let p := eigenExp s w b j
  let a := ∏ i ∈ Finset.univ.erase j, (y i) ^ (eigenExp s w b i)
  have hfun : (fun u => eigenFn s w b (Function.update y j u)) =
      fun u => a * u ^ p := by
    funext u
    unfold eigenFn
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hbase : eigenFn s w b y = a * (y j) ^ p := by
    simpa using congrFun hfun (y j)
  have hp : (y j) ^ (2 : ℕ) * (y j) ^ (p - 1 - 1) = (y j) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (hy j)]
    congr 1
    push_cast
    ring
  have hcoef : - (p * (p - 1)) =
      (s j - (w j : ℝ) / 2) * (1 - (s j - (w j : ℝ) / 2)) := by
    cases hb : b j <;> simp [p, eigenExp, hb] <;> ring
  simp only [hfun, deriv_const_mul_field', Real.deriv_rpow_const']
  calc
    _ = - (p * (p - 1)) * (a * ((y j) ^ (2 : ℕ) * (y j) ^ (p - 1 - 1))) := by ring
    _ = _ := by rw [hp, hcoef, ← hbase]
