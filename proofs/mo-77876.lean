import OMAStatements.S_mo_77876
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

open OMA.S_mo_77876
open scoped BigOperators

namespace OMA.P_mo_77876

theorem sum_eq (g : Nat) (f : Fin g → Int) : finSum g f = ∑ i, f i := by
  induction g with
  | zero => simp [finSum]
  | succ g ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

theorem eval_eq (g : Nat) (x y : LatticeVec g) :
    dualEval g (polMap g y) x = riemannForm g x y := by
  simp only [dualEval, polMap, riemannForm, sum_eq]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weil_eq (g n : Nat) (x y : LatticeVec g) :
    twistedWeil g n x y = riemannForm g x y % Int.ofNat n := by
  simp [twistedWeil, canonicalWeil, eval_eq]

theorem alternating (g : Nat) (x : LatticeVec g) : riemannForm g x x = 0 := by
  simp [riemannForm, sum_eq, mul_comm (x.v _) (x.u _)]

theorem skew (g : Nat) (x y : LatticeVec g) :
    riemannForm g x y = -riemannForm g y x := by
  simp only [riemannForm, sum_eq, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem add_form (g : Nat) (x z y : LatticeVec g) :
    riemannForm g (lAdd x z) y = riemannForm g x y + riemannForm g z y := by
  simp only [riemannForm, lAdd, sum_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem smul_form (g : Nat) (c : Int) (x y : LatticeVec g) :
    riemannForm g (lSmul c x) y = c * riemannForm g x y := by
  simp only [riemannForm, lSmul, sum_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem form_f (g : Nat) (x : LatticeVec g) (j : Fin g) :
    riemannForm g x (basisF g j) = x.u j := by
  simp [riemannForm, basisF, sum_eq, mul_ite]

theorem form_e (g : Nat) (x : LatticeVec g) (j : Fin g) :
    riemannForm g x (basisE g j) = -x.v j := by
  simp [riemannForm, basisE, sum_eq, mul_ite, Finset.sum_neg_distrib]

theorem sum_mod (g : Nat) {n : Int} (f h : Fin g → Int)
    (H : ∀ i, Int.ModEq n (f i) (h i)) : Int.ModEq n (finSum g f) (finSum g h) := by
  induction g with
  | zero => exact Int.ModEq.rfl
  | succ g ih =>
    rw [finSum, finSum]
    exact (ih _ _ (fun i => H i.castSucc)).add (H (Fin.last g))

theorem cong_form (g n : Nat) (x x' y y' : LatticeVec g)
    (hx : LatticeCong g n x x') (hy : LatticeCong g n y y') :
    twistedWeil g n x y = twistedWeil g n x' y' := by
  simp only [weil_eq, riemannForm]
  apply Int.ModEq.eq
  apply sum_mod
  intro i
  have coord (a b : Int) (h : (a - b) % Int.ofNat n = 0) :
      Int.ModEq (Int.ofNat n) a b :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 h
  exact ((coord _ _ (hx i).1).mul (coord _ _ (hy i).2)).sub
    ((coord _ _ (hx i).2).mul (coord _ _ (hy i).1))

theorem zero_form (g : Nat) (y : LatticeVec g) : riemannForm g (lZero g) y = 0 := by
  simp [riemannForm, lZero, sum_eq]

end OMA.P_mo_77876

open OMA.P_mo_77876

theorem OMA.solution : type_of% @OMA.S_mo_77876.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact fun g x y => ⟨alternating g x, skew g x y⟩
  · exact fun g x z y c => ⟨add_form g x z y, smul_form g c x y⟩
  · intro g i j
    rw [form_f, form_e, form_f]
    by_cases h : i = j
    · subst j
      simp [basisE, basisF]
    · simp [basisE, basisF, h, Ne.symm h]
  · intro g y l x
    refine ⟨eval_eq g x y, ?_, ?_⟩
    · cases y
      simp [polInv, polMap]
    · cases l
      simp [polInv, polMap]
  · intro g n x y
    simp [weil_eq, expRiemannOnNTorsion, smul_form, alternating, Int.mul_emod]
  · exact fun g n x x' y y' _ => cong_form g n x x' y y'
  · intro g n x z y _
    simp only [weil_eq, add_form]
    constructor
    · exact (Int.add_emod ..)
    · rw [← Int.add_emod, skew g y x, add_neg_cancel, Int.zero_emod]
  · intro g n x _
    constructor
    · intro h i
      have hu := h (basisF g i)
      have hv := h (basisE g i)
      simp only [weil_eq, form_f, form_e] at hu hv
      have hd := Int.dvd_iff_emod_eq_zero.mpr hv
      exact ⟨by simpa [lZero] using hu,
        by simpa [lZero] using Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mp hd)⟩
    · intro hx y
      have hy : LatticeCong g n y y := by intro i; simp
      rw [cong_form g n x (lZero g) y y hx hy, weil_eq, zero_form, Int.zero_emod]
  · intro g m n x y hm _
    have hm' : 0 < (m : Int) := by exact_mod_cast hm
    simp only [weil_eq, Int.natCast_mul]
    change ((m : Int) * (riemannForm g x y % ((m : Int) * (n : Int)))) %
      ((m : Int) * (n : Int)) = (m : Int) * (riemannForm g x y % (n : Int))
    rw [((Int.mod_modEq (riemannForm g x y) ((m : Int) * (n : Int))).mul_left (m : Int)).eq]
    exact Int.mul_emod_mul_of_pos _ _ hm'
  · intro g n T x y
    rw [weil_eq, weil_eq, T.preserves_form]
  · intro h
    have h' := congrArg (fun x : LatticeVec 1 => x.u ⟨0, by decide⟩) h
    change (1 : Int) = 0 at h'
    omega
  · constructor
    · intro h
      have h' := (h ⟨0, by decide⟩).1
      change (1 : Int) = 0 at h'
      omega
    · intro y
      simp [polarizedWeil, polarizedForm, finSum, basisE, Int.mul_emod]
