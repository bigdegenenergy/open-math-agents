import OMAStatements.S_mo_383039
import Mathlib.Analysis.Polynomial.CauchyBound

open OMA.S_mo_383039
open Filter Topology Polynomial NNReal

theorem OMA.solution : type_of% @OMA.S_mo_383039.main := by
  intro n V v g h q hmon hreg hroot
  let B : ℝ≥0 := (Finset.range q.natDegree).sup (fun i => ‖q.coeff i v‖₊) + 1
  have hb : ∀ᶠ w in 𝓝 v, ∀ i ∈ Finset.range q.natDegree, ‖q.coeff i w‖₊ ≤ B := by
    apply (eventually_all_finset _).2
    intro i hi
    obtain ⟨a, b, hb, heq⟩ := hreg i
    have ha' : Continuous fun w : V => MvPolynomial.eval w.val a :=
      (MvPolynomial.continuous_eval a).comp continuous_subtype_val
    have hb' : Continuous fun w : V => MvPolynomial.eval w.val b :=
      (MvPolynomial.continuous_eval b).comp continuous_subtype_val
    have hc : ContinuousAt (q.coeff i) v :=
      (ha'.continuousAt.div hb'.continuousAt hb).congr_of_eventuallyEq heq
    have hlt : ‖q.coeff i v‖₊ < B :=
      (Finset.le_sup (f := fun j => ‖q.coeff j v‖₊) hi).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    exact (hc.nnnorm.eventually_lt continuousAt_const hlt).mono fun _ hw => hw.le
  refine ⟨↑(B + 1), ?_⟩
  filter_upwards [hb, hroot] with w hw hz hn
  let ev := Pi.evalRingHom (fun _ : V => ℂ) w
  let p := q.map ev
  let z := MvPolynomial.eval w.val g / MvPolynomial.eval w.val h
  have hp : p.Monic := hmon.map ev
  have hr : p.IsRoot z := by
    change (q.map ev).eval z = 0
    rw [eval_map]
    exact hz hn
  have hbound : p.cauchyBound ≤ B + 1 := by
    rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
    apply add_le_add_left
    apply Finset.sup_le_iff.mpr
    intro i hi
    rw [show p.coeff i = q.coeff i w by exact coeff_map ev i]
    exact hw i (Finset.mem_range.mpr
      ((Finset.mem_range.mp hi).trans_le (natDegree_map_le (p := q) (f := ev))))
  exact NNReal.coe_le_coe.mpr ((hr.norm_lt_cauchyBound hp.ne_zero).le.trans hbound)
