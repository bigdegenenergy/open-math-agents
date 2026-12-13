import OMAStatements.S_mo_12554
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open OMA.S_mo_12554

namespace OMA.P_mo_12554

lemma walk_cons {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (s : E × Bool) (rest : List (E × Bool)) (v : V) :
    Matrix.mulVec (incidenceMat src tgt) (walkChain (s :: rest)) v =
      ((if v = stepHead src tgt s then 1 else 0) -
        (if v = stepTail src tgt s then 1 else 0)) +
      Matrix.mulVec (incidenceMat src tgt) (walkChain rest) v := by
  rcases s with ⟨e, b⟩
  simp only [Matrix.mulVec_apply_eq_sum, walkChain, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  cases b
  · simp only [Bool.false_eq_true, if_false, mul_neg, mul_one, stepHead, stepTail,
      Finset.mem_univ, if_true, incidenceMat]
    omega
  · simp [stepHead, stepTail, incidenceMat]

lemma walk_boundary {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (s : E × Bool) (rest : List (E × Bool))
    (h : IsOrientedWalk src tgt (s :: rest)) (v : V) :
    Matrix.mulVec (incidenceMat src tgt) (walkChain (s :: rest)) v =
      (if v = stepHead src tgt (rest.getLastD s) then 1 else 0) -
      (if v = stepTail src tgt s then 1 else 0) := by
  induction rest generalizing s with
  | nil =>
    rw [walk_cons]
    simp only [walkChain, Matrix.mulVec_zero, Pi.zero_apply, add_zero, List.getLastD_nil] <;> rfl
  | cons t rest ih =>
    change stepHead src tgt s = stepTail src tgt t ∧
      IsOrientedWalk src tgt (t :: rest) at h
    rw [walk_cons, ih t h.2, h.1, List.getLastD_cons]
    omega

lemma squares_zero {I : Type} [Fintype I] (x : I → Int)
    (h : (∑ i, x i * x i) = 0) : x = 0 := by
  funext i
  exact (Finset.sum_mul_self_eq_zero_iff Finset.univ x).mp h i (Finset.mem_univ i)

end OMA.P_mo_12554

open OMA.P_mo_12554

theorem OMA.solution : type_of% @OMA.S_mo_12554.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V E _ _ _ src tgt
    have hc (e : E) : (∑ v : V, incidenceMat src tgt v e) = 0 := by
      simp [incidenceMat, Finset.sum_sub_distrib]
    refine ⟨hc, ?_⟩
    intro x
    simp only [Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]
  · intro V E _ _ _ src tgt s rest h v
    exact walk_boundary src tgt s rest h v
  · intro V E F _ _ _ src tgt bdry h
    ext v f
    change Matrix.mulVec (incidenceMat src tgt) (walkChain (bdry f)) v = 0
    have hf := h f
    cases hb : bdry f with
    | nil => simp [walkChain]
    | cons s rest =>
      rw [hb] at hf
      change IsOrientedWalk src tgt (s :: rest) ∧
        stepHead src tgt (rest.getLastD s) = stepTail src tgt s at hf
      rw [walk_boundary src tgt s rest hf.1, hf.2, sub_self]
  · intro V E _ _ src tgt x
    have hv (v : V) : Matrix.mulVec (incidenceMat src tgt) x v =
        (∑ e : E, if v = tgt e then x e else 0) -
        (∑ e : E, if v = src e then x e else 0) := by
      simp [Matrix.mulVec_apply_eq_sum, incidenceMat, sub_mul, ite_mul,
        Finset.sum_sub_distrib]
    constructor
    · intro h v
      exact sub_eq_zero.mp ((hv v).symm.trans (congrFun h v))
    · intro h
      funext v
      exact (hv v).trans (sub_eq_zero.mpr (h v))
  · intro V E F _ _ _ d0 d1
    have energy (x : E → Int) :
        dotProduct x (Matrix.mulVec (laplacian1 d0 d1) x) =
          (∑ v : V, Matrix.mulVec d0 x v * Matrix.mulVec d0 x v) +
          (∑ f : F, Matrix.mulVec d1.transpose x f *
            Matrix.mulVec d1.transpose x f) := by
      rw [laplacian1, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
        ← Matrix.transpose_transpose d1, Matrix.dotProduct_transpose_mulVec,
        Matrix.transpose_transpose]
      rfl
    refine ⟨?_, energy, ?_, ?_⟩
    · simp [laplacian1, Matrix.transpose_mul]
    · intro x
      constructor
      · intro hx
        have h := energy x
        rw [hx, dotProduct_zero] at h
        have hv : 0 ≤ ∑ v : V, Matrix.mulVec d0 x v * Matrix.mulVec d0 x v :=
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have hf : 0 ≤ ∑ f : F, Matrix.mulVec d1.transpose x f *
            Matrix.mulVec d1.transpose x f :=
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        exact ⟨squares_zero _ (by omega), squares_zero _ (by omega)⟩
      · rintro ⟨hv, hf⟩
        rw [laplacian1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hv, hf]
        simp
    · intro hc u y
      rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
        hc, Matrix.zero_mulVec, dotProduct_zero]
