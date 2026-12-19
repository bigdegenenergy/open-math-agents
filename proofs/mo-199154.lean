import OMAStatements.S_mo_199154

open OMA.S_mo_199154

namespace OMA.P_mo_199154

open Matrix

variable {K X : Type} [Field K] [Fintype X] [DecidableEq X] {n : ℕ}

lemma first_card (g : Equiv.Perm X) (W : Matrix (Fin n) (Fin n) K) :
    first g W = ((Finset.univ.filter fun x => g x = x).card : K) * W.trace := by
  rw [first, ← Finset.sum_filter]
  simp [nsmul_eq_mul]

lemma second_card (g : Equiv.Perm X) :
    second g n K = ((Finset.univ.filter fun x => g x = x).card : K) * (n : K) := by
  unfold second trace diag
  rw [Fintype.sum_prod_type]
  simp only [of_apply, Prod.mk.injEq, and_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [eq_comm (a := _ ) (b := g _)]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

end OMA.P_mo_199154

theorem OMA.solution : type_of% @OMA.S_mo_199154.main := by
  constructor
  · intro K X _ _ _ _ g n W
    constructor
    · rw [OMA.P_mo_199154.first_card, OMA.P_mo_199154.second_card, mul_eq_mul_left_iff]
      simp [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, or_comm]
    · rw [OMA.P_mo_199154.first_card, OMA.P_mo_199154.second_card,
        Matrix.trace_one, Fintype.card_fin]
  · intro K _ _
    let W : (Matrix (Fin 1) (Fin 1) K)ˣ := ⟨-1, -1, by simp, by simp⟩
    have hfirst : first (Equiv.refl Unit) W.val = -1 := by
      change first (Equiv.refl Unit) (-(1 : Matrix (Fin 1) (Fin 1) K)) = -1
      simp [first, Matrix.trace_one]
    have hsecond : second (Equiv.refl Unit) 1 K = 1 := by
      rw [OMA.P_mo_199154.second_card]
      simp
    exact ⟨W, hfirst, hsecond, by rw [hfirst, hsecond]; exact_mod_cast
      (show (-1 : ℤ) ≠ 1 by decide)⟩
