import OMAStatements.S_mo_92176
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

-- Credit: @bigdegenenergy

open OMA.S_mo_92176

/-- Record the comparison results, with the outer index specifying the round. -/
private def transcript {m : ℕ} : {R : ℕ} → ParallelTree m R →
    Equiv.Perm (Fin (2 * m)) → Fin R → Fin m → Bool
  | 0, .leaf _, _ => Fin.elim0
  | _ + 1, .node pairs next, σ =>
      let bits : Fin m → Bool := fun i => decide (σ (pairs i).1 < σ (pairs i).2)
      Fin.cases bits (transcript (next bits) σ)

/-- Equal transcripts select the same branch at each node, hence the same output. -/
private theorem eval_eq_of_transcript_eq {m R : ℕ} (T : ParallelTree m R)
    (σ τ : Equiv.Perm (Fin (2 * m))) (h : transcript T σ = transcript T τ) :
    evalTree T σ = evalTree T τ := by
  induction T with
  | leaf out => rfl
  | @node R pairs next ih =>
      let bits (π : Equiv.Perm (Fin (2 * m))) : Fin m → Bool :=
        fun i => decide (π (pairs i).1 < π (pairs i).2)
      change Fin.cases (motive := fun _ => Fin m → Bool)
        (bits σ) (transcript (next (bits σ)) σ) =
        Fin.cases (motive := fun _ => Fin m → Bool)
          (bits τ) (transcript (next (bits τ)) τ) at h
      have hfirst : bits σ = bits τ := by
        simpa only [Fin.cases_zero] using congrFun h 0
      have htail : transcript (next (bits σ)) σ = transcript (next (bits τ)) τ := by
        funext i
        simpa only [Fin.cases_succ] using congrFun h i.succ
      change evalTree (next (bits σ)) σ = evalTree (next (bits τ)) τ
      rw [← hfirst] at htail ⊢
      exact ih (bits σ) htail

private theorem leaf_bound (m R : ℕ) (T : ParallelTree m R)
    (hT : ∀ σ, evalTree T σ = σ) : (2 * m).factorial ≤ 2 ^ (m * R) := by
  have hinj : Function.Injective (transcript T) := by
    intro σ τ h
    exact (hT σ).symm.trans ((eval_eq_of_transcript_eq T σ τ h).trans (hT τ))
  have hc := Fintype.card_le_of_injective (transcript T) hinj
  simpa only [Fintype.card_perm, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_bool, pow_mul] using hc

private theorem factorial_bound (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hroot : 1 ≤ Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) := by
        apply Real.one_le_sqrt.mpr
        have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        exact one_le_mul_of_one_le_of_one_le hpi hn
      have hp : 0 ≤ (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) := by positivity
      calc
        _ = 1 * _ := (one_mul _).symm
        _ ≤ Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) * _ :=
          mul_le_mul_of_nonneg_right hroot hp
        _ ≤ _ := Stirling.le_factorial_stirling (n + 1)

private theorem round_bound (m R : ℕ) (T : ParallelTree m R) (hm : 1 ≤ m)
    (hT : ∀ σ, evalTree T σ = σ) :
    2 * (Real.log (2 * (m : ℝ)) / Real.log 2) - 2 / Real.log 2 ≤ (R : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hc : (((2 * m).factorial : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m * R) := by
    exact_mod_cast leaf_bound m R T hT
  have hlog := Real.log_le_log (pow_pos (div_pos hn (Real.exp_pos 1)) (2 * m))
    ((factorial_bound (2 * m)).trans hc)
  rw [Real.log_pow, Real.log_pow, Real.log_div hn.ne' (Real.exp_ne_zero 1),
    Real.log_exp] at hlog
  push_cast at hlog
  have hscaled : (m : ℝ) * (2 * Real.log (2 * (m : ℝ)) - 2) ≤
      (m : ℝ) * ((R : ℝ) * Real.log 2) := by
    calc
      _ = (2 * (m : ℝ)) * (Real.log (2 * (m : ℝ)) - 1) := by ring
      _ ≤ ((m : ℝ) * (R : ℝ)) * Real.log 2 := hlog
      _ = _ := by ring
  rw [← mul_div_assoc, ← sub_div]
  exact (div_le_iff₀ (Real.log_pos (by norm_num))).2 (le_of_mul_le_mul_left hscaled hmpos)

theorem OMA.solution : type_of% @OMA.S_mo_92176.main :=
  ⟨leaf_bound, factorial_bound, round_bound⟩
