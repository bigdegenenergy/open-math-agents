import OMAReductions.R_mse_3040258_R2
import Mathlib

-- Credit: @bigdegenenergy
open Filter Topology

private theorem det_tendsto_of_entries {m : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin m) ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ i j, Tendsto (fun N => M N i j) atTop (nhds (L i j))) :
    Tendsto (fun N => (M N).det) atTop (nhds L.det) := by
  simp only [Matrix.det_apply']
  apply tendsto_finsetSum
  intro σ _
  exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => h (σ i) i)

theorem OMA.solution : OMA.R_mse_3040258_R2.H1 := by
  classical
  unfold OMA.R_mse_3040258_R2.H1
  intro A hA S hS k
  let a : Fin (k + 1) → ℝ := fun i => -((i.val : ℝ) + 1)
  have ha (i : Fin (k + 1)) : a i < 0 := by
    dsimp [a]
    exact neg_lt_zero.mpr (by positivity)
  have ainj : Function.Injective a := by
    intro i j hij
    apply Fin.ext
    have hval : (i.val : ℝ) = (j.val : ℝ) := by
      dsimp [a] at hij
      linarith
    exact_mod_cast hval
  let M (N : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j => S N (a i) (a j)
  have hentries (i j : Fin (k + 1)) :
      Tendsto (fun N => M N i j) atTop
        (nhds ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i j)) := by
    have hnotA : (a i, a j) ∉ A := by
      intro hp
      have hp' : 0 < a i := (hA hp).1
      exact (not_lt_of_ge (ha i).le) hp'
    have h := hS (a i) (a j)
    by_cases hij : i = j
    · subst j
      simpa [M, hnotA, ha, Matrix.one_apply] using h
    · have hne : a i ≠ a j := fun heq => hij (ainj heq)
      simpa [M, hnotA, hne, hij, Matrix.one_apply] using h
  have hd : Tendsto (fun N => (M N).det) atTop (nhds (1 : ℝ)) := by
    simpa only [Matrix.det_one] using det_tendsto_of_entries M 1 hentries
  obtain ⟨N, hN⟩ := (hd.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)).exists
  exact ⟨N, a, a, hN⟩
