import OMAStatements.S_mo_436256

open OMA.S_mo_436256
open scoped RealInnerProductSpace

namespace OMA.P_mo_436256

theorem weighted {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n m : ℕ} (p : Fin m → ℝ) (d : Fin n → Fin m → H) (c : Fin n → ℝ)
    (hc : ∀ i, c i ^ 2 = 1)
    (hd : ∀ i j, i ≠ j → ∑ w, p w * ⟪d i w, d j w⟫ = 0) :
    ∑ w, p w * ‖∑ i, c i • d i w‖ ^ 2 = ∑ i, ∑ w, p w * ‖d i w‖ ^ 2 := by
  have hcross (i j : Fin n) :
      (∑ w, p w * (c i * (c j * ⟪d i w, d j w⟫))) =
        (c i * c j) * ∑ w, p w * ⟪d i w, d j w⟫ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  calc
    _ = ∑ w, ∑ i, ∑ j, p w * (c i * (c j * ⟪d i w, d j w⟫)) := by
      simp only [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, real_inner_smul_left]
      simp only [real_inner_smul_right, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ w, p w * (c i * (c j * ⟪d i w, d j w⟫)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [hcross, ← pow_two, hc i, one_mul]
        simp only [real_inner_self_eq_norm_sq]
      · intro j _ hji
        rw [hcross, hd i j (Ne.symm hji), mul_zero]
      · simp

end OMA.P_mo_436256

open OMA.P_mo_436256

theorem OMA.solution : type_of% @OMA.S_mo_436256.main := by
  intro H _ _ n ε hε
  have hones : ∀ _ : Fin n, (1 : ℝ) ^ 2 = 1 := fun _ => one_pow _
  constructor
  · intro d hd
    have hconst (i j : Fin n) (hij : i ≠ j) :
        (∑ w : Fin 1, (1 : ℝ) * ⟪d i, d j⟫) = 0 := by
      simp [hd i j hij]
    have hs := weighted (fun _ : Fin 1 => 1) (fun i _ => d i) ε hε hconst
    have hu := weighted (fun _ : Fin 1 => 1) (fun i _ => d i) (fun _ => 1) hones hconst
    simp only [Fin.sum_univ_one, one_mul, one_smul] at hs hu
    exact ⟨hs, hs.trans hu.symm⟩
  · intro m p d hd
    have hs := weighted p d ε hε hd
    have hu := weighted p d (fun _ => 1) hones hd
    simp only [one_smul] at hu
    exact hs.trans hu.symm
