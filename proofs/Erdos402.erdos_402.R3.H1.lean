import OMAReductions.R_Erdos402_erdos_402_R3
import Mathlib.NumberTheory.MaricaSchoenheim
import Mathlib.Data.Finset.Sort

-- Credit: @bigdegenenergy

private theorem squarefree_finset_bound (B : Finset ℕ) (hB : B.Nonempty)
    (hs : ∀ b ∈ B, Squarefree b) :
    ∃ x ∈ B, ∃ y ∈ B, x.gcd y * B.card ≤ x := by
  let e := B.orderEmbOfFin (k := B.card) rfl
  let f (i : ℕ) := if h : i < B.card then e ⟨i, h⟩ else 0
  have hf (i : ℕ) (hi : i < B.card) : f i = e ⟨i, hi⟩ := dif_pos hi
  have hm (i : ℕ) (hi : i < B.card) : f i ∈ B := by
    rw [hf i hi]
    exact B.orderEmbOfFin_mem rfl _
  have hmono : StrictMonoOn f (Set.Iio B.card) := by
    intro i hi j hj hij
    rw [hf i hi, hf j hj]
    exact e.strictMono (show (⟨i, hi⟩ : Fin B.card) < ⟨j, hj⟩ from hij)
  obtain ⟨i, hi, j, hj, hij⟩ :=
    Nat.grahamConjecture_of_squarefree f (fun i hi => hs _ (hm i hi))
      hB.card_pos.ne' hmono
  exact ⟨f i, hm i hi, f j, hm j hj, hij⟩

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R3.H1 := by
  intro B d hB hd hs
  obtain ⟨x, hx, y, hy, hxy⟩ := squarefree_finset_bound B hB hs
  have hc : (B.image (d * ·)).card = B.card :=
    Finset.card_image_of_injective B (fun _ _ h => Nat.mul_left_cancel hd h)
  refine ⟨d * x, Finset.mem_image_of_mem _ hx, d * y, Finset.mem_image_of_mem _ hy, ?_⟩
  rw [hc]
  apply (le_div_iff₀ (show (0 : ℚ) < (B.card : ℚ) by exact_mod_cast hB.card_pos)).2
  have hb : (d * x).gcd (d * y) * B.card ≤ d * x := by
    rw [Nat.gcd_mul_left, mul_assoc]
    exact Nat.mul_le_mul_left d hxy
  exact_mod_cast hb
