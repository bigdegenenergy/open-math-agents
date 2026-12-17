import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2_H1_R1
import Mathlib

/-!
Pigeonhole: the `r` colour fibres of `A` partition it, so if every fibre had
`r * #fibre < #A`, summing over the `r` colours would give `r * #A < r * #A`.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2_H1_R1.H2 := by
  intro r hr A c
  by_contra h
  push_neg at h
  have hsum : A.card = ∑ j : Fin r, (A.filter (fun x => c x = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))
  have hlt : ∑ j : Fin r, r * (A.filter (fun x => c x = j)).card < ∑ _j : Fin r, A.card :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun j _ => h j)
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hlt
  exact lt_irrefl _ hlt
