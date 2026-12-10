import OMAStatements.S_mo_234889

open OMA.S_mo_234889

namespace OMA.P_mo_234889

lemma delta_eq (P : Fin 3 → Fin 3 → ℝ) :
    Delta P = P 1 0 + P 2 0 + P 2 1 - (P 0 1 + P 0 2 + P 1 2) := by
  norm_num [Delta, Finset.sum_filter, Fin.sum_univ_three,
    show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) < 2 by decide,
    show (1 : Fin 3) < 2 by decide]
  <;> ring

end OMA.P_mo_234889

open OMA.P_mo_234889

theorem OMA.solution : type_of% @OMA.S_mo_234889.main := by
  intro r c hr hc hrs hcs
  rw [Fin.sum_univ_three] at hrs hcs
  let a := min (r 2) (c 1)
  let b := min (r 1) (c 0)
  let m := min (r 1 - b) (c 1 - a)
  let n := min (r 2 - a) (c 0 - b)
  have ha0 : 0 ≤ a := le_min (hr 2) (hc 1)
  have ha1 : a ≤ r 2 := min_le_left _ _
  have ha2 : a ≤ c 1 := min_le_right _ _
  have hb0 : 0 ≤ b := le_min (hr 1) (hc 0)
  have hb1 : b ≤ r 1 := min_le_left _ _
  have hb2 : b ≤ c 0 := min_le_right _ _
  have hm0 : 0 ≤ m := le_min (sub_nonneg.mpr hb1) (sub_nonneg.mpr ha2)
  have hm1 : m ≤ r 1 - b := min_le_left _ _
  have hm2 : m ≤ c 1 - a := min_le_right _ _
  have hn0 : 0 ≤ n := le_min (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb2)
  have hn1 : n ≤ r 2 - a := min_le_left _ _
  have hn2 : n ≤ c 0 - b := min_le_right _ _
  have h00 : 0 ≤ c 0 - b - n := by linarith
  have h01 : 0 ≤ c 1 - a - m := by linarith
  have h12 : 0 ≤ r 1 - b - m := by linarith
  have h22 : 0 ≤ r 2 - a - n := by linarith
  have h02 : 0 ≤ r 0 - (c 0 - b - n) - (c 1 - a - m) := by
    have hr0 := hr 0
    have hc2 := hc 2
    dsimp [n, m, a, b]
    simp only [min_def]
    split_ifs <;> linarith
  let P : Fin 3 → Fin 3 → ℝ :=
    ![![c 0 - b - n, c 1 - a - m, r 0 - (c 0 - b - n) - (c 1 - a - m)],
      ![b, m, r 1 - b - m], ![n, a, r 2 - a - n]]
  have hP : ∀ k l, 0 ≤ P k l := by
    intro k l
    fin_cases k <;> fin_cases l <;>
      first | exact h00 | exact h01 | exact h02 | exact hb0 | exact hm0 |
        exact h12 | exact hn0 | exact ha0 | exact h22
  have hPr : ∀ k, ∑ l, P k l = r k := by
    intro k
    fin_cases k <;> simp [P, Fin.sum_univ_three] <;> ring
  have hPc : ∀ l, ∑ k, P k l = c l := by
    intro l
    fin_cases l <;> simp [P, Fin.sum_univ_three] <;> linarith
  have hD1 : Delta P = c 0 - r 0 + a - (r 1 - b - m) := by
    rw [delta_eq]
    simp [P]
    <;> ring
  have hD2 : Delta P = r 2 - c 2 + b - (c 1 - a - m) := by
    rw [delta_eq]
    simp [P]
    <;> linarith
  change IsGreatest _ (min (c 0 - r 0 + a) (r 2 - c 2 + b))
  constructor
  · refine ⟨P, hP, hPr, hPc, ?_⟩
    apply le_antisymm
    · rcases le_total (r 1 - b) (c 1 - a) with h | h
      · have hm : m = r 1 - b := min_eq_left h
        exact (min_le_left _ _).trans (by linarith)
      · have hm : m = c 1 - a := min_eq_right h
        exact (min_le_right _ _).trans (by linarith)
    · exact le_min (by linarith) (by linarith)
  · intro x hx
    obtain ⟨Q, hQ, hQr, hQc, rfl⟩ := hx
    have hr0 := hQr 0
    have hr1 := hQr 1
    have hr2 := hQr 2
    have hc0 := hQc 0
    have hc1 := hQc 1
    have hc2 := hQc 2
    simp only [Fin.sum_univ_three] at hr0 hr1 hr2 hc0 hc1 hc2
    have h21 : Q 2 1 ≤ a := le_min
      (by linarith [hQ 2 0, hQ 2 2]) (by linarith [hQ 0 1, hQ 1 1])
    have h10 : Q 1 0 ≤ b := le_min
      (by linarith [hQ 1 1, hQ 1 2]) (by linarith [hQ 0 0, hQ 2 0])
    rw [delta_eq]
    exact le_min (by linarith [hQ 1 2]) (by linarith [hQ 0 1])
