import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_variants_large_n_R2

/-! Consistently oriented stars embed in tournaments at Sumner's size bound. -/

-- Credit: @bigdegenenergy

open SumnerUniversalTournamentConjecture
open scoped BigOperators

private theorem large_outNeighborhood {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (k : ℕ) (hk : 0 < k)
    (hV : Fintype.card V = 2 * k) (hloop : ∀ x, ¬ R x x)
    (hdir : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x)) :
    ∃ x : V, k ≤ Fintype.card {y : V // R x y} := by
  classical
  let a : V → V → ℕ := fun x y => if R x y then 1 else 0
  have hout (x : V) : (∑ y : V, a x y) = Fintype.card {y : V // R x y} := by
    rw [Fintype.card_subtype (R x)]
    exact Finset.sum_boole (R x) Finset.univ
  have hpair (x : V) : (∑ y : V, a x y) + (∑ y : V, a y x) = 2 * k - 1 := by
    have hfilter : (Finset.univ.filter fun y : V => y ≠ x) = Finset.univ.erase x := by
      ext y
      simp
    calc
      _ = ∑ y : V, (a x y + a y x) := Finset.sum_add_distrib.symm
      _ = ∑ y : V, (if y ≠ x then 1 else (0 : ℕ)) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y = x
        · subst y
          simp [a, hloop x]
        · have h := hdir x y (Ne.symm hy)
          by_cases hxy : R x y
          · simp [a, hy, hxy, h.mp hxy]
          · have hyx : R y x := by
              by_contra h'
              exact hxy (h.mpr h')
            simp [a, hy, hxy, hyx]
      _ = 2 * k - 1 := by
        simp only [Finset.sum_boole, Nat.cast_id, hfilter,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hV]
  -- Every edge contributes once to each total degree sum.
  have hsum : (∑ x : V, ∑ y : V, a x y) = (∑ x : V, ∑ y : V, a y x) :=
    Finset.sum_comm
  by_contra h
  push Not at h
  have hlt (x : V) : (∑ y : V, a x y) < (∑ y : V, a y x) := by
    have hx := h x
    rw [← hout x] at hx
    have hp := hpair x
    omega
  have hnonempty : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_univ, hV]
    omega)
  exact (ne_of_lt (Finset.sum_lt_sum_of_nonempty hnonempty (fun x _ => hlt x))) hsum

private theorem extend_star_center {W V : Type} [Fintype W] [DecidableEq W] [Fintype V]
    (c : W) (v : V) (P : V → Prop) [DecidablePred P] (hv : ¬ P v)
    (hle : Fintype.card W - 1 ≤ Fintype.card {y : V // P y}) :
    ∃ f : W → V, Function.Injective f ∧ f c = v ∧ ∀ w, w ≠ c → P (f w) := by
  have hc : Fintype.card {w : W // w ≠ c} = Fintype.card W - 1 := by
    rw [Fintype.card_subtype_compl (fun w : W => w = c), Fintype.card_subtype_eq]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hc.trans_le hle)
  let f (w : W) : V := if h : w = c then v else (e ⟨w, h⟩).val
  have hfc : f c = v := by simp [f]
  have hfP (w : W) (hw : w ≠ c) : P (f w) := by
    simpa only [f, dif_neg hw] using (e ⟨w, hw⟩).property
  refine ⟨f, ?_, hfc, hfP⟩
  intro x y hxy
  by_cases hx : x = c
  · subst x
    by_contra hy
    exact hv (hfc ▸ (hxy.symm ▸ hfP y (Ne.symm hy)))
  · by_cases hy : y = c
    · subst y
      exact False.elim (hv (hfc ▸ (hxy ▸ hfP x hx)))
    · have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
        apply Subtype.ext
        simpa only [f, dif_neg hx, dif_neg hy] using hxy
      exact congrArg Subtype.val (e.injective he)

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_variants_large_n_R2.H1 := by
  intro n hn W _ _ D _ hW _ hstar V _ _ G _ hV hG
  have hk : 0 < n - 1 := by omega
  have hsize : Fintype.card V = 2 * (n - 1) := by omega
  obtain ⟨c, hc | hc⟩ := hstar
  · obtain ⟨v, hv⟩ := large_outNeighborhood G.Adj (n - 1) hk hsize hG.1 hG.2
    obtain ⟨f, hf, hfc, hleaf⟩ :=
      extend_star_center c v (G.Adj v) (hG.1 v) (by simpa only [hW] using hv)
    refine ⟨⟨f, ?_⟩, hf⟩
    intro x y hxy
    obtain ⟨rfl, hy⟩ := (hc x y).mp hxy
    rw [hfc]
    exact hleaf y hy
  · obtain ⟨v, hv⟩ := large_outNeighborhood (fun x y => G.Adj y x) (n - 1) hk hsize
      hG.1 (fun x y hxy => hG.2 y x hxy.symm)
    obtain ⟨f, hf, hfc, hleaf⟩ :=
      extend_star_center c v (fun x => G.Adj x v) (hG.1 v) (by simpa only [hW] using hv)
    refine ⟨⟨f, ?_⟩, hf⟩
    intro x y hxy
    obtain ⟨hx, rfl⟩ := (hc x y).mp hxy
    rw [hfc]
    exact hleaf x hx
