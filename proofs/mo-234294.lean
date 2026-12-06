import OMAStatements.S_mo_234294

open OMA.S_mo_234294

theorem OMA.solution : type_of% @OMA.S_mo_234294.main := by
  intro m n k l μ hl hμ hln hμn hk hsum u C chain
  have hμr : ∀ i j : Fin m, i ≤ j → μ i.rev ≤ μ j.rev := fun i j h =>
    hμ (Fin.rev_le_rev.mpr h)
  have hrev : ∑ i : Fin m, μ i.rev = ∑ i, μ i :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  have hC : ∀ i : Fin m, ∀ x, x ∈ C i ↔ μ i.rev + i.val + 1 ≤ x ∧ x ≤ n + i.val + 1 - l i :=
    fun i x => Finset.mem_Icc
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have := h1 i
      show l i ≤ n - μ i.rev
      omega
    · intro i j hij c hc1 hc2 hc3 hc4
      have hij' : i.val < j.val := hij
      have hjm := j.isLt
      let i' : Fin m := ⟨i.val + 1, by omega⟩
      have h3 := h2 i i' rfl
      have h4 := hμr i' j (by show i.val + 1 ≤ j.val; omega)
      have h5 : c ≤ n - μ j.rev := hc4
      omega
    · have key : ∑ i, (u i - l i) + ∑ i, l i + ∑ i : Fin m, μ i.rev = ∑ _i : Fin m, n := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have := h1 i
        show n - μ i.rev - l i + l i + μ i.rev = n
        omega
      rw [hrev] at key
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at key
      omega
  · rintro ⟨h1, h2, _⟩
    refine ⟨?_, ?_⟩
    · intro i
      have h6 : l i ≤ n - μ i.rev := h1 i
      have := hμn i.rev
      omega
    · intro i j hij
      by_contra hcon
      have hij' : i < j := by show i.val < j.val; omega
      have h4 := hμr i j (le_of_lt hij')
      have h7 := hl (le_of_lt hij')
      have h8 := hμn j.rev
      exact h2 i j hij' (n - μ j.rev) (by omega) (by show n - μ j.rev ≤ n - μ i.rev; omega)
        (by
          have := h1 j
          have h9 : l j ≤ n - μ j.rev := this
          omega) le_rfl
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro i
      have := h1 i
      have := hln i
      exact ⟨μ i.rev + i.val + 1, (hC i _).mpr ⟨le_rfl, by omega⟩⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [hC] at ha hb
      have hij' : i.val < j.val := hij
      have hjm := j.isLt
      let i' : Fin m := ⟨i.val + 1, by omega⟩
      have h3 := h2 i i' rfl
      have h4 := hμr i' j (by show i.val + 1 ≤ j.val; omega)
      have := hln i
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨x, hx⟩ := h1 i
      rw [hC] at hx
      have := hln i
      omega
    · intro i j hij
      by_contra hcon
      have hij' : i < j := by show i.val < j.val; omega
      have h4 := hμr i j (le_of_lt hij')
      have h7 := hl (le_of_lt hij')
      obtain ⟨y, hy⟩ := h1 j
      rw [hC] at hy
      have := hln i
      have := hln j
      refine Finset.disjoint_left.mp (h2 i j hij') ((hC i (μ j.rev + j.val + 1)).mpr ⟨by omega, by omega⟩)
        ((hC j _).mpr ⟨le_rfl, by omega⟩)
