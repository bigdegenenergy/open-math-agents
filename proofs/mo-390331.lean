import OMAStatements.S_mo_390331

open OMA.S_mo_390331

namespace OMA.P_mo_390331

lemma sqrt2_lin (α β : ℤ) (h : α ≠ 0 ∨ β ≠ 0) : (α : ℝ) + (β : ℝ) * Real.sqrt 2 ≠ 0 := by
  intro H
  rcases eq_or_ne β 0 with hb | hb
  · subst hb
    have h1 : (α : ℝ) = 0 := by simpa using H
    have h2 : α = 0 := by exact_mod_cast h1
    omega
  · have hb' : (β : ℝ) ≠ 0 := by exact_mod_cast hb
    apply irrational_sqrt_two.ne_rat ((-α : ℚ) / β)
    push_cast
    field_simp
    linarith

end OMA.P_mo_390331

theorem OMA.solution : type_of% @OMA.S_mo_390331.main := by
  intro X Y hX hY
  obtain ⟨g, h, ⟨Sg, -, hg⟩, ⟨Sh, -, hh⟩, hXe⟩ := hX
  obtain ⟨g', h', ⟨Sg', -, hg'⟩, ⟨Sh', -, hh'⟩, hYe⟩ := hY
  by_contra hne
  obtain ⟨p0, hp0⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let s : ℝ := Real.sqrt 2
  let P : ℝ → ℝ × ℝ := fun t => (p0.1 + t, p0.2 + t * s)
  have hPc : Continuous P := by
    apply Continuous.prodMk <;> fun_prop
  have hV : IsOpen (P ⁻¹' interior (sectionGraph X Y)) := isOpen_interior.preimage hPc
  have h0 : (0:ℝ) ∈ P ⁻¹' interior (sectionGraph X Y) := by
    simpa [P] using hp0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 h0
  let A : TropicalAffine → ℝ → ℝ := fun q t => (q.i:ℝ) * (P t).1 + (q.j:ℝ) * (P t).2 + q.c
  let T : Set ℝ := ⋃ q1 ∈ Sg, ⋃ q2 ∈ Sh, ⋃ q3 ∈ Sg', ⋃ q4 ∈ Sh',
      ({t | (P t).1 + 2 * (A q1 t - A q2 t) = (P t).2 + 2 * (A q3 t - A q4 t)} ∪
       {t | (P t).1 + 2 * (A q1 t - A q2 t) = 0} ∪ {t | (P t).2 + 2 * (A q3 t - A q4 t) = 0})
  have hTfin : T.Finite := by
    refine Set.Finite.biUnion Sg.finite_toSet fun q1 _ => ?_
    refine Set.Finite.biUnion Sh.finite_toSet fun q2 _ => ?_
    refine Set.Finite.biUnion Sg'.finite_toSet fun q3 _ => ?_
    refine Set.Finite.biUnion Sh'.finite_toSet fun q4 _ => ?_
    refine ((Set.Subsingleton.finite ?_).union (Set.Subsingleton.finite ?_)).union
      (Set.Subsingleton.finite ?_)
    · intro t1 ht1 t2 ht2
      simp only [Set.mem_setOf_eq, A, P] at ht1 ht2
      have key := OMA.P_mo_390331.sqrt2_lin (1 + 2*(q1.i - q2.i) - 2*(q3.i - q4.i))
        (2*(q1.j-q2.j) - 1 - 2*(q3.j-q4.j)) (by omega)
      have e : (((1 + 2*(q1.i - q2.i) - 2*(q3.i - q4.i) : ℤ) : ℝ) +
          ((2*(q1.j-q2.j) - 1 - 2*(q3.j-q4.j) : ℤ) : ℝ) * Real.sqrt 2) * (t1 - t2) = 0 := by
        push_cast
        linear_combination ht1 - ht2
      rcases mul_eq_zero.mp e with e | e
      · exact absurd e key
      · linarith
    · intro t1 ht1 t2 ht2
      simp only [Set.mem_setOf_eq, A, P] at ht1 ht2
      have key := OMA.P_mo_390331.sqrt2_lin (1 + 2*(q1.i - q2.i)) (2*(q1.j-q2.j)) (by omega)
      have e : (((1 + 2*(q1.i - q2.i) : ℤ) : ℝ) +
          ((2*(q1.j-q2.j) : ℤ) : ℝ) * Real.sqrt 2) * (t1 - t2) = 0 := by
        push_cast
        linear_combination ht1 - ht2
      rcases mul_eq_zero.mp e with e | e
      · exact absurd e key
      · linarith
    · intro t1 ht1 t2 ht2
      simp only [Set.mem_setOf_eq, A, P] at ht1 ht2
      have key := OMA.P_mo_390331.sqrt2_lin (2*(q3.i - q4.i)) (1 + 2*(q3.j-q4.j)) (by omega)
      have e : (((2*(q3.i - q4.i) : ℤ) : ℝ) +
          ((1 + 2*(q3.j-q4.j) : ℤ) : ℝ) * Real.sqrt 2) * (t1 - t2) = 0 := by
        push_cast
        linear_combination ht1 - ht2
      rcases mul_eq_zero.mp e with e | e
      · exact absurd e key
      · linarith
  have hsub : Metric.ball (0:ℝ) ε ⊆ T := by
    intro t ht
    have hmem : P t ∈ sectionGraph X Y := interior_subset (hball ht)
    have hm : ((P t).1 + 2 * X (P t) = (P t).2 + 2 * Y (P t) ∧ (P t).1 + 2 * X (P t) ≤ 0) ∨
        ((P t).1 + 2 * X (P t) = 0 ∧ 0 ≤ (P t).2 + 2 * Y (P t)) ∨
        ((P t).2 + 2 * Y (P t) = 0 ∧ 0 ≤ (P t).1 + 2 * X (P t)) := hmem
    obtain ⟨q1, hq1, e1⟩ := (hg (P t)).2
    obtain ⟨q2, hq2, e2⟩ := (hh (P t)).2
    obtain ⟨q3, hq3, e3⟩ := (hg' (P t)).2
    obtain ⟨q4, hq4, e4⟩ := (hh' (P t)).2
    rw [hXe (P t), hYe (P t), e1, e2, e3, e4] at hm
    simp only [T, Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq]
    refine ⟨q1, hq1, q2, hq2, q3, hq3, q4, hq4, ?_⟩
    rcases hm with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr e)
    · exact Or.inr e
  have hinf : (Metric.ball (0:ℝ) ε).Infinite := by
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  exact hinf (hTfin.subset hsub)
