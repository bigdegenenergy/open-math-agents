import OMAStatements.S_arxiv_2403_09103

open OMA.S_arxiv_2403_09103

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09103.main := by
  classical
  intro k A _ _ _ _ _ grade _ trace s _ _ invol grade_s sym anti trace_s
  have homogeneous (i j : ZMod 2) (x : grade i) (y : grade j) :
      trace ((x : A) * (y : A)) = trace (s x * s y) := by
    calc
      trace ((x : A) * (y : A)) = trace (s ((x : A) * (y : A))) :=
        (trace_s _).symm
      _ = (-1 : k) ^ (i.val * j.val) * trace (s y * s x) := by
        rw [anti i j x y x.property y.property, map_smul, smul_eq_mul]
      _ = trace (s x * s y) := by
        rw [sym j i (s y) (s x) (grade_s j y y.property) (grade_s i x x.property),
          Nat.mul_comm j.val i.val]
        rcases neg_one_pow_eq_or k (i.val * j.val) with h | h <;> simp [h]
  have preserved : ∀ x y : A, trace (x * y) = trace (s x * s y) := by
    refine DirectSum.Decomposition.inductionOn grade
      (motive := fun x => ∀ y, trace (x * y) = trace (s x * s y)) ?_ ?_ ?_
    · intro y
      simp
    · intro i x
      refine DirectSum.Decomposition.inductionOn grade
        (motive := fun y => trace ((x : A) * y) = trace (s x * s y)) ?_ ?_ ?_
      · simp
      · intro j y
        exact homogeneous i j x y
      · intro y z hy hz
        simp only [mul_add, map_add] at *
        rw [hy, hz]
    · intro x z hx hz y
      simp only [map_add, add_mul]
      rw [hx y, hz y]
  refine ⟨preserved, ?_, ?_⟩
  · intro x y
    simpa only [invol] using preserved (s x) y
  · intro ι b d hd
    unfold IsLeftDual at hd ⊢
    intro i j
    simpa only [Module.Basis.map_apply, ← preserved] using hd i j
