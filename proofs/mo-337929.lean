import OMAStatements.S_mo_337929

open OMA.S_mo_337929
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_337929.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro p
    induction p using Projectivization.ind with
    | h v hv =>
      simp only [glAct, Projectivization.map_mk, Matrix.mulVecLin_apply]
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      exact ⟨1, by simp [Units.val_one, Matrix.one_mulVec]⟩
  · intro A B p
    induction p using Projectivization.ind with
    | h v hv =>
      simp only [glAct, Projectivization.map_mk, Matrix.mulVecLin_apply]
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      exact ⟨1, by simp [Units.val_mul, Matrix.mulVec_mulVec]⟩
  · intro A
    constructor
    · intro h
      have hs (v : Fin n → ℂ) (hv : v ≠ 0) : ∃ c : ℂˣ, c • v = A.val *ᵥ v := by
        have hp := h (Projectivization.mk ℂ v hv)
        simp only [glAct, Projectivization.map_mk, Matrix.mulVecLin_apply] at hp
        exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 hp
      let e (i : Fin n) : Fin n → ℂ := Pi.single i 1
      have he (i : Fin n) : e i ≠ 0 := by
        intro hz
        have hi := congrFun hz i
        simpa [e] using hi
      choose c hc using fun i => hs (e i) (he i)
      have hall (i j : Fin n) : (c i : ℂ) = (c j : ℂ) := by
        by_cases hij : i = j
        · subst j
          rfl
        have hne : e i + e j ≠ 0 := by
          intro hz
          have hi := congrFun hz i
          simpa [e, Pi.add_apply, Pi.single_eq_of_ne hij] using hi
        obtain ⟨d, hd⟩ := hs (e i + e j) hne
        rw [Matrix.mulVec_add, ← hc i, ← hc j] at hd
        have hi := congrFun hd i
        have hj := congrFun hd j
        simp [e, Units.smul_def, Pi.smul_apply, Pi.add_apply,
          Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)] at hi hj
        exact hi.symm.trans hj
      let i₀ : Fin n := ⟨0, hn⟩
      refine ⟨c i₀, ?_⟩
      ext i j
      have hj := hc j
      change c j • Pi.single j (1 : ℂ) = A.val *ᵥ Pi.single j (1 : ℂ) at hj
      rw [Matrix.mulVec_single_one] at hj
      have hji := congrFun hj i
      change A.val i j = (c i₀ : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j
      by_cases hij : i = j
      · subst j
        simpa [Units.smul_def, Pi.smul_apply, hall i i₀] using hji.symm
      · simpa [Units.smul_def, Pi.smul_apply, Matrix.one_apply_ne hij,
          Pi.single_eq_of_ne hij] using hji.symm
    · rintro ⟨c, hc⟩ p
      induction p using Projectivization.ind with
      | h v hv =>
        simp only [glAct, Projectivization.map_mk, Matrix.mulVecLin_apply]
        apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
        refine ⟨(c : ℂ), ?_⟩
        change (c : ℂ) • v = A.val *ᵥ v
        rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
