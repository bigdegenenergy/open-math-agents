import OMAStatements.S_mo_401060

open OMA.S_mo_401060

namespace OMA.P_mo_401060

/-- If the input vanishes in the first m + k sectors, the output vanishes in the first m. -/
def LoweringBound (k : ℕ) (P : ParticleEnd) : Prop :=
  ∀ (x : FiniteParticles) (m : ℕ), (∀ i < m + k, x i = 0) → ∀ j < m, P x j = 0

lemma loweringBound_of_columns (k : ℕ) (v : ℕ → FiniteParticles)
    (hv : ∀ i j, j + k < i → v i j = 0) :
    LoweringBound k (Finsupp.linearCombination ℂ v) := by
  intro x m hx j hj
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hmi : m + k ≤ i := by
    by_contra! h
    exact (Finsupp.mem_support_iff.mp hi) (hx i h)
  simp [hv i j (by omega)]

lemma create_loweringBound (f : ℂ) : LoweringBound 0 (create f) := by
  apply loweringBound_of_columns
  intro i j hij
  exact Finsupp.single_eq_of_ne (by omega)

lemma annihilate_loweringBound (f : ℂ) : LoweringBound 1 (annihilate f) := by
  apply loweringBound_of_columns
  intro i j hij
  cases i with
  | zero => rfl
  | succ i => exact Finsupp.single_eq_of_ne (by omega)

noncomputable def boundedLowering : Subalgebra ℂ ParticleEnd where
  carrier := {P | ∃ k, LoweringBound k P}
  zero_mem' := ⟨0, fun _ _ _ _ _ => rfl⟩
  one_mem' := by
    refine ⟨0, fun x m hx j hj => ?_⟩
    exact hx j (by omega)
  add_mem' := by
    rintro P Q ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨max p q, fun x m hx j hj => ?_⟩
    change P x j + Q x j = 0
    rw [hp x m (fun i hi => hx i (by omega)) j hj,
      hq x m (fun i hi => hx i (by omega)) j hj, add_zero]
  mul_mem' := by
    rintro P Q ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p + q, fun x m hx j hj => ?_⟩
    exact hp (Q x) m (hq x (m + p) (fun i hi => hx i (by omega))) j hj
  algebraMap_mem' a := by
    refine ⟨0, fun x m hx j hj => ?_⟩
    change a * x j = 0
    rw [hx j (by omega), mul_zero]

lemma generated_le_boundedLowering : generated ≤ boundedLowering := by
  apply Algebra.adjoin_le
  rintro P (⟨f, rfl⟩ | ⟨f, rfl⟩)
  · exact ⟨0, create_loweringBound f⟩
  · exact ⟨1, annihilate_loweringBound f⟩

lemma includeFinite_apply (x : FiniteParticles) (n : ℕ) : includeFinite x n = x n := by
  induction x using Finsupp.induction_linear with
  | zero => rfl
  | add x y hx hy =>
    rw [map_add]
    change includeFinite x n + includeFinite y n = x n + y n
    rw [hx, hy]
  | single i a =>
    rw [includeFinite, Finsupp.linearCombination_single]
    change a * (lp.single 2 i 1 : Fock) n = Finsupp.single i a n
    by_cases h : n = i
    · subst n
      rw [lp.single_apply_self, Finsupp.single_eq_same, mul_one]
    · rw [lp.single_apply_ne _ _ _ h, Finsupp.single_eq_of_ne h, mul_zero]

lemma double_injective : Function.Injective (fun n : ℕ => 2 * n) := by
  intro i j h
  change 2 * i = 2 * j at h
  omega

lemma two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

noncomputable def keepEvenCoordinates : Fock →ₗ[ℂ] Fock where
  toFun x :=
    ⟨fun n => x (2 * n),
      memℓp_gen (((lp.memℓp x).summable two_toReal_pos).comp_injective double_injective)⟩
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)

lemma keepEvenCoordinates_norm_le (x : Fock) : ‖keepEvenCoordinates x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_tsum_le two_toReal_pos (norm_nonneg x)
  rw [lp.norm_rpow_eq_tsum two_toReal_pos x]
  let g (n : ℕ) := ‖x n‖ ^ (2 : ENNReal).toReal
  have hg : Summable g := (lp.memℓp x).summable two_toReal_pos
  change (∑' n : ℕ, g (2 * n)) ≤ ∑' n : ℕ, g n
  exact (hg.comp_injective double_injective).tsum_le_tsum_of_inj
    _ double_injective (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => le_rfl) hg

noncomputable def keepEven : Fock →L[ℂ] Fock :=
  keepEvenCoordinates.mkContinuous 1 (fun x => by simpa using keepEvenCoordinates_norm_le x)

lemma not_everyBoundedOperatorGenerated : ¬ everyBoundedOperatorGenerated := by
  intro h
  obtain ⟨P, hP, hagree⟩ := h keepEven
  obtain ⟨k, hk⟩ := generated_le_boundedLowering hP
  let j := k + 1
  let x : FiniteParticles := Finsupp.single (2 * j) 1
  have hzero : P x j = 0 := by
    apply hk x (j + 1)
    · intro i hi
      exact Finsupp.single_eq_of_ne (by dsimp [j] at *; omega)
    · omega
  have he := congrArg (fun y : Fock => y j) (hagree x)
  change includeFinite x (2 * j) = includeFinite (P x) j at he
  rw [includeFinite_apply, includeFinite_apply, hzero] at he
  exact one_ne_zero ((Finsupp.single_eq_same (a := 2 * j) (b := (1 : ℂ))).symm.trans he)

lemma not_forwardEvolutionByHeisenbergCreation : ¬ forwardEvolutionByHeisenbergCreation := by
  intro h
  have hphase :
      Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hphase_neg :
      Complex.exp ((↑(-(Real.pi / 2)) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hVac (t : ℝ) :
      evolve 1 t (Finsupp.single 0 1) = Finsupp.single 0 1 := by
    simp [evolve]
  have hCreate :
      create 1 (Finsupp.single 0 1) = Finsupp.single 1 1 := by
    simp [create]
  have hForward :
      evolve 1 (Real.pi / 2) (Finsupp.single 1 1) = Finsupp.single 1 (-Complex.I) := by
    simp only [evolve, Finsupp.linearCombination_single, one_smul, pow_one, mul_one, hphase_neg]
  have hBackward :
      evolve 1 (-(Real.pi / 2)) (Finsupp.single 1 1) = Finsupp.single 1 Complex.I := by
    simp only [evolve, Finsupp.linearCombination_single, one_smul, pow_one, mul_one, neg_neg, hphase]
  have he := h 1 (Real.pi / 2) [1]
  simp only [List.length_singleton, List.prod_cons, List.prod_nil, mul_one,
    List.foldr_cons, List.foldr_nil, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, inv_one, one_smul] at he
  rw [hForward, heisenbergCreate, LinearMap.comp_apply, LinearMap.comp_apply,
    hVac, hCreate, hBackward] at he
  have hi := congrArg (fun x : FiniteParticles => (x 1).im) he
  norm_num [Finsupp.smul_apply, Finsupp.single_eq_same] at hi

end OMA.P_mo_401060

theorem OMA.solution : type_of% @OMA.S_mo_401060.main :=
  ⟨OMA.P_mo_401060.not_everyBoundedOperatorGenerated,
    OMA.P_mo_401060.not_forwardEvolutionByHeisenbergCreation⟩
