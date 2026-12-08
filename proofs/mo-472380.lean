import OMAStatements.S_mo_472380

open OMA.S_mo_472380
open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_472380

lemma meas_state {Ω : Type} [MeasurableSpace Ω] {M : ℕ} {μ v : ℝ}
    {Z : ℕ → Fin M → Ω → ℝ} (h : ∀ n j, Measurable (Z n j)) (n : ℕ) :
    Measurable (state M μ v Z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [state, step]
    fun_prop

lemma state_same {Ω Ω' : Type} {M : ℕ} {μ v : ℝ}
    {Z : ℕ → Fin M → Ω → ℝ} {Y : ℕ → Fin M → Ω' → ℝ}
    {w : Ω} {w' : Ω'} {n : ℕ}
    (h : ∀ k < n, ∀ j, Z k j w = Y k j w') :
    state M μ v Z n w = state M μ v Y n w' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun k hk j => h k (by omega) j)
    have e' : (fun j => Z n j w) = fun j => Y n j w' :=
      funext (h n (by omega))
    simp only [state, e, e']

lemma state_nonneg {Ω : Type} {M : ℕ} {μ v : ℝ}
    {Z : ℕ → Fin M → Ω → ℝ} (hM : 2 ≤ M) (hv : 0 ≤ v) (n : ℕ) (w : Ω) :
    0 ≤ (state M μ v Z n w).2 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  induction n with
  | zero => exact hv
  | succ n ih =>
    simp only [state, step]
    positivity

lemma indep_state {Ω : Type} [MeasurableSpace Ω] {M : ℕ} {μ v : ℝ}
    {Z : ℕ → Fin M → Ω → ℝ} {P : Measure Ω}
    (h : ∀ n j, Measurable (Z n j))
    (hi : iIndepFun (fun p : ℕ × Fin M => Z p.1 p.2) P) (n : ℕ) :
    IndepFun (state M μ v Z n) (fun w j => Z n j w) P := by
  classical
  let S := (Finset.range n) ×ˢ (Finset.univ : Finset (Fin M))
  let T := ({n} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin M))
  have hd : Disjoint S T := by
    simp [S, T, Finset.disjoint_left]
    omega
  have hi' := iIndepFun.indepFun_finset S T hd hi (fun p => h p.1 p.2)
  let Y : ℕ → Fin M → (S → ℝ) → ℝ :=
    fun k j x => if hk : (k,j) ∈ S then x ⟨(k,j), hk⟩ else 0
  have hy (k j) : Measurable (Y k j) := by
    by_cases hk : (k,j) ∈ S
    · simpa [Y, hk] using (measurable_pi_apply (⟨(k,j), hk⟩ : S) : Measurable (fun x : S → ℝ => x ⟨(k,j), hk⟩))
    · simp [Y, hk]
  let G : (T → ℝ) → Fin M → ℝ := fun x j => x ⟨(n,j), by simp [T]⟩
  have hg : Measurable G := measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hh := hi'.comp (meas_state (μ := μ) (v := v) hy n) hg
  have e : (state M μ v Y n ∘ (fun w (p : S) => Z p.1.1 p.1.2 w)) = state M μ v Z n := by
    funext w
    apply state_same
    intro k hk j
    simp [Y, S, hk]
  rw [e] at hh
  exact hh

lemma sample_moments {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} (hM : 2 ≤ M) {X : Fin M → Ω → ℝ}
    (h : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hl : ∀ j, HasLaw (X j) (gaussianReal 0 1) P) :
    let A := fun w => (∑ j, X j w) / (M : ℝ)
    let B := fun w => (∑ j, (X j w - A w)^2) / ((M : ℝ) - 1)
    MemLp A 2 P ∧ Integrable B P ∧
      (∫ w, A w ∂P) = 0 ∧ (∫ w, A w ^ 2 ∂P) = 1 / (M : ℝ) ∧
      (∫ w, B w ∂P) = 1 := by
  classical
  dsimp only
  let U : Ω → ℝ := fun w => ∑ j, X j w
  let A : Ω → ℝ := fun w => U w / M
  have hm : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hm0 : (M : ℝ) ≠ 0 := by linarith
  have hmean j : ∫ w, X j w ∂P = 0 := by rw [(hl j).integral_eq, integral_id_gaussianReal]
  have hvar j : variance (X j) P = 1 := by rw [(hl j).variance_eq, variance_id_gaussianReal]; simp
  have hX j : MemLp (X j) 2 P :=
    memLp_two_of_variance_ne_zero ((h j).aestronglyMeasurable) (by rw [hvar]; norm_num)
  have hsq j : ∫ w, X j w ^ 2 ∂P = 1 := by
    rw [← variance_of_integral_eq_zero (h j).aemeasurable (hmean j), hvar]
  have hU : MemLp U 2 P := memLp_finsetSum _ (fun j _ => hX j)
  have hUm : ∫ w, U w ∂P = 0 := by
    simp only [U, integral_finsetSum _ (fun j _ => (hX j).integrable (by simp)), hmean, Finset.sum_const_zero]
  have hUv : variance U P = M := by
    have hh := IndepFun.variance_sum (s := Finset.univ) (fun j _ => hX j)
      (fun i _ j _ hij => hi.indepFun hij)
    rw [show U = ∑ j, X j by ext w; simp [U, Finset.sum_apply]]
    simpa [hvar] using hh
  have hUsq : ∫ w, U w ^ 2 ∂P = M := by
    rw [← variance_of_integral_eq_zero hU.aemeasurable hUm, hUv]
  have hA : MemLp A 2 P := by simpa [A, div_eq_mul_inv] using hU.mul_const (M : ℝ)⁻¹
  have hAm : ∫ w, A w ∂P = 0 := by simp [A, div_eq_mul_inv, integral_mul_const, hUm]
  have hAsq : ∫ w, A w ^ 2 ∂P = 1 / (M : ℝ) := by
    simp_rw [A, div_pow]
    rw [integral_div, hUsq]
    field_simp
  have he (w : Ω) : (∑ j, (X j w - A w)^2) = (∑ j, X j w ^ 2) - M * A w ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (∑ j, X j w ^ 2) - 2 * U w * A w + M * A w ^ 2 = _
    simp only [A]
    field_simp
    ring
  change MemLp A 2 P ∧ Integrable (fun w => (∑ j, (X j w - A w)^2) / ((M : ℝ) - 1)) P ∧
    (∫ w, A w ∂P) = 0 ∧ (∫ w, A w ^ 2 ∂P) = 1 / (M : ℝ) ∧
    (∫ w, (∑ j, (X j w - A w)^2) / ((M : ℝ) - 1) ∂P) = 1
  refine ⟨hA, ?_, hAm, hAsq, ?_⟩
  · simp_rw [he, div_eq_mul_inv]
    exact ((integrable_finsetSum _ fun j _ => (hX j).integrable_sq).sub (hA.integrable_sq.const_mul _)).mul_const _
  · simp_rw [he, div_eq_mul_inv]
    rw [integral_mul_const, integral_sub (integrable_finsetSum _ fun j _ => (hX j).integrable_sq)
      (hA.integrable_sq.const_mul _), integral_finsetSum _ (fun j _ => (hX j).integrable_sq),
      integral_const_mul, hAsq]
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
    <;> ring
    field_simp [show -1 + (M : ℝ) ≠ 0 by linarith] <;> ring

end OMA.P_mo_472380

open OMA.P_mo_472380

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_472380.main := by
  intro M hM μ v hv Ω _ P _ Z hZ hi hl n
  classical
  induction n with
  | zero => simp [state]
  | succ n ih =>
    let S := state M μ v Z n
    let X := fun w => (S w).1 - μ
    let V := fun w => (S w).2
    let A := fun z : Fin M → ℝ => (∑ j, z j) / (M : ℝ)
    let B := fun z : Fin M → ℝ => (∑ j, (z j - A z)^2) / ((M : ℝ) - 1)
    let Y := fun w => A (fun j => Z n j w)
    let Q := fun w => B (fun j => Z n j w)
    have hs : Measurable S := meas_state hZ n
    have hx : Measurable X := hs.fst.sub_const _
    have hV : Measurable V := hs.snd
    have hn (w : Ω) : 0 ≤ V w := state_nonneg hM hv.le n w
    have hI := indep_state (μ := μ) (v := v) hZ hi n
    have hi' : iIndepFun (Z n) P := hi.precomp (g := fun j => (n,j)) (fun i j h => congrArg Prod.snd h)
    obtain ⟨hy, hq, hYm, hYsq, hQm⟩ := sample_moments hM (hZ n) hi' (hl n)
    change MemLp Y 2 P at hy
    change Integrable Q P at hq
    change (∫ w, Y w ∂P) = 0 at hYm
    change (∫ w, Y w ^ 2 ∂P) = 1 / (M : ℝ) at hYsq
    change (∫ w, Q w ∂P) = 1 at hQm
    have hVi : Integrable V P := .of_integral_ne_zero (by change (∫ w, (S w).2 ∂P) ≠ 0; rw [ih.2]; exact hv.ne')
    have hXi : Integrable (fun w => X w ^ 2) P := by
      by_cases hz : n = 0
      · subst n; simp [X, S, state]
      · apply Integrable.of_integral_ne_zero
        change (∫ w, ((state M μ v Z n w).1 - μ)^2 ∂P) ≠ 0
        rw [ih.1]
        positivity
    have hQ : IndepFun V Q P := hI.comp measurable_snd (ψ := B) (by dsimp [B, A]; fun_prop)
    have hY : IndepFun V (fun w => Y w ^ 2) P := hI.comp measurable_snd (ψ := fun z => A z ^ 2) (by fun_prop)
    have hW : IndepFun (fun w => X w * Real.sqrt (V w)) Y P :=
      hI.comp (φ := fun p : ℝ × ℝ => (p.1 - μ) * Real.sqrt p.2) (ψ := A) (by fun_prop) (by dsimp [A]; fun_prop)
    have hL : MemLp X 2 P := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).2 hXi
    have hR : MemLp (fun w => Real.sqrt (V w)) 2 P := by
      apply (memLp_two_iff_integrable_sq (by fun_prop)).2
      simpa only [Real.sq_sqrt (hn _)] using hVi
    have hC : Integrable (fun w => X w * Real.sqrt (V w)) P := hL.integrable_mul hR
    have hC' : Integrable (fun w => X w * Real.sqrt (V w) * Y w) P :=
      hW.integrable_mul hC (hy.integrable (by simp))
    have hD : Integrable (fun w => V w * Y w ^ 2) P := hY.integrable_mul hVi hy.integrable_sq
    constructor
    · have he (w : Ω) : ((state M μ v Z (n+1) w).1 - μ)^2 =
          X w ^ 2 + 2 * (X w * Real.sqrt (V w) * Y w) + V w * Y w ^ 2 := by
        change ((S w).1 + Real.sqrt (V w) * Y w - μ)^2 = _
        rw [show (S w).1 + Real.sqrt (V w) * Y w - μ = X w + Real.sqrt (V w) * Y w by dsimp [X]; ring, add_sq, mul_pow, Real.sq_sqrt (hn w)]
        ring
      simp_rw [he]
      have hE : Integrable (fun w => X w ^ 2 + 2 * (X w * Real.sqrt (V w) * Y w)) P :=
        hXi.add (hC'.const_mul 2)
      rw [integral_add hE hD, integral_add hXi (hC'.const_mul 2),
        integral_const_mul, hW.integral_fun_mul_eq_mul_integral hC.aestronglyMeasurable hy.aestronglyMeasurable,
        hY.integral_fun_mul_eq_mul_integral hVi.aestronglyMeasurable hy.integrable_sq.aestronglyMeasurable, hYm, hYsq]
      change (∫ w, ((state M μ v Z n w).1 - μ)^2 ∂P) + 2 * (_ * 0) + (∫ w, (state M μ v Z n w).2 ∂P) * _ = _
      rw [ih.1, ih.2, Nat.cast_succ]
      ring
    · change (∫ w, V w * Q w ∂P) = v
      rw [hQ.integral_fun_mul_eq_mul_integral hVi.aestronglyMeasurable hq.aestronglyMeasurable, hQm]
      exact mul_one _ |>.trans ih.2
