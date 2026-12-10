import OMAStatements.S_mo_209042

open OMA.S_mo_209042
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.P_mo_209042

lemma bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (l x : ℝ) (hl : 0 ≤ l) (N : ℕ) :
    P.real {ω | ∃ k : ℕ, k ≤ N ∧ x ≤ B k ω} * Real.exp (l*x) ≤
      Real.exp ((N : ℝ) * l^2 / 2) := by
  classical
  letI : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let E (k : ℕ) : Set Ω := {ω | ∃ j : ℕ, j ≤ k ∧ x ≤ B j ω}
  let f (k : ℕ) (ω : Ω) := Real.exp (l * B k ω)
  have hm (k : ℕ) : ∫ ω, f k ω ∂P = Real.exp ((k : ℝ)*l^2/2) := by
    simpa [f, mgf] using mgf_gaussianReal (hB.hasLaw_eval (k : ℝ≥0)).map_eq l
  have hi (k : ℕ) : Integrable (f k) P := by
    apply (mgf_pos_iff).mp
    change 0 < ∫ ω, f k ω ∂P
    rw [hm]
    positivity
  have hE (k : ℕ) : NullMeasurableSet (E k) P := by
    have he : E k = ⋃ j : {j : ℕ // j ≤ k}, {ω | x ≤ B (j.val : ℝ≥0) ω} := by
      ext ω
      simp [E]
    rw [he]
    exact MeasurableSet.iUnion (fun j => nullMeasurableSet_le aemeasurable_const (hB.aemeasurable _))
  have hg (k : ℕ) : (∫ ω in E k, f k ω ∂P) ≤ ∫ ω in E k, f (k+1) ω ∂P := by
    let past (ω : Ω) (t : {j : ℕ // j ≤ k}) := B (t.val : ℝ≥0) ω
    let D (ω : Ω) := B ((k+1 : ℕ) : ℝ≥0) ω - B k ω
    let C : Set ({j : ℕ // j ≤ k} → ℝ) :=
      ⋃ j : {j : ℕ // j ≤ k}, {y | x ≤ y j}
    let F (y : {j : ℕ // j ≤ k} → ℝ) :=
      C.indicator (fun y => Real.exp (l*y ⟨k, le_rfl⟩)) y
    have hC : MeasurableSet C := by
      exact MeasurableSet.iUnion (fun j => measurableSet_le measurable_const (measurable_pi_apply _))
    have hF : Measurable F := by
      exact (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply _))).indicator hC
    have hp : AEMeasurable past P := aemeasurable_pi_lambda _ fun t => hB.aemeasurable _
    have hd : HasLaw D (gaussianReal 0 1) P := by
      simpa [D, Nat.cast_add, add_comm] using (hB.shift (k : ℝ≥0)).hasLaw_eval 1
    have hInd : IndepFun D past P := by
      let R (y : Set.Iic (k : ℝ≥0) → ℝ) (t : {j : ℕ // j ≤ k}) :=
        y ⟨(t.val : ℝ≥0), by change (t.val : ℝ≥0) ≤ (k : ℝ≥0); exact_mod_cast t.property⟩
      have hR : Measurable R := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
      simpa [D, past, R, Nat.cast_add, Function.comp_def] using
        (hB.indepFun_shift (k : ℝ≥0)).comp (measurable_pi_apply (1 : ℝ≥0)) hR
    have hF_eq : ∀ ω, F (past ω) = (E k).indicator (f k) ω := by
      intro ω
      have hmem : past ω ∈ C ↔ ω ∈ E k := by
        simp [C, past, E]
      by_cases hw : ω ∈ E k
      · simp [F, Set.indicator_of_mem hw, Set.indicator_of_mem (hmem.mpr hw), past, f]
      · simp [F, Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hmem.mp hw)]
    have hde : Measurable (fun z : ℝ => Real.exp (l*z)) := by fun_prop
    have heq := hInd.integral_comp_mul_comp hd.aemeasurable hp hde.aestronglyMeasurable hF.aestronglyMeasurable
    have hprod : ∀ ω, Real.exp (l*D ω) * F (past ω) = (E k).indicator (f (k+1)) ω := by
      intro ω
      rw [hF_eq]
      by_cases hw : ω ∈ E k
      · simp only [Set.indicator_of_mem hw, f, D, ← Real.exp_add]
        congr 1
        ring
      · simp [Set.indicator_of_notMem hw]
    have hmg : (∫ ω, Real.exp (l*D ω) ∂P) = Real.exp (l^2/2) := by
      simpa [mgf] using mgf_gaussianReal hd.map_eq l
    simp only [Function.comp_def, Pi.mul_apply] at heq
    simp_rw [hprod, hF_eq] at heq
    rw [integral_indicator₀ (hE k), integral_indicator₀ (hE k), hmg] at heq
    rw [heq]
    have hfpos : 0 ≤ ∫ ω in E k, f k ω ∂P := integral_nonneg (fun ω => Real.exp_nonneg _)
    have hexp : 1 ≤ Real.exp (l^2/2) := Real.one_le_exp (by positivity)
    nlinarith
  have hconst (k : ℕ) (s : Set Ω) (hs : NullMeasurableSet s P)
      (h : ∀ ω ∈ s, x ≤ B k ω) :
      P.real s * Real.exp (l*x) ≤ ∫ ω in s, f k ω ∂P := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on₀ (integrable_const _).integrableOn (hi k).integrableOn hs
      (fun ω hw => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h ω hw) hl))
  have hb (k : ℕ) : P.real (E k) * Real.exp (l*x) ≤ ∫ ω in E k, f k ω ∂P := by
    induction k with
    | zero =>
      exact hconst 0 (E 0) (hE 0) (by simp [E])
    | succ k ih =>
      let s := E (k+1) \ E k
      have hs : NullMeasurableSet s P := (hE _).diff (hE _)
      have hd : Disjoint (E k) s := Set.disjoint_left.mpr (fun ω h₁ h₂ => h₂.2 h₁)
      have hu : E k ∪ s = E (k+1) := by
        ext ω
        constructor
        · rintro (hw | hw)
          · obtain ⟨j,hj,hx⟩ := hw
            exact ⟨j, by omega, hx⟩
          · exact hw.1
        · intro hw
          by_cases h : ω ∈ E k
          · exact Or.inl h
          · exact Or.inr ⟨hw,h⟩
      have hnew : ∀ ω ∈ s, x ≤ B (k+1 : ℕ) ω := by
        intro ω hw
        obtain ⟨⟨j,hj,hx⟩, hn⟩ := hw
        have hj' : j = k+1 := by
          by_contra h
          exact hn ⟨j, by omega, hx⟩
        simpa [hj'] using hx
      rw [← hu, measureReal_union₀ hs hd.aedisjoint, setIntegral_union₀ hd.aedisjoint hs
        (hi _).integrableOn (hi _).integrableOn, add_mul]
      exact add_le_add (ih.trans (hg k)) (hconst _ _ hs hnew)
  calc
    _ ≤ ∫ ω in E N, f N ω ∂P := hb N
    _ ≤ ∫ ω, f N ω ∂P := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun ω => Real.exp_nonneg _)) (hi N)
    _ = _ := hm N

end OMA.P_mo_209042

theorem OMA.solution : type_of% @OMA.S_mo_209042.main := by
  intro a ha Ω mΩ P B hB n hn
  have hb := hB.toIsPreBrownianReal
  letI : IsProbabilityMeasure P := (hb.hasLaw_eval 0).isProbabilityMeasure
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  constructor
  · have h := gaussianReal_div_const (hb.hasLaw_eval (n : ℝ≥0)) (Real.sqrt (n : ℝ))
    have hv : NNReal.mk (Real.sqrt (n : ℝ)^2) (sq_nonneg _) = (n : ℝ≥0) := by
      ext
      simp [Real.sq_sqrt hnR.le]
    rw [hv, div_self (by exact_mod_cast (by omega : n ≠ 0)), zero_div] at h
    change (gaussianReal 0 1) {z | a < z} ≤ _
    rw [← h.measure_eq (p := fun z => a < z) measurableSet_Ioi]
    apply measure_mono
    intro ω hw
    exact ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hw⟩
  · let x := a * Real.sqrt (n : ℝ)
    let l := a / (2 * Real.sqrt (n : ℝ))
    have hl : 0 ≤ l := by dsimp [l]; positivity
    have h := OMA.P_mo_209042.bound hb l x hl (2*n)
    have hsub : {ω | ∃ k ∈ Finset.Icc n (2*n), a < B (k : ℝ≥0) ω / Real.sqrt (k : ℝ)} ⊆
        {ω | ∃ k : ℕ, k ≤ 2*n ∧ x ≤ B k ω} := by
      intro ω hw
      obtain ⟨k,hk,hka⟩ := hw
      obtain ⟨hkn,hk2⟩ := Finset.mem_Icc.mp hk
      have hkR : (n : ℝ) ≤ k := by exact_mod_cast hkn
      have hks : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (hnR.trans_le hkR)
      exact ⟨k,hk2, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkR) ha.le).trans
        ((lt_div_iff₀ hks).mp hka).le⟩
    have hh := (le_div_iff₀ (Real.exp_pos (l*x))).2 h
    rw [← Real.exp_sub] at hh
    have he : ((2*n : ℕ) : ℝ) * l^2 / 2 - l*x = -(a^2)/4 := by
      dsimp [l,x]
      push_cast
      field_simp
      nlinarith [Real.sq_sqrt hnR.le]
    rw [he] at hh
    apply (measure_mono hsub).trans
    exact ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_nonneg _) |>.2 hh
