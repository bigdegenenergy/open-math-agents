import OMAStatements.S_mo_67477

open OMA.S_mo_67477
open scoped ENNReal Uniformity BigOperators

namespace OMA.P_mo_67477

/-! ### Full shift topological entropy on a finite discrete alphabet -/

lemma discreteUniformity_pi_finite {ι A : Type*} [Finite ι] [UniformSpace A]
    [DiscreteUniformity A] : DiscreteUniformity (ι → A) := by
  haveI := Fintype.ofFinite ι
  rw [discreteUniformity_iff_setRelId_mem_uniformity]
  have hid : (SetRel.id : SetRel (ι → A) (ι → A)) =
      ⋂ i : ι, (fun p : (ι → A) × (ι → A) => (p.1 i, p.2 i)) ⁻¹' SetRel.id := by
    ext ⟨x, y⟩
    simp [SetRel.id, funext_iff]
  rw [hid, Pi.uniformity]
  refine Filter.iInter_mem.mpr fun i => ?_
  refine Filter.mem_iInf_of_mem i ?_
  exact Filter.preimage_mem_comap (DiscreteUniformity.relId_mem_uniformity A)

lemma shift_iterate {A : Type*} (k : ℕ) (x : ℕ → A) (j : ℕ) :
    (SymbolicDynamics.FullShift.shift (G := ℕ) (A := A) 1)^[k] x j = x (k + j) := by
  induction k generalizing x j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (SymbolicDynamics.FullShift.shift (G := ℕ) (A := A) 1)^[k] x (1 + j) = x (k + 1 + j)
    rw [ih]
    congr 1
    omega

lemma hasBasis_uniformity_nat_pi {A : Type*} [UniformSpace A] [DiscreteUniformity A] :
    (𝓤 (ℕ → A)).HasBasis (fun M : ℕ => 1 ≤ M)
      (fun M => {p : (ℕ → A) × (ℕ → A) | ∀ k < M, p.1 k = p.2 k}) := by
  rw [Filter.hasBasis_iff]
  intro U
  constructor
  · intro hU
    rw [Pi.uniformity, Filter.mem_iInf] at hU
    obtain ⟨I, hIfin, V, hV, hVU⟩ := hU
    have hVsub : ∀ i : I, (fun p : (ℕ → A) × (ℕ → A) => (p.1 i.val, p.2 i.val)) ⁻¹' SetRel.id ⊆ V i := by
      intro i
      obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp (hV i)
      rw [DiscreteUniformity.eq_principal_setRelId, Filter.mem_principal] at hW
      exact (Set.preimage_mono hW).trans hWV
    let S : Finset ℕ := hIfin.toFinset
    refine ⟨S.sup id + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    intro p hp
    rw [hVU, Set.mem_iInter]
    intro i
    apply hVsub i
    change p.1 i.val = p.2 i.val
    apply hp i.val
    have hiS : i.val ∈ S := hIfin.mem_toFinset.mpr i.property
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hiS)
  · rintro ⟨M, _, hMU⟩
    refine Filter.mem_of_superset ?_ hMU
    have hEq : {p : (ℕ → A) × (ℕ → A) | ∀ k < M, p.1 k = p.2 k} =
        ⋂ k ∈ Finset.range M,
          (fun p : (ℕ → A) × (ℕ → A) => (p.1 k, p.2 k)) ⁻¹' SetRel.id := by
      ext ⟨x, y⟩
      simp [SetRel.id]
    rw [hEq, Pi.uniformity]
    refine Filter.biInter_finset_mem (Finset.range M) |>.mpr fun k _ => ?_
    refine Filter.mem_iInf_of_mem k ?_
    exact Filter.preimage_mem_comap (DiscreteUniformity.relId_mem_uniformity A)

lemma mem_dynEntourage_prefix {A : Type*} {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (x y : ℕ → A) :
    (x, y) ∈ Dynamics.dynEntourage (SymbolicDynamics.FullShift.shift (G := ℕ) (A := A) 1)
      {p : (ℕ → A) × (ℕ → A) | ∀ k < M, p.1 k = p.2 k} N ↔
      ∀ t < N + M - 1, x t = y t := by
  rw [Dynamics.mem_dynEntourage]
  simp only [Set.mem_setOf_eq, shift_iterate]
  constructor
  · intro h t ht
    by_cases htN : t < N
    · simpa using h t htN 0 (by omega)
    · have h1 : N - 1 < N := by omega
      have h2 : t - (N - 1) < M := by omega
      have h3 := h (N - 1) h1 (t - (N - 1)) h2
      have h4 : N - 1 + (t - (N - 1)) = t := by omega
      rwa [h4] at h3
  · intro h j hj k hk
    exact h (j + k) (by omega)

lemma coverMincard_fullShift_univ {A : Type*} [Fintype A] [Nonempty A]
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    Dynamics.coverMincard (SymbolicDynamics.FullShift.shift (G := ℕ) (A := A) 1)
      Set.univ {p : (ℕ → A) × (ℕ → A) | ∀ k < M, p.1 k = p.2 k} N =
      ((Fintype.card A) ^ (N + M - 1) : ℕ) := by
  classical
  let T := SymbolicDynamics.FullShift.shift (G := ℕ) (A := A) 1
  let U : SetRel (ℕ → A) (ℕ → A) := {p | ∀ k < M, p.1 k = p.2 k}
  let L := N + M - 1
  let a0 : A := Classical.arbitrary A
  let ext : (Fin L → A) → (ℕ → A) := fun w k => if hk : k < L then w ⟨k, hk⟩ else a0
  let restr : (ℕ → A) → (Fin L → A) := fun x k => x k.val
  apply le_antisymm
  · let s : Finset (ℕ → A) := Finset.univ.image ext
    have hs_cov : Dynamics.IsDynCoverOf T Set.univ U N s := by
      intro x _
      refine ⟨ext (restr x), Finset.mem_coe.mpr (Finset.mem_image_of_mem ext (Finset.mem_univ _)), ?_⟩
      change (x, ext (restr x)) ∈ Dynamics.dynEntourage T U N
      rw [mem_dynEntourage_prefix hM hN]
      intro t ht
      simp [ext, restr, L, ht]
    refine hs_cov.coverMincard_le_card.trans ?_
    exact_mod_cast (Finset.card_image_le.trans (by simp [L]))
  · refine le_iInf₂ fun s hs => ?_
    have hsurj : Finset.univ ⊆ s.image restr := by
      intro w _
      obtain ⟨y, hy, hxy⟩ := hs (Set.mem_univ (ext w))
      rw [Finset.mem_image]
      refine ⟨y, Finset.mem_coe.mp hy, ?_⟩
      change (ext w, y) ∈ Dynamics.dynEntourage T U N at hxy
      rw [mem_dynEntourage_prefix hM hN] at hxy
      funext k
      have hk := hxy k.val k.isLt
      simp only [ext, k.isLt, dite_true] at hk
      exact hk.symm
    have hcard : (Fintype.card A) ^ L ≤ s.card := by
      calc (Fintype.card A) ^ L
          = (Finset.univ : Finset (Fin L → A)).card := by simp [L]
        _ ≤ (s.image restr).card := Finset.card_le_card hsurj
        _ ≤ s.card := Finset.card_image_le
    exact_mod_cast hcard

lemma coverEntropy_fullShift_univ {A : Type*} [Fintype A] [Nonempty A]
    [UniformSpace A] [DiscreteUniformity A] :
    Dynamics.coverEntropy (SymbolicDynamics.FullShift.shift (G := ℕ) (A := A) 1) Set.univ =
      ((Real.log (Fintype.card A : ℕ) : ℝ) : EReal) := by
  let T := SymbolicDynamics.FullShift.shift (G := ℕ) (A := A) 1
  rw [Dynamics.coverEntropy_eq_iSup_basis (hasBasis_uniformity_nat_pi (A := A))]
  have hEnt : ∀ M : ℕ, 1 ≤ M →
      Dynamics.coverEntropyEntourage T Set.univ
        {p : (ℕ → A) × (ℕ → A) | ∀ k < M, p.1 k = p.2 k} =
        ((Real.log (Fintype.card A : ℕ) : ℝ) : EReal) := by
    intro M hM
    unfold Dynamics.coverEntropyEntourage
    let b : ℝ≥0∞ := (Fintype.card A : ℝ≥0∞) ^ (M - 1)
    have hcard_pos : 0 < Fintype.card A := Fintype.card_pos
    have hb_ne_zero : b ≠ 0 := by
      exact pow_ne_zero (M - 1) (Nat.cast_ne_zero.mpr hcard_pos.ne')
    have hb_ne_top : b ≠ ∞ := by
      exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        (Dynamics.coverMincard T Set.univ
          {p : (ℕ → A) × (ℕ → A) | ∀ k < M, p.1 k = p.2 k} N).toENNReal =
          b * (Fintype.card A : ℝ≥0∞) ^ N := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      rw [coverMincard_fullShift_univ hM hN]
      have hExp : N + M - 1 = (M - 1) + N := by omega
      rw [hExp, pow_add]
      simp [b]
    have h1 : ExpGrowth.expGrowthSup
        (fun N : ℕ => (Dynamics.coverMincard T Set.univ
          {p : (ℕ → A) × (ℕ → A) | ∀ k < M, p.1 k = p.2 k} N).toENNReal) =
        ExpGrowth.expGrowthSup (fun N : ℕ => (Fintype.card A : ℝ≥0∞) ^ N) := by
      apply le_antisymm
      · exact ExpGrowth.expGrowthSup_le_of_eventually_le hb_ne_top
          (hev.mono fun N hN => hN.le)
      · exact ExpGrowth.expGrowthSup_of_eventually_ge hb_ne_zero
          (hev.mono fun N hN => hN.ge)
    rw [h1, ExpGrowth.expGrowthSup_pow]
    have hcast : (Fintype.card A : ℝ≥0∞) = ENNReal.ofReal (Fintype.card A : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    rw [hcast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr hcard_pos)]
  apply le_antisymm
  · exact iSup₂_le fun M hM => (hEnt M hM).le
  · exact le_iSup₂_of_le 1 le_rfl (hEnt 1 le_rfl).ge

/-! ### Basic helpers for `average`, `transition`, `evolve`, `variance`, `l2Deviation`, `energy` -/

lemma state_card_pos (n : ℕ) : (0 : ℝ) < (n + 2 : ℕ) := by positivity

lemma state_card_ne_zero (n : ℕ) : ((n + 2 : ℕ) : ℝ) ≠ 0 := (state_card_pos n).ne'

lemma average_const {n : ℕ} (a : ℝ) : average (n := n) (fun _ => a) = a := by
  unfold average
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ a (state_card_ne_zero n)

lemma average_add {n : ℕ} (f g : State n → ℝ) :
    average (fun i => f i + g i) = average f + average g := by
  unfold average
  rw [Finset.sum_add_distrib, add_div]

lemma average_sub {n : ℕ} (f g : State n → ℝ) :
    average (fun i => f i - g i) = average f - average g := by
  unfold average
  rw [Finset.sum_sub_distrib, sub_div]

lemma average_mul_left {n : ℕ} (a : ℝ) (f : State n → ℝ) :
    average (fun i => a * f i) = a * average f := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

lemma average_sub_average {n : ℕ} (f : State n → ℝ) :
    average (fun i => f i - average f) = 0 := by
  rw [average_sub, average_const, sub_self]

lemma transition_symm {n : ℕ} (c t : ℝ) (i j : State n) :
    transition c t i j = transition c t j i := by
  unfold transition
  simp [eq_comm]

lemma transition_nonneg {n : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (i j : State n) :
    0 ≤ transition c t i j := by
  unfold transition
  have hexp_le : Real.exp (-c * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have h1 : 0 ≤ if i = j then Real.exp (-c * t) else 0 := by
    split_ifs <;> positivity
  have h2 : 0 ≤ (1 - Real.exp (-c * t)) / (n + 2 : ℕ) := by
    apply div_nonneg (by linarith) (by positivity)
  linarith

lemma transition_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (i j : State n) :
    0 < transition c 1 i j := by
  unfold transition
  have hexp_lt : Real.exp (-c * 1) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h1 : 0 ≤ if i = j then Real.exp (-c * 1) else 0 := by
    split_ifs <;> positivity
  have h2 : 0 < (1 - Real.exp (-c * 1)) / (n + 2 : ℕ) := by
    apply div_pos (by linarith) (state_card_pos n)
  linarith

lemma sum_transition {n : ℕ} (c t : ℝ) (i : State n) :
    ∑ j : State n, transition c t i j = 1 := by
  unfold transition
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [state_card_ne_zero n]
  ring

lemma evolve_eq {n : ℕ} (c t : ℝ) (f : State n → ℝ) (i : State n) :
    evolve c t f i = Real.exp (-c * t) * f i + (1 - Real.exp (-c * t)) * average f := by
  unfold evolve transition average
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum]
  ring

lemma average_evolve {n : ℕ} (c t : ℝ) (f : State n → ℝ) :
    average (evolve c t f) = average f := by
  have h : evolve c t f = fun i => Real.exp (-c * t) * f i + (1 - Real.exp (-c * t)) * average f := by
    funext i
    exact evolve_eq c t f i
  rw [h, average_add, average_mul_left, average_const]
  ring

lemma evolve_zero {n : ℕ} (c : ℝ) (f : State n → ℝ) : evolve c 0 f = f := by
  funext i
  rw [evolve_eq]
  simp

lemma evolve_add {n : ℕ} (c t u : ℝ) (f : State n → ℝ) :
    evolve c (t + u) f = evolve c t (evolve c u f) := by
  funext i
  rw [evolve_eq, evolve_eq, average_evolve, evolve_eq]
  have hexp : Real.exp (-c * (t + u)) = Real.exp (-c * t) * Real.exp (-c * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

lemma hasDerivAt_evolve {n : ℕ} (c : ℝ) (f : State n → ℝ) (i : State n) :
    HasDerivAt (fun t => evolve c t f i) (generator c f i) 0 := by
  have hfun : (fun t => evolve c t f i) =
      fun t => Real.exp (-c * t) * f i + (1 - Real.exp (-c * t)) * average f := by
    funext t
    exact evolve_eq c t f i
  rw [hfun]
  have hexp : HasDerivAt (fun t => Real.exp (-c * t)) (-c) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    simpa using h1.exp
  have h2 : HasDerivAt
      (fun t => Real.exp (-c * t) * f i + (1 - Real.exp (-c * t)) * average f)
      (-c * f i + (0 - -c) * average f) 0 :=
    (hexp.mul_const (f i)).add (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp).mul_const (average f))
  exact h2.congr_deriv (by unfold generator; ring)

lemma variance_nonneg {n : ℕ} (f : State n → ℝ) : 0 ≤ variance f := by
  unfold variance average
  apply div_nonneg
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · positivity

lemma variance_evolve {n : ℕ} (c t : ℝ) (f : State n → ℝ) :
    variance (evolve c t f) = (Real.exp (-c * t)) ^ 2 * variance f := by
  unfold variance
  rw [average_evolve]
  have h : (fun i => (evolve c t f i - average f) ^ 2) =
      fun i => (Real.exp (-c * t)) ^ 2 * (f i - average f) ^ 2 := by
    funext i
    rw [evolve_eq]
    ring
  rw [h, average_mul_left]

lemma l2Deviation_evolve {n : ℕ} (c t : ℝ) (f : State n → ℝ) :
    l2Deviation (evolve c t f) = Real.exp (-c * t) * l2Deviation f := by
  unfold l2Deviation
  rw [variance_evolve, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

lemma energy_eq {n : ℕ} (c : ℝ) (f : State n → ℝ) :
    energy c f = c * variance f := by
  unfold energy generator variance
  have h1 : (fun i => f i * (c * (average f - f i))) =
      fun i => (-c) * ((f i - average f) ^ 2 + average f * (f i - average f)) := by
    funext i
    ring
  rw [h1, average_mul_left, average_add, average_mul_left, average_sub_average]
  ring

lemma exists_pos_l2Deviation (n : ℕ) : ∃ f : State n → ℝ, 0 < l2Deviation f := by
  let f : State n → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨f, ?_⟩
  unfold l2Deviation
  rw [Real.sqrt_pos]
  unfold variance average
  apply div_pos _ (state_card_pos n)
  have h0 : (0 : State n) ≠ (1 : State n) := by
    intro h
    have := congrArg Fin.val h
    norm_num at this
  have havg : average f = 1 / (n + 2 : ℕ) := by
    unfold average f
    simp
  have hterm : 0 < (f 0 - average f) ^ 2 := by
    rw [havg]
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0]
    have hne : (1 : ℝ) - 1 / (n + 2 : ℕ) ≠ 0 := by
      have h2 : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 n
      have hlt : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (state_card_pos n)]
        linarith
      linarith
    exact sq_pos_of_ne_zero hne
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun i _ => sq_nonneg (f i - average f)) (Finset.mem_univ 0))

lemma admissiblePaths_eq_univ {n : ℕ} {c : ℝ} (hc : 0 < c) :
    admissiblePaths n c = Set.univ := by
  ext x
  simp only [admissiblePaths, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  intro k
  exact transition_pos hc (x k) (x (k + 1))

lemma prove_separation : separation := by
  intro n c hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht i
    exact ⟨fun j => ⟨transition_nonneg hc ht i j, transition_symm c t i j⟩, sum_transition c t i⟩
  · intro t u f
    exact ⟨evolve_zero c f, evolve_add c t u f, average_evolve c t f⟩
  · intro f i
    exact hasDerivAt_evolve c f i
  · intro f t
    exact ⟨l2Deviation_evolve c t f, energy_eq c f⟩
  · exact exists_pos_l2Deviation n
  · intro x m
    unfold cylinderMass
    apply div_pos _ (state_card_pos n)
    exact Finset.prod_pos fun k _ => transition_pos hc _ _
  · refine ⟨admissiblePaths_eq_univ hc, ?_⟩
    rw [admissiblePaths_eq_univ hc]
    have h := coverEntropy_fullShift_univ (A := State n)
    simpa [shift] using h

/-! ### Complete-graph relation -/

lemma iterateKernel_of_average_zero {n : ℕ} (c : ℝ) (k : ℕ) (h : State n → ℝ)
    (hh : average h = 0) :
    iterateKernel c k h = fun i => Real.exp (-c * k) * h i := by
  induction k with
  | zero =>
    funext i
    simp [iterateKernel]
  | succ k ih =>
    funext i
    rw [iterateKernel, ih, evolve_eq, average_mul_left, hh]
    simp only [mul_zero, add_zero]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

lemma sum_mul_iterateKernel {n : ℕ} (c : ℝ) (k : ℕ) (f0 g0 : State n → ℝ) :
    ∑ i : State n, f0 i * iterateKernel c k g0 i =
      ∑ w : Fin (k + 1) → State n,
        (∏ t : Fin k, transition c 1 (w t.castSucc) (w t.succ)) * f0 (w 0) * g0 (w (Fin.last k)) := by
  induction k generalizing f0 with
  | zero =>
    let e : (Fin 1 → State n) ≃ State n := Equiv.funUnique (Fin 1) (State n)
    rw [← Fintype.sum_equiv e _ (fun i => f0 i * iterateKernel c 0 g0 i)]
    · intro w
      simp [e, iterateKernel, Fin.last]
  | succ k ih =>
    have h1 : ∑ i : State n, f0 i * iterateKernel c (k + 1) g0 i =
        ∑ j : State n, (∑ i : State n, f0 i * transition c 1 i j) * iterateKernel c k g0 j := by
      simp_rw [iterateKernel, evolve, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, ih (fun j => ∑ i : State n, f0 i * transition c 1 i j)]
    let e : (Fin (k + 2) → State n) ≃ State n × (Fin (k + 1) → State n) :=
      { toFun := fun w => (w 0, fun j => w j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by
          funext j
          refine Fin.cases ?_ ?_ j
          · simp
          · intro r; simp
        right_inv := fun ⟨a, w⟩ => by
          ext <;> simp }
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    let cw : Fin (k + 2) → State n := Fin.cons i w
    change (∏ t : Fin k, transition c 1 (w t.castSucc) (w t.succ)) *
        (f0 i * transition c 1 i (w 0)) * g0 (w (Fin.last k)) =
      (∏ t : Fin (k + 1), transition c 1 (cw t.castSucc) (cw t.succ)) *
        f0 (cw 0) * g0 (cw (Fin.last (k + 1)))
    have hprod : (∏ t : Fin (k + 1),
        transition c 1 (cw t.castSucc) (cw t.succ)) =
        transition c 1 i (w 0) *
          ∏ t : Fin k, transition c 1 (w t.castSucc) (w t.succ) := by
      rw [Fin.prod_univ_succ]
      simp [cw]
    rw [hprod]
    have hlast : cw (Fin.last (k + 1)) = w (Fin.last k) := by
      rw [← Fin.succ_last]
      simp [cw]
    rw [hlast]
    have hzero : cw 0 = i := by simp [cw]
    rw [hzero]
    ring

lemma cylinderMass_wordPath {n : ℕ} (c : ℝ) (k : ℕ) (w : Fin (k + 1) → State n) :
    cylinderMass c (wordPath w) k =
      (∏ t : Fin k, transition c 1 (w t.castSucc) (w t.succ)) / (n + 2 : ℕ) := by
  unfold cylinderMass wordPath
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  have h1 : t.val < k + 1 := Nat.lt_succ_of_lt t.isLt
  have h2 : t.val + 1 < k + 1 := Nat.succ_lt_succ t.isLt
  simp only [h1, h2, dite_true]
  rfl

lemma prove_completeGraphRelation : completeGraphRelation := by
  constructor
  · intro n c k f g
    constructor
    · unfold lagCovariance average
      rw [sum_mul_iterateKernel, Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [cylinderMass_wordPath]
      ring
    · unfold lagCovariance
      rw [iterateKernel_of_average_zero c k (fun j => g j - average g) (average_sub_average g)]
      simp only [iterateKernel]
      have h : (fun i => (f i - average f) * (Real.exp (-c * k) * (g i - average g))) =
          fun i => Real.exp (-c * k) * ((f i - average f) * (g i - average g)) := by
        funext i
        ring
      rw [h, average_mul_left]
  · intro n
    refine ⟨Real.log (n + 2 : ℕ), ?_, ?_, ?_⟩
    · have hrate_pos : 0 < completeGraphRate n := by
        unfold completeGraphRate
        have h1 : (1 : ℝ) < (n + 2 : ℕ) := by
          have : 1 < n + 2 := by omega
          exact_mod_cast this
        exact div_pos (state_card_pos n) (by linarith)
      rw [admissiblePaths_eq_univ hrate_pos]
      have h := coverEntropy_fullShift_univ (A := State n)
      simpa [shift] using h
    · unfold completeGraphRate
      rw [Real.exp_log (state_card_pos n)]
    · intro i j
      unfold generator completeGraphRate average
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hcard_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := state_card_ne_zero n
      have hsub_ne : ((n + 2 : ℕ) : ℝ) - 1 ≠ 0 := by
        have : 1 < n + 2 := by omega
        have h1 : (1 : ℝ) < (n + 2 : ℕ) := by exact_mod_cast this
        linarith
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        field_simp [hcard_ne, hsub_ne]
        ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        field_simp [hcard_ne, hsub_ne]
        ring

/-! ### Fixed-clock separation on four states -/

lemma swapRate_nonneg {c : ℝ} (hc2 : c ≤ 4 / 3) : 0 ≤ swapRate c := by
  unfold swapRate
  linarith

lemma swapWeight_nonneg {c t : ℝ} (hc2 : c ≤ 4 / 3) (ht : 0 ≤ t) : 0 ≤ swapWeight c t := by
  unfold swapWeight
  have hr := swapRate_nonneg hc2
  have hexp : Real.exp (-(2 * swapRate c) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  linarith

lemma swapWeight_lt_half {c t : ℝ} : swapWeight c t < 1 / 2 := by
  unfold swapWeight
  have hexp : 0 < Real.exp (-(2 * swapRate c) * t) := Real.exp_pos _
  linarith

lemma swapWeight_zero (c : ℝ) : swapWeight c 0 = 0 := by
  unfold swapWeight
  simp

lemma hasDerivAt_swapWeight (c : ℝ) :
    HasDerivAt (fun t => swapWeight c t) (swapRate c) 0 := by
  unfold swapWeight
  have h1 : HasDerivAt (fun t : ℝ => -(2 * swapRate c) * t) (-(2 * swapRate c)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(2 * swapRate c))
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(2 * swapRate c) * t)) (-(2 * swapRate c)) 0 := by
    simpa using h1.exp
  have h3 : HasDerivAt (fun t => (1 - Real.exp (-(2 * swapRate c) * t)) / 2)
      ((0 - -(2 * swapRate c)) / 2) 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2).div_const 2
  exact h3.congr_deriv (by ring)

lemma average_comp_rev (f : State 2 → ℝ) : average (fun i => f i.rev) = average f := by
  unfold average
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl

lemma evolve_comp_rev (c t : ℝ) (f : State 2 → ℝ) (i : State 2) :
    evolve c t (fun j => f j.rev) i = evolve c t f i.rev := by
  rw [evolve_eq, evolve_eq, average_comp_rev]

lemma fixedEvolve_eq_sum (c t : ℝ) (f : State 2 → ℝ) (i : State 2) :
    fixedEvolve c t f i = ∑ j : State 2, fixedTransition c t i j * f j := by
  unfold fixedEvolve fixedTransition evolve
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma fixedEvolve_zero (c : ℝ) (f : State 2 → ℝ) : fixedEvolve c 0 f = f := by
  funext i
  unfold fixedEvolve
  rw [swapWeight_zero, evolve_zero]
  ring

lemma fixedEvolve_add (c t u : ℝ) (f : State 2 → ℝ) :
    fixedEvolve c (t + u) f = fixedEvolve c t (fixedEvolve c u f) := by
  funext i
  have havg : average (fixedEvolve c u f) = average f := by
    have hfun : fixedEvolve c u f =
        fun j => (1 - swapWeight c u) * evolve c u f j +
          swapWeight c u * evolve c u f j.rev := by
      funext j
      unfold fixedEvolve
      ring
    rw [hfun, average_add, average_mul_left, average_mul_left, average_comp_rev, average_evolve]
    ring
  have hev_fixed : ∀ j : State 2,
      evolve c t (fixedEvolve c u f) j =
        (1 - swapWeight c u) * evolve c (t + u) f j +
          swapWeight c u * evolve c (t + u) f j.rev := by
    intro j
    rw [evolve_eq, havg]
    unfold fixedEvolve
    rw [evolve_eq, evolve_eq, evolve_eq, evolve_eq]
    have hexp : Real.exp (-c * (t + u)) = Real.exp (-c * t) * Real.exp (-c * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  change evolve c (t + u) f i +
      swapWeight c (t + u) * (evolve c (t + u) f i.rev - evolve c (t + u) f i) =
    evolve c t (fixedEvolve c u f) i +
      swapWeight c t * (evolve c t (fixedEvolve c u f) i.rev - evolve c t (fixedEvolve c u f) i)
  rw [hev_fixed i, hev_fixed i.rev, Fin.rev_rev]
  have hsw : (1 - 2 * swapWeight c (t + u)) =
      (1 - 2 * swapWeight c t) * (1 - 2 * swapWeight c u) := by
    unfold swapWeight
    have hexp : Real.exp (-(2 * swapRate c) * (t + u)) =
        Real.exp (-(2 * swapRate c) * t) * Real.exp (-(2 * swapRate c) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith [hexp]
  have hsw' : swapWeight c (t + u) =
      swapWeight c t + swapWeight c u - 2 * swapWeight c t * swapWeight c u := by
    linarith [hsw]
  rw [hsw']
  ring

lemma hasDerivAt_fixedEvolve (c : ℝ) (f : State 2 → ℝ) (i : State 2) :
    HasDerivAt (fun t => fixedEvolve c t f i) (fixedGenerator c f i) 0 := by
  unfold fixedEvolve fixedGenerator
  have h1 := hasDerivAt_evolve c f i
  have h2 := hasDerivAt_evolve c f i.rev
  have h3 := hasDerivAt_swapWeight c
  have h4 : HasDerivAt
      (fun t => evolve c t f i + swapWeight c t * (evolve c t f i.rev - evolve c t f i))
      (generator c f i + (swapRate c * (evolve c 0 f i.rev - evolve c 0 f i) +
        swapWeight c 0 * (generator c f i.rev - generator c f i))) 0 :=
    h1.add (h3.mul (h2.sub h1))
  have hval : generator c f i + (swapRate c * (evolve c 0 f i.rev - evolve c 0 f i) +
      swapWeight c 0 * (generator c f i.rev - generator c f i)) =
      generator c f i + swapRate c * (f i.rev - f i) := by
    rw [swapWeight_zero, evolve_zero]
    ring
  rw [← hval]
  exact h4

lemma rev_ne_self_fin4 (i : State 2) : i.rev ≠ i := by
  fin_cases i <;> decide

lemma fixedGenerator_indicator (c : ℝ) (i : State 2) :
    fixedGenerator c (fun j => if i = j then 1 else 0) i = -1 := by
  unfold fixedGenerator generator swapRate average
  have hrev : i ≠ i.rev := (rev_ne_self_fin4 i).symm
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hrev]
  norm_num
  ring

lemma variance_fixedEvolve_le {c t : ℝ} (hc2 : c ≤ 4 / 3) (ht : 0 ≤ t) (f : State 2 → ℝ) :
    variance (fixedEvolve c t f) ≤ variance (evolve c t f) := by
  let g := evolve c t f
  let w := swapWeight c t
  have hw0 : 0 ≤ w := swapWeight_nonneg hc2 ht
  have hw1 : w ≤ 1 := le_of_lt (lt_trans swapWeight_lt_half (by norm_num))
  have hfun : fixedEvolve c t f = fun i => (1 - w) * g i + w * g i.rev := by
    funext i
    unfold fixedEvolve
    simp only [g, w]
    ring
  have havg : average (fixedEvolve c t f) = average g := by
    rw [hfun, average_add, average_mul_left, average_mul_left, average_comp_rev]
    ring
  unfold variance
  rw [havg]
  have hle : ∀ i : State 2,
      (fixedEvolve c t f i - average g) ^ 2 ≤
        (1 - w) * (g i - average g) ^ 2 + w * (g i.rev - average g) ^ 2 := by
    intro i
    rw [hfun]
    have hdiff : ((1 - w) * (g i - average g) ^ 2 + w * (g i.rev - average g) ^ 2) -
        ((1 - w) * g i + w * g i.rev - average g) ^ 2 =
        w * (1 - w) * (g i - g i.rev) ^ 2 := by
      ring
    have hnonneg : 0 ≤ w * (1 - w) * (g i - g i.rev) ^ 2 := by
      have : 0 ≤ 1 - w := by linarith
      positivity
    linarith
  have hsum : average (fun i => (fixedEvolve c t f i - average g) ^ 2) ≤
      average (fun i => (1 - w) * (g i - average g) ^ 2 + w * (g i.rev - average g) ^ 2) := by
    unfold average
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun i _ => hle i
  refine hsum.trans_eq ?_
  rw [average_add, average_mul_left, average_mul_left]
  have hrev_avg : average (fun i : State 2 => (g i.rev - average g) ^ 2) =
      average (fun i : State 2 => (g i - average g) ^ 2) :=
    average_comp_rev (fun i => (g i - average g) ^ 2)
  rw [hrev_avg]
  ring

lemma prove_fixedClockSeparation : fixedClockSeparation := by
  intro c hc hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht i
    have hw0 : 0 ≤ swapWeight c t := swapWeight_nonneg hc2 ht
    have hw1 : 0 ≤ 1 - swapWeight c t := by linarith [swapWeight_lt_half (c := c) (t := t)]
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · unfold fixedTransition
      have h1 := transition_nonneg hc ht i j
      have h2 := transition_nonneg hc ht i.rev j
      nlinarith
    · unfold fixedTransition
      rw [transition_symm c t i j]
      have hrev : transition c t i.rev j = transition c t j.rev i := by
        unfold transition
        have hiff : i.rev = j ↔ j.rev = i := by
          constructor
          · intro h; rw [← h, Fin.rev_rev]
          · intro h; rw [← h, Fin.rev_rev]
        simp [hiff]
      rw [hrev]
    · unfold fixedTransition
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_transition, sum_transition]
      ring
  · intro t f i
    exact fixedEvolve_eq_sum c t f i
  · intro t u f
    exact ⟨fixedEvolve_zero c f, fixedEvolve_add c t u f⟩
  · intro f i
    exact hasDerivAt_fixedEvolve c f i
  · intro i
    exact fixedGenerator_indicator c i
  · intro t ht f
    rw [← l2Deviation_evolve c t f]
    unfold l2Deviation
    exact Real.sqrt_le_sqrt (variance_fixedEvolve_le hc2 ht f)
  · let f : State 2 → ℝ := fun i => if i = 0 ∨ i = 3 then 1 else -1
    have hrev : ∀ i : State 2, f i.rev = f i := by
      intro i
      fin_cases i <;> simp [f]
    have hfev : ∀ t : ℝ, fixedEvolve c t f = evolve c t f := by
      intro t
      funext i
      unfold fixedEvolve
      have hev_rev : evolve c t f i.rev = evolve c t f i := by
        rw [evolve_eq, evolve_eq, hrev i]
      rw [hev_rev]
      ring
    refine ⟨f, ?_, ?_⟩
    · unfold l2Deviation
      rw [Real.sqrt_pos]
      unfold variance average
      have hf0 : f 0 = 1 := by simp [f]
      have hf1 : f 1 = -1 := by
        have h10 : (1 : State 2) ≠ 0 := by decide
        have h13 : (1 : State 2) ≠ 3 := by decide
        simp [f, h10, h13]
      have hf2 : f 2 = -1 := by
        have h20 : (2 : State 2) ≠ 0 := by decide
        have h23 : (2 : State 2) ≠ 3 := by decide
        simp [f, h20, h23]
      have hf3 : f 3 = 1 := by simp [f]
      have hsumf : ∑ i : State 2, f i = 0 := by
        rw [Fin.sum_univ_four, hf0, hf1, hf2, hf3]
        norm_num
      have havg : (∑ i : State 2, f i) / ((2 + 2 : ℕ) : ℝ) = 0 := by
        rw [hsumf, zero_div]
      rw [havg, Fin.sum_univ_four, hf0, hf1, hf2, hf3]
      norm_num
    · intro t _
      rw [hfev t, l2Deviation_evolve]
  · have hpaths : fixedPaths c = Set.univ := by
      ext x
      simp only [fixedPaths, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro k
      unfold fixedTransition
      have hw0 : 0 ≤ swapWeight c 1 := swapWeight_nonneg hc2 (by norm_num)
      have hw1 : 0 < 1 - swapWeight c 1 := by linarith [swapWeight_lt_half (c := c) (t := 1)]
      have h1 : 0 < transition c 1 (x k) (x (k + 1)) := transition_pos hc _ _
      have h2 : 0 < transition c 1 (x k).rev (x (k + 1)) := transition_pos hc _ _
      nlinarith
    rw [hpaths]
    have h := coverEntropy_fullShift_univ (A := State 2)
    simpa [shift] using h

/-! ### Sampled product relation -/

lemma productEvolve_tensorObservable {n m : ℕ} (rates : Fin (m + 2) → ℝ) (t : ℝ)
    (f : Fin (m + 2) → State n → ℝ) (i : Configuration n m) :
    productEvolve rates t (tensorObservable f) i = ∏ a, evolve (rates a) t (f a) (i a) := by
  unfold productEvolve productTransition tensorObservable evolve
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]

lemma prove_sampledProductRelation : sampledProductRelation := by
  intro n m rates hrates
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t f i
    exact productEvolve_tensorObservable rates t f i
  · intro t f hf i
    rw [productEvolve_tensorObservable]
    have hterm : ∀ a : Fin (m + 2),
        evolve (rates a) t f (i a) = Real.exp (-rates a * t) * f (i a) := by
      intro a
      rw [evolve_eq, hf]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib]
    unfold tensorObservable
    congr 1
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  · intro t f hf a i
    let g : Fin (m + 2) → State n → ℝ := fun b => if b = a then f else fun _ => 1
    have hfun : (fun j : Configuration n m => f (j a)) = tensorObservable g := by
      funext j
      unfold tensorObservable
      rw [Finset.prod_eq_single a]
      · simp [g]
      · intro b _ hba
        simp [g, hba]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [hfun, productEvolve_tensorObservable]
    rw [Finset.prod_eq_single a]
    · simp only [g, ↓reduceIte]
      rw [evolve_eq, hf]
      ring
    · intro b _ hba
      simp only [g, hba, ↓reduceIte]
      rw [evolve_eq, average_const]
      ring
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · have hpaths : productPaths n rates = Set.univ := by
      ext x
      simp only [productPaths, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro k
      unfold productTransition
      exact Finset.prod_pos fun a _ => transition_pos (hrates a) _ _
    refine ⟨hpaths, ?_⟩
    rw [hpaths]
    haveI : DiscreteUniformity (Configuration n m) :=
      discreteUniformity_pi_finite (ι := Fin (m + 2)) (A := State n)
    have h := coverEntropy_fullShift_univ (A := Configuration n m)
    have hcard : Fintype.card (Configuration n m) = (n + 2) ^ (m + 2) := by
      simp [Configuration]
    rw [hcard, Nat.cast_pow, Real.log_pow] at h
    simpa [productShift] using h

end OMA.P_mo_67477

theorem OMA.solution : type_of% @OMA.S_mo_67477.main :=
  ⟨OMA.P_mo_67477.prove_separation,
   OMA.P_mo_67477.prove_completeGraphRelation,
   OMA.P_mo_67477.prove_fixedClockSeparation,
   OMA.P_mo_67477.prove_sampledProductRelation⟩
