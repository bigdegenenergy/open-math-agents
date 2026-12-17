import OMAStatements.S_mo_444172

open OMA.S_mo_444172
open scoped RestrictedProduct Matrix.Norms.Elementwise BigOperators

namespace OMA.P_mo_444172

open Filter Function
open Matrix hiding diagonal
open Matrix.GeneralLinearGroup (det)
open scoped Topology

noncomputable section

private def detNorm {R : Type} [NormedField R] (g : GL2 R) : ℝ :=
  ‖(det g : R)‖

private theorem detNorm_mul {R : Type} [NormedField R] (g h : GL2 R) :
    detNorm (g * h) = detNorm g * detNorm h := by
  simp [detNorm, norm_mul]

private theorem detNorm_inv {R : Type} [NormedField R] (g : GL2 R) :
    detNorm g⁻¹ = (detNorm g)⁻¹ := by
  simp [detNorm, norm_inv]

private theorem detNorm_pos {R : Type} [NormedField R] (g : GL2 R) : 0 < detNorm g :=
  norm_pos_iff.mpr (Units.ne_zero _)

private theorem detNorm_Kp (p : Nat.Primes) (g : GL2 (Qp p)) (hg : g ∈ Kp p) :
    detNorm g = 1 := by
  have bound (a : GL2 (Qp p)) (ha : ∀ i j, ‖a i j‖ ≤ 1) : detNorm a ≤ 1 := by
    rw [detNorm, GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le
      (by rw [norm_mul]; exact mul_le_one₀ (ha _ _) (norm_nonneg _) (ha _ _))
      (by rw [norm_neg, norm_mul]; exact mul_le_one₀ (ha _ _) (norm_nonneg _) (ha _ _)))
  have h₁ := bound g (fun i j => (hg i j).1)
  have h₂ := bound g⁻¹ (fun i j => (hg i j).2)
  rw [detNorm_inv] at h₂
  exact h₁.antisymm ((inv_le_one₀ (detNorm_pos g)).mp h₂)

private theorem finite_det_support (x : FiniteGL) :
    HasFiniteMulSupport (fun p : Nat.Primes => detNorm (x p)) := by
  apply Filter.eventually_cofinite.mp
  filter_upwards [x.2] with p hp
  exact detNorm_Kp p (x p) hp

private def finiteDet (x : FiniteGL) : ℝ :=
  ∏ᶠ p : Nat.Primes, detNorm (x p)

private theorem finiteDet_mul (x y : FiniteGL) : finiteDet (x * y) = finiteDet x * finiteDet y := by
  change (∏ᶠ p : Nat.Primes, detNorm (x p * y p)) = _
  simp_rw [detNorm_mul]
  exact finprod_mul_distrib (finite_det_support x) (finite_det_support y)

private theorem finiteDet_nonneg (x : FiniteGL) : 0 ≤ finiteDet x := by
  rw [finiteDet, finprod_eq_prod _ (finite_det_support x)]
  exact Finset.prod_nonneg fun p _ => (detNorm_pos (x p)).le

private def finiteAbs (q : ℚ) : ℝ := ∏ᶠ p : Nat.Primes, ‖(q : Qp p)‖

private theorem rational_support (q : ℚ) (hq : q ≠ 0) :
    HasFiniteMulSupport (fun p : Nat.Primes => ‖(q : Qp p)‖) := by
  have bound (r : ℚ) : ∀ᶠ p : Nat.Primes in cofinite, ‖(r : Qp p)‖ ≤ 1 := by
    apply Filter.Eventually.mono
      ((Set.finite_Iic r.den).preimage Subtype.val_injective.injOn).compl_mem_cofinite
    intro p hp
    let _ : Fact p.val.Prime := primeFact p
    exact Padic.norm_rat_le_one (p := p.val) (q := r)
      (fun hd => hp (Nat.le_of_dvd r.den_pos hd))
  apply Filter.eventually_cofinite.mp
  filter_upwards [bound q, bound q⁻¹] with p hp hp'
  have hpos : 0 < ‖(q : Qp p)‖ := norm_pos_iff.mpr (by exact_mod_cast hq)
  rw [Rat.cast_inv, norm_inv] at hp'
  exact hp.antisymm ((inv_le_one₀ hpos).mp hp')

private theorem finiteAbs_nat (n : ℕ) (hn : n ≠ 0) : finiteAbs n = (n : ℝ)⁻¹ := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => simp [finiteAbs]
  | prime p hp =>
    let _ : Fact p.Prime := ⟨hp⟩
    unfold finiteAbs
    simp_rw [Rat.cast_natCast]
    refine (finprod_eq_single (fun q : Nat.Primes => ‖(p : Qp q)‖)
      (⟨p, hp⟩ : Nat.Primes) ?_).trans Padic.norm_p
    intro q hq
    let _ : Fact q.val.Prime := primeFact q
    apply (Padic.norm_natCast_eq_one_iff (p := q.val) (n := p)).mpr
    exact (Nat.coprime_primes q.property hp).mpr (fun h => hq (Subtype.ext h))
  | mul a b ha hb =>
    have ha₀ : a ≠ 0 := fun h => hn (by simp [h])
    have hb₀ : b ≠ 0 := fun h => hn (by simp [h])
    rw [Nat.cast_mul, Nat.cast_mul, mul_inv, ← ha ha₀, ← hb hb₀]
    unfold finiteAbs
    simp_rw [Rat.cast_mul, norm_mul]
    exact finprod_mul_distrib (rational_support a (by exact_mod_cast ha₀))
      (rational_support b (by exact_mod_cast hb₀))

private theorem finiteAbs_int (z : ℤ) (hz : z ≠ 0) : finiteAbs z = ‖(z : ℝ)‖⁻¹ := by
  calc
    finiteAbs z = finiteAbs z.natAbs := by
      unfold finiteAbs
      simp only [Rat.cast_natCast, Rat.cast_intCast, norm_natAbs]
    _ = (z.natAbs : ℝ)⁻¹ := finiteAbs_nat _ (by simpa using hz)
    _ = _ := by rw [← norm_natAbs, Real.norm_natCast]

private theorem rational_product (q : ℚ) (hq : q ≠ 0) :
    ‖(q : ℝ)‖ * finiteAbs q = 1 := by
  have hn : q.num ≠ 0 := fun h => hq (Rat.zero_iff_num_zero.mpr h)
  have hd := q.den_pos.ne'
  have hf : finiteAbs q = finiteAbs q.num / finiteAbs q.den := by
    unfold finiteAbs
    conv_lhs => arg 1; ext p; rw [Rat.cast_def, norm_div]
    exact finprod_div_distrib (by simpa using rational_support q.num (by exact_mod_cast hn))
      (by simpa using rational_support q.den (by exact_mod_cast hd))
  rw [hf, finiteAbs_int _ hn, finiteAbs_nat _ hd, Rat.cast_def, norm_div]
  simp only [Real.norm_natCast]
  have hdR : (q.den : ℝ) ≠ 0 := by exact_mod_cast hd
  have hnR : ‖(q.num : ℝ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast hn)
  field_simp

private theorem finiteDet_diagonal (γ : GL2 ℚ) :
    finiteDet (diagonal γ).2 = finiteAbs (det γ : ℚ) := by
  unfold finiteDet finiteAbs
  congr 1

private def witness (g : AdelicGL) : ℂ :=
  ((g.1.val.det ^ 2 * finiteDet g.2 ^ 2 : ℝ) : ℂ)

private theorem witness_left : LeftInvariant witness := by
  intro γ g
  have h := rational_product (det γ : ℚ) (Units.ne_zero _)
  have h₂ := congrArg (fun r : ℝ => r ^ 2) h
  simp only [mul_pow, one_pow, Real.norm_eq_abs, sq_abs] at h₂
  have ha : (diagonal γ).1.val.det = ((det γ : ℚ) : ℝ) := by
    change (det (GeneralLinearGroup.map (Rat.castHom ℝ) γ) : ℝ) = _
    rw [GeneralLinearGroup.map_det]
    rfl
  unfold witness
  congr 1
  change (((diagonal γ).1.val * g.1.val).det ^ 2 *
    finiteDet ((diagonal γ).2 * g.2) ^ 2) = _
  rw [Matrix.det_mul, ha, finiteDet_mul, finiteDet_diagonal, mul_pow, mul_pow, mul_mul_mul_comm, h₂,
    one_mul]

private theorem witness_norm (g : AdelicGL) :
    ‖witness g‖ = g.1.val.det ^ 2 * finiteDet g.2 ^ 2 := by
  rw [witness, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private def Kf : Subgroup FiniteGL where
  carrier := { x | ∀ p, x p ∈ Kp p }
  one_mem' := fun p => (Kp p).one_mem
  mul_mem' := fun hx hy p => (Kp p).mul_mem (hx p) (hy p)
  inv_mem' := fun hx p => (Kp p).inv_mem (hx p)

private theorem Kp_open (p : Nat.Primes) : IsOpen (Kp p : Set (GL2 (Qp p))) := by
  let B := Metric.closedBall (0 : Qp p) 1
  have hB : IsOpen B := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hopen (i j : Fin 2) :
      IsOpen {g : GL2 (Qp p) | g i j ∈ B ∧ (g⁻¹) i j ∈ B} := by
    have proj : Continuous fun a : Matrix (Fin 2) (Fin 2) (Qp p) => a i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hB.preimage (proj.comp Units.continuous_val)).inter
      (hB.preimage (proj.comp Units.continuous_coe_inv))
  convert isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (hopen i)) using 1
  ext g
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, B, Metric.mem_closedBall, dist_zero_right]
  rfl

private theorem finiteDet_Kf (x : FiniteGL) (hx : x ∈ Kf) : finiteDet x = 1 :=
  finprod_eq_one_of_forall_eq_one (fun p => detNorm_Kp p (x p) (hx p))

private theorem witness_K : KFinite witness := by
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {witness})
  rw [Submodule.span_le]
  rintro h ⟨k, hk, rfl⟩
  have hk' := congrArg Matrix.det hk.1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← pow_two] at hk'
  have he : (fun g => witness (g * k)) = witness := by
    funext g
    unfold witness
    congr 1
    change (g.1.val * k.1.val).det ^ 2 * finiteDet (g.2 * k.2) ^ 2 = _
    rw [Matrix.det_mul, finiteDet_mul, finiteDet_Kf _ hk.2, mul_one, mul_pow, hk', mul_one]
  exact Submodule.subset_span (Set.mem_singleton_iff.mpr he)

private theorem extend_smul_witness (c : ℂ) (x : FiniteGL)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    S_mo_444172.extend (c • witness) x A = c * ((A.det ^ 2 * finiteDet x ^ 2 : ℝ) : ℂ) := by
  unfold S_mo_444172.extend
  split
  next hu => rfl
  next hu =>
    have hz : A.det = 0 := by
      by_contra hz
      exact hu ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz))
    simp [hz]

private theorem witness_smooth : Smooth witness := by
  constructor
  · intro x
    have he : S_mo_444172.extend witness x = fun A => ((A.det ^ 2 * finiteDet x ^ 2 : ℝ) : ℂ) := by
      funext A
      simpa using extend_smul_witness 1 x A
    rw [he]
    apply ContDiff.contDiffOn
    change ContDiff ℝ ⊤ (Complex.ofRealCLM ∘ fun A : Matrix (Fin 2) (Fin 2) ℝ =>
      A.det ^ 2 * finiteDet x ^ 2)
    apply Complex.ofRealCLM.contDiff.comp
    simp_rw [Matrix.det_fin_two]
    fun_prop
  · refine ⟨Kf, ?_, ?_⟩
    · exact RestrictedProduct.isOpen_forall_mem Kp_open
    · intro x y u hu
      unfold witness
      rw [finiteDet_mul, finiteDet_Kf u hu, mul_one]

private def eigenvalue (X : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  deriv (fun t : ℝ => (((1 + t • X).det ^ 2 : ℝ) : ℂ)) 0

private theorem D_smul_witness (X : Matrix (Fin 2) (Fin 2) ℝ) (c : ℂ) :
    D X (c • witness) = (c * eigenvalue X) • witness := by
  funext g
  unfold D
  simp only [extend_smul_witness, Matrix.det_mul, mul_pow, Complex.ofReal_mul]
  have he : (fun t : ℝ => c *
      ((g.1.val.det ^ 2 : ℝ) * ((1 + t • X).det ^ 2 : ℝ) * (finiteDet g.2 ^ 2 : ℝ) : ℂ)) =
      (fun t : ℝ => (c * witness g) * (((1 + t • X).det ^ 2 : ℝ) : ℂ)) := by
    funext t
    simp only [witness, Complex.ofReal_mul]
    ring
  change deriv (fun t : ℝ => c *
      ((g.1.val.det ^ 2 : ℝ) * ((1 + t • X).det ^ 2 : ℝ) * (finiteDet g.2 ^ 2 : ℝ) : ℂ)) 0 = _
  rw [he, deriv_const_mul_field]
  change (c * witness g) * eigenvalue X = (c * eigenvalue X) * witness g
  ring

private theorem central_smul_witness (b : Bool) (c : ℂ) :
    centralOp b (c • witness) ∈ Submodule.span ℂ {witness} := by
  cases b
  · refine Submodule.mem_span_singleton.mpr ⟨∑ i : Fin 2, c * eigenvalue (E i i), ?_⟩
    funext g
    simp [centralOp, D_smul_witness, add_mul]
  · refine Submodule.mem_span_singleton.mpr
      ⟨∑ ij : Fin 2 × Fin 2, c * eigenvalue (E ij.2 ij.1) * eigenvalue (E ij.1 ij.2), ?_⟩
    funext g
    simp [centralOp, D_smul_witness, Finset.sum_mul]

private theorem witness_Z : ZFinite witness := by
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {witness})
  rw [Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact Submodule.subset_span (Set.mem_singleton _)
  | cons b l ih =>
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ih
    change centralOp b (l.foldr centralOp witness) ∈ Submodule.span ℂ {witness}
    change c • witness = l.foldr centralOp witness at hc
    rw [← hc]
    exact central_smul_witness b c

private theorem witness_slice : ModerateSlice witness := by
  intro x
  refine ⟨2 * (finiteDet x ^ 2) * 2 + 1, 4, by positivity, by norm_num, ?_⟩
  intro y
  have h₀₀ : ‖y 0 0‖ ≤ height y :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h₀₁ : ‖y 0 1‖ ≤ height y :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h₁₀ : ‖y 1 0‖ ≤ height y :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have h₁₁ : ‖y 1 1‖ ≤ height y :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn := (norm_nonneg (y 0 0)).trans h₀₀
  have hb : ‖y.val.det‖ ≤ 2 * height y ^ 2 := by
    rw [Matrix.det_fin_two]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, two_mul, pow_two]
    exact add_le_add (mul_le_mul h₀₀ h₁₁ (norm_nonneg _) hn)
      (mul_le_mul h₀₁ h₁₀ (norm_nonneg _) hn)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Real.norm_eq_abs, sq_abs] at hsq
  rw [witness_norm]
  change y.val.det ^ 2 * finiteDet x ^ 2 ≤ _ * height y ^ (4 : ℝ)
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ (2 * height y ^ 2) ^ 2 * finiteDet x ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (2 * finiteDet x ^ 2 * 2) * height y ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private def localScalar (p : Nat.Primes) (k : ℕ) : GL2 (Qp p) :=
  GeneralLinearGroup.scalar (Fin 2)
    ((Units.mk0 (p.val : Qp p) (by exact_mod_cast p.property.ne_zero))⁻¹ ^ k)

private theorem scalar_norm (p : Nat.Primes) (k : ℕ) :
    height (localScalar p k) = (p.val : ℝ) ^ k ∧
      detNorm (localScalar p k) = ((p.val : ℝ) ^ k) ^ 2 := by
  let _ : Fact p.val.Prime := primeFact p
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  let u : (Qp p)ˣ := Units.mk0 (p.val : Qp p) (by exact_mod_cast p.property.ne_zero)
  have hu : ‖((u⁻¹ ^ k : (Qp p)ˣ) : Qp p)‖ = (p.val : ℝ) ^ k := by
    simp [u, norm_inv]
  have hui : ‖(((u⁻¹ ^ k)⁻¹ : (Qp p)ˣ) : Qp p)‖ = ((p.val : ℝ) ^ k)⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, norm_inv, hu]
  have h_entry (v : (Qp p)ˣ) :
      entryHeight (GeneralLinearGroup.scalar (Fin 2) v).val = ‖(v : Qp p)‖ := by
    simp [entryHeight, GeneralLinearGroup.coe_scalar, Matrix.scalar, norm_nonneg]
  change height (GeneralLinearGroup.scalar (Fin 2) (u⁻¹ ^ k)) = _ ∧ _
  constructor
  · rw [height, ← map_inv, h_entry, h_entry, hu, hui]
    exact max_eq_left ((inv_le_one_of_one_le₀ (one_le_pow₀ hp)).trans (one_le_pow₀ hp))
  · change detNorm (GeneralLinearGroup.scalar (Fin 2) (u⁻¹ ^ k)) = _
    rw [detNorm, GeneralLinearGroup.det_scalar]
    change ‖((u⁻¹ ^ k : (Qp p)ˣ) : Qp p) ^ 2‖ = _
    rw [norm_pow, hu]

private def testFinite (S : Finset Nat.Primes) (T : ℕ) : FiniteGL :=
  ⟨fun p => if p ∈ S then localScalar p ((Nat.log p.val T).succ) else 1, by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with p hp
    have h : p ∉ S := hp
    simp [h]⟩

private theorem one_height {R : Type} [NormedField R] : height (1 : GL2 R) = 1 := by
  simp [height, entryHeight]

private theorem finiteDet_test (S : Finset Nat.Primes) (T : ℕ) :
    finiteDet (testFinite S T) =
      ∏ p ∈ S, (((p.val : ℝ) ^ (Nat.log p.val T).succ) ^ 2) := by
  unfold finiteDet
  rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
  · apply Finset.prod_congr rfl
    intro p hp
    change detNorm (if p ∈ S then _ else _) = _
    rw [if_pos hp]
    exact (scalar_norm p _).2
  · intro p hp
    by_contra h
    have h' : p ∉ S := h
    apply hp
    change detNorm (if p ∈ S then _ else _) = 1
    rw [if_neg h']
    simp [detNorm]

private theorem witness_no_sup : ¬ ModerateSup witness := by
  rintro ⟨C, N, hC, hN, bound⟩
  obtain ⟨n : ℕ, hn : N < n⟩ := exists_nat_gt N
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq Nat.Primes (n + 1)
  obtain ⟨T, hT⟩ :=
    exists_nat_gt (max C (max 1 ((S.sup Subtype.val : ℕ) : ℝ)))
  have hT₁ : (1 : ℝ) < T := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hT
  have hTC : C < T := (le_max_left _ _).trans_lt hT
  have hT₀ : T ≠ 0 := by
    intro he
    subst T
    norm_num at hT₁
  have range (p : Nat.Primes) (hp : p ∈ S) :
      (T : ℝ) ≤ (p.val : ℝ) ^ (Nat.log p.val T).succ ∧
        (p.val : ℝ) ^ (Nat.log p.val T).succ ≤ (T : ℝ) ^ 2 := by
    constructor
    · exact_mod_cast (Nat.lt_pow_succ_log_self p.property.one_lt T).le
    · have hpt : p.val ≤ T := by
        have hps : p.val ≤ S.sup Subtype.val := Finset.le_sup hp
        have hst : ((S.sup Subtype.val : ℕ) : ℝ) ≤ T :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hT.le
        exact hps.trans (by exact_mod_cast hst)
      exact_mod_cast (show p.val ^ (Nat.log p.val T).succ ≤ T ^ 2 by
        rw [pow_succ, pow_two]
        exact Nat.mul_le_mul (Nat.pow_log_le_self _ hT₀) hpt)
  let g : AdelicGL := (1, testFinite S T)
  have hsup : supHeight g ≤ (T : ℝ) ^ 2 := by
    unfold supHeight
    apply max_le
    · change height (1 : GL2 ℝ) ≤ _
      rw [one_height]
      exact one_le_pow₀ hT₁.le
    · apply ciSup_le
      intro p
      change height (if p ∈ S then _ else _) ≤ _
      by_cases hp : p ∈ S
      · rw [if_pos hp, (scalar_norm p _).1]
        exact (range p hp).2
      · rw [if_neg hp, one_height]
        exact one_le_pow₀ hT₁.le
  have hsup₀ : 0 ≤ supHeight g := by
    unfold supHeight
    exact le_trans (by change 0 ≤ height (1 : GL2 ℝ); rw [one_height]; norm_num)
      (le_max_left _ _)
  have hbig : ((T : ℝ) ^ 2) ^ (n + 1) ≤ finiteDet g.2 := by
    change _ ≤ finiteDet (testFinite S T)
    rw [finiteDet_test, ← hS, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity)
      (fun p hp => pow_le_pow_left₀ (by positivity) (range p hp).1 2)
  have hbase : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ hT₁.le
  have hlarge : (1 : ℝ) ≤ finiteDet g.2 :=
    (one_le_pow₀ hbase).trans hbig
  have hw : ((T : ℝ) ^ 2) ^ (n + 1) ≤ ‖witness g‖ := by
    rw [witness_norm]
    change _ ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ).det ^ 2 * finiteDet g.2 ^ 2
    rw [Matrix.det_one, one_pow, one_mul, show finiteDet g.2 ^ 2 = _ by exact pow_two _]
    exact hbig.trans (le_mul_of_one_le_right (by linarith) hlarge)
  have hsmall : ‖witness g‖ ≤ C * ((T : ℝ) ^ 2) ^ n := by
    refine (bound g).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    calc
      _ ≤ ((T : ℝ) ^ 2) ^ N := Real.rpow_le_rpow hsup₀ hsup hN.le
      _ ≤ _ := by
        rw [← Real.rpow_natCast ((T : ℝ) ^ (2 : ℕ)) n]
        exact Real.rpow_le_rpow_of_exponent_le hbase hn.le
  have hab : C < (T : ℝ) ^ 2 := by nlinarith
  have hlt : C * ((T : ℝ) ^ 2) ^ n < ((T : ℝ) ^ 2) ^ (n + 1) := by
    rw [pow_succ ((T : ℝ) ^ (2 : ℕ)) n, mul_comm (((T : ℝ) ^ 2) ^ n)]
    exact mul_lt_mul_of_pos_right hab (by positivity)
  exact (not_lt_of_ge (hw.trans hsmall)) hlt

theorem counterexample : ∃ f, LeftInvariant f ∧ KFinite f ∧ Smooth f ∧ ZFinite f ∧
    ModerateSlice f ∧ ¬ ModerateSup f :=
  ⟨witness, witness_left, witness_K, witness_smooth, witness_Z, witness_slice, witness_no_sup⟩

end

end OMA.P_mo_444172

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444172.main) := by
  intro H
  obtain ⟨f, hleft, hk, hsmooth, hz, hslice, hsup⟩ := OMA.P_mo_444172.counterexample
  exact hsup ((H f hleft hk hsmooth hz).1.mp hslice)
