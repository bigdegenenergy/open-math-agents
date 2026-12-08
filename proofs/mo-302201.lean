import OMAStatements.S_mo_302201

open OMA.S_mo_302201

namespace OMA.P_mo_302201

open scoped InnerProductSpace NNReal

-- ============================================================================
-- Section 1: The ICC group G of finitary permutations of Nat
-- ============================================================================

def finPermSubgroup : Subgroup (Equiv.Perm ℕ) where
  carrier := { σ | { n : ℕ | σ n ≠ n }.Finite }
  mul_mem' {σ τ} hσ hτ := by
    refine (hσ.union hτ).subset fun n hn => ?_
    simp only [Set.mem_setOf_eq, Equiv.Perm.coe_mul, Function.comp_apply] at hn
    by_cases h : τ n = n
    · left; simpa [h] using hn
    · right; exact h
  one_mem' := by simp
  inv_mem' {σ} hσ := by
    refine (hσ.image σ).subset fun n hn => ?_
    simp only [Set.mem_setOf_eq] at hn
    refine ⟨σ⁻¹ n, ?_, σ.apply_symm_apply n⟩
    simp only [Set.mem_setOf_eq]
    intro h
    apply hn
    exact h.symm.trans (σ.apply_symm_apply n)

abbrev G := finPermSubgroup

noncomputable instance instDecidableEqG : DecidableEq G := Classical.decEq G

lemma G_icc (x : G) (hx : x ≠ 1) :
    Set.Infinite { y : G | ∃ g : G, y = g * x * g⁻¹ } := by
  have hx1 : (x : Equiv.Perm ℕ) ≠ 1 := fun h => hx (Subtype.ext h)
  have hex : ∃ i : ℕ, (x : Equiv.Perm ℕ) i ≠ i := by
    by_contra h
    push Not at h
    exact hx1 (Equiv.ext h)
  obtain ⟨i, hi⟩ := hex
  have hfin : { n : ℕ | (x : Equiv.Perm ℕ) n ≠ n }.Finite := x.2
  obtain ⟨N0, hN0⟩ := hfin.bddAbove
  let N := max (max N0 i) ((x : Equiv.Perm ℕ) i) + 1
  have hfix : ∀ n ≥ N, (x : Equiv.Perm ℕ) n = n := by
    intro n hn
    by_contra hne
    have hle : n ≤ N0 := hN0 hne
    omega
  have hiN : i < N := by omega
  have hxiN : (x : Equiv.Perm ℕ) i < N := by omega
  let tau : ℕ → G := fun m => ⟨Equiv.swap i m, by
    refine (Set.finite_singleton i |>.union (Set.finite_singleton m)).subset fun n hn => ?_
    simp only [Set.mem_setOf_eq] at hn
    by_contra h
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h
    exact hn (Equiv.swap_apply_of_ne_of_ne h.1 h.2)⟩
  let f : ℕ → G := fun k => tau (N + k) * x * (tau (N + k))⁻¹
  have hf_mem : ∀ k, f k ∈ { y : G | ∃ g : G, y = g * x * g⁻¹ } := fun k => ⟨tau (N + k), rfl⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hEq
    by_contra hne
    have hval := congrArg (fun g : G => (g : Equiv.Perm ℕ) (N + k₁)) hEq
    have h1 : ((f k₁ : G) : Equiv.Perm ℕ) (N + k₁) = (x : Equiv.Perm ℕ) i := by
      change Equiv.swap i (N + k₁) ((x : Equiv.Perm ℕ) ((Equiv.swap i (N + k₁))⁻¹ (N + k₁))) = _
      rw [Equiv.swap_inv, Equiv.swap_apply_right]
      exact Equiv.swap_apply_of_ne_of_ne hi (by omega)
    have h2 : ((f k₂ : G) : Equiv.Perm ℕ) (N + k₁) = N + k₁ := by
      change Equiv.swap i (N + k₂) ((x : Equiv.Perm ℕ) ((Equiv.swap i (N + k₂))⁻¹ (N + k₁))) = _
      rw [Equiv.swap_inv]
      have hne1 : N + k₁ ≠ i := by omega
      have hne2 : N + k₁ ≠ N + k₂ := by omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hfix (N + k₁) (by omega),
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    rw [h1, h2] at hval
    omega
  exact (Set.infinite_range_of_injective hf_inj).mono (by rintro _ ⟨k, rfl⟩; exact hf_mem k)

def seqG (n : ℕ) : G :=
  ⟨Equiv.swap (3 * n) (3 * n + 1) * Equiv.swap (3 * n + 1) (3 * n + 2), by
    refine ((Set.finite_singleton (3 * n)).union
      ((Set.finite_singleton (3 * n + 1)).union (Set.finite_singleton (3 * n + 2)))).subset ?_
    intro k hk
    simp only [Set.mem_setOf_eq, Equiv.Perm.coe_mul, Function.comp_apply] at hk
    by_contra h
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h
    rcases h with ⟨h0, h1, h2⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h0 h1] at hk
    exact hk rfl⟩

lemma seqG_apply_zero (n : ℕ) : (seqG n : Equiv.Perm ℕ) (3 * n) = 3 * n + 1 := by
  change Equiv.swap (3 * n) (3 * n + 1) (Equiv.swap (3 * n + 1) (3 * n + 2) (3 * n)) = _
  have h0 : Equiv.swap (3 * n + 1) (3 * n + 2) (3 * n) = 3 * n :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [h0, Equiv.swap_apply_left]

lemma seqG_inv_apply_zero (n : ℕ) : ((seqG n : Equiv.Perm ℕ)⁻¹) (3 * n) = 3 * n + 2 := by
  change (Equiv.swap (3 * n + 1) (3 * n + 2))
    (Equiv.swap (3 * n) (3 * n + 1) (3 * n)) = _
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left]

lemma seqG_apply_other {m n : ℕ} (hmn : m ≠ n) :
    (seqG m : Equiv.Perm ℕ) (3 * n) = 3 * n := by
  change Equiv.swap (3 * m) (3 * m + 1) (Equiv.swap (3 * m + 1) (3 * m + 2) (3 * n)) = _
  have h0 : Equiv.swap (3 * m + 1) (3 * m + 2) (3 * n) = 3 * n :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [h0]
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

lemma seqG_inv_apply_other {m n : ℕ} (hmn : m ≠ n) :
    ((seqG m : Equiv.Perm ℕ)⁻¹) (3 * n) = 3 * n := by
  change Equiv.swap (3 * m + 1) (3 * m + 2) (Equiv.swap (3 * m) (3 * m + 1) (3 * n)) = _
  have h0 : Equiv.swap (3 * m) (3 * m + 1) (3 * n) = 3 * n :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [h0]
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

lemma seqG_ne_one (n : ℕ) : seqG n ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : G => (g : Equiv.Perm ℕ) (3 * n)) h
  rw [seqG_apply_zero] at h1
  change 3 * n + 1 = 3 * n at h1
  omega

lemma seqG_injective : Function.Injective seqG := by
  intro m n h
  by_contra hne
  have h1 := congrArg (fun g : G => (g : Equiv.Perm ℕ) (3 * n)) h
  rw [seqG_apply_other hne, seqG_apply_zero] at h1
  omega

lemma seqG_inv_ne (k n : ℕ) : (seqG k)⁻¹ ≠ seqG n := by
  intro h
  have h1 := congrArg (fun g : G => (g : Equiv.Perm ℕ) (3 * n)) h
  rw [Subgroup.coe_inv] at h1
  by_cases hkn : k = n
  · subst hkn
    rw [seqG_inv_apply_zero, seqG_apply_zero] at h1
    omega
  · rw [seqG_inv_apply_other hkn, seqG_apply_zero] at h1
    omega

-- ============================================================================
-- Section 2: L2 Hilbert spaces, basis vectors, and permutation unitaries
-- ============================================================================

noncomputable abbrev L2 (α : Type*) := lp (fun _ : α => ℂ) 2

noncomputable def delta {α : Type*} [DecidableEq α] (a : α) : L2 α :=
  lp.single 2 a (1 : ℂ)

lemma delta_apply {α : Type*} [DecidableEq α] (a b : α) :
    delta a b = if b = a then 1 else 0 := by
  simp [delta, lp.single_apply, Pi.single_apply, eq_comm]

lemma inner_delta_left {α : Type*} [DecidableEq α] (a : α) (f : L2 α) :
    ⟪delta a, f⟫_ℂ = f a := by
  simp [delta, lp.inner_single_left]

lemma inner_delta_right {α : Type*} [DecidableEq α] (a : α) (f : L2 α) :
    ⟪f, delta a⟫_ℂ = starRingEnd ℂ (f a) := by
  simp [delta, lp.inner_single_right]

lemma norm_delta {α : Type*} [DecidableEq α] (a : α) : ‖delta a‖ = 1 := by
  simp [delta, lp.norm_single]

lemma inner_delta_delta {α : Type*} [DecidableEq α] (a b : α) :
    ⟪delta a, delta b⟫_ℂ = if a = b then 1 else 0 := by
  rw [inner_delta_left, delta_apply]

lemma lp_single_eq_smul_delta {α : Type*} [DecidableEq α] (a : α) (c : ℂ) :
    lp.single (E := fun _ : α => ℂ) 2 a c = c • delta a := by
  ext b
  simp [delta, lp.single_apply, Pi.single_apply]

lemma ext_of_apply_delta {α : Type*} [DecidableEq α] {A B : Operator (L2 α)}
    (h : ∀ a : α, A (delta a) = B (delta a)) : A = B := by
  apply ContinuousLinearMap.ext; intro f
  have hsum : HasSum (fun a : α => f a • delta a) f := by
    simpa [lp_single_eq_smul_delta] using lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top f
  have hA : HasSum (fun a : α => A (f a • delta a)) (A f) := hsum.map A A.continuous
  have hB : HasSum (fun a : α => B (f a • delta a)) (B f) := hsum.map B B.continuous
  have heq : (fun a : α => A (f a • delta a)) = (fun a : α => B (f a • delta a)) := by
    ext a
    simp [map_smul, h a]
  rw [heq] at hA
  exact hA.unique hB

lemma memℓp_comp_equiv {α : Type*} (e : α ≃ α) (f : L2 α) :
    Memℓp (fun a => f (e a)) 2 := by
  have hf : Memℓp f 2 := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf ⊢
  exact (e.summable_iff).mpr hf

noncomputable def permLinearIsometry {α : Type*} (e : α ≃ α) : L2 α →ₗᵢ[ℂ] L2 α where
  toFun f := ⟨fun a => f (e a), memℓp_comp_equiv e f⟩
  map_add' f g := by ext a; rfl
  map_smul' c f := by ext a; rfl
  norm_map' f := by
    change ‖(⟨fun a => f (e a), memℓp_comp_equiv e f⟩ : L2 α)‖ = ‖f‖
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    exact e.tsum_eq (fun a => ‖f a‖ ^ (2 : ENNReal).toReal)

noncomputable def permOp {α : Type*} (e : α ≃ α) : Operator (L2 α) :=
  (permLinearIsometry e).toContinuousLinearMap

lemma permOp_apply {α : Type*} (e : α ≃ α) (f : L2 α) (a : α) :
    permOp e f a = f (e a) := rfl

lemma permOp_delta {α : Type*} [DecidableEq α] (e : α ≃ α) (a : α) :
    permOp e (delta a) = delta (e.symm a) := by
  ext b
  rw [permOp_apply, delta_apply, delta_apply]
  by_cases h : e b = a
  · have h' : b = e.symm a := by rw [← h, e.symm_apply_apply]
    simp [h, h']
  · have h' : b ≠ e.symm a := fun hb => h (by rw [hb, e.apply_symm_apply])
    simp [h, h']

lemma permOp_mul {α : Type*} (e₁ e₂ : α ≃ α) :
    permOp e₁ * permOp e₂ = permOp (e₁.trans e₂) := by
  ext f a
  rfl

lemma permOp_one {α : Type*} : permOp (Equiv.refl α) = 1 := by
  ext f a
  rfl

lemma permOp_star {α : Type*} (e : α ≃ α) :
    star (permOp e) = permOp e.symm := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change (∑' a, ⟪f (e.symm a), g a⟫_ℂ) = ∑' a, ⟪f a, g (e a)⟫_ℂ
  rw [← e.tsum_eq (fun a => ⟪f (e.symm a), g a⟫_ℂ)]
  simp

lemma permOp_unitary_left {α : Type*} (e : α ≃ α) :
    star (permOp e) * permOp e = 1 := by
  rw [permOp_star, permOp_mul, Equiv.symm_trans_self, permOp_one]

lemma permOp_unitary_right {α : Type*} (e : α ≃ α) :
    permOp e * star (permOp e) = 1 := by
  rw [permOp_star, permOp_mul, Equiv.self_trans_symm, permOp_one]

-- ============================================================================
-- Section 3: Group von Neumann algebra M = L(G) on H0 = L2 G
-- ============================================================================

noncomputable abbrev H0 := L2 G

noncomputable def lam (g : G) : Operator H0 :=
  permOp (Equiv.mulLeft g⁻¹)

noncomputable def rho (g : G) : Operator H0 :=
  permOp (Equiv.mulRight g)

lemma lam_apply (g : G) (f : H0) (x : G) : lam g f x = f (g⁻¹ * x) := rfl

lemma rho_apply (g : G) (f : H0) (x : G) : rho g f x = f (x * g) := rfl

lemma lam_delta (g x : G) : lam g (delta x) = delta (g * x) := by
  rw [lam, permOp_delta]
  simp

lemma rho_delta (g x : G) : rho g (delta x) = delta (x * g⁻¹) := by
  rw [rho, permOp_delta]
  simp

lemma lam_star (g : G) : star (lam g) = lam g⁻¹ := by
  rw [lam, permOp_star, lam]
  congr 1

lemma rho_star (g : G) : star (rho g) = rho g⁻¹ := by
  rw [rho, permOp_star, rho]
  congr 1

lemma lam_comm_rho (g h : G) : lam g * rho h = rho h * lam g := by
  ext f x
  change f (g⁻¹ * x * h) = f (g⁻¹ * (x * h))
  rw [mul_assoc]

lemma rho_range_star_closed (x : Operator H0) (hx : x ∈ Set.range rho) :
    star x ∈ Set.range rho := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g⁻¹, (rho_star g).symm⟩

noncomputable def M : VonNeumannAlgebra H0 where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range rho)
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.centralizer (Set.range rho ∪ star (Set.range rho)))) =
      Set.centralizer (Set.range rho ∪ star (Set.range rho))
    exact Set.centralizer_centralizer_centralizer _

lemma mem_M_iff {a : Operator H0} : a ∈ M ↔ ∀ g : G, rho g * a = a * rho g := by
  change a ∈ StarSubalgebra.centralizer ℂ (Set.range rho) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h g
    exact (h (rho g) ⟨g, rfl⟩).1
  · rintro h _ ⟨g, rfl⟩
    exact ⟨h g, by rw [rho_star]; exact h g⁻¹⟩

lemma lam_mem_M (g : G) : lam g ∈ M := by
  rw [mem_M_iff]
  intro h
  exact (lam_comm_rho g h).symm

lemma M_isFactor :
    ∀ a ∈ M.carrier ∩ M.carrier.centralizer, ∃ c : ℂ, a = c • (1 : Operator H0) := by
  intro a ⟨haM, haM'⟩
  have haM_comm : ∀ g : G, rho g * a = a * rho g := mem_M_iff.mp haM
  have haL_comm : ∀ g : G, lam g * a = a * lam g := by
    intro g
    exact haM' (lam g) (lam_mem_M g)
  let xi : H0 := a (delta 1)
  have hconj : ∀ g x : G, xi (g * x * g⁻¹) = xi x := by
    intro g x
    have h1 : lam g⁻¹ (rho g⁻¹ (delta (1 : G))) = delta 1 := by
      rw [rho_delta, lam_delta]
      simp
    have h2 : lam g⁻¹ (rho g⁻¹ xi) = xi := by
      change lam g⁻¹ (rho g⁻¹ (a (delta 1))) = a (delta 1)
      have hcomm1 : rho g⁻¹ (a (delta 1)) = a (rho g⁻¹ (delta 1)) := by
        simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H0 => T (delta 1)) (haM_comm g⁻¹)
      have hcomm2 : lam g⁻¹ (a (rho g⁻¹ (delta 1))) = a (lam g⁻¹ (rho g⁻¹ (delta 1))) := by
        simpa [mul_apply_eq_comp] using
          congrArg (fun T : Operator H0 => T (rho g⁻¹ (delta 1))) (haL_comm g⁻¹)
      rw [hcomm1, hcomm2, h1]
    have h3 := congrArg (fun f : H0 => f x) h2
    simpa [lam_apply, rho_apply, mul_assoc] using h3
  have hzero : ∀ x : G, x ≠ 1 → xi x = 0 := by
    intro x hx
    by_contra hne
    have hsum : Summable (fun y : G => ‖xi y‖ ^ (2 : ℝ)) := by
      have hf : Memℓp xi 2 := lp.memℓp xi
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf
      simpa using hf
    let S : Set G := { y : G | ∃ g : G, y = g * x * g⁻¹ }
    have hS_inf : S.Infinite := G_icc x hx
    have hconst : ∀ y ∈ S, ‖xi y‖ ^ (2 : ℝ) = ‖xi x‖ ^ (2 : ℝ) := by
      rintro y ⟨g, rfl⟩
      rw [hconj g x]
    have hpos : 0 < ‖xi x‖ ^ (2 : ℝ) := by
      have : 0 < ‖xi x‖ := norm_pos_iff.mpr hne
      positivity
    obtain ⟨t, ht_sub, ht_card⟩ := hS_inf.exists_subset_card_eq
      (Nat.floor ((∑' y : G, ‖xi y‖ ^ (2 : ℝ)) / (‖xi x‖ ^ (2 : ℝ))) + 1)
    have hle : ∑ y ∈ t, ‖xi y‖ ^ (2 : ℝ) ≤ ∑' y : G, ‖xi y‖ ^ (2 : ℝ) :=
      hsum.sum_le_tsum t (fun y _ => by positivity)
    have hsum_t : ∑ y ∈ t, ‖xi y‖ ^ (2 : ℝ) = (t.card : ℝ) * (‖xi x‖ ^ (2 : ℝ)) := by
      rw [Finset.sum_congr rfl (fun y hy => hconst y (ht_sub hy)), Finset.sum_const, nsmul_eq_mul]
    rw [hsum_t, ht_card] at hle
    have hlt : (∑' y : G, ‖xi y‖ ^ (2 : ℝ)) / (‖xi x‖ ^ (2 : ℝ)) <
        ((Nat.floor ((∑' y : G, ‖xi y‖ ^ (2 : ℝ)) / (‖xi x‖ ^ (2 : ℝ))) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have hlt' : ∑' y : G, ‖xi y‖ ^ (2 : ℝ) <
        ((Nat.floor ((∑' y : G, ‖xi y‖ ^ (2 : ℝ)) / (‖xi x‖ ^ (2 : ℝ))) + 1 : ℕ) : ℝ) *
          (‖xi x‖ ^ (2 : ℝ)) := by
      exact (div_lt_iff₀ hpos).mp hlt
    linarith
  refine ⟨xi 1, ?_⟩
  apply ext_of_apply_delta
  intro x
  have hdx : delta x = rho x⁻¹ (delta 1) := by
    rw [rho_delta]
    simp
  rw [hdx]
  have hcomm : a (rho x⁻¹ (delta 1)) = rho x⁻¹ (a (delta 1)) := by
    simpa [mul_apply_eq_comp] using
      congrArg (fun T : Operator H0 => T (delta 1)) (haM_comm x⁻¹).symm
  rw [hcomm]
  change rho x⁻¹ xi = xi 1 • rho x⁻¹ (delta 1)
  have hxi : xi = xi 1 • delta 1 := by
    ext y
    by_cases hy : y = 1
    · subst hy; simp [delta_apply]
    · simp [hzero y hy, delta_apply, hy]
  conv_lhs => rw [hxi]
  rw [map_smul]

-- Trace on M
noncomputable def tr (a : Operator H0) : ℂ := ⟪delta 1, a (delta 1)⟫_ℂ

lemma eq_zero_of_apply_delta_one {a : Operator H0} (ha : a ∈ M) (h0 : a (delta 1) = 0) :
    a = 0 := by
  apply ext_of_apply_delta
  intro x
  have hdx : delta x = rho x⁻¹ (delta 1) := by rw [rho_delta]; simp
  have hcomm : a (rho x⁻¹ (delta 1)) = rho x⁻¹ (a (delta 1)) := by
    simpa [mul_apply_eq_comp] using
      congrArg (fun T : Operator H0 => T (delta 1)) (mem_M_iff.mp ha x⁻¹).symm
  rw [hdx, hcomm, h0, map_zero, zero_apply]

lemma star_apply_delta_one {a : Operator H0} (ha : a ∈ M) (g : G) :
    star a (delta 1) g = starRingEnd ℂ (a (delta 1) g⁻¹) := by
  rw [← inner_delta_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  have hdg : delta g = rho g⁻¹ (delta 1) := by rw [rho_delta]; simp
  have hcomm : a (rho g⁻¹ (delta 1)) = rho g⁻¹ (a (delta 1)) := by
    simpa [mul_apply_eq_comp] using
      congrArg (fun T : Operator H0 => T (delta 1)) (mem_M_iff.mp ha g⁻¹).symm
  rw [hdg, hcomm, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    rho_star, inv_inv, rho_delta, one_mul, inner_delta_right]

lemma tr_mul {a b : Operator H0} (ha : a ∈ M) (hb : b ∈ M) :
    tr (a * b) = tr (b * a) := by
  have h1 : tr (a * b) = ∑' g : G, (a (delta 1) g⁻¹) * (b (delta 1) g) := by
    rw [tr, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, lp.inner_eq_tsum]
    congr 1; ext g
    rw [star_apply_delta_one ha g]
    simp [Complex.inner, mul_comm]
  have h2 : tr (b * a) = ∑' g : G, (b (delta 1) g⁻¹) * (a (delta 1) g) := by
    rw [tr, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, lp.inner_eq_tsum]
    congr 1; ext g
    rw [star_apply_delta_one hb g]
    simp [Complex.inner, mul_comm]
  rw [h1, h2, ← (Equiv.inv G).tsum_eq (fun g => (b (delta 1) g⁻¹) * (a (delta 1) g))]
  congr 1; ext g
  simp [mul_comm]

lemma tr_star_mul_self (a : Operator H0) :
    tr (star a * a) = ((‖a (delta 1)‖ ^ 2 : ℝ) : ℂ) := by
  rw [tr, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

lemma tr_one : tr 1 = 1 := by
  rw [tr, one_apply_eq_self, inner_delta_delta]
  simp

lemma tr_add (a b : Operator H0) : tr (a + b) = tr a + tr b := by
  simp [tr, inner_add_right]

lemma tr_smul (c : ℂ) (a : Operator H0) : tr (c • a) = c * tr a := by
  simp [tr, inner_smul_right]

lemma tr_sum {ι : Type*} (s : Finset ι) (f : ι → Operator H0) :
    tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tr]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tr_add, ih]

lemma isClosed_M : IsClosed (M : Set (Operator H0)) := by
  have h : (M : Set (Operator H0)) = ⋂ g : G, { a : Operator H0 | rho g * a = a * rho g } := by
    ext a
    simp [mem_M_iff]
  rw [h]
  refine isClosed_iInter fun g => isClosed_eq ?_ ?_
  · exact continuous_const.mul continuous_id
  · exact continuous_id.mul continuous_const

lemma range_proj_mem_M {b : Operator H0} (hb : b ∈ M) :
    b.toLinearMap.range.topologicalClosure.starProjection ∈ M := by
  rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M]
  intro y hy
  rw [Submodule.range_starProjection]
  intro v hv
  have hcomm : y * b = b * y := (VonNeumannAlgebra.mem_commutant_iff.mp hy b hb).symm
  have hmap : y '' (b.toLinearMap.range : Set H0) ⊆ (b.toLinearMap.range : Set H0) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨y x, ?_⟩
    simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H0 => T x) hcomm.symm
  have hcl : y '' closure (b.toLinearMap.range : Set H0) ⊆ closure (b.toLinearMap.range : Set H0) :=
    (image_closure_subset_closure_image y.continuous).trans
      (closure_minimal (hmap.trans subset_closure) isClosed_closure)
  exact hcl ⟨v, hv, rfl⟩

noncomputable instance instStarModuleRealOpH0 : StarModule ℝ (Operator H0) where
  star_smul r a := by
    have h : r • a = (r : ℂ) • a := by
      apply ContinuousLinearMap.ext; intro x
      change r • a x = (r : ℂ) • a x
      exact (Complex.coe_smul r (a x)).symm
    have h2 : r • star a = (r : ℂ) • star a := by
      apply ContinuousLinearMap.ext; intro x
      change r • star a x = (r : ℂ) • star a x
      exact (Complex.coe_smul r (star a x)).symm
    rw [h, star_smul, Complex.star_def, Complex.conj_ofReal, ← h2, star_trivial r]

noncomputable instance instCFCComplexOpH0 :
    ContinuousFunctionalCalculus ℂ (Operator H0) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus

noncomputable instance instCFCRealOpH0 :
    ContinuousFunctionalCalculus ℝ (Operator H0) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma isSelfAdjoint_e_mul_cfc {e a : Operator H0} (he : IsStarProjection e)
    (_ha : IsSelfAdjoint a) (hea : e * a = a) (hae : a * e = a) (f : ℝ → ℝ) :
    e * cfc f a = cfc f a * e := by
  let S : StarSubalgebra ℂ (Operator H0) := StarSubalgebra.centralizer ℂ {e}
  haveI : IsClosed (S : Set (Operator H0)) := by
    have hS : (S : Set (Operator H0)) = { x : Operator H0 | e * x = x * e } := by
      ext x
      change x ∈ StarSubalgebra.centralizer ℂ {e} ↔ e * x = x * e
      rw [StarSubalgebra.mem_centralizer_iff]
      simp [he.isSelfAdjoint.star_eq]
    rw [hS]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have haS : a ∈ S := by
    rw [StarSubalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff.mp hg, he.isSelfAdjoint.star_eq]
    exact ⟨hea.trans hae.symm, hea.trans hae.symm⟩
  have hcfcS : cfc f a ∈ S := cfc_mem (𝕜' := ℂ) f haS
  rw [StarSubalgebra.mem_centralizer_iff] at hcfcS
  exact (hcfcS e rfl).1

set_option maxHeartbeats 800000 in
lemma minimal_proj_selfAdjoint_scalar {e : Operator H0}
    (he : IsMinimalProjection M.carrier e)
    {a : Operator H0} (haM : a ∈ M) (haSA : IsSelfAdjoint a)
    (hea : e * a = a) (hae : a * e = a) :
    ∃ c : ℝ, a = (c : ℂ) • e := by
  have heM : e ∈ M := he.1
  have heP : IsStarProjection e := he.2.1
  have he_ne : e ≠ 0 := he.2.2.1
  have he_min := he.2.2.2
  have : IsClosed (M.toStarSubalgebra : Set (Operator H0)) := isClosed_M
  let posF : ℝ → ℝ → ℝ := fun t x => max (x - t) 0
  let negF : ℝ → ℝ → ℝ := fun t x => max (t - x) 0
  have hpos_cont : ∀ t, Continuous (posF t) := fun t => (continuous_id.sub continuous_const).max continuous_const
  have hneg_cont : ∀ t, Continuous (negF t) := fun t => (continuous_const.sub continuous_id).max continuous_const
  have hcfc_mem : ∀ f : ℝ → ℝ, cfc f a ∈ M := fun f =>
    cfc_mem (𝕜' := ℂ) (s := M.toStarSubalgebra) f haM
  have hpos_nonneg : ∀ t, 0 ≤ cfc (posF t) a := fun t =>
    cfc_nonneg (fun x _ => le_max_right _ _)
  have hneg_nonneg : ∀ t, 0 ≤ cfc (negF t) a := fun t =>
    cfc_nonneg (fun x _ => le_max_right _ _)
  have hdecomp : ∀ t : ℝ, a - (t : ℂ) • (1 : Operator H0) = cfc (posF t) a - cfc (negF t) a := by
    intro t
    have hsub : cfc (posF t) a - cfc (negF t) a = cfc (fun x : ℝ => x - t) a := by
      rw [← cfc_sub (posF t) (negF t) a (hpos_cont t).continuousOn (hneg_cont t).continuousOn]
      congr 1; ext x
      simp only [posF, negF]
      rcases le_total t x with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
    rw [hsub, cfc_sub (fun x : ℝ => x) (fun _ => t) a continuous_id.continuousOn continuous_const.continuousOn,
      cfc_id' ℝ a, cfc_const t a, Algebra.algebraMap_eq_smul_one]
    congr 1
  have hmul_zero : ∀ t, cfc (posF t) a * cfc (negF t) a = 0 := by
    intro t
    rw [← cfc_mul (posF t) (negF t) a (hpos_cont t).continuousOn (hneg_cont t).continuousOn]
    have hfn : (fun x : ℝ => posF t x * negF t x) = 0 := by
      ext x
      simp only [posF, negF, Pi.zero_apply]
      rcases le_total t x with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
      · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    rw [hfn, cfc_zero]
  have hdichot : ∀ t : ℝ, e * cfc (posF t) a = 0 ∨ e * cfc (negF t) a = 0 := by
    intro t
    let b := e * cfc (posF t) a
    let b' := e * cfc (negF t) a
    have hbM : b ∈ M := mul_mem heM (hcfc_mem (posF t))
    let q := b.toLinearMap.range.topologicalClosure.starProjection
    have hqM : q ∈ M := range_proj_mem_M hbM
    have hqP : IsStarProjection q := isStarProjection_starProjection
    have hq_le : q.toLinearMap.range ≤ e.toLinearMap.range := by
      rw [Submodule.range_starProjection]
      have hsub : b.toLinearMap.range ≤ e.toLinearMap.range := by
        rintro _ ⟨x, rfl⟩
        exact ⟨cfc (posF t) a x, rfl⟩
      have he_closed : IsClosed (e.toLinearMap.range : Set H0) := by
        have hker : e.toLinearMap.range = (1 - e).ker := by
          ext v
          simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
            sub_apply, one_apply_eq_self, sub_eq_zero]
          constructor
          · rintro ⟨x, rfl⟩
            have hex : e (e x) = e x := by
              simpa [mul_apply_eq_comp] using
                congrArg (fun T : Operator H0 => T x) heP.isIdempotentElem.eq
            exact hex.symm
          · intro hv
            exact ⟨v, hv.symm⟩
        rw [hker]
        exact (1 - e).isClosed_ker
      exact Submodule.topologicalClosure_minimal _ hsub he_closed
    rcases he_min q hqM hqP hq_le with hq0 | hqe
    · left
      apply ContinuousLinearMap.ext; intro x
      have hx : b x ∈ b.toLinearMap.range.topologicalClosure :=
        Submodule.le_topologicalClosure _ ⟨x, rfl⟩
      have hqx : q (b x) = b x := Submodule.starProjection_eq_self_iff.mpr hx
      rw [hq0, zero_apply] at hqx
      exact hqx.symm
    · right
      have hb_SA : IsSelfAdjoint b := by
        have hcomm := isSelfAdjoint_e_mul_cfc heP haSA hea hae (posF t)
        have hSA1 : IsSelfAdjoint (cfc (posF t) a) := (hpos_nonneg t).isSelfAdjoint
        rw [IsSelfAdjoint, star_mul, hSA1.star_eq, heP.isSelfAdjoint.star_eq]
        exact hcomm.symm
      have hbb' : b * b' = 0 := by
        have hcomm := isSelfAdjoint_e_mul_cfc heP haSA hea hae (posF t)
        calc b * b' = e * (cfc (posF t) a * e) * cfc (negF t) a := by simp only [b, b', mul_assoc]
          _ = e * (e * cfc (posF t) a) * cfc (negF t) a := by rw [← hcomm]
          _ = (e * e) * (cfc (posF t) a * cfc (negF t) a) := by simp only [mul_assoc]
          _ = 0 := by rw [hmul_zero t, mul_zero]
      have horth : ∀ x : H0, ∀ v ∈ b.toLinearMap.range.topologicalClosure, ⟪v, b' x⟫_ℂ = 0 := by
        intro x v hv
        have hsub : (b.toLinearMap.range : Set H0) ⊆ { u : H0 | ⟪u, b' x⟫_ℂ = 0 } := by
          rintro _ ⟨y, rfl⟩
          change ⟪b y, b' x⟫_ℂ = 0
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            hb_SA.star_eq]
          have : (b * b') x = 0 := by rw [hbb']; rfl
          rw [mul_apply_eq_comp] at this
          rw [this, inner_zero_right]
        have hcl : IsClosed { u : H0 | ⟪u, b' x⟫_ℂ = 0 } :=
          isClosed_eq (continuous_id.inner continuous_const) continuous_const
        exact closure_minimal hsub hcl hv
      apply ContinuousLinearMap.ext; intro x
      have hx1 : b' x ∈ e.toLinearMap.range := ⟨cfc (negF t) a x, rfl⟩
      have hx2 : q (b' x) = 0 := by
        have hq_mem : q (b' x) ∈ b.toLinearMap.range.topologicalClosure := by
          rw [← Submodule.range_starProjection b.toLinearMap.range.topologicalClosure]
          exact ⟨b' x, rfl⟩
        have h0 : ⟪q (b' x), q (b' x)⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hqP.isSelfAdjoint.star_eq]
          have hqq : q (q (b' x)) = q (b' x) :=
            congrArg (fun T : Operator H0 => T (b' x)) hqP.isIdempotentElem.eq
          rw [hqq]
          exact horth x (q (b' x)) hq_mem
        exact inner_self_eq_zero.mp h0
      rw [hqe] at hx2
      have hx3 : e (b' x) = b' x := by
        obtain ⟨y, hy⟩ := hx1
        rw [← hy]
        simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H0 => T y) heP.isIdempotentElem.eq
      rw [hx3] at hx2
      exact hx2
  -- Now use inner product bounds on range e
  have hnorm_re : ∀ v : H0, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    intro v
    rw [inner_self_eq_norm_sq_to_K, sq, sq, Complex.mul_re]
    change (Complex.ofReal ‖v‖).re * (Complex.ofReal ‖v‖).re -
      (Complex.ofReal ‖v‖).im * (Complex.ofReal ‖v‖).im = ‖v‖ * ‖v‖
    simp
  have hle_of_pos0 : ∀ t : ℝ, e * cfc (posF t) a = 0 →
      ∀ v : H0, e v = v → (⟪a v, v⟫_ℂ).re ≤ t * ‖v‖ ^ 2 := by
    intro t ht v hv
    have h1 : e * (a - (t : ℂ) • 1) = -(e * cfc (negF t) a) := by
      rw [hdecomp t, mul_sub, ht, zero_sub]
    have h2 : a v - (t : ℂ) • v = -(e (cfc (negF t) a v)) := by
      have h3 := congrArg (fun T : Operator H0 => T v) h1
      simp only [mul_apply_eq_comp, sub_apply,
        smul_apply, one_apply_eq_self,
        neg_apply, map_sub, map_smul] at h3
      have heav : e (a v) = a v := by
        simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H0 => T v) hea
      rw [heav, hv] at h3
      exact h3
    have hnonneg : 0 ≤ (⟪cfc (negF t) a v, v⟫_ℂ).re := by
      have hp := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (hneg_nonneg t)
      exact hp.re_inner_nonneg_left v
    have hinner : ⟪a v - (t : ℂ) • v, v⟫_ℂ = -⟪cfc (negF t) a v, v⟫_ℂ := by
      rw [h2, inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, heP.isSelfAdjoint.star_eq, hv]
    have hre := congrArg Complex.re hinner
    simp only [inner_sub_left, inner_smul_left, Complex.sub_re, Complex.neg_re,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hnorm_re] at hre
    linarith
  have hge_of_neg0 : ∀ t : ℝ, e * cfc (negF t) a = 0 →
      ∀ v : H0, e v = v → t * ‖v‖ ^ 2 ≤ (⟪a v, v⟫_ℂ).re := by
    intro t ht v hv
    have h1 : e * (a - (t : ℂ) • 1) = e * cfc (posF t) a := by
      rw [hdecomp t, mul_sub, ht, sub_zero]
    have h2 : a v - (t : ℂ) • v = e (cfc (posF t) a v) := by
      have h3 := congrArg (fun T : Operator H0 => T v) h1
      simp only [mul_apply_eq_comp, sub_apply,
        smul_apply, one_apply_eq_self,
        map_sub, map_smul] at h3
      have heav : e (a v) = a v := by
        simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H0 => T v) hea
      rw [heav, hv] at h3
      exact h3
    have hnonneg : 0 ≤ (⟪cfc (posF t) a v, v⟫_ℂ).re := by
      have hp := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (hpos_nonneg t)
      exact hp.re_inner_nonneg_left v
    have hinner : ⟪a v - (t : ℂ) • v, v⟫_ℂ = ⟪cfc (posF t) a v, v⟫_ℂ := by
      rw [h2, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, heP.isSelfAdjoint.star_eq, hv]
    have hre := congrArg Complex.re hinner
    simp only [inner_sub_left, inner_smul_left, Complex.sub_re,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hnorm_re] at hre
    linarith
  -- Pick a unit vector v0 in range e
  have hex_v0 : ∃ v0 : H0, e v0 = v0 ∧ v0 ≠ 0 := by
    by_contra h
    push Not at h
    apply he_ne
    apply ContinuousLinearMap.ext; intro x
    have hex : e (e x) = e x := by
      simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H0 => T x) heP.isIdempotentElem.eq
    exact h (e x) hex
  obtain ⟨v0, hv0_e, hv0_ne⟩ := hex_v0
  let c : ℝ := (⟪a v0, v0⟫_ℂ).re / ‖v0‖ ^ 2
  refine ⟨c, ?_⟩
  have hinner_eq : ∀ v : H0, e v = v → (⟪a v, v⟫_ℂ).re = c * ‖v‖ ^ 2 := by
    intro v hv
    have hle : (⟪a v, v⟫_ℂ).re ≤ c * ‖v‖ ^ 2 := by
      by_contra hlt
      push Not at hlt
      let t := (c + (⟪a v, v⟫_ℂ).re / ‖v‖ ^ 2) / 2
      have hv_ne : v ≠ 0 := by
        intro h0; subst h0; simp at hlt
      have hv_pos : 0 < ‖v‖ ^ 2 := by positivity
      have hv0_pos : 0 < ‖v0‖ ^ 2 := by positivity
      have hc_lt_t : c < t := by
        have : c < (⟪a v, v⟫_ℂ).re / ‖v‖ ^ 2 := (lt_div_iff₀ hv_pos).mpr hlt
        simp only [t]; linarith
      have ht_lt_v : t < (⟪a v, v⟫_ℂ).re / ‖v‖ ^ 2 := by
        have : c < (⟪a v, v⟫_ℂ).re / ‖v‖ ^ 2 := (lt_div_iff₀ hv_pos).mpr hlt
        simp only [t]; linarith
      rcases hdichot t with hpos0 | hneg0
      · have hle_v := hle_of_pos0 t hpos0 v hv
        have : (⟪a v, v⟫_ℂ).re / ‖v‖ ^ 2 ≤ t := (div_le_iff₀ hv_pos).mpr hle_v
        linarith
      · have hge_v0 := hge_of_neg0 t hneg0 v0 hv0_e
        have : t ≤ c := (le_div_iff₀ hv0_pos).mpr hge_v0
        linarith
    have hge : c * ‖v‖ ^ 2 ≤ (⟪a v, v⟫_ℂ).re := by
      by_contra hlt
      push Not at hlt
      have hv_ne : v ≠ 0 := by
        intro h0; subst h0; simp at hlt
      have hv_pos : 0 < ‖v‖ ^ 2 := by positivity
      have hv0_pos : 0 < ‖v0‖ ^ 2 := by positivity
      let t := ((⟪a v, v⟫_ℂ).re / ‖v‖ ^ 2 + c) / 2
      have hv_lt_t : (⟪a v, v⟫_ℂ).re / ‖v‖ ^ 2 < t := by
        have : (⟪a v, v⟫_ℂ).re / ‖v‖ ^ 2 < c := (div_lt_iff₀ hv_pos).mpr hlt
        simp only [t]; linarith
      have ht_lt_c : t < c := by
        have : (⟪a v, v⟫_ℂ).re / ‖v‖ ^ 2 < c := (div_lt_iff₀ hv_pos).mpr hlt
        simp only [t]; linarith
      rcases hdichot t with hpos0 | hneg0
      · have hle_v0 := hle_of_pos0 t hpos0 v0 hv0_e
        have : c ≤ t := (div_le_iff₀ hv0_pos).mpr hle_v0
        linarith
      · have hge_v := hge_of_neg0 t hneg0 v hv
        have : t ≤ (⟪a v, v⟫_ℂ).re / ‖v‖ ^ 2 := (le_div_iff₀ hv_pos).mpr hge_v
        linarith
    linarith
  have hdiff_SA : IsSelfAdjoint (a - (c : ℂ) • e) := by
    rw [IsSelfAdjoint, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal,
      haSA.star_eq, heP.isSelfAdjoint.star_eq]
  have hzero_all : ∀ x : H0, ⟪(a - (c : ℂ) • e) x, x⟫_ℂ = 0 := by
    intro x
    have hex : e (e x) = e x := by
      simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H0 => T x) heP.isIdempotentElem.eq
    have hdiff_e : (a - (c : ℂ) • e) x = (a - (c : ℂ) • e) (e x) := by
      simp only [sub_apply, smul_apply]
      have haex : a (e x) = a x := by
        simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H0 => T x) hae
      rw [haex, hex]
    have he_diff : e ((a - (c : ℂ) • e) (e x)) = (a - (c : ℂ) • e) (e x) := by
      simp only [sub_apply, smul_apply, map_sub, map_smul]
      have haex : e (a (e x)) = a (e x) := by
        simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H0 => T (e x)) hea
      rw [haex, hex, hex]
    have hinner_eq_ex : ⟪(a - (c : ℂ) • e) x, x⟫_ℂ = ⟪(a - (c : ℂ) • e) (e x), e x⟫_ℂ := by
      rw [hdiff_e, ← he_diff, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, heP.isSelfAdjoint.star_eq, he_diff]
    rw [hinner_eq_ex]
    have hsymm : (a - (c : ℂ) • e).toLinearMap.IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hdiff_SA
    have him : (⟪(a - (c : ℂ) • e) (e x), e x⟫_ℂ).im = 0 := by
      have hconj := inner_conj_symm (𝕜 := ℂ) (e x) ((a - (c : ℂ) • e) (e x))
      have hsy := hsymm (e x) (e x)
      change ⟪(a - (c : ℂ) • e) (e x), e x⟫_ℂ = ⟪e x, (a - (c : ℂ) • e) (e x)⟫_ℂ at hsy
      rw [← hsy] at hconj
      exact Complex.conj_eq_iff_im.mp hconj
    have hre : (⟪(a - (c : ℂ) • e) (e x), e x⟫_ℂ).re = 0 := by
      simp only [sub_apply, smul_apply, hex,
        inner_sub_left, inner_smul_left, Complex.sub_re, Complex.conj_ofReal,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        inner_self_eq_norm_sq_to_K]
      simp only [hinner_eq (e x) hex, sq, Complex.mul_re]
      change c * (‖e x‖ * ‖e x‖) - c * ((Complex.ofReal ‖e x‖).re * (Complex.ofReal ‖e x‖).re -
        (Complex.ofReal ‖e x‖).im * (Complex.ofReal ‖e x‖).im) = 0
      simp
    exact Complex.ext hre him
  have hsub0 : (a - (c : ℂ) • e).toLinearMap = 0 :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hdiff_SA).inner_map_self_eq_zero.mp hzero_all
  exact sub_eq_zero.mp (ContinuousLinearMap.coe_inj.mp hsub0)

lemma minimal_proj_compression {e : Operator H0}
    (he : IsMinimalProjection M.carrier e)
    {a : Operator H0} (ha : a ∈ M) :
    ∃ c : ℂ, e * a * e = c • e := by
  have heM : e ∈ M := he.1
  have heP : IsStarProjection e := he.2.1
  let b := e * a * e
  have hbM : b ∈ M := mul_mem (mul_mem heM ha) heM
  let b1 : Operator H0 := ((1 / 2 : ℂ)) • (b + star b)
  let b2 : Operator H0 := ((-Complex.I / 2 : ℂ)) • (b - star b)
  have hb1M : b1 ∈ M := M.toStarSubalgebra.smul_mem (add_mem hbM (star_mem hbM)) _
  have hb2M : b2 ∈ M := M.toStarSubalgebra.smul_mem (sub_mem hbM (star_mem hbM)) _
  have hb1SA : IsSelfAdjoint b1 := by
    simp only [b1, IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have hb2SA : IsSelfAdjoint b2 := by
    simp only [b2, IsSelfAdjoint, star_smul, star_sub, star_star]
    rw [← neg_sub, smul_neg, ← neg_smul]
    congr 1; simp; ring
  have heb : e * b = b := by
    simp only [b, ← mul_assoc, heP.isIdempotentElem.eq]
  have hbe : b * e = b := by
    simp only [b, mul_assoc, heP.isIdempotentElem.eq]
  have hesb : e * star b = star b := by
    have := congrArg star hbe
    simpa [star_mul, heP.isSelfAdjoint.star_eq] using this
  have hsbe : star b * e = star b := by
    have := congrArg star heb
    simpa [star_mul, heP.isSelfAdjoint.star_eq] using this
  have heb1 : e * b1 = b1 := by simp [b1, mul_add, heb, hesb]
  have hb1e : b1 * e = b1 := by simp [b1, add_mul, hbe, hsbe]
  have heb2 : e * b2 = b2 := by simp [b2, mul_sub, heb, hesb]
  have hb2e : b2 * e = b2 := by simp [b2, sub_mul, hbe, hsbe]
  obtain ⟨c1, hc1⟩ := minimal_proj_selfAdjoint_scalar he hb1M hb1SA heb1 hb1e
  obtain ⟨c2, hc2⟩ := minimal_proj_selfAdjoint_scalar he hb2M hb2SA heb2 hb2e
  refine ⟨(c1 : ℂ) + Complex.I * (c2 : ℂ), ?_⟩
  have hsum : b1 + Complex.I • b2 = b := by
    simp only [b1, b2, smul_smul, smul_add, smul_sub]
    have h1 : (1 / 2 : ℂ) + Complex.I * (-Complex.I / 2) = 1 := by
      ring_nf; simp [Complex.I_sq]; norm_num
    have h2 : (1 / 2 : ℂ) - Complex.I * (-Complex.I / 2) = 0 := by
      ring_nf; simp [Complex.I_sq]
    calc (1 / 2 : ℂ) • b + (1 / 2 : ℂ) • star b +
          ((Complex.I * (-Complex.I / 2)) • b - (Complex.I * (-Complex.I / 2)) • star b)
        = ((1 / 2 : ℂ) + Complex.I * (-Complex.I / 2)) • b +
          ((1 / 2 : ℂ) - Complex.I * (-Complex.I / 2)) • star b := by
          rw [add_smul, sub_smul]; abel
      _ = b := by rw [h1, h2, one_smul, zero_smul, add_zero]
  calc e * a * e = b := rfl
    _ = b1 + Complex.I • b2 := hsum.symm
    _ = (c1 : ℂ) • e + Complex.I • ((c2 : ℂ) • e) := by rw [hc1, hc2]
    _ = ((c1 : ℂ) + Complex.I * (c2 : ℂ)) • e := by rw [smul_smul, add_smul]

set_option maxHeartbeats 800000 in
lemma M_no_minimal_proj : ¬ ∃ e, IsMinimalProjection M.carrier e := by
  rintro ⟨e, he⟩
  have heM : e ∈ M := he.1
  have heP : IsStarProjection e := he.2.1
  have he_ne : e ≠ 0 := he.2.2.1
  have htre_pos : 0 < (tr e).re := by
    have h1 : tr e = tr (star e * e) := by
      rw [heP.isSelfAdjoint.star_eq, heP.isIdempotentElem.eq]
    rw [h1, tr_star_mul_self]
    simp only [Complex.ofReal_re]
    have hne : e (delta 1) ≠ 0 := fun h => he_ne (eq_zero_of_apply_delta_one heM h)
    positivity
  have htre_im : (tr e).im = 0 := by
    have h1 : tr e = tr (star e * e) := by
      rw [heP.isSelfAdjoint.star_eq, heP.isIdempotentElem.eq]
    rw [h1, tr_star_mul_self]
    simp only [Complex.ofReal_im]
  have htre_ne : tr e ≠ 0 := fun h => by rw [h] at htre_pos; simp at htre_pos
  -- Central support of e is 1
  let W : Submodule ℂ H0 :=
    (⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range).topologicalClosure
  let PW : Operator H0 := W.starProjection
  have hPW_mem_M : PW ∈ M := by
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M]
    intro y hy
    rw [Submodule.range_starProjection]
    intro v hv
    have hmap : y '' ((⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range : Submodule ℂ H0) : Set H0) ⊆
        ((⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range : Submodule ℂ H0) : Set H0) := by
      rintro _ ⟨w, hw, rfl⟩
      have hinv : (⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range) ≤
          Submodule.comap y.toLinearMap (⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range) := by
        refine iSup₂_le fun a ha => ?_
        rintro _ ⟨x, rfl⟩
        change y ((a * e) x) ∈ (⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range)
        have hcomm : y * (a * e) = (a * e) * y :=
          (VonNeumannAlgebra.mem_commutant_iff.mp hy (a * e) (mul_mem ha heM)).symm
        have heq : y ((a * e) x) = (a * e) (y x) := by
          simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H0 => T x) hcomm
        rw [heq]
        exact le_iSup₂ (f := fun a (_ : a ∈ M) => (a * e).toLinearMap.range) a ha ⟨y x, rfl⟩
      exact hinv hw
    exact ((image_closure_subset_closure_image y.continuous).trans
      (closure_minimal (hmap.trans subset_closure) isClosed_closure))
      ⟨v, hv, rfl⟩
  have hPW_mem_M' : PW ∈ M.carrier.centralizer := by
    change PW ∈ (M : Set (Operator H0)).centralizer
    rw [← VonNeumannAlgebra.coe_commutant, SetLike.mem_coe,
      VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M.commutant]
    intro y hy
    rw [VonNeumannAlgebra.commutant_commutant] at hy
    rw [Submodule.range_starProjection]
    intro v hv
    have hmap : y '' ((⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range : Submodule ℂ H0) : Set H0) ⊆
        ((⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range : Submodule ℂ H0) : Set H0) := by
      rintro _ ⟨w, hw, rfl⟩
      have hinv : (⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range) ≤
          Submodule.comap y.toLinearMap (⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range) := by
        refine iSup₂_le fun a ha => ?_
        rintro _ ⟨x, rfl⟩
        change y ((a * e) x) ∈ (⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range)
        have heq : y ((a * e) x) = ((y * a) * e) x := by simp [mul_apply_eq_comp, mul_assoc]
        rw [heq]
        exact le_iSup₂ (f := fun a (_ : a ∈ M) => (a * e).toLinearMap.range)
          (y * a) (mul_mem hy ha) ⟨x, rfl⟩
      exact hinv hw
    exact ((image_closure_subset_closure_image y.continuous).trans
      (closure_minimal (hmap.trans subset_closure) isClosed_closure))
      ⟨v, hv, rfl⟩
  have hPW_eq_one : PW = 1 := by
    obtain ⟨c, hc⟩ := M_isFactor PW ⟨hPW_mem_M, hPW_mem_M'⟩
    have hidem : PW * PW = PW := (isStarProjection_starProjection (U := W)).isIdempotentElem.eq
    have hc2 : (c * c - c) • (1 : Operator H0) = 0 := by
      have : (c • (1 : Operator H0)) * (c • (1 : Operator H0)) = c • (1 : Operator H0) := by
        simpa [hc] using hidem
      rw [smul_mul_smul_comm, mul_one] at this
      rw [sub_smul, this, sub_self]
    have h1ne : (1 : Operator H0) ≠ 0 := by
      intro h0
      have := congrArg (fun T : Operator H0 => T (delta 1)) h0
      simp only [one_apply_eq_self, zero_apply] at this
      have hnorm := norm_delta (1 : G)
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hc01 : c = 0 ∨ c = 1 := by
      have h0 : c * c - c = 0 := (smul_eq_zero.mp hc2).resolve_right h1ne
      have hfac : c * (c - 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with rfl | h
      · left; rfl
      · right; exact sub_eq_zero.mp h
    rcases hc01 with rfl | rfl
    · exfalso
      rw [zero_smul] at hc
      have he_le : e.toLinearMap.range ≤ W := by
        have h1 : e.toLinearMap.range = ((1 : Operator H0) * e).toLinearMap.range := by simp
        rw [h1]
        exact (le_iSup₂ (f := fun a (_ : a ∈ M) => (a * e).toLinearMap.range) 1 (one_mem M)).trans
          (Submodule.le_topologicalClosure _)
      apply he_ne
      apply ContinuousLinearMap.ext
      intro x
      have hx : e x ∈ W := he_le ⟨x, rfl⟩
      have hqx : PW (e x) = e x := Submodule.starProjection_eq_self_iff.mpr hx
      rw [hc, zero_apply] at hqx
      exact hqx.symm
    · simpa using hc
  -- Now consider finite families a : Fin N -> Operator H0 in M with e * star (a i) * a j * e = delta_{ij} e
  have hbound : ∀ (N : ℕ) (a : Fin N → Operator H0),
      (∀ i, a i ∈ M) →
      (∀ i j, e * star (a i) * a j * e = if i = j then e else 0) →
      (N : ℝ) * (tr e).re ≤ 1 := by
    intro N a haM horth
    let p : Fin N → Operator H0 := fun i => a i * e * star (a i)
    let P : Operator H0 := ∑ i : Fin N, p i
    have hp_orth : ∀ i j, p i * p j = if i = j then p i else 0 := by
      intro i j
      have hcalc : p i * p j = a i * (e * star (a i) * a j * e) * star (a j) := by
        simp only [p, mul_assoc]
      rw [hcalc, horth i j]
      split_ifs with h
      · subst h; rfl
      · simp
    have hP_SA : IsSelfAdjoint P := by
      rw [IsSelfAdjoint, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change star (a i * e * star (a i)) = a i * e * star (a i)
      rw [star_mul, star_mul, star_star, heP.isSelfAdjoint.star_eq, mul_assoc]
    have hP_idem : IsIdempotentElem P := by
      rw [IsIdempotentElem]
      change (∑ i : Fin N, p i) * (∑ j : Fin N, p j) = ∑ i : Fin N, p i
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, hp_orth]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq Finset.univ i (fun _ => p i)]
      exact if_pos (Finset.mem_univ i)
    have hP_le_one : (tr P).re ≤ 1 := by
      have h1P : IsStarProjection (1 - P) := by
        refine ⟨?_, ?_⟩
        · rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, one_mul, mul_one, hP_idem.eq]
          abel
        · rw [IsSelfAdjoint, star_sub, star_one, hP_SA.star_eq]
      have hnn : 0 ≤ (tr (1 - P)).re := by
        have h1 : tr (1 - P) = tr (star (1 - P) * (1 - P)) := by
          rw [h1P.isSelfAdjoint.star_eq, h1P.isIdempotentElem.eq]
        rw [h1, tr_star_mul_self]
        simp only [Complex.ofReal_re]
        positivity
      have hsub : tr (1 - P) = 1 - tr P := by
        rw [sub_eq_add_neg, tr_add, tr_one]
        have : tr (-P) = -tr P := by
          rw [← neg_one_smul ℂ P, tr_smul]; ring
        rw [this, sub_eq_add_neg]
      rw [hsub, Complex.sub_re, Complex.one_re] at hnn
      linarith
    have htrP : tr P = (N : ℂ) * tr e := by
      rw [tr_sum]
      have htrp : ∀ i : Fin N, tr (p i) = tr e := by
        intro i
        calc tr (a i * e * star (a i)) = tr (star (a i) * (a i * e)) :=
              tr_mul (mul_mem (haM i) heM) (star_mem (haM i))
          _ = tr (star (a i) * a i * (e * e)) := by rw [heP.isIdempotentElem.eq]; simp only [mul_assoc]
          _ = tr ((star (a i) * a i * e) * e) := by simp only [mul_assoc]
          _ = tr (e * (star (a i) * a i * e)) :=
              tr_mul (mul_mem (mul_mem (star_mem (haM i)) (haM i)) heM) heM
          _ = tr (e * star (a i) * a i * e) := by simp only [mul_assoc]
          _ = tr e := by rw [horth i i]; simp
      simp [htrp]
    rw [htrP, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hP_le_one
    exact hP_le_one
  -- Pick a maximal N with an orthonormal family in M e
  let S : Set ℕ := { N | ∃ a : Fin N → Operator H0, (∀ i, a i ∈ M) ∧
    (∀ i j, e * star (a i) * a j * e = if i = j then e else 0) }
  have hS_nonempty : S.Nonempty := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Nat.floor (1 / (tr e).re), ?_⟩
    rintro N ⟨a, haM, horth⟩
    have hle := hbound N a haM horth
    have hle' : (N : ℝ) ≤ 1 / (tr e).re := (le_div_iff₀ htre_pos).mpr hle
    exact Nat.le_floor hle'
  let N := sSup S
  have hN_mem : N ∈ S := Nat.sSup_mem hS_nonempty hS_bdd
  obtain ⟨a, haM, horth⟩ := hN_mem
  -- Show P = sum a_i e a_i* equals 1
  let P : Operator H0 := ∑ i : Fin N, a i * e * star (a i)
  have hPa : ∀ x : Operator H0, x ∈ M → P * (x * e) = x * e := by
    intro x hxM
    -- Define coefficients c_i from e * (a i)* * x * e = c_i e
    have hc_ex : ∀ i : Fin N, ∃ c : ℂ, e * star (a i) * x * e = c • e := fun i => by
      have h := minimal_proj_compression he (mul_mem (star_mem (haM i)) hxM)
      simpa [mul_assoc] using h
    choose c hc using hc_ex
    let y : Operator H0 := x - ∑ i : Fin N, c i • a i
    have hyM : y ∈ M := sub_mem hxM (sum_mem fun i _ => M.toStarSubalgebra.smul_mem (haM i) _)
    have hy_orth : ∀ i : Fin N, e * star (a i) * y * e = 0 := by
      intro i
      simp only [y, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      rw [hc i]
      have hsum : ∑ j : Fin N, c j • (e * star (a i) * a j * e) = c i • e := by
        simp_rw [horth i]
        simp
      rw [hsum, sub_self]
    -- Show y * e = 0; otherwise we could extend a to Fin (N + 1)
    have hye0 : y * e = 0 := by
      by_contra hye_ne
      obtain ⟨d, hd⟩ := minimal_proj_compression he (mul_mem (star_mem hyM) hyM)
      have hd_eq : e * star y * y * e = d • e := by simpa [mul_assoc] using hd
      have hye_tr : tr (star (y * e) * (y * e)) = d * tr e := by
        have : star (y * e) * (y * e) = e * star y * y * e := by
          simp [star_mul, heP.isSelfAdjoint.star_eq, mul_assoc]
        rw [this, hd_eq, tr_smul]
      have hd_pos : 0 < d.re := by
        have h1 : tr (star (y * e) * (y * e)) = ((‖(y * e) (delta 1)‖ ^ 2 : ℝ) : ℂ) :=
          tr_star_mul_self (y * e)
        have hne1 : (y * e) (delta 1) ≠ 0 :=
          fun h0 => hye_ne (eq_zero_of_apply_delta_one (mul_mem hyM heM) h0)
        have hpos1 : 0 < ‖(y * e) (delta 1)‖ ^ 2 := by positivity
        have hre := congrArg Complex.re (h1.symm.trans hye_tr)
        simp only [Complex.ofReal_re, Complex.mul_re, htre_im, mul_zero, sub_zero] at hre
        nlinarith
      have hd_im : d.im = 0 := by
        have h1 : tr (star (y * e) * (y * e)) = ((‖(y * e) (delta 1)‖ ^ 2 : ℝ) : ℂ) :=
          tr_star_mul_self (y * e)
        have him := congrArg Complex.im (h1.symm.trans hye_tr)
        simp only [Complex.ofReal_im, Complex.mul_im, htre_im, mul_zero, zero_add] at him
        have : d.im * (tr e).re = 0 := him.symm
        exact (mul_eq_zero.mp this).resolve_right (ne_of_gt htre_pos)
      have hd_eq_re : d = (d.re : ℂ) := Complex.ext rfl hd_im
      let r : ℝ := (Real.sqrt d.re)⁻¹
      let a' : Fin (N + 1) → Operator H0 := Fin.snoc a ((r : ℂ) • y)
      have ha'M : ∀ i : Fin (N + 1), a' i ∈ M := by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [a', Fin.snoc_last]
          exact M.toStarSubalgebra.smul_mem hyM _
        · simp only [a', Fin.snoc_castSucc]
          exact haM j
      have ha'orth : ∀ i j : Fin (N + 1), e * star (a' i) * a' j * e = if i = j then e else 0 := by
        intro i j
        refine Fin.lastCases ?_ (fun i0 => ?_) i <;> refine Fin.lastCases ?_ (fun j0 => ?_) j
        · simp only [a', Fin.snoc_last, ↓reduceIte, star_smul, Complex.star_def, Complex.conj_ofReal,
            mul_smul_comm, smul_mul_assoc, smul_smul]
          rw [hd_eq, smul_smul, hd_eq_re]
          have hrr : (r : ℂ) * (r : ℂ) * (d.re : ℂ) = 1 := by
            norm_cast
            simp only [r]
            have hsq : Real.sqrt d.re * Real.sqrt d.re = d.re := Real.mul_self_sqrt (le_of_lt hd_pos)
            have hne : Real.sqrt d.re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
            field_simp [hne]
            linarith
          rw [hrr, one_smul]
        · simp only [a', Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j0).symm, ↓reduceIte,
            star_smul, Complex.star_def, Complex.conj_ofReal, mul_smul_comm, smul_mul_assoc]
          have h0 : e * star y * a j0 * e = 0 := by
            have := congrArg star (hy_orth j0)
            simpa [star_mul, heP.isSelfAdjoint.star_eq, mul_assoc] using this
          rw [h0, smul_zero]
        · simp only [a', Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, ↓reduceIte,
            mul_smul_comm, smul_mul_assoc]
          rw [hy_orth i0, smul_zero]
        · simp only [a', Fin.snoc_castSucc, Fin.castSucc_inj]
          exact horth i0 j0
      have hN1_mem : N + 1 ∈ S := ⟨a', ha'M, ha'orth⟩
      have hle : N + 1 ≤ N := le_csSup hS_bdd hN1_mem
      omega
    have hxe_eq : x * e = ∑ i : Fin N, c i • (a i * e) := by
      have : x * e - (∑ i : Fin N, c i • a i) * e = 0 := by
        simpa [y, sub_mul] using hye0
      rw [sub_eq_zero.mp this, Finset.sum_mul]
      simp
    rw [hxe_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm]
    congr 1
    simp only [P, Finset.sum_mul]
    have hterm : ∀ i : Fin N, a i * e * star (a i) * (a j * e) = if i = j then a j * e else 0 := by
      intro i
      have : a i * e * star (a i) * (a j * e) = a i * (e * star (a i) * a j * e) := by
        simp only [mul_assoc]
      rw [this, horth i j]
      split_ifs with h
      · subst h; rfl
      · simp
    simp [hterm]
  have hP_eq_one : P = 1 := by
    have hW_eq : ∀ v ∈ W, P v = v := by
      have hsub : (⨆ (a : Operator H0) (_ : a ∈ M), (a * e).toLinearMap.range) ≤ (1 - P).ker := by
        refine iSup₂_le fun x hx => ?_
        rintro _ ⟨u, rfl⟩
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
          one_apply_eq_self, sub_eq_zero]
        have := congrArg (fun T : Operator H0 => T u) (hPa x hx)
        simpa [mul_apply_eq_comp] using this.symm
      have hcl : W ≤ (1 - P).ker :=
        Submodule.topologicalClosure_minimal _ hsub (1 - P).isClosed_ker
      intro v hv
      have h0 := hcl hv
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
        one_apply_eq_self, sub_eq_zero] at h0
      exact h0.symm
    apply ContinuousLinearMap.ext
    intro v
    have hvW : v ∈ W := by
      have h1 : PW v = v := by rw [hPW_eq_one]; rfl
      exact Submodule.starProjection_eq_self_iff.mp h1
    exact hW_eq v hvW
  -- Now M is spanned by the N^2 elements a_i * e * star (a_j)
  classical
  let basisSet : Finset (Operator H0) :=
    (Finset.univ : Finset (Fin N × Fin N)).image (fun ij => a ij.1 * e * star (a ij.2))
  let spanM : Submodule ℂ (Operator H0) := Submodule.span ℂ (basisSet : Set (Operator H0))
  have hM_le : ∀ x ∈ M, x ∈ spanM := by
    intro x hxM
    have hx : x = P * x * P := by rw [hP_eq_one, one_mul, mul_one]
    rw [hx]
    simp only [P, Finset.sum_mul, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨c, hc⟩ := minimal_proj_compression he (mul_mem (mul_mem (star_mem (haM i)) hxM) (haM j))
    have hterm : a i * e * star (a i) * x * (a j * e * star (a j)) =
        c • (a i * e * star (a j)) := by
      calc a i * e * star (a i) * x * (a j * e * star (a j))
          = a i * (e * (star (a i) * x * a j) * e) * star (a j) := by simp only [mul_assoc]
        _ = a i * (c • e) * star (a j) := by rw [hc]
        _ = c • (a i * e * star (a j)) := by simp
    rw [hterm]
    refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have : FiniteDimensional ℂ spanM := FiniteDimensional.span_of_finite ℂ basisSet.finite_toSet
  -- Contradiction: lam (seqG k) for k : Nat are linearly independent in spanM
  have hlin : LinearIndependent ℂ (fun k : ℕ => (⟨lam (seqG k), hM_le _ (lam_mem_M _)⟩ : spanM)) := by
    rw [linearIndependent_iff']
    intro s f hsum k hk
    have hval := congrArg (fun u : spanM => (u.1 (delta 1)) (seqG k)) hsum
    have hzero : (∑ i ∈ s, f i • lam (seqG i)) (delta 1) (seqG k) = 0 := by
      simpa [Submodule.coe_sum, Submodule.coe_smul] using hval
    have hcalc : (∑ i ∈ s, f i • lam (seqG i)) (delta 1) (seqG k) = f k := by
      rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
      have h1 : ∀ i ∈ s, (f i • lam (seqG i)) (delta 1) (seqG k) = if i = k then f k else 0 := by
        intro i _
        rw [smul_apply, lam_delta, mul_one]
        change (f i • delta (seqG i)) (seqG k) = _
        rw [lp.coeFn_smul, Pi.smul_apply, delta_apply, smul_eq_mul]
        by_cases hik : i = k
        · subst hik; simp
        · have hne : seqG k ≠ seqG i := fun h => hik (seqG_injective h.symm)
          simp [hne, hik]
      rw [Finset.sum_congr rfl h1]
      simp [hk]
    rw [hcalc] at hzero
    exact hzero
  have hfin : Finite ℕ := hlin.finite
  exact not_finite ℕ

-- ============================================================================
-- Section 4: Amplification R = M ⊗ 1 on H = L2 (G × Nat)
-- ============================================================================

noncomputable abbrev H := L2 (G × ℕ)

noncomputable def rhoH (g : G) : Operator H :=
  permOp ((Equiv.mulRight g).prodCongr (Equiv.refl ℕ))

noncomputable def lamH (g : G) : Operator H :=
  permOp ((Equiv.mulLeft g⁻¹).prodCongr (Equiv.refl ℕ))

lemma lamH_delta (g h : G) (n : ℕ) :
    lamH g (delta (h, n)) = delta (g * h, n) := by
  rw [lamH, permOp_delta]
  simp

-- Slice embeddings iota n : H0 ->L[ℂ] H and projections proj n : H ->L[ℂ] H0
lemma memℓp_iota (n : ℕ) (f : H0) :
    Memℓp (fun p : G × ℕ => if p.2 = n then f p.1 else 0) 2 := by
  have hf : Memℓp f 2 := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf ⊢
  have h1 : Summable (fun g : G => ‖(if (g, n).2 = n then f (g, n).1 else (0 : ℂ))‖ ^ (2 : ENNReal).toReal) := by
    simpa using hf
  have h2 : Function.Injective (fun g : G => (g, n)) := fun _ _ h => (Prod.mk.inj h).1
  rw [← h2.summable_iff]
  · exact h1
  · rintro ⟨g, k⟩ hk
    have hkn : k ≠ n := fun h => hk ⟨g, by simp [h]⟩
    simp [hkn]

noncomputable def iotaLI (n : ℕ) : H0 →ₗᵢ[ℂ] H where
  toFun f := ⟨fun p => if p.2 = n then f p.1 else 0, memℓp_iota n f⟩
  map_add' f g := by
    ext ⟨x, k⟩
    change (if k = n then (f + g) x else 0) = (if k = n then f x else 0) + (if k = n then g x else 0)
    split_ifs <;> simp
  map_smul' c f := by
    ext ⟨x, k⟩
    change (if k = n then (c • f) x else 0) = c * (if k = n then f x else 0)
    split_ifs <;> simp
  norm_map' f := by
    change ‖(⟨fun p : G × ℕ => if p.2 = n then f p.1 else 0, memℓp_iota n f⟩ : H)‖ = ‖f‖
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    have h2 : Function.Injective (fun g : G => (g, n)) := fun _ _ h => (Prod.mk.inj h).1
    have hsum : Summable (fun g : G => ‖f g‖ ^ (2 : ENNReal).toReal) := by
      have hf : Memℓp f 2 := lp.memℓp f
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf
      exact hf
    have hhas : HasSum (fun p : G × ℕ => ‖(if p.2 = n then f p.1 else (0 : ℂ))‖ ^ (2 : ENNReal).toReal)
        (∑' g : G, ‖f g‖ ^ (2 : ENNReal).toReal) := by
      rw [← h2.hasSum_iff]
      · have hfn : ((fun p : G × ℕ => ‖(if p.2 = n then f p.1 else (0 : ℂ))‖ ^ (2 : ENNReal).toReal) ∘
            fun g : G => (g, n)) = fun g : G => ‖f g‖ ^ (2 : ENNReal).toReal := by
          ext g; simp
        rw [hfn]
        exact hsum.hasSum
      · rintro ⟨g, k⟩ hk
        have hkn : k ≠ n := fun h => hk ⟨g, by simp [h]⟩
        change ‖(if k = n then f g else (0 : ℂ))‖ ^ (2 : ENNReal).toReal = 0
        rw [if_neg hkn, norm_zero, ENNReal.toReal_ofNat, Real.zero_rpow (by norm_num)]
    exact hhas.tsum_eq

noncomputable def iota (n : ℕ) : H0 →L[ℂ] H := (iotaLI n).toContinuousLinearMap

noncomputable def proj (n : ℕ) : H →L[ℂ] H0 := (iota n).adjoint

lemma iota_apply (n : ℕ) (f : H0) (x : G) (k : ℕ) :
    iota n f (x, k) = if k = n then f x else 0 := rfl

lemma iota_delta (n : ℕ) (x : G) : iota n (delta x) = delta (x, n) := by
  ext ⟨y, k⟩
  rw [iota_apply, delta_apply, delta_apply]
  by_cases h : k = n
  · subst h; simp
  · simp [h]

lemma proj_apply (n : ℕ) (f : H) (x : G) : proj n f x = f (x, n) := by
  rw [← inner_delta_left, proj, ContinuousLinearMap.adjoint_inner_right,
    iota_delta, inner_delta_left]

lemma proj_delta (n k : ℕ) (x : G) :
    proj n (delta (x, k)) = if k = n then delta x else 0 := by
  ext y
  rw [proj_apply, delta_apply]
  by_cases hkn : k = n
  · subst hkn; simp [delta_apply]
  · simp [hkn, Ne.symm hkn]

lemma proj_comp_iota (m n : ℕ) :
    proj m ∘L iota n = if m = n then 1 else 0 := by
  ext f x
  rw [ContinuousLinearMap.comp_apply, proj_apply, iota_apply]
  split_ifs with h
  · subst h; simp
  · simp

noncomputable def Emat (m n : ℕ) : Operator H := iota m ∘L proj n

lemma Emat_apply (m n : ℕ) (f : H) (x : G) (k : ℕ) :
    Emat m n f (x, k) = if k = m then f (x, n) else 0 := by
  rw [Emat, ContinuousLinearMap.comp_apply, iota_apply, proj_apply]

lemma Emat_star (m n : ℕ) : star (Emat m n) = Emat n m := by
  rw [ContinuousLinearMap.star_eq_adjoint, Emat, ContinuousLinearMap.adjoint_comp,
    proj, ContinuousLinearMap.adjoint_adjoint]
  rfl

lemma Emat_delta (m n k : ℕ) (x : G) :
    Emat m n (delta (x, k)) = if k = n then delta (x, m) else 0 := by
  rw [Emat, ContinuousLinearMap.comp_apply, proj_delta]
  split_ifs <;> simp [iota_delta]

lemma norm_rpow_two_L2 {α : Type*} (u : L2 α) :
    ‖u‖ ^ (2 : ℝ) = ∑' i : α, ‖u i‖ ^ (2 : ℝ) := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) u

-- Amplification of an operator a : Operator H0 to Operator H
lemma memℓp_amp (a : Operator H0) (f : H) :
    Memℓp (fun p : G × ℕ => a (proj p.2 f) p.1) 2 := by
  have hf : Memℓp f 2 := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf ⊢
  have hf_prod : Summable (fun k : ℕ => ∑' x : G, ‖f (x, k)‖ ^ (2 : ℝ)) := by
    have h1 : Summable (fun p : G × ℕ => ‖f p‖ ^ (2 : ℝ)) := by simpa using hf
    exact h1.prod_symm.prod
  have hslice_norm : ∀ k : ℕ, ‖proj k f‖ ^ (2 : ℝ) = ∑' x : G, ‖f (x, k)‖ ^ (2 : ℝ) := by
    intro k
    rw [norm_rpow_two_L2]
    simp [proj_apply]
  have hle : ∀ k : ℕ, ∑' x : G, ‖a (proj k f) x‖ ^ (2 : ℝ) ≤
      ‖a‖ ^ (2 : ℝ) * ∑' x : G, ‖f (x, k)‖ ^ (2 : ℝ) := by
    intro k
    rw [← norm_rpow_two_L2 (a (proj k f)), ← hslice_norm k,
      ← Real.mul_rpow (norm_nonneg a) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (a.le_opNorm _) (by norm_num)
  have hsum_k : Summable (fun k : ℕ => ∑' x : G, ‖a (proj k f) x‖ ^ (2 : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => by positivity) hle
      (hf_prod.mul_left _)
  have hsum_x : ∀ k : ℕ, Summable (fun x : G => ‖a (proj k f) x‖ ^ (2 : ℝ)) := by
    intro k
    have hmemk : Memℓp (a (proj k f)) 2 := lp.memℓp (a (proj k f))
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hmemk
    simpa using hmemk
  have hprod : Summable (fun p : ℕ × G => ‖a (proj p.1 f) p.2‖ ^ (2 : ℝ)) :=
    (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨hsum_x, hsum_k⟩
  simpa using hprod.prod_symm

noncomputable def amp (a : Operator H0) : Operator H :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun p => a (proj p.2 f) p.1, memℓp_amp a f⟩
      map_add' := fun f g => by
        ext ⟨x, k⟩
        change a (proj k (f + g)) x = a (proj k f) x + a (proj k g) x
        simp
      map_smul' := fun c f => by
        ext ⟨x, k⟩
        change a (proj k (c • f)) x = c * a (proj k f) x
        simp }
    ‖a‖
    (fun f => by
      let g : H := ⟨fun p : G × ℕ => a (proj p.2 f) p.1, memℓp_amp a f⟩
      change ‖g‖ ≤ ‖a‖ * ‖f‖
      have hf : Memℓp f 2 := lp.memℓp f
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf
      have hf_prod : Summable (fun k : ℕ => ∑' x : G, ‖f (x, k)‖ ^ (2 : ℝ)) := by
        have h1 : Summable (fun p : G × ℕ => ‖f p‖ ^ (2 : ℝ)) := by simpa using hf
        exact h1.prod_symm.prod
      have h1 : ‖g‖ ^ (2 : ℝ) = ∑' k : ℕ, ‖a (proj k f)‖ ^ (2 : ℝ) := by
        rw [norm_rpow_two_L2]
        have hmem := memℓp_amp a f
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hmem
        have hps : Summable (fun p : ℕ × G => ‖a (proj p.1 f) p.2‖ ^ (2 : ℝ)) := by
          simpa using hmem.prod_symm
        have hsym : (∑' p : G × ℕ, ‖a (proj p.2 f) p.1‖ ^ (2 : ℝ)) =
            ∑' k : ℕ, ∑' x : G, ‖a (proj k f) x‖ ^ (2 : ℝ) := by
          rw [← hps.tsum_prod]
          exact ((Equiv.prodComm ℕ G).tsum_eq (fun p : G × ℕ => ‖a (proj p.2 f) p.1‖ ^ (2 : ℝ))).symm
        change (∑' p : G × ℕ, ‖a (proj p.2 f) p.1‖ ^ (2 : ℝ)) = _
        rw [hsym]
        congr 1; ext k
        exact (norm_rpow_two_L2 (a (proj k f))).symm
      have h2 : ‖f‖ ^ (2 : ℝ) = ∑' k : ℕ, ‖proj k f‖ ^ (2 : ℝ) := by
        rw [norm_rpow_two_L2]
        have hps : Summable (fun p : ℕ × G => ‖f (p.2, p.1)‖ ^ (2 : ℝ)) := by
          simpa [Prod.swap] using hf.prod_symm
        have hsym : (∑' p : G × ℕ, ‖f p‖ ^ (2 : ℝ)) =
            ∑' k : ℕ, ∑' x : G, ‖f (x, k)‖ ^ (2 : ℝ) := by
          rw [← hps.tsum_prod]
          exact ((Equiv.prodComm ℕ G).tsum_eq (fun p : G × ℕ => ‖f p‖ ^ (2 : ℝ))).symm
        rw [hsym]
        congr 1; ext k
        rw [norm_rpow_two_L2]
        simp [proj_apply]
      have hle_sq : ‖g‖ ^ (2 : ℝ) ≤ (‖a‖ * ‖f‖) ^ (2 : ℝ) := by
        rw [h1, Real.mul_rpow (norm_nonneg a) (norm_nonneg f), h2, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_) ?_ ?_
        · rw [← Real.mul_rpow (norm_nonneg a) (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (a.le_opNorm _) (by norm_num)
        · have hmem := memℓp_amp a f
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hmem
          have hps : Summable (fun p : ℕ × G => ‖a (proj p.1 f) p.2‖ ^ (2 : ℝ)) := by
            simpa using hmem.prod_symm
          have := hps.prod
          refine this.congr fun k => ?_
          exact (norm_rpow_two_L2 (a (proj k f))).symm
        · refine (hf_prod.mul_left (‖a‖ ^ (2 : ℝ))).congr fun k => ?_
          congr 1
          rw [norm_rpow_two_L2]
          simp [proj_apply]
      have hsq : ‖g‖ ^ (2 : ℕ) ≤ (‖a‖ * ‖f‖) ^ (2 : ℕ) := by
        simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hle_sq
      have hsq' : ‖g‖ * ‖g‖ ≤ (‖a‖ * ‖f‖) * (‖a‖ * ‖f‖) := by
        simpa only [sq] using hsq
      by_contra hlt
      push Not at hlt
      have hpos : 0 < (‖g‖ - ‖a‖ * ‖f‖) * (‖g‖ + ‖a‖ * ‖f‖) :=
        mul_pos (by linarith) (by linarith [norm_nonneg g, mul_nonneg (norm_nonneg a) (norm_nonneg f)])
      have hdiff : (‖g‖ - ‖a‖ * ‖f‖) * (‖g‖ + ‖a‖ * ‖f‖) = ‖g‖ * ‖g‖ - (‖a‖ * ‖f‖) * (‖a‖ * ‖f‖) := by ring
      rw [hdiff] at hpos
      exact not_le.mpr (sub_pos.mp hpos) hsq')

lemma amp_apply (a : Operator H0) (f : H) (x : G) (k : ℕ) :
    amp a f (x, k) = a (proj k f) x := rfl

lemma proj_comp_amp (a : Operator H0) (k : ℕ) :
    proj k ∘L amp a = a ∘L proj k := by
  ext f x
  rw [ContinuousLinearMap.comp_apply, proj_apply, amp_apply, ContinuousLinearMap.comp_apply]

lemma amp_comp_iota (a : Operator H0) (k : ℕ) :
    amp a ∘L iota k = iota k ∘L a := by
  ext f ⟨x, m⟩
  rw [ContinuousLinearMap.comp_apply, amp_apply, ContinuousLinearMap.comp_apply, iota_apply]
  have hpm : proj m (iota k f) = if m = k then f else 0 := by
    have h1 := congrArg (fun T : Operator H0 => T f) (proj_comp_iota m k)
    simp only [ContinuousLinearMap.comp_apply] at h1
    split_ifs at h1 ⊢ <;> simpa using h1
  rw [hpm]
  split_ifs <;> simp

lemma amp_one : amp 1 = 1 := by
  ext f ⟨x, k⟩
  simp [amp_apply, proj_apply]

lemma amp_zero : amp 0 = 0 := by
  ext f ⟨x, k⟩
  simp [amp_apply]

lemma amp_mul (a b : Operator H0) : amp (a * b) = amp a * amp b := by
  ext f ⟨x, k⟩
  have : proj k (amp b f) = b (proj k f) := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : H →L[ℂ] H0 => T f) (proj_comp_amp b k)
  simp [amp_apply, mul_apply_eq_comp, this]

lemma amp_smul (c : ℂ) (a : Operator H0) : amp (c • a) = c • amp a := by
  ext f ⟨x, k⟩
  simp [amp_apply]

lemma amp_star (a : Operator H0) : star (amp a) = amp (star a) := by
  apply ext_of_apply_delta
  rintro ⟨x, k⟩
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have h1 : delta (x, k) = iota k (delta x) := (iota_delta k x).symm
  rw [h1]
  have h2 : amp (star a) (iota k (delta x)) = iota k (star a (delta x)) := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : H0 →L[ℂ] H => T (delta x)) (amp_comp_iota (star a) k)
  rw [h2, ← ContinuousLinearMap.adjoint_inner_left]
  conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_left]
  change ⟪proj k (amp a v), delta x⟫_ℂ = ⟪proj k v, star a (delta x)⟫_ℂ
  have h3 : proj k (amp a v) = a (proj k v) := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : H →L[ℂ] H0 => T v) (proj_comp_amp a k)
  rw [h3, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma amp_injective : Function.Injective amp := by
  intro a b h
  have h0 : proj 0 ∘L amp a ∘L iota 0 = proj 0 ∘L amp b ∘L iota 0 := by rw [h]
  have hL : proj 0 ∘L amp a ∘L iota 0 = a := by
    rw [amp_comp_iota, ← ContinuousLinearMap.comp_assoc, proj_comp_iota]
    apply ContinuousLinearMap.ext; intro x; simp
  have hR : proj 0 ∘L amp b ∘L iota 0 = b := by
    rw [amp_comp_iota, ← ContinuousLinearMap.comp_assoc, proj_comp_iota]
    apply ContinuousLinearMap.ext; intro x; simp
  rw [hL, hR] at h0
  exact h0

lemma amp_comm_Emat (a : Operator H0) (m n : ℕ) :
    Emat m n * amp a = amp a * Emat m n := by
  change (iota m ∘L proj n) ∘L amp a = amp a ∘L (iota m ∘L proj n)
  rw [ContinuousLinearMap.comp_assoc, proj_comp_amp, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc, amp_comp_iota]

lemma eq_amp_of_comm_Emat {A : Operator H} (h : ∀ m n : ℕ, Emat m n * A = A * Emat m n) :
    A = amp (proj 0 ∘L A ∘L iota 0) := by
  apply ext_of_apply_delta
  rintro ⟨x, k⟩
  have h1 : delta (x, k) = Emat k 0 (delta (x, 0)) := by simp [Emat_delta]
  have hcomm : A (Emat k 0 (delta (x, 0))) = Emat k 0 (A (delta (x, 0))) := by
    simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H => T (delta (x, 0))) (h k 0).symm
  rw [h1, hcomm]
  have h2 : amp (proj 0 ∘L A ∘L iota 0) (Emat k 0 (delta (x, 0))) =
      Emat k 0 (amp (proj 0 ∘L A ∘L iota 0) (delta (x, 0))) := by
    simpa [mul_apply_eq_comp] using
      congrArg (fun T : Operator H => T (delta (x, 0))) (amp_comm_Emat (proj 0 ∘L A ∘L iota 0) k 0).symm
  rw [h2]
  ext ⟨y, m⟩
  rw [Emat_apply, Emat_apply]
  split_ifs with hmk
  · rw [amp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      proj_apply, proj_delta]
    simp [iota_delta]
  · rfl

lemma amp_lam (g : G) : amp (lam g) = lamH g := by
  ext f ⟨x, k⟩
  simp [amp_apply, lam_apply, proj_apply, lamH, permOp_apply]

lemma amp_rho (g : G) : amp (rho g) = rhoH g := by
  ext f ⟨x, k⟩
  simp [amp_apply, rho_apply, proj_apply, rhoH, permOp_apply]

-- Define R as commutant of {rhoH g} ∪ {Emat m n}
noncomputable def RGen : Set (Operator H) :=
  Set.range rhoH ∪ Set.range (fun p : ℕ × ℕ => Emat p.1 p.2)

noncomputable def R : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ RGen
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.centralizer (RGen ∪ star RGen))) =
      Set.centralizer (RGen ∪ star RGen)
    exact Set.centralizer_centralizer_centralizer _

lemma mem_R_iff {A : Operator H} :
    A ∈ R ↔ (∀ g : G, rhoH g * A = A * rhoH g) ∧ (∀ m n : ℕ, Emat m n * A = A * Emat m n) := by
  change A ∈ StarSubalgebra.centralizer ℂ RGen ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨fun g => (h _ (Or.inl ⟨g, rfl⟩)).1, fun m n => (h _ (Or.inr ⟨(m, n), rfl⟩)).1⟩
  · rintro ⟨h1, h2⟩ _ (⟨g, rfl⟩ | ⟨⟨m, n⟩, rfl⟩)
    · refine ⟨h1 g, ?_⟩
      have hst : star (rhoH g) = rhoH g⁻¹ := by
        rw [← amp_rho, amp_star, rho_star, amp_rho]
      rw [hst]
      exact h1 g⁻¹
    · refine ⟨h2 m n, ?_⟩
      rw [Emat_star]
      exact h2 n m

lemma amp_mem_R_iff {a : Operator H0} : amp a ∈ R ↔ a ∈ M := by
  rw [mem_R_iff, mem_M_iff]
  constructor
  · rintro ⟨h1, _⟩ g
    apply amp_injective
    rw [amp_mul, amp_mul, amp_rho]
    exact h1 g
  · intro h
    refine ⟨fun g => ?_, fun m n => amp_comm_Emat a m n⟩
    rw [← amp_rho, ← amp_mul, ← amp_mul, h g]

lemma mem_R_iff_exists_amp {A : Operator H} : A ∈ R ↔ ∃ a ∈ M, A = amp a := by
  constructor
  · intro hA
    have hE := (mem_R_iff.mp hA).2
    refine ⟨proj 0 ∘L A ∘L iota 0, ?_, eq_amp_of_comm_Emat hE⟩
    rw [← amp_mem_R_iff, ← eq_amp_of_comm_Emat hE]
    exact hA
  · rintro ⟨a, ha, rfl⟩
    exact amp_mem_R_iff.mpr ha

lemma amp_isStarProjection_iff {a : Operator H0} :
    IsStarProjection (amp a) ↔ IsStarProjection a := by
  constructor
  · rintro ⟨hidem, hSA⟩
    refine ⟨?_, ?_⟩
    · exact amp_injective (by rw [amp_mul]; exact hidem.eq)
    · exact amp_injective (by rw [← amp_star]; exact hSA.star_eq)
  · rintro ⟨hidem, hSA⟩
    refine ⟨?_, ?_⟩
    · change amp a * amp a = amp a
      rw [← amp_mul, hidem.eq]
    · change star (amp a) = amp a
      rw [amp_star, hSA.star_eq]

lemma amp_range_le_iff {a b : Operator H0} (ha : IsStarProjection a) (hb : IsStarProjection b) :
    (amp a).toLinearMap.range ≤ (amp b).toLinearMap.range ↔
      a.toLinearMap.range ≤ b.toLinearMap.range := by
  -- For star projections, range f <= range g <-> g * f = f
  have hiff : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      {f g : Operator E}, IsStarProjection f → IsStarProjection g →
      (f.toLinearMap.range ≤ g.toLinearMap.range ↔ g * f = f) := by
    intro E _ _ _ f g hf hg
    constructor
    · intro hle
      apply ContinuousLinearMap.ext
      intro x
      have hx : f x ∈ g.toLinearMap.range := hle ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hx
      change g (f x) = f x
      rw [← hy]
      exact congrArg (fun T : Operator E => T y) hg.isIdempotentElem.eq
    · rintro hgf _ ⟨x, rfl⟩
      exact ⟨f x, congrArg (fun T : Operator E => T x) hgf⟩
  rw [hiff (amp_isStarProjection_iff.mpr ha) (amp_isStarProjection_iff.mpr hb), hiff ha hb]
  constructor
  · intro h; exact amp_injective (by rw [amp_mul]; exact h)
  · intro h; rw [← amp_mul, h]

lemma R_isNonTypeIFactor : IsNonTypeIFactor R := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun T : Operator H => T (delta (1, 0))) h0
    simp only [one_apply_eq_self, zero_apply] at this
    have hnorm := norm_delta ((1 : G), (0 : ℕ))
    rw [this, norm_zero] at hnorm
    norm_num at hnorm
  · rintro A ⟨hAR, hAR'⟩
    obtain ⟨a, haM, rfl⟩ := mem_R_iff_exists_amp.mp hAR
    have haM' : a ∈ M.carrier.centralizer := by
      intro b hbM
      have hcomm := hAR' (amp b) (amp_mem_R_iff.mpr hbM)
      exact amp_injective (by rw [amp_mul, amp_mul]; exact hcomm)
    obtain ⟨c, hc⟩ := M_isFactor a ⟨haM, haM'⟩
    exact ⟨c, by rw [hc, amp_smul, amp_one]⟩
  · rintro ⟨E, hER, hEP, hEne, hEmin⟩
    obtain ⟨e, heM, rfl⟩ := mem_R_iff_exists_amp.mp hER
    apply M_no_minimal_proj
    have heP : IsStarProjection e := amp_isStarProjection_iff.mp hEP
    refine ⟨e, heM, heP, fun h0 => hEne (by rw [h0, amp_zero]), ?_⟩
    intro f hfM hfP hfle
    have hres := hEmin (amp f) (amp_mem_R_iff.mpr hfM) (amp_isStarProjection_iff.mpr hfP)
      ((amp_range_le_iff hfP heP).mpr hfle)
    rcases hres with h0 | heq
    · left; exact amp_injective (by rw [h0, amp_zero])
    · right; exact amp_injective heq

-- ============================================================================
-- Section 5: Projections p, q and proof of Claim
-- ============================================================================

noncomputable def p0 : Operator H0 :=
  (Submodule.span ℂ {delta (1 : G)}).starProjection

lemma p0_apply (f : H0) : p0 f = f 1 • delta 1 := by
  have h1 : p0 f = ⟪delta (1 : G), f⟫_ℂ • delta 1 := by
    rw [p0]
    have hu : ‖delta (1 : G)‖ = 1 := norm_delta 1
    simpa [hu] using Submodule.starProjection_singleton ℂ (v := delta (1 : G)) f
  rw [h1, inner_delta_left]

lemma p0_isStarProjection : IsStarProjection p0 :=
  isStarProjection_starProjection

lemma p0_ne_zero : p0 ≠ 0 := by
  intro h
  have := congrArg (fun T : Operator H0 => T (delta 1)) h
  rw [p0_apply, delta_apply] at this
  simp only [↓reduceIte, one_smul, zero_apply] at this
  have hnorm := norm_delta (1 : G)
  rw [this, norm_zero] at hnorm
  norm_num at hnorm

lemma p0_range : p0.toLinearMap.range = Submodule.span ℂ {delta (1 : G)} :=
  Submodule.range_starProjection _

lemma starProjection_eq_of_range_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {f g : Operator E} (hf : IsStarProjection f) (hg : IsStarProjection g)
    (h : f.toLinearMap.range = g.toLinearMap.range) : f = g := by
  have hgf : g * f = f := by
    apply ContinuousLinearMap.ext; intro x
    obtain ⟨y, hy⟩ : f x ∈ g.toLinearMap.range := h ▸ ⟨x, rfl⟩
    rw [mul_apply_eq_comp, ← hy]
    simpa [mul_apply_eq_comp] using congrArg (fun T : Operator E => T y) hg.isIdempotentElem.eq
  have hfg : f * g = g := by
    apply ContinuousLinearMap.ext; intro x
    obtain ⟨y, hy⟩ : g x ∈ f.toLinearMap.range := h.symm ▸ ⟨x, rfl⟩
    rw [mul_apply_eq_comp, ← hy]
    simpa [mul_apply_eq_comp] using congrArg (fun T : Operator E => T y) hf.isIdempotentElem.eq
  have hfg' : f * g = f := by
    have := congrArg star hgf
    simpa [star_mul, hf.isSelfAdjoint.star_eq, hg.isSelfAdjoint.star_eq] using this
  exact hfg'.symm.trans hfg

lemma rankOne_minimal_in_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {v : E} (hv : v ≠ 0) :
    IsMinimalProjection Set.univ (Submodule.span ℂ {v}).starProjection := by
  let P : Operator E := (Submodule.span ℂ {v}).starProjection
  have hPP : IsStarProjection P := isStarProjection_starProjection
  have hPne : P ≠ 0 := by
    intro h0
    have h1 : P v = v := Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton v))
    rw [h0, zero_apply] at h1
    exact hv h1.symm
  refine ⟨trivial, hPP, hPne, ?_⟩
  intro f _ hfP hfle
  change f.toLinearMap.range ≤ P.toLinearMap.range at hfle
  have hPr : P.toLinearMap.range = Submodule.span ℂ {v} := Submodule.range_starProjection _
  by_cases h0 : f = 0
  · exact Or.inl h0
  · right
    have hex : ∃ x : E, f x ≠ 0 := by
      by_contra h
      push Not at h
      exact h0 (ContinuousLinearMap.ext h)
    obtain ⟨x, hx⟩ := hex
    have hfx_mem : f x ∈ Submodule.span ℂ {v} := hPr ▸ hfle ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfx_mem
    have hc_ne : c ≠ 0 := by
      intro hc0; subst hc0; simp at hc; exact hx hc.symm
    have hv_mem : v ∈ f.toLinearMap.range := by
      refine ⟨c⁻¹ • x, ?_⟩
      change f (c⁻¹ • x) = v
      rw [map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    have hle2 : P.toLinearMap.range ≤ f.toLinearMap.range := by
      rw [hPr]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem
    exact starProjection_eq_of_range_eq hfP hPP (le_antisymm hfle hle2)

lemma p0_minimal_in_univ : IsMinimalProjection Set.univ p0 := by
  apply rankOne_minimal_in_univ
  intro hz
  have hnorm := norm_delta (1 : G)
  rw [hz, norm_zero] at hnorm
  norm_num at hnorm

noncomputable def p : Operator H := amp p0

lemma p_apply (f : H) (x : G) (k : ℕ) :
    p f (x, k) = if x = 1 then f (1, k) else 0 := by
  rw [p, amp_apply, p0_apply]
  change (proj k f 1 • delta 1) x = _
  rw [lp.coeFn_smul, Pi.smul_apply, delta_apply, proj_apply, smul_eq_mul]
  split_ifs <;> simp

lemma p_isStarProjection : IsStarProjection p :=
  amp_isStarProjection_iff.mpr p0_isStarProjection

lemma p_not_mem_R : p ∉ R := by
  intro hpR
  have hp0M : p0 ∈ M := amp_mem_R_iff.mp hpR
  apply M_no_minimal_proj
  refine ⟨p0, hp0M, p0_isStarProjection, p0_ne_zero, ?_⟩
  intro f _ hfP hfle
  exact p0_minimal_in_univ.2.2.2 f trivial hfP hfle

lemma p_RFinite : RFinite R p := by
  refine ⟨p_not_mem_R, p_isStarProjection, 1, fun _ => p, ?_, ?_⟩
  · intro _
    refine ⟨Set.subset_centralizer_centralizer (Or.inr rfl), p_isStarProjection, ?_, ?_⟩
    · intro h0
      exact p0_ne_zero (amp_injective (by rw [amp_zero]; exact h0))
    · intro f hf hfP hfle
      have hE_comm : ∀ m n : ℕ, Emat m n ∈ (R.carrier ∪ {p}).centralizer := by
        intro m n x hx
        rcases hx with hxR | rfl
        · exact ((mem_R_iff.mp hxR).2 m n).symm
        · exact (amp_comm_Emat p0 m n).symm
      have hf_comm : ∀ m n : ℕ, Emat m n * f = f * Emat m n := by
        intro m n
        exact hf (Emat m n) (hE_comm m n)
      set f0 := proj 0 ∘L f ∘L iota 0
      have hf_amp : f = amp f0 := eq_amp_of_comm_Emat hf_comm
      have hf0P : IsStarProjection f0 := amp_isStarProjection_iff.mp (hf_amp ▸ hfP)
      have hf0le : f0.toLinearMap.range ≤ p0.toLinearMap.range :=
        (amp_range_le_iff hf0P p0_isStarProjection).mp (hf_amp ▸ hfle)
      rcases p0_minimal_in_univ.2.2.2 f0 trivial hf0P hf0le with h0 | heq
      · left; rw [hf_amp, h0, amp_zero]
      · right; rw [hf_amp, heq]; rfl
  · simp only [iSup_const]
    have hp_closed : IsClosed (p.toLinearMap.range : Set H) := by
      have hker : p.toLinearMap.range = (1 - p).ker := by
        ext v
        simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
          sub_apply, one_apply_eq_self, sub_eq_zero]
        constructor
        · rintro ⟨x, rfl⟩
          have hpx : p (p x) = p x := by
            simpa [mul_apply_eq_comp] using
              congrArg (fun T : Operator H => T x) p_isStarProjection.isIdempotentElem.eq
          exact hpx.symm
        · intro hv; exact ⟨v, hv.symm⟩
      rw [hker]
      exact (1 - p).isClosed_ker
    exact hp_closed.submodule_topologicalClosure_eq.symm

lemma p_not_finiteDimensional : ¬ FiniteDimensional ℂ ↥(p.toLinearMap.range) := by
  intro hfin
  have hmem : ∀ k : ℕ, delta ((1 : G), k) ∈ p.toLinearMap.range := by
    intro k
    refine ⟨delta (1, k), ?_⟩
    ext ⟨x, m⟩
    change p (delta (1, k)) (x, m) = delta (1, k) (x, m)
    rw [p_apply, delta_apply, delta_apply]
    by_cases hx : x = 1
    · subst hx; simp
    · simp [hx]
  have hlin : LinearIndependent ℂ (fun k : ℕ => (⟨delta ((1 : G), k), hmem k⟩ : p.toLinearMap.range)) := by
    rw [linearIndependent_iff']
    intro s f hsum k hk
    have hval := congrArg (fun u : p.toLinearMap.range => u.1 (1, k)) hsum
    have hzero : (∑ i ∈ s, f i • delta ((1 : G), i)) (1, k) = 0 := by
      simpa [Submodule.coe_sum, Submodule.coe_smul] using hval
    have hcalc : (∑ i ∈ s, f i • delta ((1 : G), i)) (1, k) = f k := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      have h1 : ∀ i ∈ s, (f i • delta ((1 : G), i)) (1, k) = if i = k then f k else 0 := by
        intro i _
        rw [lp.coeFn_smul, Pi.smul_apply, delta_apply, smul_eq_mul]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik, Ne.symm hik]
      rw [Finset.sum_congr rfl h1]
      simp [hk]
    rw [hcalc] at hzero
    exact hzero
  have hfinN : Finite ℕ := hlin.finite
  exact not_finite ℕ

-- Construct unit vector w = sum_n coeff n * delta (seqG n, n)
noncomputable def coeff (n : ℕ) : ℝ := (Real.sqrt 3 / 2) * (1 / 2 : ℝ) ^ n

lemma coeff_pos (n : ℕ) : 0 < coeff n := by
  simp only [coeff]
  positivity

lemma coeff_sq_tsum : ∑' n : ℕ, (coeff n) ^ 2 = 1 := by
  have h1 : ∀ n : ℕ, (coeff n) ^ 2 = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    simp only [coeff]
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  simp_rw [h1]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma memℓp_w : Memℓp (fun p : G × ℕ => if p.1 = seqG p.2 then (coeff p.2 : ℂ) else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hinj : Function.Injective (fun n : ℕ => (seqG n, n)) := fun _ _ h => (Prod.mk.inj h).2
  rw [← hinj.summable_iff]
  · have h1 : ∀ n : ℕ, ‖(if seqG n = seqG n then (coeff n : ℂ) else 0)‖ ^ (2 : ENNReal).toReal =
        (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
      intro n
      rw [if_pos rfl, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (coeff_pos n))]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, coeff]
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    change Summable (fun n : ℕ => ‖(if seqG n = seqG n then (coeff n : ℂ) else 0)‖ ^ (2 : ENNReal).toReal)
    rw [show (fun n : ℕ => ‖(if seqG n = seqG n then (coeff n : ℂ) else 0)‖ ^ (2 : ENNReal).toReal) =
        fun n : ℕ => (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n from funext h1]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  · rintro ⟨x, n⟩ h
    have hne : x ≠ seqG n := fun hx => h ⟨n, by simp [hx]⟩
    change ‖(if x = seqG n then (coeff n : ℂ) else 0)‖ ^ (2 : ENNReal).toReal = 0
    rw [if_neg hne, norm_zero, ENNReal.toReal_ofNat, Real.zero_rpow (by norm_num)]

noncomputable def w : H :=
  ⟨fun p => if p.1 = seqG p.2 then (coeff p.2 : ℂ) else 0, memℓp_w⟩

lemma w_apply (x : G) (n : ℕ) :
    w (x, n) = if x = seqG n then (coeff n : ℂ) else 0 := rfl

lemma norm_w : ‖w‖ = 1 := by
  have hsq : ‖w‖ ^ 2 = 1 := by
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) w
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    rw [h1]
    have hinj : Function.Injective (fun n : ℕ => (seqG n, n)) := fun _ _ h => (Prod.mk.inj h).2
    have hsum_c : Summable (fun n : ℕ => (coeff n) ^ 2) := by
      have h2 : ∀ n : ℕ, (coeff n) ^ 2 = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
        intro n
        simp only [coeff]
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      simp_rw [h2]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hhas : HasSum (fun p : G × ℕ => ‖w p‖ ^ 2) 1 := by
      rw [← hinj.hasSum_iff]
      · have hfn : (fun n : ℕ => ‖w (seqG n, n)‖ ^ 2) = fun n : ℕ => (coeff n) ^ 2 := by
          ext n
          simp [w_apply, Real.norm_of_nonneg (le_of_lt (coeff_pos n))]
        change HasSum (fun n : ℕ => ‖w (seqG n, n)‖ ^ 2) 1
        rw [hfn, ← coeff_sq_tsum]
        exact hsum_c.hasSum
      · rintro ⟨x, n⟩ hne
        have hx : x ≠ seqG n := fun h => hne ⟨n, by simp [h]⟩
        simp [w_apply, hx]
    exact hhas.tsum_eq
  nlinarith [norm_nonneg w]

lemma w_ne_zero : w ≠ 0 := by
  intro h
  have := norm_w
  rw [h, norm_zero] at this
  norm_num at this

noncomputable def q : Operator H :=
  (Submodule.span ℂ {w}).starProjection

lemma q_apply (f : H) : q f = ⟪w, f⟫_ℂ • w := by
  rw [q]
  simpa [norm_w] using Submodule.starProjection_singleton ℂ (v := w) f

lemma q_isStarProjection : IsStarProjection q :=
  isStarProjection_starProjection

lemma q_ne_zero : q ≠ 0 := by
  intro h
  have := congrArg (fun T : Operator H => T w) h
  rw [q_apply, inner_self_eq_norm_sq_to_K, norm_w] at this
  simp at this
  exact w_ne_zero this

lemma q_range : q.toLinearMap.range = Submodule.span ℂ {w} :=
  Submodule.range_starProjection _

lemma q_minimal_in_univ : IsMinimalProjection Set.univ q :=
  rankOne_minimal_in_univ w_ne_zero

lemma q_not_mem_R : q ∉ R := by
  intro hqR
  apply R_isNonTypeIFactor.2.2
  exact ⟨q, hqR, q_isStarProjection, q_ne_zero, fun f _ hfP hfle =>
    q_minimal_in_univ.2.2.2 f trivial hfP hfle⟩

lemma q_RFinite : RFinite R q := by
  refine ⟨q_not_mem_R, q_isStarProjection, 1, fun _ => q, ?_, ?_⟩
  · intro _
    exact ⟨Set.subset_centralizer_centralizer (Or.inr rfl), q_isStarProjection, q_ne_zero,
      fun f _ hfP hfle => q_minimal_in_univ.2.2.2 f trivial hfP hfle⟩
  · simp only [iSup_const]
    have hq_closed : IsClosed (q.toLinearMap.range : Set H) := by
      rw [q_range]
      exact Submodule.closed_of_finiteDimensional _
    exact hq_closed.submodule_topologicalClosure_eq.symm

lemma p_apply_w : p w = 0 := by
  ext ⟨x, n⟩
  rw [p_apply, w_apply]
  split_ifs with h1 h2
  · exfalso; exact seqG_ne_one n h2.symm
  · rfl
  · rfl

lemma p_mul_q : p * q = 0 := by
  apply ContinuousLinearMap.ext; intro f
  rw [mul_apply_eq_comp, q_apply, map_smul, p_apply_w, smul_zero,
    zero_apply]

lemma q_mul_p : q * p = 0 := by
  have := congrArg star p_mul_q
  simpa [star_mul, p_isStarProjection.isSelfAdjoint.star_eq,
    q_isStarProjection.isSelfAdjoint.star_eq] using this

lemma projectionJoin_p_q_eq_add : projectionJoin p q = p + q := by
  have hpqP : IsStarProjection (p + q) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, mul_add, add_mul, add_mul, p_isStarProjection.isIdempotentElem.eq,
        q_isStarProjection.isIdempotentElem.eq, p_mul_q, q_mul_p]
      simp
    · rw [IsSelfAdjoint, star_add, p_isStarProjection.isSelfAdjoint.star_eq,
        q_isStarProjection.isSelfAdjoint.star_eq]
  have hrange : (p + q).toLinearMap.range = p.toLinearMap.range ⊔ q.toLinearMap.range := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        refine ⟨p x, ?_⟩
        simp only [ContinuousLinearMap.coe_coe, add_apply]
        have h1 : p (p x) = p x := by
          simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H => T x) p_isStarProjection.isIdempotentElem.eq
        have h2 : q (p x) = 0 := by
          simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H => T x) q_mul_p
        rw [h1, h2, add_zero]
      · rintro _ ⟨x, rfl⟩
        refine ⟨q x, ?_⟩
        simp only [ContinuousLinearMap.coe_coe, add_apply]
        have h1 : p (q x) = 0 := by
          simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H => T x) p_mul_q
        have h2 : q (q x) = q x := by
          simpa [mul_apply_eq_comp] using congrArg (fun T : Operator H => T x) q_isStarProjection.isIdempotentElem.eq
        rw [h1, h2, zero_add]
  have hclosed : IsClosed ((p.toLinearMap.range ⊔ q.toLinearMap.range : Submodule ℂ H) : Set H) := by
    rw [← hrange]
    have hker : (p + q).toLinearMap.range = (1 - (p + q)).ker := by
      ext v
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
        sub_apply, one_apply_eq_self, sub_eq_zero]
      constructor
      · rintro ⟨x, rfl⟩
        have hpx : (p + q) ((p + q) x) = (p + q) x :=
          congrArg (fun T : Operator H => T x) hpqP.isIdempotentElem.eq
        exact hpx.symm
      · intro hv; exact ⟨v, hv.symm⟩
    rw [hker]
    exact (1 - (p + q)).isClosed_ker
  apply starProjection_eq_of_range_eq isStarProjection_starProjection hpqP
  change (p.toLinearMap.range ⊔ q.toLinearMap.range).topologicalClosure.starProjection.range = _
  rw [Submodule.range_starProjection, hclosed.submodule_topologicalClosure_eq, hrange]

lemma compression_formula (k : ℕ) (x : H) :
    ((p + q) * lamH (seqG k)⁻¹ * (p + q)) x =
      ((coeff k : ℂ) * ⟪w, x⟫_ℂ) • delta ((1 : G), k) := by
  have h1 : p (lamH (seqG k)⁻¹ (p x)) = 0 := by
    ext ⟨g, n⟩
    rw [p_apply]
    split_ifs with hg
    · subst hg
      change p x ((seqG k)⁻¹⁻¹ * 1, n) = 0
      rw [inv_inv, mul_one, p_apply]
      simp [seqG_ne_one k]
    · rfl
  have h2 : p (lamH (seqG k)⁻¹ w) = (coeff k : ℂ) • delta ((1 : G), k) := by
    ext ⟨g, n⟩
    rw [p_apply]
    change (if g = 1 then w ((seqG k)⁻¹⁻¹ * 1, n) else 0) = ((coeff k : ℂ) • delta ((1 : G), k)) (g, n)
    rw [inv_inv, mul_one, w_apply, lp.coeFn_smul, Pi.smul_apply, delta_apply, smul_eq_mul]
    by_cases hg : g = 1
    · subst hg
      by_cases hkn : k = n
      · subst hkn; simp
      · have hne : seqG k ≠ seqG n := fun h => hkn (seqG_injective h)
        simp [hne, Ne.symm hkn]
    · simp [hg]
  have h3 : ⟪w, lamH (seqG k)⁻¹ (p x)⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    have hfun : (fun a : G × ℕ => ⟪w a, lamH (seqG k)⁻¹ (p x) a⟫_ℂ) = fun _ => 0 := by
      funext ⟨g, n⟩
      rw [w_apply]
      split_ifs with hg
      · subst hg
        change ⟪(coeff n : ℂ), p x ((seqG k)⁻¹⁻¹ * seqG n, n)⟫_ℂ = 0
        rw [inv_inv, p_apply]
        have hne : seqG k * seqG n ≠ 1 := by
          intro h
          exact seqG_inv_ne k n (eq_inv_of_mul_eq_one_right h).symm
        simp [hne]
      · simp
    rw [hfun, tsum_zero]
  have h4 : ⟪w, lamH (seqG k)⁻¹ w⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    have hfun : (fun a : G × ℕ => ⟪w a, lamH (seqG k)⁻¹ w a⟫_ℂ) = fun _ => 0 := by
      funext ⟨g, n⟩
      rw [w_apply]
      split_ifs with hg
      · subst hg
        change ⟪(coeff n : ℂ), w ((seqG k)⁻¹⁻¹ * seqG n, n)⟫_ℂ = 0
        rw [inv_inv, w_apply]
        have hne : seqG k * seqG n ≠ seqG n := by
          intro h
          exact seqG_ne_one k (mul_right_cancel (h.trans (one_mul _).symm))
        simp [hne]
      · simp
    rw [hfun, tsum_zero]
  change (p + q) (lamH (seqG k)⁻¹ ((p + q) x)) = _
  simp only [add_apply, map_add]
  rw [h1, q_apply (lamH (seqG k)⁻¹ (p x)), h3, zero_smul, q_apply x, map_smul, map_smul,
    h2, map_smul, q_apply (lamH (seqG k)⁻¹ w), h4, zero_smul, smul_zero]
  rw [zero_add, add_zero, zero_add, smul_smul, mul_comm]

lemma commutant_R_join_trivial :
    ∀ T ∈ (R.carrier ∪ {projectionJoin p q}).centralizer, ∃ c : ℂ, T = c • (1 : Operator H) := by
  intro T hT
  have hTr : projectionJoin p q * T = T * projectionJoin p q := hT _ (Or.inr rfl)
  rw [projectionJoin_p_q_eq_add] at hTr
  have hTlam : ∀ g : G, lamH g * T = T * lamH g := fun g => by
    have hmem : lamH g ∈ R := by
      rw [← amp_lam]
      exact amp_mem_R_iff.mpr (lam_mem_M g)
    exact hT _ (Or.inl hmem)
  let X : ℕ → Operator H := fun k => (p + q) * lamH (seqG k)⁻¹ * (p + q)
  have hTX : ∀ k : ℕ, X k * T = T * X k := fun k => by
    simp only [X, mul_assoc]
    rw [hTr, ← mul_assoc (lamH (seqG k)⁻¹), hTlam, mul_assoc, ← mul_assoc (p + q), hTr, mul_assoc]
  have hTXstar : ∀ k : ℕ, star (X k) * T = T * star (X k) := fun k => by
    have hXstar : star (X k) = (p + q) * lamH (seqG k) * (p + q) := by
      simp only [X, star_mul, star_add, p_isStarProjection.isSelfAdjoint.star_eq,
        q_isStarProjection.isSelfAdjoint.star_eq, ← amp_lam, amp_star, lam_star, inv_inv, mul_assoc]
    rw [hXstar]
    simp only [mul_assoc]
    rw [hTr, ← mul_assoc (lamH (seqG k)), hTlam, mul_assoc, ← mul_assoc (p + q), hTr, mul_assoc]
  -- Compute star (X 0) (delta (1, 0)) = coeff 0 • w
  have hXstar_delta : star (X 0) (delta ((1 : G), 0)) = (coeff 0 : ℂ) • w := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      compression_formula 0 v, inner_smul_left, inner_smul_right, inner_delta_delta]
    simp only [↓reduceIte, mul_one, map_mul, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) ⟪w, v⟫_ℂ = ⟪v, w⟫_ℂ from inner_conj_symm v w]
  -- T commutes with star (X 0) * X 0, which acts on v as (coeff 0)^2 * <w, v> • w
  have hX0_w : X 0 w = (coeff 0 : ℂ) • delta ((1 : G), 0) := by
    rw [compression_formula 0 w, inner_self_eq_norm_sq_to_K, norm_w]
    simp
  have hT_w : T w = ⟪w, T w⟫_ℂ • w := by
    have hcomm := congrArg (fun A : Operator H => A w) (hTX 0)
    have hcomm2 := congrArg (fun v : H => star (X 0) v) hcomm
    have hcomm3 := congrArg (fun A : Operator H => A (X 0 w)) (hTXstar 0)
    have hL : star (X 0) (X 0 (T w)) = ((coeff 0 : ℂ) * (coeff 0 : ℂ) * ⟪w, T w⟫_ℂ) • w := by
      rw [compression_formula 0 (T w), map_smul, hXstar_delta, smul_smul]
      ring_nf
    have hR : T (star (X 0) (X 0 w)) = ((coeff 0 : ℂ) * (coeff 0 : ℂ)) • T w := by
      rw [hX0_w, map_smul, hXstar_delta, smul_smul, map_smul]
    have hEq : star (X 0) (X 0 (T w)) = T (star (X 0) (X 0 w)) := hcomm2.trans hcomm3
    rw [hL, hR] at hEq
    have hc0 : (coeff 0 : ℂ) * (coeff 0 : ℂ) ≠ 0 := by
      have : (coeff 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (coeff_pos 0))
      exact mul_ne_zero this this
    have hEq' : ((coeff 0 : ℂ) * (coeff 0 : ℂ)) • (⟪w, T w⟫_ℂ • w) =
        ((coeff 0 : ℂ) * (coeff 0 : ℂ)) • T w := by
      rw [smul_smul]
      exact hEq
    exact (smul_right_injective H hc0 hEq').symm
  let c : ℂ := ⟪w, T w⟫_ℂ
  have hT_1k : ∀ k : ℕ, T (delta ((1 : G), k)) = c • delta ((1 : G), k) := by
    intro k
    have hcomm : X k (T w) = T (X k w) := congrArg (fun A : Operator H => A w) (hTX k)
    have hXk_w : X k w = (coeff k : ℂ) • delta ((1 : G), k) := by
      rw [compression_formula k w, inner_self_eq_norm_sq_to_K, norm_w]
      simp
    rw [hT_w, map_smul, hXk_w, map_smul, smul_comm] at hcomm
    have hck : (coeff k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (coeff_pos k))
    exact (smul_right_injective H hck hcomm).symm
  refine ⟨c, ?_⟩
  apply ext_of_apply_delta
  rintro ⟨g, k⟩
  have hdgk : delta (g, k) = lamH g (delta (1, k)) := by rw [lamH_delta, mul_one]
  rw [hdgk]
  have hcomm : T (lamH g (delta ((1 : G), k))) = lamH g (T (delta ((1 : G), k))) :=
    congrArg (fun A : Operator H => A (delta ((1 : G), k))) (hTlam g).symm
  rw [hcomm, hT_1k k, map_smul]
  simp

lemma join_not_RFinite : ¬ RFinite R (projectionJoin p q) := by
  rintro ⟨_, _, n, e, he_min, hrange⟩
  have hbicomm : (R.carrier ∪ {projectionJoin p q}).centralizer.centralizer = Set.univ := by
    ext A
    simp only [Set.mem_univ, iff_true]
    intro T hT
    obtain ⟨c, rfl⟩ := commutant_R_join_trivial T hT
    simp
  have hfin_e : ∀ i : Fin n, FiniteDimensional ℂ ↥((e i).toLinearMap.range) := by
    intro i
    obtain ⟨_, heP, he_ne, he_m⟩ := he_min i
    have hex : ∃ v : H, v ∈ (e i).toLinearMap.range ∧ v ≠ 0 := by
      by_contra h
      push Not at h
      apply he_ne
      apply ContinuousLinearMap.ext; intro x
      exact h (e i x) ⟨x, rfl⟩
    obtain ⟨v, hv_mem, hv_ne⟩ := hex
    let pv : Operator H := (Submodule.span ℂ {v}).starProjection
    have hpv_mem : pv ∈ (R.carrier ∪ {projectionJoin p q}).centralizer.centralizer := by
      rw [hbicomm]; trivial
    have hpvP : IsStarProjection pv := isStarProjection_starProjection
    have hpv_le : pv.toLinearMap.range ≤ (e i).toLinearMap.range := by
      rw [Submodule.range_starProjection]
      exact Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv_mem
    have hpv_ne : pv ≠ 0 := by
      intro h0
      have hv1 : pv v = v :=
        Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton v))
      rw [h0, zero_apply] at hv1
      exact hv_ne hv1.symm
    rcases he_m pv hpv_mem hpvP hpv_le with h0 | heq
    · exact absurd h0 hpv_ne
    · rw [← heq]
      change FiniteDimensional ℂ (pv.range)
      rw [Submodule.range_starProjection]
      exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
  have hfin_sup : FiniteDimensional ℂ ↥(⨆ i : Fin n, (e i).toLinearMap.range) :=
    Submodule.finiteDimensional_iSup (fun i : Fin n => (e i).toLinearMap.range)
  have hclosed_sup : IsClosed ((⨆ i : Fin n, (e i).toLinearMap.range : Submodule ℂ H) : Set H) :=
    Submodule.closed_of_finiteDimensional _
  rw [hclosed_sup.submodule_topologicalClosure_eq] at hrange
  have hfin_join : FiniteDimensional ℂ ↥((projectionJoin p q).toLinearMap.range) := by
    rw [hrange]
    exact hfin_sup
  have hp_le_join : p.toLinearMap.range ≤ (projectionJoin p q).toLinearMap.range := by
    rw [projectionJoin]
    change p.toLinearMap.range ≤ (p.toLinearMap.range ⊔ q.toLinearMap.range).topologicalClosure.starProjection.range
    rw [Submodule.range_starProjection]
    exact le_sup_left.trans (Submodule.le_topologicalClosure _)
  have : FiniteDimensional ℂ ↥(p.toLinearMap.range) :=
    FiniteDimensional.of_injective (Submodule.inclusion hp_le_join) (Submodule.inclusion_injective hp_le_join)
  exact p_not_finiteDimensional this

-- ============================================================================
-- Section 6: Universe lift from Type 0 to Type u
-- ============================================================================

universe u

noncomputable abbrev Hu := L2 (ULift.{u} (G × ℕ))

lemma memℓp_ulift (f : H) : Memℓp (fun a : ULift.{u} (G × ℕ) => f a.down) 2 := by
  have hf : Memℓp f 2 := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf ⊢
  exact (Equiv.ulift.summable_iff).mpr hf

lemma memℓp_ulift_symm (f : Hu.{u}) : Memℓp (fun a : G × ℕ => f (ULift.up a)) 2 := by
  have hf : Memℓp f 2 := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf ⊢
  exact (Equiv.ulift.symm.summable_iff).mpr hf

noncomputable def liftIso : H ≃ₗᵢ[ℂ] Hu.{u} where
  toFun f := ⟨fun a => f a.down, memℓp_ulift f⟩
  invFun f := ⟨fun a => f (ULift.up a), memℓp_ulift_symm f⟩
  left_inv f := by ext a; rfl
  right_inv f := by ext ⟨a⟩; rfl
  map_add' f g := by ext ⟨a⟩; rfl
  map_smul' c f := by ext ⟨a⟩; rfl
  norm_map' f := by
    change ‖(⟨fun a : ULift.{u} (G × ℕ) => f a.down, memℓp_ulift f⟩ : Hu.{u})‖ = ‖f‖
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    exact Equiv.ulift.tsum_eq (fun a => ‖f a‖ ^ (2 : ENNReal).toReal)

noncomputable def conjOp (A : Operator H) : Operator Hu.{u} :=
  liftIso.toLinearIsometry.toContinuousLinearMap ∘L A ∘L liftIso.symm.toLinearIsometry.toContinuousLinearMap

noncomputable def unconjOp (A : Operator Hu.{u}) : Operator H :=
  liftIso.symm.toLinearIsometry.toContinuousLinearMap ∘L A ∘L liftIso.toLinearIsometry.toContinuousLinearMap

lemma unconjOp_conjOp (A : Operator H) : unconjOp (conjOp.{u} A) = A := by
  apply ContinuousLinearMap.ext; intro x
  simp [unconjOp, conjOp]

lemma conjOp_unconjOp (A : Operator Hu.{u}) : conjOp.{u} (unconjOp A) = A := by
  apply ContinuousLinearMap.ext; intro x
  simp [unconjOp, conjOp]

lemma conjOp_injective : Function.Injective (conjOp.{u}) :=
  Function.LeftInverse.injective unconjOp_conjOp

lemma conjOp_zero : conjOp.{u} 0 = 0 := by
  apply ContinuousLinearMap.ext; intro x; simp [conjOp]

lemma conjOp_one : conjOp.{u} 1 = 1 := by
  apply ContinuousLinearMap.ext; intro x; simp [conjOp]

lemma conjOp_add (A B : Operator H) : conjOp.{u} (A + B) = conjOp A + conjOp B := by
  apply ContinuousLinearMap.ext; intro x; simp [conjOp]

lemma conjOp_smul (c : ℂ) (A : Operator H) : conjOp.{u} (c • A) = c • conjOp A := by
  apply ContinuousLinearMap.ext; intro x; simp [conjOp]

lemma conjOp_mul (A B : Operator H) : conjOp.{u} (A * B) = conjOp A * conjOp B := by
  apply ContinuousLinearMap.ext; intro x; simp [conjOp]

lemma conjOp_star (A : Operator H) : conjOp.{u} (star A) = star (conjOp A) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.eq_adjoint_iff _ _ |>.mpr
  intro x y
  change ⟪liftIso (A.adjoint (liftIso.symm x)), y⟫_ℂ = ⟪x, liftIso (A (liftIso.symm y))⟫_ℂ
  conv_lhs => rw [← liftIso.apply_symm_apply y]
  rw [liftIso.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
  conv_rhs => rw [← liftIso.apply_symm_apply x]
  rw [liftIso.inner_map_map]

lemma conjOp_isStarProjection_iff (A : Operator H) :
    IsStarProjection (conjOp.{u} A) ↔ IsStarProjection A := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨conjOp_injective (by rw [conjOp_mul]; exact h1.eq),
      conjOp_injective (by rw [conjOp_star]; exact h2.star_eq)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by change conjOp A * conjOp A = conjOp A; rw [← conjOp_mul, h1.eq],
      by change star (conjOp A) = conjOp A; rw [← conjOp_star, h2.star_eq]⟩

lemma conjOp_centralizer (S : Set (Operator H)) :
    (conjOp.{u} '' S).centralizer = conjOp.{u} '' S.centralizer := by
  ext B
  constructor
  · intro hB
    refine ⟨unconjOp B, ?_, conjOp_unconjOp B⟩
    intro A hA
    have h1 := hB (conjOp A) ⟨A, hA, rfl⟩
    apply conjOp_injective
    rw [conjOp_mul, conjOp_mul, conjOp_unconjOp]
    exact h1
  · rintro ⟨A, hA, rfl⟩ C ⟨D, hD, rfl⟩
    rw [← conjOp_mul, ← conjOp_mul, hA D hD]

noncomputable def Ru : VonNeumannAlgebra Hu.{u} where
  carrier := conjOp.{u} '' R.carrier
  mul_mem' := by rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩; exact ⟨A * B, R.mul_mem' hA hB, conjOp_mul A B⟩
  one_mem' := ⟨1, R.one_mem', conjOp_one⟩
  add_mem' := by rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩; exact ⟨A + B, R.add_mem' hA hB, conjOp_add A B⟩
  zero_mem' := ⟨0, R.zero_mem', conjOp_zero⟩
  algebraMap_mem' c := ⟨c • 1, by simpa [Algebra.algebraMap_eq_smul_one] using R.toStarSubalgebra.algebraMap_mem' c,
    by rw [conjOp_smul, conjOp_one, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by rintro _ ⟨A, hA, rfl⟩; exact ⟨star A, R.star_mem' hA, conjOp_star A⟩
  centralizer_centralizer' := by
    rw [conjOp_centralizer, conjOp_centralizer, R.centralizer_centralizer']

lemma conjOp_range (A : Operator H) :
    (conjOp.{u} A).toLinearMap.range = A.toLinearMap.range.map liftIso.toLinearEquiv.toLinearMap := by
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_map]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨A (liftIso.symm x), ⟨liftIso.symm x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨liftIso x, by simp [conjOp]⟩

lemma conjOp_minimal_iff (S : Set (Operator H)) (e : Operator H) :
    IsMinimalProjection (conjOp.{u} '' S) (conjOp.{u} e) ↔ IsMinimalProjection S e := by
  have hrange_le : ∀ f g : Operator H,
      (conjOp.{u} f).toLinearMap.range ≤ (conjOp.{u} g).toLinearMap.range ↔
        f.toLinearMap.range ≤ g.toLinearMap.range := by
    intro f g
    rw [conjOp_range, conjOp_range]
    exact Submodule.map_le_map_iff_of_injective liftIso.injective _ _
  constructor
  · rintro ⟨⟨e', he', heq⟩, heP, hene, hmin⟩
    have h1 : e' = e := conjOp_injective heq
    subst e'
    refine ⟨he', (conjOp_isStarProjection_iff e).mp heP,
      fun h0 => hene (by rw [h0, conjOp_zero]), ?_⟩
    intro f hf hfP hfle
    rcases hmin (conjOp f) ⟨f, hf, rfl⟩ ((conjOp_isStarProjection_iff f).mpr hfP)
      ((hrange_le f e).mpr hfle) with h0 | hfe
    · left; exact conjOp_injective (by rw [h0, conjOp_zero])
    · right; exact conjOp_injective hfe
  · rintro ⟨he, heP, hene, hmin⟩
    refine ⟨⟨e, he, rfl⟩, (conjOp_isStarProjection_iff e).mpr heP,
      fun h0 => hene (conjOp_injective (by rw [h0, conjOp_zero])), ?_⟩
    rintro F ⟨f, hf, rfl⟩ hfP hfle
    rcases hmin f hf ((conjOp_isStarProjection_iff f).mp hfP) ((hrange_le f e).mp hfle) with rfl | rfl
    · left; exact conjOp_zero
    · right; rfl

lemma conjOp_RFinite_iff (A : Operator H) :
    RFinite Ru.{u} (conjOp.{u} A) ↔ RFinite R A := by
  have hunion : Ru.{u}.carrier ∪ {conjOp.{u} A} = conjOp.{u} '' (R.carrier ∪ {A}) := by
    change (conjOp.{u} '' R.carrier) ∪ {conjOp.{u} A} = _
    rw [Set.image_union, Set.image_singleton]
  have hbicomm : (Ru.{u}.carrier ∪ {conjOp.{u} A}).centralizer.centralizer =
      conjOp.{u} '' (R.carrier ∪ {A}).centralizer.centralizer := by
    rw [hunion, conjOp_centralizer, conjOp_centralizer]
  have hmem_Ru : conjOp.{u} A ∈ Ru.{u} ↔ A ∈ R := by
    change conjOp.{u} A ∈ conjOp.{u} '' R.carrier ↔ A ∈ R.carrier
    exact conjOp_injective.mem_set_image
  have hcl_map : ∀ U : Submodule ℂ H,
      (U.map liftIso.{u}.toLinearEquiv.toLinearMap).topologicalClosure =
        U.topologicalClosure.map liftIso.{u}.toLinearEquiv.toLinearMap := by
    intro U
    ext y
    exact (congrArg (y ∈ ·) (liftIso.toHomeomorph.image_closure (U : Set H)).symm).to_iff
  constructor
  · rintro ⟨hnot, hP, n, E, hEmin, hrange⟩
    refine ⟨fun h => hnot (hmem_Ru.mpr h), (conjOp_isStarProjection_iff A).mp hP,
      n, fun i => unconjOp (E i), ?_, ?_⟩
    · intro i
      have hi := hEmin i
      rw [hbicomm, ← conjOp_unconjOp (E i)] at hi
      exact (conjOp_minimal_iff _ _).mp hi
    · rw [conjOp_range] at hrange
      have hsup : (⨆ i : Fin n, (E i).toLinearMap.range) =
          (⨆ i : Fin n, (unconjOp (E i)).toLinearMap.range).map liftIso.toLinearEquiv.toLinearMap := by
        rw [Submodule.map_iSup]
        refine iSup_congr fun i => ?_
        rw [← conjOp_range, conjOp_unconjOp]
      rw [hsup, hcl_map] at hrange
      exact Submodule.map_injective_of_injective liftIso.injective hrange
  · rintro ⟨hnot, hP, n, e, hemin, hrange⟩
    refine ⟨fun h => hnot (hmem_Ru.mp h), (conjOp_isStarProjection_iff A).mpr hP,
      n, fun i => conjOp (e i), ?_, ?_⟩
    · intro i
      rw [hbicomm]
      exact (conjOp_minimal_iff _ _).mpr (hemin i)
    · rw [conjOp_range, hrange, ← hcl_map, Submodule.map_iSup]
      congr 1
      exact iSup_congr fun i => (conjOp_range (e i)).symm

lemma conjOp_projectionJoin (A B : Operator H) :
    projectionJoin (conjOp.{u} A) (conjOp.{u} B) = conjOp.{u} (projectionJoin A B) := by
  have hcl_map : ∀ U : Submodule ℂ H,
      (U.map liftIso.{u}.toLinearEquiv.toLinearMap).topologicalClosure =
        U.topologicalClosure.map liftIso.{u}.toLinearEquiv.toLinearMap := by
    intro U
    ext y
    exact (congrArg (y ∈ ·) (liftIso.toHomeomorph.image_closure (U : Set H)).symm).to_iff
  apply starProjection_eq_of_range_eq isStarProjection_starProjection
    ((conjOp_isStarProjection_iff _).mpr isStarProjection_starProjection)
  have hL : (projectionJoin (conjOp.{u} A) (conjOp.{u} B)).toLinearMap.range =
      ((conjOp.{u} A).toLinearMap.range ⊔ (conjOp.{u} B).toLinearMap.range).topologicalClosure :=
    Submodule.range_starProjection _
  have hR : (conjOp.{u} (projectionJoin A B)).toLinearMap.range =
      ((A.toLinearMap.range ⊔ B.toLinearMap.range).topologicalClosure).map liftIso.toLinearEquiv.toLinearMap := by
    rw [conjOp_range]
    congr 1
    exact Submodule.range_starProjection _
  have hmid : ((conjOp.{u} A).toLinearMap.range ⊔ (conjOp.{u} B).toLinearMap.range).topologicalClosure =
      ((A.toLinearMap.range ⊔ B.toLinearMap.range).topologicalClosure).map liftIso.toLinearEquiv.toLinearMap := by
    rw [conjOp_range, conjOp_range, ← Submodule.map_sup, hcl_map]
  exact hL.trans (hmid.trans hR.symm)

lemma Ru_isNonTypeIFactor : IsNonTypeIFactor Ru.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    exact R_isNonTypeIFactor.1 (conjOp_injective (by rw [conjOp_one, conjOp_zero]; exact h0))
  · rintro A ⟨hAR, hAR'⟩
    have hR' : Ru.{u}.carrier.centralizer = conjOp.{u} '' R.carrier.centralizer :=
      conjOp_centralizer R.carrier
    obtain ⟨a, haR, rfl⟩ := hAR
    rw [hR'] at hAR'
    obtain ⟨a', haR', heq⟩ := hAR'
    have h1 : a' = a := conjOp_injective heq
    subst a'
    obtain ⟨c, hc⟩ := R_isNonTypeIFactor.2.1 a ⟨haR, haR'⟩
    exact ⟨c, by rw [hc, conjOp_smul, conjOp_one]⟩
  · rintro ⟨E, hE⟩
    have hE' := hE
    rw [← conjOp_unconjOp E] at hE'
    exact R_isNonTypeIFactor.2.2 ⟨unconjOp E, (conjOp_minimal_iff R.carrier (unconjOp E)).mp hE'⟩

lemma conjOp_p_not_finiteDimensional :
    ¬ FiniteDimensional ℂ ↥((conjOp.{u} p).toLinearMap.range) := by
  intro hfin
  rw [conjOp_range] at hfin
  have heq : ↥(p.toLinearMap.range) ≃ₗ[ℂ] ↥(p.toLinearMap.range.map liftIso.{u}.toLinearEquiv.toLinearMap) :=
    LinearEquiv.ofInjective (liftIso.toLinearEquiv.toLinearMap.domRestrict _)
      (fun x y h => Subtype.ext (liftIso.injective h)) |>.trans
      (LinearEquiv.ofEq _ _ (by ext y; simp [LinearMap.mem_range]))
  exact p_not_finiteDimensional (Module.Finite.equiv heq.symm)

end OMA.P_mo_302201

theorem OMA.solution : type_of% @OMA.S_mo_302201.main := by
  refine ⟨OMA.P_mo_302201.Hu, inferInstance, inferInstance, inferInstance,
    OMA.P_mo_302201.Ru, OMA.P_mo_302201.conjOp OMA.P_mo_302201.p,
    OMA.P_mo_302201.conjOp OMA.P_mo_302201.q,
    OMA.P_mo_302201.Ru_isNonTypeIFactor,
    (OMA.P_mo_302201.conjOp_RFinite_iff _).mpr OMA.P_mo_302201.p_RFinite,
    (OMA.P_mo_302201.conjOp_RFinite_iff _).mpr OMA.P_mo_302201.q_RFinite,
    fun h => OMA.P_mo_302201.conjOp_p_not_finiteDimensional h.1, ?_⟩
  rw [OMA.P_mo_302201.conjOp_projectionJoin, OMA.P_mo_302201.conjOp_RFinite_iff]
  exact OMA.P_mo_302201.join_not_RFinite
