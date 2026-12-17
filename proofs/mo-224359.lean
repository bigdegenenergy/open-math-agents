import OMAStatements.S_mo_224359
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Tactic

open OMA.S_mo_224359

namespace OMA.P_mo_224359

/-! ### Part 1: Cardinality of the wreath product subgroup -/

def wreathEquiv (m n : ℕ) (hm : 1 ≤ m) :
    wreathSubgroup m n ≃ Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin m)) where
  toFun σ :=
    let j0 : Fin m := ⟨0, hm⟩
    let π : Equiv.Perm (Fin n) :=
      { toFun := fun i => (σ.1 (i, j0)).1
        invFun := fun i => (σ.1⁻¹ (i, j0)).1
        left_inv := fun i => by
          have hinv := (wreathSubgroup m n).inv_mem σ.2
          change (σ.1⁻¹ ((σ.1 (i, j0)).1, j0)).1 = i
          rw [hinv (σ.1 (i, j0)).1 j0 (σ.1 (i, j0)).2]
          exact congrArg Prod.fst (σ.1.symm_apply_apply (i, j0))
        right_inv := fun i => by
          change (σ.1 ((σ.1⁻¹ (i, j0)).1, j0)).1 = i
          rw [σ.2 (σ.1⁻¹ (i, j0)).1 j0 (σ.1⁻¹ (i, j0)).2]
          exact congrArg Prod.fst (σ.1.apply_symm_apply (i, j0)) }
    let τ : Fin n → Equiv.Perm (Fin m) := fun i =>
      { toFun := fun j => (σ.1 (i, j)).2
        invFun := fun j => (σ.1⁻¹ (π i, j)).2
        left_inv := fun j => by
          change (σ.1⁻¹ ((σ.1 (i, j0)).1, (σ.1 (i, j)).2)).2 = j
          rw [σ.2 i j0 j]
          exact congrArg Prod.snd (σ.1.symm_apply_apply (i, j))
        right_inv := fun j => by
          have hinv := (wreathSubgroup m n).inv_mem σ.2
          change (σ.1 (i, (σ.1⁻¹ (π i, j)).2)).2 = j
          have h1 : (σ.1⁻¹ (π i, j)).1 = i := by
            rw [hinv (π i) j j0]
            exact π.left_inv i
          rw [show (i, (σ.1⁻¹ (π i, j)).2) = σ.1⁻¹ (π i, j) from Prod.ext h1.symm rfl]
          exact congrArg Prod.snd (σ.1.apply_symm_apply (π i, j)) }
    (π, τ)
  invFun p :=
    ⟨{ toFun := fun x => (p.1 x.1, p.2 x.1 x.2)
       invFun := fun x => (p.1⁻¹ x.1, (p.2 (p.1⁻¹ x.1))⁻¹ x.2)
       left_inv := fun ⟨i, j⟩ => by simp
       right_inv := fun ⟨i, j⟩ => by simp },
     fun _ _ _ => rfl⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro ⟨i, j⟩
    exact Prod.ext (σ.2 i ⟨0, hm⟩ j) rfl
  right_inv p := by
    rcases p with ⟨π, τ⟩
    refine Prod.ext (Equiv.Perm.ext fun _ => rfl) (funext fun _ => Equiv.Perm.ext fun _ => rfl)

lemma card_wreathSubgroup_inst (m n : ℕ) (inst : Fintype (wreathSubgroup m n)) (hm : 1 ≤ m) :
    @Fintype.card (wreathSubgroup m n) inst = (Nat.factorial m) ^ n * Nat.factorial n := by
  rw [@Fintype.card_congr _ _ inst _ (wreathEquiv m n hm), Fintype.card_prod, Fintype.card_pi,
    Fintype.card_perm, Fintype.card_fin]
  simp [Fintype.card_perm, Fintype.card_fin, mul_comm]

lemma card_wreathSubgroup (m n : ℕ) [inst : Fintype (wreathSubgroup m n)] (hm : 1 ≤ m) :
    Fintype.card (wreathSubgroup m n) = (Nat.factorial m) ^ n * Nat.factorial n :=
  card_wreathSubgroup_inst m n inst hm

/-! ### Part 2: Induced character class invariance and Frobenius reciprocity -/

lemma indChar_conj {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (ψ : G → ℚ) (x g : G) :
    indChar H ψ (x * g * x⁻¹) = indChar H ψ g := by
  classical
  unfold indChar
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun y => ?_
  have h : (x⁻¹ * y)⁻¹ * g * (x⁻¹ * y) = y⁻¹ * (x * g * x⁻¹) * y := by group
  change (if y⁻¹ * (x * g * x⁻¹) * y ∈ H then ψ (y⁻¹ * (x * g * x⁻¹) * y) else 0) =
    if (x⁻¹ * y)⁻¹ * g * (x⁻¹ * y) ∈ H then ψ ((x⁻¹ * y)⁻¹ * g * (x⁻¹ * y)) else 0
  simp only [h]

open Classical in
lemma charInner_indChar {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (ψ χ : G → ℚ)
    (hχ : ∀ x g : G, χ (x * g * x⁻¹) = χ g) :
    charInner G (indChar H ψ) χ =
      ((Fintype.card H : ℚ)⁻¹) * ∑ h : H, ψ h * χ (h : G)⁻¹ := by
  classical
  unfold charInner indChar
  have hlhs : (Fintype.card G : ℚ)⁻¹ * ∑ g : G,
      ((Fintype.card H : ℚ)⁻¹ * ∑ x : G, if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ g⁻¹ =
      ∑ x : G, ∑ g : G, (Fintype.card G : ℚ)⁻¹ *
        ((Fintype.card H : ℚ)⁻¹ * (if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ g⁻¹) := by
    rw [Finset.mul_sum]
    have hstep : ∀ g : G, (Fintype.card G : ℚ)⁻¹ *
        (((Fintype.card H : ℚ)⁻¹ * ∑ x : G,
          if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ g⁻¹) =
        ∑ x : G, (Fintype.card G : ℚ)⁻¹ * ((Fintype.card H : ℚ)⁻¹ *
          (if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ g⁻¹) := fun g => by
      simp only [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
  rw [hlhs]
  have hinner : ∀ x : G,
      ∑ g : G, (Fintype.card G : ℚ)⁻¹ *
        ((Fintype.card H : ℚ)⁻¹ *
          (if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ g⁻¹) =
      (Fintype.card G : ℚ)⁻¹ * (Fintype.card H : ℚ)⁻¹ * ∑ h : H, ψ h * χ (h : G)⁻¹ := by
    intro x
    let e : G ≃ G := (Equiv.mulLeft x).trans (Equiv.mulRight x⁻¹)
    have hsum : (∑ g : G, (Fintype.card G : ℚ)⁻¹ *
        ((Fintype.card H : ℚ)⁻¹ *
          (if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ g⁻¹)) =
        ∑ y : G, (Fintype.card G : ℚ)⁻¹ * (Fintype.card H : ℚ)⁻¹ *
          (if y ∈ H then ψ y * χ y⁻¹ else 0) := by
      refine Fintype.sum_equiv e.symm _ _ fun g => ?_
      change _ = (Fintype.card G : ℚ)⁻¹ * (Fintype.card H : ℚ)⁻¹ *
        (if e.symm g ∈ H then ψ (e.symm g) * χ (e.symm g)⁻¹ else 0)
      have he : e.symm g = x⁻¹ * g * x := by simp [e, mul_assoc]
      have hginv : (x⁻¹ * g * x)⁻¹ = x⁻¹ * g⁻¹ * x := by group
      have hchi : χ (x⁻¹ * g⁻¹ * x) = χ g⁻¹ := by simpa using hχ x⁻¹ g⁻¹
      rw [he, hginv, hchi]
      split_ifs <;> ring
    rw [hsum, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (h : H) _ => (h : G)) ?_ ?_ ?_ ?_
    · intro h _; simp
    · intro h₁ _ h₂ _ heq; exact Subtype.ext heq
    · intro y hy; exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hG, one_mul]

/-! ### Part 3: Linearity of frobeniusChar -/

lemma frobeniusChar_add {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (χ₁ χ₂ : Equiv.Perm α → ℚ) :
    frobeniusChar k (fun σ => χ₁ σ + χ₂ σ) = frobeniusChar k χ₁ + frobeniusChar k χ₂ := by
  unfold frobeniusChar
  simp_rw [map_add, add_mul, Finset.sum_add_distrib, smul_add]

lemma frobeniusChar_smul {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (χ : Equiv.Perm α → ℚ) (c : ℚ) :
    frobeniusChar k (fun σ => c * χ σ) = c • frobeniusChar k χ := by
  unfold frobeniusChar
  simp_rw [map_mul, mul_assoc, ← Finset.mul_sum, ← MvPolynomial.smul_eq_C_mul]
  rw [smul_comm]

lemma frobeniusChar_sum {α ι : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (s : Finset ι) (f : ι → Equiv.Perm α → ℚ) :
    frobeniusChar k (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, frobeniusChar k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [frobeniusChar]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [frobeniusChar_add, ih]

/-! ### Symmetric polynomial identities via Newton recurrence -/

lemma mul_hsymm_eq_sum (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R] (k : ℕ) :
    (k : MvPolynomial σ R) * MvPolynomial.hsymm σ R k =
      ∑ i ∈ Finset.range k, MvPolynomial.hsymm σ R i * MvPolynomial.psum σ R (k - i) := by
  rcases k with _ | k
  · simp
  · set n := k + 1
    simp_rw [MvPolynomial.hsymm, MvPolynomial.psum, Finset.sum_mul, Finset.mul_sum]
    have hstep : ∀ i ∈ Finset.range n,
        ∑ s : Sym σ i, ∑ x : σ,
          (s.1.map MvPolynomial.X).prod * (MvPolynomial.X x : MvPolynomial σ R) ^ (n - i) =
        ∑ x : σ, ∑ t : Sym σ n,
          if n - i ≤ t.1.count x then (t.1.map MvPolynomial.X).prod else 0 := by
      intro i hi
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun s _ => ⟨s.1 + Multiset.replicate (n - i) x, by
          have hi_lt : i < n := Finset.mem_range.mp hi
          simp [s.2, Nat.add_sub_of_le hi_lt.le]⟩)
        ?_ ?_ ?_ ?_
      · intro s _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp
        rw [Multiset.count_add, Multiset.count_replicate_self]
        exact le_add_self
      · intro s₁ _ s₂ _ h
        apply Subtype.ext
        exact add_right_cancel (congrArg Subtype.val h)
      · intro t ht
        have hcnt : n - i ≤ t.1.count x := (Finset.mem_filter.mp ht).2
        have hrep : Multiset.replicate (n - i) x ≤ t.1 :=
          Multiset.le_count_iff_replicate_le.mp hcnt
        have hi_lt : i < n := Finset.mem_range.mp hi
        refine ⟨⟨t.1 - Multiset.replicate (n - i) x, ?_⟩, Finset.mem_univ _, ?_⟩
        · rw [Multiset.card_sub hrep, t.2, Multiset.card_replicate]
          omega
        · apply Subtype.ext
          exact tsub_add_cancel_of_le hrep
      · intro s _
        rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hswap : ∀ x : σ,
        (∑ i ∈ Finset.range n, ∑ t : Sym σ n,
          if n - i ≤ t.1.count x then (t.1.map MvPolynomial.X).prod else (0 : MvPolynomial σ R)) =
        ∑ t : Sym σ n, ∑ i ∈ Finset.range n,
          if n - i ≤ t.1.count x then (t.1.map MvPolynomial.X).prod else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    have hlhs : (n : MvPolynomial σ R) * ∑ t : Sym σ n, (t.1.map MvPolynomial.X).prod =
        ∑ t : Sym σ n, ∑ x : σ, (t.1.count x : MvPolynomial σ R) * (t.1.map MvPolynomial.X).prod := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have ht : t ∈ Finset.univ.sym n := Finset.mem_sym_iff.mpr (fun _ _ => Finset.mem_univ _)
      have hcnt : ∑ x : σ, t.1.count x = n := Finset.sum_count_of_mem_sym ht
      rw [← Nat.cast_sum, hcnt]
    conv_lhs => rw [← Finset.mul_sum]
    rw [hlhs]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
    have hle : t.1.count x ≤ n := by
      simpa [t.2] using Multiset.count_le_card x t.1
    have hflt : (Finset.range n).filter (fun i => n - i ≤ t.1.count x) =
        Finset.Ico (n - t.1.count x) n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hflt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    congr 2
    omega

lemma two_mul_hsymm_two (σ : Type*) [Fintype σ] [DecidableEq σ] :
    (2 : MvPolynomial σ ℚ) * MvPolynomial.hsymm σ ℚ 2 =
      MvPolynomial.psum σ ℚ 1 ^ 2 + MvPolynomial.psum σ ℚ 2 := by
  have h := mul_hsymm_eq_sum σ ℚ 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, Nat.reduceSub,
    MvPolynomial.hsymm_zero, MvPolynomial.hsymm_one, one_mul] at h
  rw [← MvPolynomial.psum_one] at h
  rw [h]
  ring

lemma hsymm_fin4_one :
    MvPolynomial.hsymm (Fin 4) ℚ 1 = MvPolynomial.psum (Fin 4) ℚ 1 := by
  simp [MvPolynomial.hsymm_one, MvPolynomial.psum_one]

lemma hsymm_fin4_two :
    MvPolynomial.hsymm (Fin 4) ℚ 2 =
      ((1 / 2 : ℚ) • (MvPolynomial.psum (Fin 4) ℚ 1 ^ 2 + MvPolynomial.psum (Fin 4) ℚ 2)) := by
  have h := two_mul_hsymm_two (Fin 4)
  have h2' := congrArg ((MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial (Fin 4) ℚ) * ·) h
  rw [← mul_assoc, ← map_ofNat (MvPolynomial.C (σ := Fin 4)) 2, ← map_mul] at h2'
  have h12 : (1 / 2 : ℚ) * 2 = 1 := by norm_num
  rw [h12, map_one, one_mul, ← MvPolynomial.smul_eq_C_mul] at h2'
  exact h2'

lemma hsymm_fin4_three :
    MvPolynomial.hsymm (Fin 4) ℚ 3 =
      (1 / 6 : ℚ) • (MvPolynomial.psum (Fin 4) ℚ 1 ^ 3 +
        3 * MvPolynomial.psum (Fin 4) ℚ 1 * MvPolynomial.psum (Fin 4) ℚ 2 +
        2 * MvPolynomial.psum (Fin 4) ℚ 3) := by
  have h := mul_hsymm_eq_sum (Fin 4) ℚ 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_ofNat, Nat.sub_zero, Nat.reduceSub, MvPolynomial.hsymm_zero, one_mul,
    hsymm_fin4_one, hsymm_fin4_two, MvPolynomial.smul_eq_C_mul] at h
  have h6 : (6 : MvPolynomial (Fin 4) ℚ) * MvPolynomial.hsymm (Fin 4) ℚ 3 =
      MvPolynomial.psum (Fin 4) ℚ 1 ^ 3 +
        3 * MvPolynomial.psum (Fin 4) ℚ 1 * MvPolynomial.psum (Fin 4) ℚ 2 +
        2 * MvPolynomial.psum (Fin 4) ℚ 3 := by
    have hc2 : (2 : MvPolynomial (Fin 4) ℚ) * MvPolynomial.C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin 4)) 2, ← map_mul]
      norm_num
    linear_combination 2 * h +
      (MvPolynomial.psum (Fin 4) ℚ 1 ^ 2 + MvPolynomial.psum (Fin 4) ℚ 2) *
        MvPolynomial.psum (Fin 4) ℚ 1 * hc2
  have h6' := congrArg ((MvPolynomial.C (1 / 6 : ℚ) : MvPolynomial (Fin 4) ℚ) * ·) h6
  rw [← mul_assoc, ← map_ofNat (MvPolynomial.C (σ := Fin 4)) 6, ← map_mul] at h6'
  have h16 : (1 / 6 : ℚ) * 6 = 1 := by norm_num
  rw [h16, map_one, one_mul, ← MvPolynomial.smul_eq_C_mul] at h6'
  exact h6'

lemma hsymm_fin4_four :
    MvPolynomial.hsymm (Fin 4) ℚ 4 =
      (1 / 24 : ℚ) • (MvPolynomial.psum (Fin 4) ℚ 1 ^ 4 +
        6 * MvPolynomial.psum (Fin 4) ℚ 1 ^ 2 * MvPolynomial.psum (Fin 4) ℚ 2 +
        3 * MvPolynomial.psum (Fin 4) ℚ 2 ^ 2 +
        8 * MvPolynomial.psum (Fin 4) ℚ 1 * MvPolynomial.psum (Fin 4) ℚ 3 +
        6 * MvPolynomial.psum (Fin 4) ℚ 4) := by
  have h := mul_hsymm_eq_sum (Fin 4) ℚ 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_ofNat, Nat.sub_zero, Nat.reduceSub, MvPolynomial.hsymm_zero, one_mul,
    hsymm_fin4_one, hsymm_fin4_two, hsymm_fin4_three, MvPolynomial.smul_eq_C_mul] at h
  have h24 : (24 : MvPolynomial (Fin 4) ℚ) * MvPolynomial.hsymm (Fin 4) ℚ 4 =
      MvPolynomial.psum (Fin 4) ℚ 1 ^ 4 +
        6 * MvPolynomial.psum (Fin 4) ℚ 1 ^ 2 * MvPolynomial.psum (Fin 4) ℚ 2 +
        3 * MvPolynomial.psum (Fin 4) ℚ 2 ^ 2 +
        8 * MvPolynomial.psum (Fin 4) ℚ 1 * MvPolynomial.psum (Fin 4) ℚ 3 +
        6 * MvPolynomial.psum (Fin 4) ℚ 4 := by
    have hc2 : (2 : MvPolynomial (Fin 4) ℚ) * MvPolynomial.C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin 4)) 2, ← map_mul]; norm_num
    have hc6 : (6 : MvPolynomial (Fin 4) ℚ) * MvPolynomial.C (1 / 6 : ℚ) = 1 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin 4)) 6, ← map_mul]; norm_num
    linear_combination 6 * h +
      3 * (MvPolynomial.psum (Fin 4) ℚ 1 ^ 2 + MvPolynomial.psum (Fin 4) ℚ 2) *
        MvPolynomial.psum (Fin 4) ℚ 2 * hc2 +
      (MvPolynomial.psum (Fin 4) ℚ 1 ^ 3 +
        3 * MvPolynomial.psum (Fin 4) ℚ 1 * MvPolynomial.psum (Fin 4) ℚ 2 +
        2 * MvPolynomial.psum (Fin 4) ℚ 3) * MvPolynomial.psum (Fin 4) ℚ 1 * hc6
  have h24' := congrArg ((MvPolynomial.C (1 / 24 : ℚ) : MvPolynomial (Fin 4) ℚ) * ·) h24
  rw [← mul_assoc, ← map_ofNat (MvPolynomial.C (σ := Fin 4)) 24, ← map_mul] at h24'
  have h124 : (1 / 24 : ℚ) * 24 = 1 := by norm_num
  rw [h124, map_one, one_mul, ← MvPolynomial.smul_eq_C_mul] at h24'
  exact h24'

lemma esymm_fin4_four :
    MvPolynomial.esymm (Fin 4) ℚ 4 =
      (1 / 24 : ℚ) • (MvPolynomial.psum (Fin 4) ℚ 1 ^ 4 -
        6 * MvPolynomial.psum (Fin 4) ℚ 1 ^ 2 * MvPolynomial.psum (Fin 4) ℚ 2 +
        3 * MvPolynomial.psum (Fin 4) ℚ 2 ^ 2 +
        8 * MvPolynomial.psum (Fin 4) ℚ 1 * MvPolynomial.psum (Fin 4) ℚ 3 -
        6 * MvPolynomial.psum (Fin 4) ℚ 4) := by
  have h1 : MvPolynomial.esymm (Fin 4) ℚ 1 = MvPolynomial.psum (Fin 4) ℚ 1 := by
    simp [MvPolynomial.esymm_one, MvPolynomial.psum_one]
  have h2 := MvPolynomial.mul_esymm_eq_sum (Fin 4) ℚ 2
  have h3 := MvPolynomial.mul_esymm_eq_sum (Fin 4) ℚ 3
  have h4 := MvPolynomial.mul_esymm_eq_sum (Fin 4) ℚ 4
  have ha2 : (Finset.antidiagonal 2).filter (fun a => a.1 < 2) = {(0, 2), (1, 1)} := by decide
  have ha3 : (Finset.antidiagonal 3).filter (fun a => a.1 < 3) = {(0, 3), (1, 2), (2, 1)} := by decide
  have ha4 : (Finset.antidiagonal 4).filter (fun a => a.1 < 4) =
      {(0, 4), (1, 3), (2, 2), (3, 1)} := by decide
  rw [ha2, Finset.sum_pair (by decide)] at h2
  rw [ha3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h3
  rw [ha4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h4
  simp [h1] at h2 h3 h4
  norm_num at h2 h3 h4
  have h24 : (24 : MvPolynomial (Fin 4) ℚ) * MvPolynomial.esymm (Fin 4) ℚ 4 =
      MvPolynomial.psum (Fin 4) ℚ 1 ^ 4 -
        6 * MvPolynomial.psum (Fin 4) ℚ 1 ^ 2 * MvPolynomial.psum (Fin 4) ℚ 2 +
        3 * MvPolynomial.psum (Fin 4) ℚ 2 ^ 2 +
        8 * MvPolynomial.psum (Fin 4) ℚ 1 * MvPolynomial.psum (Fin 4) ℚ 3 -
        6 * MvPolynomial.psum (Fin 4) ℚ 4 := by
    rw [MvPolynomial.psum_one]
    linear_combination 6 * h4 + 2 * (∑ i : Fin 4, MvPolynomial.X i) * h3 +
      ((∑ i : Fin 4, MvPolynomial.X i) ^ 2 - 3 * MvPolynomial.psum (Fin 4) ℚ 2) * h2
  have h24' := congrArg ((MvPolynomial.C (1 / 24 : ℚ) : MvPolynomial (Fin 4) ℚ) * ·) h24
  rw [← mul_assoc, ← map_ofNat (MvPolynomial.C (σ := Fin 4)) 24, ← map_mul] at h24'
  have h124 : (1 / 24 : ℚ) * 24 = 1 := by norm_num
  rw [h124, map_one, one_mul, ← MvPolynomial.smul_eq_C_mul] at h24'
  exact h24'

lemma plethysmH2H2_eq_psum :
    plethysmH2H2 =
      (1 / 8 : ℚ) • (MvPolynomial.psum (Fin 4) ℚ 1 ^ 4 +
        2 * MvPolynomial.psum (Fin 4) ℚ 1 ^ 2 * MvPolynomial.psum (Fin 4) ℚ 2 +
        3 * MvPolynomial.psum (Fin 4) ℚ 2 ^ 2 +
        2 * MvPolynomial.psum (Fin 4) ℚ 4) := by
  let f : Sym (Fin 4) 2 → MvPolynomial (Fin 4) ℚ := fun s => (s.1.map MvPolynomial.X).prod
  have hbase := two_mul_hsymm_two (Sym (Fin 4) 2)
  have hmap := congrArg (MvPolynomial.aeval f) hbase
  simp only [map_mul, map_ofNat, map_add, map_pow] at hmap
  have hp1 : MvPolynomial.aeval f (MvPolynomial.psum (Sym (Fin 4) 2) ℚ 1) =
      MvPolynomial.hsymm (Fin 4) ℚ 2 := by
    simp [MvPolynomial.psum, MvPolynomial.hsymm, f]
  have hprod_sq : ∀ m : Multiset (Fin 4),
      ((m.map (MvPolynomial.X (R := ℚ))).prod) ^ 2 =
        (m.map (fun i => (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) ^ 2)).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp [mul_pow, ih]
  have haeval_sq : ∀ m : Multiset (Fin 4),
      MvPolynomial.aeval (fun i : Fin 4 => MvPolynomial.X i ^ 2)
          ((m.map (MvPolynomial.X (R := ℚ))).prod) =
        (m.map (fun i => (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) ^ 2)).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, MvPolynomial.aeval_X, ih]
  have hp2 : MvPolynomial.aeval f (MvPolynomial.psum (Sym (Fin 4) 2) ℚ 2) =
      MvPolynomial.aeval (fun i : Fin 4 => (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) ^ 2)
        (MvPolynomial.hsymm (Fin 4) ℚ 2) := by
    simp only [MvPolynomial.psum, MvPolynomial.hsymm, map_sum, map_pow, f]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.aeval_X, hprod_sq s.1, haeval_sq s.1]
  have hsq := congrArg
    (MvPolynomial.aeval (R := ℚ) (fun i : Fin 4 => (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) ^ 2))
    (two_mul_hsymm_two (Fin 4))
  simp only [map_mul, map_ofNat, map_add, map_pow] at hsq
  have hsq1 : MvPolynomial.aeval (fun i : Fin 4 => (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) ^ 2)
      (MvPolynomial.psum (Fin 4) ℚ 1) = MvPolynomial.psum (Fin 4) ℚ 2 := by
    simp [MvPolynomial.psum]
  have hsq2 : MvPolynomial.aeval (fun i : Fin 4 => (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) ^ 2)
      (MvPolynomial.psum (Fin 4) ℚ 2) = MvPolynomial.psum (Fin 4) ℚ 4 := by
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsq1, hsq2] at hsq
  change (2 : MvPolynomial (Fin 4) ℚ) * plethysmH2H2 = _ at hmap
  rw [hp1, hp2] at hmap
  rw (occs := .pos [1]) [hsymm_fin4_two] at hmap
  rw [MvPolynomial.smul_eq_C_mul] at hmap
  have h8 : (8 : MvPolynomial (Fin 4) ℚ) * plethysmH2H2 =
      MvPolynomial.psum (Fin 4) ℚ 1 ^ 4 +
        2 * MvPolynomial.psum (Fin 4) ℚ 1 ^ 2 * MvPolynomial.psum (Fin 4) ℚ 2 +
        3 * MvPolynomial.psum (Fin 4) ℚ 2 ^ 2 +
        2 * MvPolynomial.psum (Fin 4) ℚ 4 := by
    have hc4 : (4 : MvPolynomial (Fin 4) ℚ) * (MvPolynomial.C (1 / 2 : ℚ)) ^ 2 = 1 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin 4)) 4, ← map_pow, ← map_mul]; norm_num
    linear_combination 4 * hmap + 2 * hsq +
      (MvPolynomial.psum (Fin 4) ℚ 1 ^ 2 + MvPolynomial.psum (Fin 4) ℚ 2) ^ 2 * hc4
  have h8' := congrArg ((MvPolynomial.C (1 / 8 : ℚ) : MvPolynomial (Fin 4) ℚ) * ·) h8
  rw [← mul_assoc, ← map_ofNat (MvPolynomial.C (σ := Fin 4)) 8, ← map_mul] at h8'
  have h18 : (1 / 8 : ℚ) * 8 = 1 := by norm_num
  rw [h18, map_one, one_mul, ← MvPolynomial.smul_eq_C_mul] at h8'
  exact h8'

/-! ### S_4 classification and character table -/

def a0 : Fin 2 × Fin 2 := (0, 0)
def a1 : Fin 2 × Fin 2 := (0, 1)
def a2 : Fin 2 × Fin 2 := (1, 0)
def a3 : Fin 2 × Fin 2 := (1, 1)

def rep4 : Partition4 → Equiv.Perm (Fin 2 × Fin 2)
  | .p1111 => 1
  | .p211 => Equiv.swap a0 a1
  | .p22 => Equiv.swap a0 a1 * Equiv.swap a2 a3
  | .p31 => Equiv.swap a0 a1 * Equiv.swap a1 a2
  | .p4 => Equiv.swap a0 a1 * Equiv.swap a1 a2 * Equiv.swap a2 a3

def fpCount (σ : Equiv.Perm (Fin 2 × Fin 2)) : ℕ :=
  [a0, a1, a2, a3].countP (fun x => decide (σ x = x))

def classify4 (σ : Equiv.Perm (Fin 2 × Fin 2)) : Partition4 :=
  let c1 := fpCount σ
  if c1 = 4 then .p1111
  else if c1 = 2 then .p211
  else if c1 = 1 then .p31
  else if fpCount (σ * σ) = 4 then .p22
  else .p4

def allPerms4 : List (Equiv.Perm (Fin 2 × Fin 2)) :=
  permsOfList [a0, a1, a2, a3]

lemma allPerms4_nodup : allPerms4.Nodup :=
  nodup_permsOfList (by decide)

lemma mem_allPerms4 (σ : Equiv.Perm (Fin 2 × Fin 2)) : σ ∈ allPerms4 :=
  mem_permsOfList_of_mem fun x _ => by fin_cases x <;> simp [a0, a1, a2, a3]

lemma finset_univ_perm4 :
    (Finset.univ : Finset (Equiv.Perm (Fin 2 × Fin 2))) = allPerms4.toFinset := by
  ext σ
  simp [mem_allPerms4]

lemma sum_perm4 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2 × Fin 2) → M) :
    ∑ σ : Equiv.Perm (Fin 2 × Fin 2), f σ = (allPerms4.map f).sum := by
  rw [finset_univ_perm4, List.sum_toFinset _ allPerms4_nodup]

def permEqBool (σ τ : Equiv.Perm (Fin 2 × Fin 2)) : Bool :=
  [a0, a1, a2, a3].all fun x => decide (σ x = τ x)

lemma permEqBool_eq {σ τ : Equiv.Perm (Fin 2 × Fin 2)} : permEqBool σ τ = true ↔ σ = τ := by
  simp only [permEqBool, List.all_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · intro h
    apply Equiv.Perm.ext
    intro x
    fin_cases x
    · exact h a0 (Or.inl rfl)
    · exact h a1 (Or.inr (Or.inl rfl))
    · exact h a2 (Or.inr (Or.inr (Or.inl rfl)))
    · exact h a3 (Or.inr (Or.inr (Or.inr rfl)))
  · rintro rfl x _; rfl

def isConjToRepBool (σ : Equiv.Perm (Fin 2 × Fin 2)) : Bool :=
  allPerms4.any fun c => permEqBool (c * rep4 (classify4 σ) * c⁻¹) σ

lemma allPerms4_conj : allPerms4.all isConjToRepBool = true := by
  decide +kernel

lemma isConj_rep4_classify4 (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    IsConj (rep4 (classify4 σ)) σ := by
  have h := List.all_eq_true.mp allPerms4_conj σ (mem_allPerms4 σ)
  simp only [isConjToRepBool, List.any_eq_true, permEqBool_eq] at h
  obtain ⟨c, _, hc⟩ := h
  exact isConj_iff.mpr ⟨c, hc⟩

lemma card_filter_fin2x2 (p : Fin 2 × Fin 2 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = [a0, a1, a2, a3].countP (fun x => decide (p x)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two,
    a0, a1, a2, a3, List.countP_cons, List.countP_nil]
  split_ifs <;> simp_all

lemma fixedPoints_eq_fpCount (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    fixedPoints σ = (fpCount σ : ℚ) := by
  unfold fixedPoints fpCount
  rw [card_filter_fin2x2]

lemma allPerms4_fp :
    allPerms4.all (fun σ =>
      decide (fpCount σ = fpCount (rep4 (classify4 σ)) ∧
        fpCount (σ * σ) = fpCount (rep4 (classify4 σ) * rep4 (classify4 σ)))) = true := by
  decide +kernel

lemma allPerms4_inv :
    allPerms4.all (fun σ => decide (classify4 σ⁻¹ = classify4 σ)) = true := by
  decide +kernel

lemma classify4_inv (σ : Equiv.Perm (Fin 2 × Fin 2)) : classify4 σ⁻¹ = classify4 σ := by
  have h := List.all_eq_true.mp allPerms4_inv σ (mem_allPerms4 σ)
  simpa using h

lemma sign_rep4_p1111 : Equiv.Perm.sign (rep4 .p1111) = 1 := by
  simp [rep4]

lemma sign_rep4_p211 : Equiv.Perm.sign (rep4 .p211) = -1 := by
  exact Equiv.Perm.sign_swap (by decide)

lemma sign_rep4_p22 : Equiv.Perm.sign (rep4 .p22) = 1 := by
  simp [rep4, Equiv.Perm.sign_swap (by decide : a0 ≠ a1),
    Equiv.Perm.sign_swap (by decide : a2 ≠ a3)]

lemma sign_rep4_p31 : Equiv.Perm.sign (rep4 .p31) = 1 := by
  simp [rep4, Equiv.Perm.sign_swap (by decide : a0 ≠ a1),
    Equiv.Perm.sign_swap (by decide : a1 ≠ a2)]

lemma sign_rep4_p4 : Equiv.Perm.sign (rep4 .p4) = -1 := by
  simp [rep4, Equiv.Perm.sign_swap (by decide : a0 ≠ a1),
    Equiv.Perm.sign_swap (by decide : a1 ≠ a2),
    Equiv.Perm.sign_swap (by decide : a2 ≠ a3)]

lemma cycleType_rep4_p1111 : (rep4 .p1111).cycleType = 0 := by
  simp [rep4]

lemma cycleType_rep4_p211 : (rep4 .p211).cycleType = {2} := by
  rw [← Equiv.Perm.isSwap_iff_cycleType]
  exact ⟨a0, a1, by decide, rfl⟩

lemma cycleType_rep4_p22 : (rep4 .p22).cycleType = {2, 2} := by
  have hd : Equiv.Perm.Disjoint (Equiv.swap a0 a1) (Equiv.swap a2 a3) := by
    intro x
    fin_cases x <;> decide
  rw [rep4, hd.cycleType_mul]
  have hs1 : (Equiv.swap a0 a1).cycleType = {2} :=
    Equiv.Perm.isSwap_iff_cycleType.mp ⟨a0, a1, by decide, rfl⟩
  have hs2 : (Equiv.swap a2 a3).cycleType = {2} :=
    Equiv.Perm.isSwap_iff_cycleType.mp ⟨a2, a3, by decide, rfl⟩
  rw [hs1, hs2]
  rfl

lemma isCycle_rep4_p31 : (rep4 .p31).IsCycle := by
  refine ⟨a0, by decide, fun y hy => ?_⟩
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exfalso; apply hy; decide

lemma cycleType_rep4_p31 : (rep4 .p31).cycleType = {3} := by
  rw [isCycle_rep4_p31.cycleType]
  have hcard : (rep4 .p31).support.card = 3 := by
    have hs : (rep4 .p31).support = {a0, a1, a2} := by
      ext y
      fin_cases y <;> simp [rep4, a0, a1, a2] <;> decide
    rw [hs]
    decide
  rw [hcard]

lemma isCycle_rep4_p4 : (rep4 .p4).IsCycle := by
  refine ⟨a0, by decide, fun y hy => ?_⟩
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩

lemma cycleType_rep4_p4 : (rep4 .p4).cycleType = {4} := by
  rw [isCycle_rep4_p4.cycleType]
  have hcard : (rep4 .p4).support.card = 4 := by
    have hs : (rep4 .p4).support = Finset.univ := by
      ext y
      fin_cases y <;> simp [rep4, a0, a1, a2] <;> decide
    rw [hs]
    decide
  rw [hcard]

lemma psumPart_rep4 (c : Partition4) :
    MvPolynomial.psumPart (Fin 4) ℚ (rep4 c).partition =
      match c with
      | .p4 => MvPolynomial.psum (Fin 4) ℚ 4
      | .p31 => MvPolynomial.psum (Fin 4) ℚ 3 * MvPolynomial.psum (Fin 4) ℚ 1
      | .p22 => MvPolynomial.psum (Fin 4) ℚ 2 ^ 2
      | .p211 => MvPolynomial.psum (Fin 4) ℚ 2 * MvPolynomial.psum (Fin 4) ℚ 1 ^ 2
      | .p1111 => MvPolynomial.psum (Fin 4) ℚ 1 ^ 4 := by
  have hsup : ∀ σ : Equiv.Perm (Fin 2 × Fin 2), σ.support.card = σ.cycleType.sum := fun σ => by
    rw [Equiv.Perm.sum_cycleType]
  have hcard : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
  unfold MvPolynomial.psumPart
  rw [Equiv.Perm.parts_partition, hcard, hsup]
  cases c
  · simp [cycleType_rep4_p4]
  · simp [cycleType_rep4_p31, mul_comm]
  · simp [cycleType_rep4_p22, sq]
  · simp [cycleType_rep4_p211]; ring
  · simp [cycleType_rep4_p1111]; ring

def charVal4 (ν c : Partition4) : ℚ :=
  match ν, c with
  | .p4, _ => 1
  | .p31, .p4 => -1
  | .p31, .p31 => 0
  | .p31, .p22 => -1
  | .p31, .p211 => 1
  | .p31, .p1111 => 3
  | .p22, .p4 => 0
  | .p22, .p31 => -1
  | .p22, .p22 => 2
  | .p22, .p211 => 0
  | .p22, .p1111 => 2
  | .p211, .p4 => 1
  | .p211, .p31 => 0
  | .p211, .p22 => -1
  | .p211, .p211 => -1
  | .p211, .p1111 => 3
  | .p1111, .p4 => -1
  | .p1111, .p31 => 1
  | .p1111, .p22 => 1
  | .p1111, .p211 => -1
  | .p1111, .p1111 => 1

lemma irredChar4_eq_charVal4 (ν : Partition4) (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    irredChar4 ν σ = charVal4 ν (classify4 σ) := by
  have hfp := List.all_eq_true.mp allPerms4_fp σ (mem_allPerms4 σ)
  simp only [decide_eq_true_eq] at hfp
  obtain ⟨hfp1, hfp2⟩ := hfp
  have hconj := isConj_rep4_classify4 σ
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign (rep4 (classify4 σ)) := by
    conv_lhs => rw [← hu]
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have h1 : fixedPoints σ = (fpCount (rep4 (classify4 σ)) : ℚ) := by
    rw [fixedPoints_eq_fpCount, hfp1]
  have h2 : fixedPoints (σ * σ) = (fpCount (rep4 (classify4 σ) * rep4 (classify4 σ)) : ℚ) := by
    rw [fixedPoints_eq_fpCount, hfp2]
  have hfp_p4 : fpCount (rep4 .p4) = 0 := by decide
  have hfp_p31 : fpCount (rep4 .p31) = 1 := by decide
  have hfp_p22 : fpCount (rep4 .p22) = 0 := by decide
  have hfp_p211 : fpCount (rep4 .p211) = 2 := by decide
  have hfp_p1111 : fpCount (rep4 .p1111) = 4 := by decide
  have hfp2_p4 : fpCount (rep4 .p4 * rep4 .p4) = 0 := by decide
  have hfp2_p31 : fpCount (rep4 .p31 * rep4 .p31) = 1 := by decide
  have hfp2_p22 : fpCount (rep4 .p22 * rep4 .p22) = 4 := by decide
  have hfp2_p211 : fpCount (rep4 .p211 * rep4 .p211) = 4 := by decide
  have hfp2_p1111 : fpCount (rep4 .p1111 * rep4 .p1111) = 4 := by decide
  cases ν <;> cases h : classify4 σ <;>
    simp only [irredChar4, h1, h2, hsign, h, sign_rep4_p4, sign_rep4_p31, sign_rep4_p22,
      sign_rep4_p211, sign_rep4_p1111, hfp_p4, hfp_p31, hfp_p22, hfp_p211, hfp_p1111,
      hfp2_p4, hfp2_p31, hfp2_p22, hfp2_p211, hfp2_p1111, charVal4] <;>
    norm_num

lemma list_sum_classify4 {M : Type*} [AddCommMonoid M] (l : List (Equiv.Perm (Fin 2 × Fin 2)))
    (g : Partition4 → M) :
    (l.map (fun σ => g (classify4 σ))).sum =
      (l.countP (fun σ => decide (classify4 σ = .p4))) • g .p4 +
      (l.countP (fun σ => decide (classify4 σ = .p31))) • g .p31 +
      (l.countP (fun σ => decide (classify4 σ = .p22))) • g .p22 +
      (l.countP (fun σ => decide (classify4 σ = .p211))) • g .p211 +
      (l.countP (fun σ => decide (classify4 σ = .p1111))) • g .p1111 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases h : classify4 a <;> simp [add_nsmul] <;> abel

lemma sum_perm4_classify {M : Type*} [AddCommMonoid M] (g : Partition4 → M) :
    ∑ σ : Equiv.Perm (Fin 2 × Fin 2), g (classify4 σ) =
      6 • g .p4 + 8 • g .p31 + 3 • g .p22 + 6 • g .p211 + 1 • g .p1111 := by
  rw [sum_perm4, list_sum_classify4]
  have hc4 : allPerms4.countP (fun σ => decide (classify4 σ = .p4)) = 6 := by decide +kernel
  have hc31 : allPerms4.countP (fun σ => decide (classify4 σ = .p31)) = 8 := by decide +kernel
  have hc22 : allPerms4.countP (fun σ => decide (classify4 σ = .p22)) = 3 := by decide +kernel
  have hc211 : allPerms4.countP (fun σ => decide (classify4 σ = .p211)) = 6 := by decide +kernel
  have hc1111 : allPerms4.countP (fun σ => decide (classify4 σ = .p1111)) = 1 := by decide +kernel
  rw [hc4, hc31, hc22, hc211, hc1111]

def inWreath22Bool (σ : Equiv.Perm (Fin 2 × Fin 2)) : Bool :=
  decide ((σ (0, 0)).1 = (σ (0, 1)).1 ∧ (σ (1, 0)).1 = (σ (1, 1)).1)

lemma inWreath22Bool_iff (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    inWreath22Bool σ = true ↔ σ ∈ wreathSubgroup 2 2 := by
  simp only [inWreath22Bool, decide_eq_true_eq]
  change ((σ (0, 0)).1 = (σ (0, 1)).1 ∧ (σ (1, 0)).1 = (σ (1, 1)).1) ↔
    ∀ (i : Fin 2) (j₁ j₂ : Fin 2), (σ (i, j₁)).1 = (σ (i, j₂)).1
  constructor
  · rintro ⟨h0, h1⟩ i j₁ j₂
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  · intro h
    exact ⟨h 0 0 1, h 1 0 1⟩

lemma list_sum_filter {α M : Type*} [AddCommMonoid M] (l : List α) (b : α → Bool) (f : α → M) :
    (l.map (fun x => if b x = true then f x else 0)).sum = ((l.filter b).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : b a = true
    · simp [h, List.filter_cons_of_pos, ih]
    · simp [h, List.filter_cons_of_neg, ih]

lemma sum_wreath22_classify {M : Type*} [AddCommMonoid M]
    [DecidablePred (· ∈ wreathSubgroup 2 2)] (g : Partition4 → M) :
    ∑ σ : Equiv.Perm (Fin 2 × Fin 2), (if σ ∈ wreathSubgroup 2 2 then g (classify4 σ) else 0) =
      2 • g .p4 + 0 • g .p31 + 3 • g .p22 + 2 • g .p211 + 1 • g .p1111 := by
  have hite : (∑ σ : Equiv.Perm (Fin 2 × Fin 2),
      if σ ∈ wreathSubgroup 2 2 then g (classify4 σ) else 0) =
      ∑ σ : Equiv.Perm (Fin 2 × Fin 2),
      if inWreath22Bool σ = true then g (classify4 σ) else 0 := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [inWreath22Bool_iff]
  rw [hite, sum_perm4, list_sum_filter, list_sum_classify4]
  have hw4 : (allPerms4.filter inWreath22Bool).countP
      (fun σ => decide (classify4 σ = .p4)) = 2 := by decide +kernel
  have hw31 : (allPerms4.filter inWreath22Bool).countP
      (fun σ => decide (classify4 σ = .p31)) = 0 := by decide +kernel
  have hw22 : (allPerms4.filter inWreath22Bool).countP
      (fun σ => decide (classify4 σ = .p22)) = 3 := by decide +kernel
  have hw211 : (allPerms4.filter inWreath22Bool).countP
      (fun σ => decide (classify4 σ = .p211)) = 2 := by decide +kernel
  have hw1111 : (allPerms4.filter inWreath22Bool).countP
      (fun σ => decide (classify4 σ = .p1111)) = 1 := by decide +kernel
  rw [hw4, hw31, hw22, hw211, hw1111]

/-! ### Part 4, 5, 6, 7 -/

lemma charInner_irredChar4 (ν₁ ν₂ : Partition4) :
    charInner (Equiv.Perm (Fin 2 × Fin 2)) (irredChar4 ν₁) (irredChar4 ν₂) =
      if ν₁ = ν₂ then 1 else 0 := by
  unfold charInner
  have hcard : Fintype.card (Equiv.Perm (Fin 2 × Fin 2)) = 24 := by
    rw [Fintype.card_perm]
    decide
  rw [hcard]
  have hsum : (∑ σ : Equiv.Perm (Fin 2 × Fin 2), irredChar4 ν₁ σ * irredChar4 ν₂ σ⁻¹) =
      ∑ σ : Equiv.Perm (Fin 2 × Fin 2), charVal4 ν₁ (classify4 σ) * charVal4 ν₂ (classify4 σ) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [irredChar4_eq_charVal4, irredChar4_eq_charVal4, classify4_inv]
  rw [hsum, sum_perm4_classify (fun c => charVal4 ν₁ c * charVal4 ν₂ c)]
  cases ν₁ <;> cases ν₂ <;> simp [charVal4] <;> norm_num

lemma frobeniusChar_irredChar4 (ν : Partition4) :
    frobeniusChar 4 (irredChar4 ν) = schur4 ν := by
  unfold frobeniusChar
  have hcard : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
  have hfac : (Nat.factorial (Fintype.card (Fin 2 × Fin 2)) : ℚ) = 24 := by
    rw [hcard]; norm_num
  rw [hfac]
  have hsum : (∑ σ : Equiv.Perm (Fin 2 × Fin 2),
      MvPolynomial.C (irredChar4 ν σ) * MvPolynomial.psumPart (Fin 4) ℚ σ.partition) =
      ∑ σ : Equiv.Perm (Fin 2 × Fin 2),
        MvPolynomial.C (charVal4 ν (classify4 σ)) *
          MvPolynomial.psumPart (Fin 4) ℚ (rep4 (classify4 σ)).partition := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [irredChar4_eq_charVal4, Equiv.Perm.partition_eq_of_isConj.mp (isConj_rep4_classify4 σ).symm]
  rw [hsum, sum_perm4_classify (fun c =>
    MvPolynomial.C (charVal4 ν c) * MvPolynomial.psumPart (Fin 4) ℚ (rep4 c).partition)]
  simp only [psumPart_rep4, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  have hinv : (MvPolynomial.C ((24 : ℚ)⁻¹) : MvPolynomial (Fin 4) ℚ) =
      MvPolynomial.C (1 / 24 : ℚ) := by norm_num
  rw [hinv]
  have h0 : (MvPolynomial.C (0 : ℚ) : MvPolynomial (Fin 4) ℚ) = 0 := map_zero _
  have h2 : (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial (Fin 4) ℚ) =
      12 * MvPolynomial.C (1 / 24 : ℚ) := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin 4)) 12, ← map_mul]; norm_num
  have h4 : (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial (Fin 4) ℚ) ^ 2 =
      6 * MvPolynomial.C (1 / 24 : ℚ) := by
    rw [← map_pow, ← map_ofNat (MvPolynomial.C (σ := Fin 4)) 6, ← map_mul]; norm_num
  have h6 : (MvPolynomial.C (1 / 6 : ℚ) : MvPolynomial (Fin 4) ℚ) =
      4 * MvPolynomial.C (1 / 24 : ℚ) := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin 4)) 4, ← map_mul]; norm_num
  cases ν <;>
    simp only [schur4, charVal4, hsymm_fin4_one, hsymm_fin4_two, hsymm_fin4_three,
      hsymm_fin4_four, esymm_fin4_four, MvPolynomial.smul_eq_C_mul] <;>
    (simp only [map_neg, map_one, map_ofNat, Nat.cast_ofNat, mul_pow, h0]
     try simp only [h4]
     try simp only [h2, h6]
     ring)

lemma fixedPoints_conj (x g : Equiv.Perm (Fin 2 × Fin 2)) :
    fixedPoints (x * g * x⁻¹) = fixedPoints g := by
  unfold fixedPoints
  congr 1
  refine Finset.card_bij (fun y _ => x⁻¹ y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have := congrArg (fun a => x⁻¹ a) hy
    simpa [Equiv.Perm.mul_apply] using this
  · intro y₁ _ y₂ _ h; exact x⁻¹.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨x y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simp [Equiv.Perm.mul_apply, hy]

lemma irredChar4_conj (ν : Partition4) (x g : Equiv.Perm (Fin 2 × Fin 2)) :
    irredChar4 ν (x * g * x⁻¹) = irredChar4 ν g := by
  have h1 := fixedPoints_conj x g
  have h2 : fixedPoints ((x * g * x⁻¹) * (x * g * x⁻¹)) = fixedPoints (g * g) := by
    have hsq : (x * g * x⁻¹) * (x * g * x⁻¹) = x * (g * g) * x⁻¹ := by group
    rw [hsq, fixedPoints_conj]
  have h3 : Equiv.Perm.sign (x * g * x⁻¹) = Equiv.Perm.sign g := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  cases ν
  · rfl
  · simp [irredChar4, h1]
  · simp only [irredChar4, h1, h2]
  · simp [irredChar4, h1, h3]
  · simp [irredChar4, h3]

lemma classFn_decomp (f : Equiv.Perm (Fin 2 × Fin 2) → ℚ)
    (hf : ∀ x g, f (x * g * x⁻¹) = f g) :
    (∀ σ, f σ = ∑ ν : Partition4,
      charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) * irredChar4 ν σ) ∧
    frobeniusChar 4 f = ∑ ν : Partition4,
      charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) • schur4 ν := by
  have hf_class : ∀ σ, f σ = f (rep4 (classify4 σ)) := by
    intro σ
    obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_rep4_classify4 σ)
    conv_lhs => rw [← hc, hf]
  have hinner : ∀ ν, charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) =
      (1 / 24 : ℚ) * (6 * (f (rep4 .p4) * charVal4 ν .p4) +
        8 * (f (rep4 .p31) * charVal4 ν .p31) +
        3 * (f (rep4 .p22) * charVal4 ν .p22) +
        6 * (f (rep4 .p211) * charVal4 ν .p211) +
        1 * (f (rep4 .p1111) * charVal4 ν .p1111)) := by
    intro ν
    unfold charInner
    have hcard : Fintype.card (Equiv.Perm (Fin 2 × Fin 2)) = 24 := by
      rw [Fintype.card_perm]; decide
    rw [hcard]
    have hsum : (∑ σ : Equiv.Perm (Fin 2 × Fin 2), f σ * irredChar4 ν σ⁻¹) =
        ∑ σ : Equiv.Perm (Fin 2 × Fin 2),
          f (rep4 (classify4 σ)) * charVal4 ν (classify4 σ) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hf_class σ, irredChar4_eq_charVal4, classify4_inv]
    rw [hsum, sum_perm4_classify (fun c => f (rep4 c) * charVal4 ν c)]
    norm_num
  have hpt : ∀ σ, f σ = ∑ ν : Partition4,
      charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) * irredChar4 ν σ := by
    intro σ
    rw [hf_class σ]
    have hsum_part : ∀ (g : Partition4 → ℚ),
        (∑ ν : Partition4, g ν) = g .p4 + g .p31 + g .p22 + g .p211 + g .p1111 := by
      intro g
      have hu : (Finset.univ : Finset Partition4) = {.p4, .p31, .p22, .p211, .p1111} := rfl
      rw [hu]
      simp [add_assoc]
    rw [hsum_part]
    simp_rw [hinner, irredChar4_eq_charVal4]
    cases classify4 σ <;> norm_num [charVal4] <;> ring
  refine ⟨hpt, ?_⟩
  have hfun : f = fun σ => ∑ ν : Partition4,
      charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) * irredChar4 ν σ :=
    funext hpt
  conv_lhs => rw [hfun]
  rw [frobeniusChar_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [frobeniusChar_smul, frobeniusChar_irredChar4]

open Classical in
lemma indChar_wreath22_one :
    indChar (wreathSubgroup 2 2) (fun _ => 1) 1 = 3 := by
  unfold indChar
  have hwm : 1 ≤ 2 := by decide
  rw [card_wreathSubgroup 2 2 hwm]
  have hsum : (∑ x : Equiv.Perm (Fin 2 × Fin 2),
      if x⁻¹ * 1 * x ∈ wreathSubgroup 2 2 then (1 : ℚ) else 0) = 24 := by
    have h1 : ∀ x : Equiv.Perm (Fin 2 × Fin 2), x⁻¹ * 1 * x ∈ wreathSubgroup 2 2 := fun x => by
      simp
    simp only [h1, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (Equiv.Perm (Fin 2 × Fin 2)) = 24 := by
      rw [Fintype.card_perm]; decide
    rw [hcard]
    norm_num
  rw [hsum]
  norm_num

open Classical in
lemma charInner_indChar_wreath22 (ν : Partition4) :
    charInner (Equiv.Perm (Fin 2 × Fin 2))
      (indChar (wreathSubgroup 2 2) (fun _ => 1)) (irredChar4 ν) =
      if ν = .p4 ∨ ν = .p22 then 1 else 0 := by
  rw [charInner_indChar (wreathSubgroup 2 2) (fun _ => 1) (irredChar4 ν) (irredChar4_conj ν)]
  have hwm : 1 ≤ 2 := by decide
  rw [card_wreathSubgroup_inst 2 2 _ hwm]
  have hsub : ∀ (inst : Fintype (wreathSubgroup 2 2)),
      (@Finset.univ _ inst).sum (fun h => (1 : ℚ) * irredChar4 ν (h : Equiv.Perm (Fin 2 × Fin 2))⁻¹) =
      ∑ σ : Equiv.Perm (Fin 2 × Fin 2),
        if σ ∈ wreathSubgroup 2 2 then charVal4 ν (classify4 σ) else 0 := by
    intro inst
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (h : wreathSubgroup 2 2) _ => (h : Equiv.Perm (Fin 2 × Fin 2)))
      ?_ ?_ ?_ ?_
    · intro h _; simp
    · intro h₁ _ h₂ _ heq; exact Subtype.ext heq
    · intro σ hσ; exact ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩, @Finset.mem_univ _ inst _, rfl⟩
    · intro h _
      rw [one_mul, irredChar4_eq_charVal4, classify4_inv]
  rw [hsub _, sum_wreath22_classify (fun c => charVal4 ν c)]
  cases ν <;> simp [charVal4] <;> norm_num

lemma plethysmH2H2_eq_schur :
    plethysmH2H2 = schur4 .p4 + schur4 .p22 := by
  rw [plethysmH2H2_eq_psum]
  simp only [schur4, hsymm_fin4_four, hsymm_fin4_two, hsymm_fin4_three, hsymm_fin4_one,
    MvPolynomial.smul_eq_C_mul]
  have h8 : (MvPolynomial.C (1 / 8 : ℚ) : MvPolynomial (Fin 4) ℚ) =
      3 * MvPolynomial.C (1 / 24 : ℚ) := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin 4)) 3, ← map_mul]; norm_num
  have h4 : (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial (Fin 4) ℚ) ^ 2 =
      6 * MvPolynomial.C (1 / 24 : ℚ) := by
    rw [← map_pow, ← map_ofNat (MvPolynomial.C (σ := Fin 4)) 6, ← map_mul]; norm_num
  have h6 : (MvPolynomial.C (1 / 6 : ℚ) : MvPolynomial (Fin 4) ℚ) =
      4 * MvPolynomial.C (1 / 24 : ℚ) := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin 4)) 4, ← map_mul]; norm_num
  rw [mul_pow, h8, h4, h6]
  ring

lemma frobeniusChar_indChar_wreath22 :
    frobeniusChar 4 (indChar (wreathSubgroup 2 2) (fun _ => 1)) = plethysmH2H2 := by
  have hdecomp := (classFn_decomp (indChar (wreathSubgroup 2 2) (fun _ => 1))
    (indChar_conj (wreathSubgroup 2 2) (fun _ => 1))).2
  rw [hdecomp]
  simp_rw [charInner_indChar_wreath22]
  have hu : (Finset.univ : Finset Partition4) = {.p4, .p31, .p22, .p211, .p1111} := rfl
  rw [hu]
  simp [plethysmH2H2_eq_schur]

end OMA.P_mo_224359

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_224359.main := by
  refine ⟨fun m n hm => OMA.P_mo_224359.card_wreathSubgroup m n hm, ?_, ?_,
    OMA.P_mo_224359.charInner_irredChar4,
    OMA.P_mo_224359.frobeniusChar_irredChar4,
    OMA.P_mo_224359.classFn_decomp, ?_⟩
  · intro G _ _ H ψ
    exact ⟨OMA.P_mo_224359.indChar_conj H ψ, fun χ hχ => OMA.P_mo_224359.charInner_indChar H ψ χ hχ⟩
  · intro α _ _ k χ₁ χ₂ c
    exact ⟨OMA.P_mo_224359.frobeniusChar_add k χ₁ χ₂, OMA.P_mo_224359.frobeniusChar_smul k χ₁ c⟩
  · exact ⟨OMA.P_mo_224359.frobeniusChar_indChar_wreath22,
      OMA.P_mo_224359.charInner_indChar_wreath22,
      OMA.P_mo_224359.plethysmH2H2_eq_schur,
      OMA.P_mo_224359.indChar_wreath22_one⟩
