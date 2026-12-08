import OMAStatements.S_mo_221328

open OMA.S_mo_221328
open Matrix

namespace OMA.P_mo_221328

section PlaneAlgebra

variable {n : ℕ} {F : Type*} [Field F]

def plane (i : Fin n ⊕ Fin n) : Fin n :=
  Sum.elim id id i

@[simp] lemma plane_inl (i : Fin n) : plane (Sum.inl i) = i := rfl
@[simp] lemma plane_inr (i : Fin n) : plane (Sum.inr i) = i := rfl

def IsPlaneMonomial (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ r c, plane r ≠ π (plane c) → M r c = 0

def IsPlaneBorel (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (π : Equiv.Perm (Fin n)) : Prop :=
  IsPlaneMonomial M π ∧ ∀ j, M (Sum.inr (π j)) (Sum.inl j) = 0

lemma isPlaneMonomial_one_iff (x : Sp n F) :
    IsPlaneMonomial x.val 1 ↔ x ∈ standardLongRootGroup := by
  rfl

lemma isPlaneBorel_one_iff (x : Sp n F) :
    IsPlaneBorel x.val 1 ↔ x ∈ standardBorel := by
  rfl

lemma isPlaneMonomial_mul {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F}
    {π₁ π₂ : Equiv.Perm (Fin n)}
    (hA : IsPlaneMonomial A π₁) (hB : IsPlaneMonomial B π₂) :
    IsPlaneMonomial (A * B) (π₁ * π₂) := by
  intro r c hrc
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : plane r = π₁ (plane k)
  · have hkc : plane k ≠ π₂ (plane c) := by
      intro h
      apply hrc
      simp [hk, h]
    rw [hB k c hkc, mul_zero]
  · rw [hA r k hk, zero_mul]

lemma isPlaneBorel_mul {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F}
    {π₁ π₂ : Equiv.Perm (Fin n)}
    (hA : IsPlaneBorel A π₁) (hB : IsPlaneBorel B π₂) :
    IsPlaneBorel (A * B) (π₁ * π₂) := by
  refine ⟨isPlaneMonomial_mul hA.1 hB.1, fun j => ?_⟩
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : plane k = π₂ j
  · rcases k with k | k
    · simp only [plane_inl] at hk
      subst hk
      have h1 := hA.2 (π₂ j)
      simpa using congrArg (· * B (Sum.inl (π₂ j)) (Sum.inl j)) h1
    · simp only [plane_inr] at hk
      subst hk
      have h2 := hB.2 j
      rw [h2, mul_zero]
  · rw [hB.1 k (Sum.inl j) (by simpa using hk), mul_zero]

lemma coe_inv_inl_inl (u : Sp n F) (a d : Fin n) :
    u⁻¹.val (Sum.inl a) (Sum.inl d) = u.val (Sum.inr d) (Sum.inr a) := by
  have hinv : u⁻¹.val = (-J (Fin n) F) * u.valᵀ * J (Fin n) F := SymplecticGroup.coe_inv u
  rw [hinv, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, J, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.one_apply, neg_zero, neg_neg]
  rw [Fintype.sum_sum_type]
  simp [Matrix.one_apply, Finset.sum_ite_eq']

lemma coe_inv_inl_inr (u : Sp n F) (a d : Fin n) :
    u⁻¹.val (Sum.inl a) (Sum.inr d) = -u.val (Sum.inl d) (Sum.inr a) := by
  have hinv : u⁻¹.val = (-J (Fin n) F) * u.valᵀ * J (Fin n) F := SymplecticGroup.coe_inv u
  rw [hinv, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, J, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.one_apply, neg_zero, neg_neg]
  rw [Fintype.sum_sum_type]
  simp [Matrix.one_apply, Finset.sum_ite_eq']

lemma coe_inv_inr_inl (u : Sp n F) (a d : Fin n) :
    u⁻¹.val (Sum.inr a) (Sum.inl d) = -u.val (Sum.inr d) (Sum.inl a) := by
  have hinv : u⁻¹.val = (-J (Fin n) F) * u.valᵀ * J (Fin n) F := SymplecticGroup.coe_inv u
  rw [hinv, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, J, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.one_apply, neg_zero, neg_neg]
  rw [Fintype.sum_sum_type]
  simp [Matrix.one_apply, Finset.sum_ite_eq']

lemma coe_inv_inr_inr (u : Sp n F) (a d : Fin n) :
    u⁻¹.val (Sum.inr a) (Sum.inr d) = u.val (Sum.inl d) (Sum.inl a) := by
  have hinv : u⁻¹.val = (-J (Fin n) F) * u.valᵀ * J (Fin n) F := SymplecticGroup.coe_inv u
  rw [hinv, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, J, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.one_apply, neg_zero, neg_neg]
  rw [Fintype.sum_sum_type]
  simp [Matrix.one_apply, Finset.sum_ite_eq']

lemma isPlaneMonomial_inv {u : Sp n F} {π : Equiv.Perm (Fin n)}
    (hu : IsPlaneMonomial u.val π) :
    IsPlaneMonomial u⁻¹.val π⁻¹ := by
  intro r c hrc
  have hne : plane c ≠ π (plane r) := by
    intro h
    apply hrc
    have := congrArg (fun x => π⁻¹ x) h
    simpa using this.symm
  rcases r with a | a <;> rcases c with d | d
  · rw [coe_inv_inl_inl]
    exact hu (Sum.inr d) (Sum.inr a) hne
  · rw [coe_inv_inl_inr, hu (Sum.inl d) (Sum.inr a) hne, neg_zero]
  · rw [coe_inv_inr_inl, hu (Sum.inr d) (Sum.inl a) hne, neg_zero]
  · rw [coe_inv_inr_inr]
    exact hu (Sum.inl d) (Sum.inl a) hne

lemma isPlaneBorel_inv {u : Sp n F} {π : Equiv.Perm (Fin n)}
    (hu : IsPlaneBorel u.val π) :
    IsPlaneBorel u⁻¹.val π⁻¹ := by
  refine ⟨isPlaneMonomial_inv hu.1, fun j => ?_⟩
  rw [coe_inv_inr_inl]
  have h := hu.2 (π⁻¹ j)
  have hπj : π (π⁻¹ j) = j := by simp
  rw [hπj] at h
  rw [h, neg_zero]

lemma isPlaneBorel_conj_standardBorel {u z : Sp n F} {π : Equiv.Perm (Fin n)}
    (hu : IsPlaneBorel u.val π) :
    u * z * u⁻¹ ∈ standardBorel ↔ z ∈ standardBorel := by
  constructor
  · intro h
    have hz : z = u⁻¹ * (u * z * u⁻¹) * u := by group
    rw [hz, ← isPlaneBorel_one_iff]
    have h1 : IsPlaneBorel (u⁻¹ * (u * z * u⁻¹) * u).val (π⁻¹ * 1 * π) :=
      isPlaneBorel_mul (isPlaneBorel_mul (isPlaneBorel_inv hu) h) hu
    simpa using h1
  · intro h
    rw [← isPlaneBorel_one_iff]
    have h1 : IsPlaneBorel (u * z * u⁻¹).val (π * 1 * π⁻¹) :=
      isPlaneBorel_mul (isPlaneBorel_mul hu h) (isPlaneBorel_inv hu)
    simpa using h1

lemma isPlaneMonomial_unique {u : Sp n F} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h1 : IsPlaneMonomial u.val π₁) (h2 : IsPlaneMonomial u.val π₂) :
    π₁ = π₂ := by
  ext j
  have hmul : (u⁻¹.val * u.val) (Sum.inl j) (Sum.inl j) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    simp
  have hnz : ∃ r, u.val r (Sum.inl j) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Matrix.mul_apply] at hmul
    have hzero : ∑ k, u⁻¹.val (Sum.inl j) k * u.val k (Sum.inl j) = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [hall k, mul_zero])
    rw [hzero] at hmul
    exact zero_ne_one hmul
  rcases hnz with ⟨r, hr⟩
  have hr1 : plane r = π₁ j := by
    by_contra hne
    exact hr (h1 r (Sum.inl j) hne)
  have hr2 : plane r = π₂ j := by
    by_contra hne
    exact hr (h2 r (Sum.inl j) hne)
  rw [← hr1, hr2]

def mkLongRoot (a b c d : Fin n → F) (hdet : ∀ i, a i * d i - c i * b i = 1) : Sp n F :=
  ⟨fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [diagonal_transpose, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; exact mul_comm _ _
    · rw [diagonal_transpose, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; exact mul_comm _ _
    · rw [diagonal_transpose, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hdet i]
      · simp [hij]⟩

lemma mkLongRoot_mem (a b c d : Fin n → F) (hdet : ∀ i, a i * d i - c i * b i = 1) :
    mkLongRoot a b c d hdet ∈ standardLongRootGroup := by
  intro r s hrs
  rcases r with i | i <;> rcases s with j | j
  · have hij : i ≠ j := hrs
    simp [mkLongRoot, diagonal_apply_ne _ hij]
  · have hij : i ≠ j := hrs
    simp [mkLongRoot, diagonal_apply_ne _ hij]
  · have hij : i ≠ j := hrs
    simp [mkLongRoot, diagonal_apply_ne _ hij]
  · have hij : i ≠ j := hrs
    simp [mkLongRoot, diagonal_apply_ne _ hij]

end PlaneAlgebra

section NormalizerOfTorus

variable {n : ℕ} {F : Type*} [Field F] [CharZero F]

def regDiagVal (c : Fin n ⊕ Fin n) : F :=
  Sum.elim (fun i => (i.val + 2 : F)) (fun i => ((i.val + 2 : F))⁻¹) c

lemma regDiagVal_injective : Function.Injective (regDiagVal (n := n) (F := F)) := by
  intro a b hab
  rcases a with i | i <;> rcases b with j | j
  · simp only [regDiagVal, Sum.elim_inl] at hab
    have h1 : (i.val + 2 : ℕ) = (j.val + 2 : ℕ) := by
      exact_mod_cast hab
    exact congrArg Sum.inl (Fin.ext (by omega))
  · simp only [regDiagVal, Sum.elim_inl, Sum.elim_inr] at hab
    have hne : (j.val + 2 : F) ≠ 0 := by exact_mod_cast (show j.val + 2 ≠ 0 by omega)
    have hmul : (i.val + 2 : F) * (j.val + 2 : F) = 1 := by
      rw [hab, inv_mul_cancel₀ hne]
    have hnat : (i.val + 2) * (j.val + 2) = 1 := by
      exact_mod_cast hmul
    have : 4 ≤ (i.val + 2) * (j.val + 2) := by nlinarith
    omega
  · simp only [regDiagVal, Sum.elim_inl, Sum.elim_inr] at hab
    have hne : (i.val + 2 : F) ≠ 0 := by exact_mod_cast (show i.val + 2 ≠ 0 by omega)
    have hmul : (j.val + 2 : F) * (i.val + 2 : F) = 1 := by
      rw [← hab, inv_mul_cancel₀ hne]
    have hnat : (j.val + 2) * (i.val + 2) = 1 := by
      exact_mod_cast hmul
    have : 4 ≤ (j.val + 2) * (i.val + 2) := by nlinarith
    omega
  · simp only [regDiagVal, Sum.elim_inr] at hab
    have h1 : (i.val + 2 : F) = (j.val + 2 : F) := inv_injective hab
    have h2 : (i.val + 2 : ℕ) = (j.val + 2 : ℕ) := by exact_mod_cast h1
    exact congrArg Sum.inr (Fin.ext (by omega))

def regTorus : Sp n F :=
  ⟨fromBlocks (diagonal (fun i : Fin n => (i.val + 2 : F))) 0 0
      (diagonal (fun i : Fin n => ((i.val + 2 : F))⁻¹)), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simp, ?_⟩
    simp only [diagonal_transpose, Matrix.zero_mul, sub_zero, diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      have hne : (i.val + 2 : F) ≠ 0 := by exact_mod_cast (show i.val + 2 ≠ 0 by omega)
      simp [mul_inv_cancel₀ hne]
    · simp [h]⟩

lemma regTorus_mem : regTorus (n := n) (F := F) ∈ diagonalTorus := by
  intro i j hij
  simp [regTorus, diagonal_apply_ne _ hij]

lemma regTorus_diag (c : Fin n ⊕ Fin n) :
    (regTorus (n := n) (F := F)).val c c = regDiagVal c := by
  rcases c with i | i <;> simp [regTorus, regDiagVal]

lemma J_ne_zero_iff (a b : Fin n ⊕ Fin n) :
    J (Fin n) F a b ≠ 0 ↔ b = Sum.swap a := by
  rcases a with i | i <;> rcases b with j | j
  · simp [J]
  · simp only [J, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply, Sum.swap_inl,
      Sum.inr.injEq, ne_eq, neg_eq_zero]
    by_cases h : i = j <;> simp [h, eq_comm]
  · simp only [J, fromBlocks_apply₂₁, Matrix.one_apply, Sum.swap_inr, Sum.inl.injEq, ne_eq]
    by_cases h : i = j <;> simp [h, eq_comm]
  · simp [J]

lemma normalizer_diagonalTorus_isPlaneMonomial (w : Sp n F)
    (hw : ∀ t ∈ diagonalTorus, w * t * w⁻¹ ∈ diagonalTorus) :
    ∃ π : Equiv.Perm (Fin n), IsPlaneMonomial w.val π := by
  let t : Sp n F := regTorus
  have ht_mem : t ∈ diagonalTorus := regTorus_mem
  have hd : w * t * w⁻¹ ∈ diagonalTorus := hw t ht_mem
  have hwt : w.val * t.val = (w * t * w⁻¹).val * w.val := by
    have : w * t = (w * t * w⁻¹) * w := by group
    exact congrArg Subtype.val this
  have hcol_unique : ∀ r c₁ c₂, w.val r c₁ ≠ 0 → w.val r c₂ ≠ 0 → c₁ = c₂ := by
    intro r c₁ c₂ h1 h2
    have heq : ∀ c, w.val r c * t.val c c = (w * t * w⁻¹).val r r * w.val r c := by
      intro c
      have hrc := congrArg (fun M : Matrix _ _ F => M r c) hwt
      rw [Matrix.mul_apply, Matrix.mul_apply] at hrc
      rw [Finset.sum_eq_single c (fun k _ hkc => by rw [ht_mem k c hkc, mul_zero])
            (fun h => absurd (Finset.mem_univ c) h),
          Finset.sum_eq_single r (fun k _ hkr => by rw [hd r k (Ne.symm hkr), zero_mul])
            (fun h => absurd (Finset.mem_univ r) h)] at hrc
      exact hrc
    have ht1 : t.val c₁ c₁ = (w * t * w⁻¹).val r r :=
      mul_left_cancel₀ h1 (by rw [mul_comm (w.val r c₁), mul_comm (w.val r c₁)]; exact (heq c₁).symm ▸ by ring)
    have ht2 : t.val c₂ c₂ = (w * t * w⁻¹).val r r :=
      mul_left_cancel₀ h2 (by rw [mul_comm (w.val r c₂), mul_comm (w.val r c₂)]; exact (heq c₂).symm ▸ by ring)
    have hval : regDiagVal (F := F) c₁ = regDiagVal (F := F) c₂ := by
      rw [← regTorus_diag, ← regTorus_diag, ht1, ht2]
    exact regDiagVal_injective hval
  have hrow_exists : ∀ r, ∃ c, w.val r c ≠ 0 := by
    intro r
    by_contra hall
    push Not at hall
    have h1 : (w.val * w⁻¹.val) r r = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel]
      simp
    rw [Matrix.mul_apply] at h1
    have h0 : ∑ k, w.val r k * w⁻¹.val k r = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [hall k, zero_mul])
    rw [h0] at h1
    exact zero_ne_one h1
  choose φ hφ using hrow_exists
  have hzero_of_ne : ∀ r c, c ≠ φ r → w.val r c = 0 := by
    intro r c hne
    by_contra hnz
    exact hne (hcol_unique r c (φ r) hnz (hφ r))
  have hφ_surj : Function.Surjective φ := by
    intro c
    by_contra hno
    push Not at hno
    have hcol0 : ∀ r, w.val r c = 0 := fun r => hzero_of_ne r c (Ne.symm (hno r))
    have h1 : (w⁻¹.val * w.val) c c = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]
      simp
    rw [Matrix.mul_apply] at h1
    have h0 : ∑ k, w⁻¹.val c k * w.val k c = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [hcol0 k, mul_zero])
    rw [h0] at h1
    exact zero_ne_one h1
  have hφ_bij : Function.Bijective φ :=
    ⟨Finite.injective_iff_surjective.mpr hφ_surj, hφ_surj⟩
  have hφ_swap : ∀ r, φ (Sum.swap r) = Sum.swap (φ r) := by
    intro r
    have hsymp : (w.val * J (Fin n) F * w.valᵀ) r (Sum.swap r) = J (Fin n) F r (Sum.swap r) := by
      have hmem := SymplecticGroup.mem_iff.mp w.property
      exact congrArg (fun M : Matrix _ _ F => M r (Sum.swap r)) hmem
    have hJnz : J (Fin n) F r (Sum.swap r) ≠ 0 := (J_ne_zero_iff r (Sum.swap r)).mpr rfl
    rw [Matrix.mul_apply] at hsymp
    rw [Finset.sum_eq_single (φ (Sum.swap r))
      (fun b _ hb => by
        simp only [Matrix.transpose_apply]
        rw [hzero_of_ne (Sum.swap r) b hb, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at hsymp
    rw [Matrix.mul_apply] at hsymp
    rw [Finset.sum_eq_single (φ r)
      (fun a _ ha => by rw [hzero_of_ne r a ha, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)] at hsymp
    have hprod_nz : w.val r (φ r) * J (Fin n) F (φ r) (φ (Sum.swap r)) *
        w.valᵀ (φ (Sum.swap r)) (Sum.swap r) ≠ 0 := by
      rw [hsymp]
      exact hJnz
    have hJφ : J (Fin n) F (φ r) (φ (Sum.swap r)) ≠ 0 := by
      intro h0
      apply hprod_nz
      rw [h0, mul_zero, zero_mul]
    exact (J_ne_zero_iff (φ r) (φ (Sum.swap r))).mp hJφ
  let ψ : Fin n → Fin n := fun i => plane (φ (Sum.inl i))
  have hplane_φ : ∀ r, plane (φ r) = ψ (plane r) := by
    intro r
    rcases r with i | i
    · rfl
    · have hsw := hφ_swap (Sum.inl i)
      simp only [Sum.swap_inl] at hsw
      change plane (φ (Sum.inr i)) = plane (φ (Sum.inl i))
      rw [hsw]
      cases φ (Sum.inl i) <;> rfl
  have hψ_surj : Function.Surjective ψ := by
    intro j
    rcases hφ_surj (Sum.inl j) with ⟨r, hr⟩
    refine ⟨plane r, ?_⟩
    rw [← hplane_φ r, hr, plane_inl]
  have hψ_bij : Function.Bijective ψ :=
    ⟨Finite.injective_iff_surjective.mpr hψ_surj, hψ_surj⟩
  let eψ : Equiv.Perm (Fin n) := Equiv.ofBijective ψ hψ_bij
  refine ⟨eψ⁻¹, fun r c hrc => ?_⟩
  apply hzero_of_ne r c
  intro hceq
  apply hrc
  have h1 : plane c = eψ (plane r) := by
    rw [hceq]
    exact hplane_φ r
  have h2 := congrArg (fun x => eψ⁻¹ x) h1
  simpa using h2.symm

end NormalizerOfTorus

section GaloisActionLemmas

variable {n : ℕ} {K : Type*} [Field K]

lemma galoisAction_mul (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x y : Sp n (AlgebraicClosure K)) :
    galoisAction σ (x * y) = galoisAction σ x * galoisAction σ y := by
  apply Subtype.ext
  change (x.val * y.val).map σ = x.val.map σ * y.val.map σ
  exact Matrix.map_mul

lemma galoisAction_one (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    galoisAction σ (1 : Sp n (AlgebraicClosure K)) = 1 := by
  apply Subtype.ext
  change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AlgebraicClosure K)).map σ = 1
  exact Matrix.map_one σ (map_zero σ) (map_one σ)

lemma galoisAction_inv (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : Sp n (AlgebraicClosure K)) :
    galoisAction σ x⁻¹ = (galoisAction σ x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← galoisAction_mul, inv_mul_cancel, galoisAction_one]

lemma galoisAction_trans (σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : Sp n (AlgebraicClosure K)) :
    galoisAction (σ * τ) x = galoisAction σ (galoisAction τ x) := by
  apply Subtype.ext
  ext r c
  rfl

lemma galoisAction_diagonalTorus (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (t : Sp n (AlgebraicClosure K)) :
    galoisAction σ t ∈ diagonalTorus ↔ t ∈ diagonalTorus := by
  constructor
  · intro h i j hij
    have h0 := h i j hij
    change σ (t.val i j) = 0 at h0
    exact (map_eq_zero_iff σ σ.injective).mp h0
  · intro h i j hij
    change σ (t.val i j) = 0
    rw [h i j hij, map_zero]

lemma galoisAction_standardLongRootGroup (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : Sp n (AlgebraicClosure K)) :
    galoisAction σ x ∈ standardLongRootGroup ↔ x ∈ standardLongRootGroup := by
  constructor
  · intro h i j hij
    have h0 := h i j hij
    change σ (x.val i j) = 0 at h0
    exact (map_eq_zero_iff σ σ.injective).mp h0
  · intro h i j hij
    change σ (x.val i j) = 0
    rw [h i j hij, map_zero]

lemma galoisAction_standardBorel (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (x : Sp n (AlgebraicClosure K)) :
    galoisAction σ x ∈ standardBorel ↔ x ∈ standardBorel := by
  constructor
  · intro h
    refine ⟨(galoisAction_standardLongRootGroup σ x).mp h.1, fun i => ?_⟩
    have h0 := h.2 i
    change σ (x.val (Sum.inr i) (Sum.inl i)) = 0 at h0
    exact (map_eq_zero_iff σ σ.injective).mp h0
  · intro h
    refine ⟨(galoisAction_standardLongRootGroup σ x).mpr h.1, fun i => ?_⟩
    change σ (x.val (Sum.inr i) (Sum.inl i)) = 0
    rw [h.2 i, map_zero]

lemma isPlaneMonomial_galoisAction (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    {u : Sp n (AlgebraicClosure K)} {π : Equiv.Perm (Fin n)}
    (hu : IsPlaneMonomial u.val π) :
    IsPlaneMonomial (galoisAction σ u).val π := by
  intro r c hrc
  change σ (u.val r c) = 0
  rw [hu r c hrc, map_zero]

end GaloisActionLemmas

section FixedVectorConstruction

set_option maxHeartbeats 800000 in
lemma exists_nonzero_fixed_vector {K : Type*} [Field K] {n : ℕ}
    (g : Sp n (AlgebraicClosure K))
    (π : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Equiv.Perm (Fin n))
    (hπ : ∀ σ, IsPlaneMonomial (g⁻¹ * galoisAction σ g).val (π σ))
    (i₀ : Fin n) :
    ∃ v : Fin n ⊕ Fin n → AlgebraicClosure K,
      v ≠ 0 ∧
      (∀ r, (g⁻¹.val *ᵥ v) r ≠ 0 → plane r = i₀) ∧
      (∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
        π σ i₀ = i₀ → ∀ r, σ (v r) = v r) := by
  let Kbar := AlgebraicClosure K
  let S : Set Kbar := Set.range (fun p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) => g.val p.1 p.2)
  have hSfin : S.Finite := Set.finite_range _
  have : Finite S := hSfin.to_subtype
  let E : IntermediateField K Kbar := IntermediateField.adjoin K S
  have : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let F : IntermediateField K Kbar := IntermediateField.normalClosure K E Kbar
  have : Normal K F := normalClosure.normal K E Kbar
  have : FiniteDimensional K F := normalClosure.is_finiteDimensional K E Kbar
  have hgF : ∀ r c, g.val r c ∈ F := fun r c =>
    IntermediateField.le_normalClosure E (IntermediateField.subset_adjoin K S ⟨(r, c), rfl⟩)
  have hπ_eq : ∀ σ₁ σ₂ : Kbar ≃ₐ[K] Kbar,
      AlgEquiv.restrictNormalHom F σ₁ = AlgEquiv.restrictNormalHom F σ₂ → π σ₁ = π σ₂ := by
    intro σ₁ σ₂ hres
    have hge : galoisAction σ₁ g = galoisAction σ₂ g := by
      apply Subtype.ext
      ext r c
      change σ₁ (g.val r c) = σ₂ (g.val r c)
      let x : F := ⟨g.val r c, hgF r c⟩
      have h1 : ((AlgEquiv.restrictNormalHom F σ₁ x : F) : Kbar) = σ₁ (g.val r c) :=
        AlgEquiv.restrictNormalHom_apply F σ₁ x
      have h2 : ((AlgEquiv.restrictNormalHom F σ₂ x : F) : Kbar) = σ₂ (g.val r c) :=
        AlgEquiv.restrictNormalHom_apply F σ₂ x
      rw [← h1, ← h2, hres]
    have h1 := hπ σ₁
    have h2 := hπ σ₂
    rw [hge] at h1
    exact isPlaneMonomial_unique h1 h2
  have : Finite (F ≃ₐ[K] F) :=
    Finite.of_injective (fun e : F ≃ₐ[K] F => e.toAlgHom) AlgEquiv.coe_toAlgHom_injective
  let : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite (F ≃ₐ[K] F)
  let lift : (F ≃ₐ[K] F) → (Kbar ≃ₐ[K] Kbar) := fun τ => τ.liftNormal Kbar
  have hlift_res : ∀ τ : F ≃ₐ[K] F, AlgEquiv.restrictNormalHom F (lift τ) = τ :=
    fun τ => τ.restrict_liftNormal Kbar
  let H : Finset (F ≃ₐ[K] F) :=
    Finset.univ.filter (fun τ => π (lift τ) i₀ = i₀)
  have hone_mem : (1 : F ≃ₐ[K] F) ∈ H := by
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
    have hres : AlgEquiv.restrictNormalHom F (lift 1) =
        AlgEquiv.restrictNormalHom F (1 : Kbar ≃ₐ[K] Kbar) := by
      rw [hlift_res, map_one]
    rw [hπ_eq (lift 1) 1 hres, map_one]
    rfl
  have hH_mul : ∀ τ₁ ∈ H, ∀ τ₂ ∈ H, τ₁ * τ₂ ∈ H := by
    intro τ₁ h1 τ₂ h2
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    have hres : AlgEquiv.restrictNormalHom F (lift (τ₁ * τ₂)) =
        AlgEquiv.restrictNormalHom F (lift τ₁ * lift τ₂) := by
      rw [hlift_res, map_mul, hlift_res, hlift_res]
    rw [hπ_eq _ _ hres, map_mul, Equiv.Perm.mul_apply, h2, h1]
  have hH_inv : ∀ τ ∈ H, τ⁻¹ ∈ H := by
    intro τ hτ
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    have hres : AlgEquiv.restrictNormalHom F (lift τ⁻¹) =
        AlgEquiv.restrictNormalHom F (lift τ)⁻¹ := by
      rw [hlift_res, map_inv, hlift_res]
    rw [hπ_eq _ _ hres, map_inv]
    exact Equiv.Perm.inv_eq_iff_eq.mpr hτ.symm
  let u : Fin n ⊕ Fin n → F := fun r => ⟨g.val r (Sum.inl i₀), hgF r (Sum.inl i₀)⟩
  have hu_nz : ∃ r₀, u r₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : (g⁻¹.val * g.val) (Sum.inl i₀) (Sum.inl i₀) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]
      simp
    rw [Matrix.mul_apply] at h1
    have h0 : ∑ k, g⁻¹.val (Sum.inl i₀) k * g.val k (Sum.inl i₀) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hk : g.val k (Sum.inl i₀) = 0 := congrArg Subtype.val (hall k)
      rw [hk, mul_zero]
    rw [h0] at h1
    exact zero_ne_one h1
  rcases hu_nz with ⟨r₀, hr₀⟩
  have hc_exists : ∃ c : F, ∑ τ ∈ H, τ (c * u r₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hli : LinearIndependent F (fun τ : F ≃ₐ[K] F => (τ : F → F)) := by
      have hbase := linearIndependent_monoidHom F F
      have hinj : Function.Injective (fun τ : F ≃ₐ[K] F => (τ : F →* F)) := by
        intro a b hab
        apply AlgEquiv.ext
        intro x
        exact DFunLike.congr_fun hab x
      exact hbase.comp (fun τ : F ≃ₐ[K] F => (τ : F →* F)) hinj
    have hsum_zero : ∑ τ ∈ H, (τ (u r₀)) • (τ : F → F) = 0 := by
      ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hc := hall c
      have hrew : ∑ τ ∈ H, τ (u r₀) * τ c = ∑ τ ∈ H, τ (c * u r₀) := by
        apply Finset.sum_congr rfl
        intro τ _
        rw [map_mul, mul_comm]
      rw [hrew, hc]
    have hcoeff := linearIndependent_iff'.mp hli H (fun τ => τ (u r₀)) hsum_zero 1 hone_mem
    exact hr₀ (by simpa using hcoeff)
  rcases hc_exists with ⟨c, hc⟩
  let vF : Fin n ⊕ Fin n → F := fun r => ∑ τ ∈ H, τ (c * u r)
  let v : Fin n ⊕ Fin n → Kbar := fun r => (vF r : Kbar)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv0
    apply hc
    have h0 : v r₀ = 0 := congrFun hv0 r₀
    exact Subtype.ext h0
  · intro r hne
    have hterm : ∀ τ ∈ H,
        (g⁻¹.val *ᵥ (fun k => ((τ (c * u k) : F) : Kbar))) r ≠ 0 → plane r = i₀ := by
      intro τ hτ htnz
      have hτi₀ : π (lift τ) i₀ = i₀ := (Finset.mem_filter.mp hτ).2
      have hvec : (fun k => ((τ (c * u k) : F) : Kbar)) =
          ((τ c : F) : Kbar) • (fun k => (galoisAction (lift τ) g).val k (Sum.inl i₀)) := by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, IntermediateField.coe_mul]
        congr 1
        change ((τ (u k) : F) : Kbar) = lift τ (g.val k (Sum.inl i₀))
        exact (τ.liftNormal_commutes Kbar (u k)).symm
      rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at htnz
      have hcol : (g⁻¹.val *ᵥ (fun k => (galoisAction (lift τ) g).val k (Sum.inl i₀))) r =
          (g⁻¹ * galoisAction (lift τ) g).val r (Sum.inl i₀) := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hcol] at htnz
      by_contra hpr
      have hzero : (g⁻¹ * galoisAction (lift τ) g).val r (Sum.inl i₀) = 0 :=
        hπ (lift τ) r (Sum.inl i₀) (by simpa [hτi₀] using hpr)
      rw [hzero, mul_zero] at htnz
      exact htnz rfl
    have hsum_eq : (g⁻¹.val *ᵥ v) r =
        ∑ τ ∈ H, (g⁻¹.val *ᵥ (fun k => ((τ (c * u k) : F) : Kbar))) r := by
      simp only [Matrix.mulVec, dotProduct, v, vF, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsum_eq] at hne
    obtain ⟨τ, hτ, htnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hterm τ hτ htnz
  · intro σ hσ r
    let τ₀ : F ≃ₐ[K] F := AlgEquiv.restrictNormalHom F σ
    have hτ₀_mem : τ₀ ∈ H := by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
      have hres : AlgEquiv.restrictNormalHom F (lift τ₀) = AlgEquiv.restrictNormalHom F σ :=
        hlift_res τ₀
      rw [hπ_eq _ _ hres, hσ]
    have hσv : σ (v r) = ((τ₀ (vF r) : F) : Kbar) :=
      (AlgEquiv.restrictNormalHom_apply F σ (vF r)).symm
    rw [hσv]
    congr 1
    simp only [vF, map_sum]
    refine Finset.sum_bij (fun τ _ => τ₀ * τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      exact hH_mul τ₀ hτ₀_mem τ hτ
    · intro τ₁ _ τ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      refine ⟨τ₀⁻¹ * τ, hH_mul τ₀⁻¹ (hH_inv τ₀ hτ₀_mem) τ hτ, by simp⟩
    · intro τ _
      rfl

end FixedVectorConstruction

end OMA.P_mo_221328

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_221328.main := by
  intro K _ _ n g hT
  open OMA.P_mo_221328 in
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  have hnorm : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      ∀ t ∈ diagonalTorus,
        (g⁻¹ * galoisAction σ g) * t * (g⁻¹ * galoisAction σ g)⁻¹ ∈ diagonalTorus := by
    intro σ t ht
    have h1 : galoisAction σ⁻¹ t ∈ diagonalTorus := (galoisAction_diagonalTorus σ⁻¹ t).mpr ht
    have h2 : g * galoisAction σ⁻¹ t * g⁻¹ ∈ conjugate g diagonalTorus := by
      show g⁻¹ * (g * galoisAction σ⁻¹ t * g⁻¹) * g ∈ diagonalTorus
      have : g⁻¹ * (g * galoisAction σ⁻¹ t * g⁻¹) * g = galoisAction σ⁻¹ t := by group
      rw [this]
      exact h1
    have h3 : galoisAction σ (g * galoisAction σ⁻¹ t * g⁻¹) ∈ conjugate g diagonalTorus :=
      (hT σ _).mpr h2
    change g⁻¹ * galoisAction σ (g * galoisAction σ⁻¹ t * g⁻¹) * g ∈ diagonalTorus at h3
    have h4 : galoisAction σ (g * galoisAction σ⁻¹ t * g⁻¹) =
        galoisAction σ g * t * (galoisAction σ g)⁻¹ := by
      rw [galoisAction_mul, galoisAction_mul, galoisAction_inv, ← galoisAction_trans]
      simp only [mul_inv_cancel]
      have hid : galoisAction (1 : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) t = t := by
        apply Subtype.ext; ext r c; rfl
      rw [hid]
    rw [h4] at h3
    have h5 : (g⁻¹ * galoisAction σ g) * t * (g⁻¹ * galoisAction σ g)⁻¹ =
        g⁻¹ * (galoisAction σ g * t * (galoisAction σ g)⁻¹) * g := by group
    rw [h5]
    exact h3
  have hπ_exists : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      ∃ π : Equiv.Perm (Fin n), IsPlaneMonomial (g⁻¹ * galoisAction σ g).val π :=
    fun σ => normalizer_diagonalTorus_isPlaneMonomial (g⁻¹ * galoisAction σ g) (hnorm σ)
  choose πFun hπFun using hπ_exists
  let π : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Equiv.Perm (Fin n) :=
    MonoidHom.mk' πFun (fun σ τ => by
      have hmul : g⁻¹ * galoisAction (σ * τ) g =
          (g⁻¹ * galoisAction σ g) * galoisAction σ (g⁻¹ * galoisAction τ g) := by
        rw [galoisAction_mul, galoisAction_inv, ← galoisAction_trans]
        group
      have h1 : IsPlaneMonomial (g⁻¹ * galoisAction (σ * τ) g).val (πFun (σ * τ)) :=
        hπFun (σ * τ)
      have h2 : IsPlaneMonomial (g⁻¹ * galoisAction (σ * τ) g).val (πFun σ * πFun τ) := by
        rw [hmul]
        exact isPlaneMonomial_mul (hπFun σ) (isPlaneMonomial_galoisAction σ (hπFun τ))
      exact isPlaneMonomial_unique h1 h2)
  have hπ : ∀ σ, IsPlaneMonomial (g⁻¹ * galoisAction σ g).val (π σ) := hπFun
  let sameOrbit : Fin n → Fin n → Prop := fun i j => ∃ σ, π σ i = j
  have hOrb_refl : ∀ i, sameOrbit i i := fun i => ⟨1, by simp⟩
  have hOrb_symm : ∀ i j, sameOrbit i j → sameOrbit j i := by
    rintro i j ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    rw [map_inv]
    exact Equiv.Perm.inv_eq_iff_eq.mpr hσ.symm
  have hOrb_trans : ∀ i j k, sameOrbit i j → sameOrbit j k → sameOrbit i k := by
    rintro i j k ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨τ * σ, ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, hσ, hτ]
  let orbSetoid : Setoid (Fin n) :=
    ⟨sameOrbit, ⟨hOrb_refl, fun h => hOrb_symm _ _ h, fun h1 h2 => hOrb_trans _ _ _ h1 h2⟩⟩
  let orbRep : Quotient orbSetoid → Fin n := fun q => Quotient.out q
  have hrep_mem : ∀ j : Fin n, sameOrbit (orbRep (Quotient.mk orbSetoid j)) j :=
    fun j => Quotient.exact (Quotient.out_eq (Quotient.mk orbSetoid j))
  choose τRep hτRep using hrep_mem
  have hvRep_ex : ∀ q : Quotient orbSetoid,
      ∃ v : Fin n ⊕ Fin n → AlgebraicClosure K,
        v ≠ 0 ∧
        (∀ r, (g⁻¹.val *ᵥ v) r ≠ 0 → plane r = orbRep q) ∧
        (∀ σ, π σ (orbRep q) = orbRep q → ∀ r, σ (v r) = v r) :=
    fun q => exists_nonzero_fixed_vector g π hπ (orbRep q)
  choose vRep hvRep_nz hvRep_supp hvRep_fix using hvRep_ex
  let v : Fin n → (Fin n ⊕ Fin n → AlgebraicClosure K) :=
    fun j r => τRep j (vRep (Quotient.mk orbSetoid j) r)
  have hv_nz : ∀ j, v j ≠ 0 := by
    intro j h0
    apply hvRep_nz (Quotient.mk orbSetoid j)
    ext r
    have hr := congrFun h0 r
    exact (map_eq_zero_iff (τRep j) (τRep j).injective).mp hr
  have hv_supp : ∀ j r, (g⁻¹.val *ᵥ v j) r ≠ 0 → plane r = j := by
    intro j r hne
    let q := Quotient.mk orbSetoid j
    let w : Fin n ⊕ Fin n → AlgebraicClosure K := g⁻¹.val *ᵥ vRep q
    have hvRep_eq : vRep q = g.val *ᵥ w := by
      simp only [w, Matrix.mulVec_mulVec]
      have hmul : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
      rw [hmul, Matrix.one_mulVec]
    have hv_eq : v j = (galoisAction (τRep j) g).val *ᵥ (fun k => τRep j (w k)) := by
      ext s
      change τRep j (vRep q s) = _
      rw [hvRep_eq]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      rfl
    rw [hv_eq, Matrix.mulVec_mulVec] at hne
    change ((g⁻¹ * galoisAction (τRep j) g).val *ᵥ (fun k => τRep j (w k))) r ≠ 0 at hne
    rw [Matrix.mulVec, dotProduct] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hk1 : (g⁻¹ * galoisAction (τRep j) g).val r k ≠ 0 := left_ne_zero_of_mul hk
    have hk2 : τRep j (w k) ≠ 0 := right_ne_zero_of_mul hk
    have hwk : w k ≠ 0 := fun h0 => hk2 (by rw [h0, map_zero])
    have hpk : plane k = orbRep q := hvRep_supp q k hwk
    by_contra hpr
    apply hk1
    apply hπ (τRep j) r k
    rw [hpk, hτRep j]
    exact hpr
  have hv_equiv : ∀ σ j r, σ (v j r) = v (π σ j) r := by
    intro σ j r
    let k := π σ j
    have hq : Quotient.mk orbSetoid j = Quotient.mk orbSetoid k :=
      Quotient.sound ⟨σ, rfl⟩
    let q := Quotient.mk orbSetoid j
    let γ := (τRep k)⁻¹ * σ * τRep j
    have hγ : π γ (orbRep q) = orbRep q := by
      have h1 : π (τRep j) (orbRep q) = j := hτRep j
      have h2 : π (τRep k) (orbRep q) = k := by
        simpa [q, hq] using hτRep k
      simp only [γ, map_mul, map_inv, Equiv.Perm.mul_apply, h1]
      exact Equiv.Perm.inv_eq_iff_eq.mpr h2.symm
    have hfix := hvRep_fix q γ hγ r
    have h2 := congrArg (τRep k) hfix
    change (τRep k * γ) (vRep q r) = (τRep k) (vRep q r) at h2
    have hmul : τRep k * γ = σ * τRep j := by simp only [γ]; group
    rw [hmul, AlgEquiv.mul_apply] at h2
    change σ (τRep j (vRep q r)) = τRep k (vRep (Quotient.mk orbSetoid k) r)
    rw [← hq]
    exact h2
  let a : Fin n → AlgebraicClosure K := fun j => (g⁻¹.val *ᵥ v j) (Sum.inl j)
  let c : Fin n → AlgebraicClosure K := fun j => (g⁻¹.val *ᵥ v j) (Sum.inr j)
  have hac_nz : ∀ j, a j ≠ 0 ∨ c j ≠ 0 := by
    intro j
    by_contra hboth
    push Not at hboth
    have hgv0 : g⁻¹.val *ᵥ v j = 0 := by
      ext r
      by_contra hne
      have hpr := hv_supp j r hne
      rcases r with i | i
      · simp only [plane_inl] at hpr; subst hpr; exact hne hboth.1
      · simp only [plane_inr] at hpr; subst hpr; exact hne hboth.2
    apply hv_nz j
    have hmul : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
    calc v j = (1 : Matrix _ _ _) *ᵥ v j := (Matrix.one_mulVec _).symm
      _ = (g.val * g⁻¹.val) *ᵥ v j := by rw [hmul]
      _ = g.val *ᵥ (g⁻¹.val *ᵥ v j) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hgv0, Matrix.mulVec_zero]
  classical
  let b : Fin n → AlgebraicClosure K := fun j => if a j ≠ 0 then 0 else -(c j)⁻¹
  let d : Fin n → AlgebraicClosure K := fun j => if a j ≠ 0 then (a j)⁻¹ else 0
  have hdet : ∀ j, a j * d j - c j * b j = 1 := by
    intro j
    by_cases ha : a j ≠ 0
    · simp [b, d, ha]
    · have hc : c j ≠ 0 := (hac_nz j).resolve_left ha
      push Not at ha
      simp [b, d, ha, mul_neg, mul_inv_cancel₀ hc]
  let h₀ : Sp n (AlgebraicClosure K) := mkLongRoot a b c d hdet
  have hh₀_mem : h₀ ∈ standardLongRootGroup := mkLongRoot_mem a b c d hdet
  let h : Sp n (AlgebraicClosure K) := g * h₀ * g⁻¹
  refine ⟨h, ?_, ?_⟩
  · show g⁻¹ * (g * h₀ * g⁻¹) * g ∈ standardLongRootGroup
    have : g⁻¹ * (g * h₀ * g⁻¹) * g = h₀ := by group
    rw [this]
    exact hh₀_mem
  · let g' : Sp n (AlgebraicClosure K) := g * h₀
    have hconj_eq : conjugate h (conjugate g standardBorel) = conjugate g' standardBorel := by
      ext x
      change g⁻¹ * (h⁻¹ * x * h) * g ∈ standardBorel ↔ g'⁻¹ * x * g' ∈ standardBorel
      have : g⁻¹ * (h⁻¹ * x * h) * g = g'⁻¹ * x * g' := by
        simp only [h, g']; group
      rw [this]
    rw [hconj_eq]
    have hg'_col : ∀ j r, g'.val r (Sum.inl j) = v j r := by
      intro j r
      have hgv : g.val *ᵥ (g⁻¹.val *ᵥ v j) = v j := by
        rw [Matrix.mulVec_mulVec]
        have hmul : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
        rw [hmul, Matrix.one_mulVec]
      have hr := congrFun hgv r
      rw [← hr]
      change (g.val * h₀.val) r (Sum.inl j) = (g.val *ᵥ (g⁻¹.val *ᵥ v j)) r
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : plane k = j
      · rcases k with i | i
        · simp only [plane_inl] at hk; subst hk; simp [h₀, mkLongRoot, a]
        · simp only [plane_inr] at hk; subst hk; simp [h₀, mkLongRoot, c]
      · have h0 : (g⁻¹.val *ᵥ v j) k = 0 := by
          by_contra hnz
          exact hk (hv_supp j k hnz)
        have h1 : h₀.val k (Sum.inl j) = 0 := hh₀_mem k (Sum.inl j) hk
        rw [h0, h1]
    intro σ x
    let u : Sp n (AlgebraicClosure K) := g'⁻¹ * galoisAction σ g'
    have hu_mono : IsPlaneMonomial u.val (π σ) := by
      have hu_eq : u = h₀⁻¹ * (g⁻¹ * galoisAction σ g) * galoisAction σ h₀ := by
        simp only [u, g', galoisAction_mul]
        group
      rw [hu_eq]
      have h1 : IsPlaneMonomial h₀⁻¹.val 1 := by
        simpa using isPlaneMonomial_inv ((isPlaneMonomial_one_iff h₀).mpr hh₀_mem)
      have h2 : IsPlaneMonomial (galoisAction σ h₀).val 1 :=
        (isPlaneMonomial_one_iff _).mpr ((galoisAction_standardLongRootGroup σ h₀).mpr hh₀_mem)
      simpa using isPlaneMonomial_mul (isPlaneMonomial_mul h1 (hπ σ)) h2
    have hu_borel : IsPlaneBorel u.val (π σ) := by
      refine ⟨hu_mono, fun j => ?_⟩
      change (g'⁻¹.val * (galoisAction σ g').val) (Sum.inr (π σ j)) (Sum.inl j) = 0
      rw [Matrix.mul_apply]
      have hcol : ∀ k, (galoisAction σ g').val k (Sum.inl j) = g'.val k (Sum.inl (π σ j)) := by
        intro k
        change σ (g'.val k (Sum.inl j)) = g'.val k (Sum.inl (π σ j))
        rw [hg'_col j k, hg'_col (π σ j) k]
        exact hv_equiv σ j k
      simp_rw [hcol]
      rw [← Matrix.mul_apply]
      have hmul : g'⁻¹.val * g'.val = 1 := congrArg Subtype.val (inv_mul_cancel g')
      rw [hmul]
      simp
    have hstep : g'⁻¹ * galoisAction σ x * g' =
        u * galoisAction σ (g'⁻¹ * x * g') * u⁻¹ := by
      simp only [u, galoisAction_mul, galoisAction_inv]
      group
    change g'⁻¹ * galoisAction σ x * g' ∈ standardBorel ↔ g'⁻¹ * x * g' ∈ standardBorel
    rw [hstep, isPlaneBorel_conj_standardBorel hu_borel, galoisAction_standardBorel]
