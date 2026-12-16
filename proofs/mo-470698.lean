import OMAStatements.S_mo_470698

namespace OMA.P_mo_470698

open OMA.S_mo_470698
open scoped BigOperators

private noncomputable def signC {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

private theorem sum_alternants {n : ℕ} (c : (Fin n → ℤ) → ℂ)
    (hc : ∀ (k : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), c (k ∘ σ) = c k)
    (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0) (f : ℂ)
    (hf : HasSum (fun k => c k * fourierMonomial x k) f) :
    HasSum (fun k => c k * alternant x (fun i => k i + (i.val : ℤ)))
      (f * (Matrix.vandermonde x).det) := by
  classical
  let weight (σ : Equiv.Perm (Fin n)) : ℂ :=
    signC σ * ∏ i : Fin n, x (σ i) ^ i.val
  have hperm (σ : Equiv.Perm (Fin n)) (k : Fin n → ℤ) :
      (∏ i, x (σ i) ^ k i) = fourierMonomial x (k ∘ σ.symm) := by
    unfold fourierMonomial
    exact Fintype.prod_equiv σ _ _ (fun i => by simp)
  have hreindex (σ : Equiv.Perm (Fin n)) :
      HasSum (fun k => c k * ∏ i, x (σ i) ^ k i) f := by
    let e := Equiv.piCongrLeft' (fun _ : Fin n => ℤ) σ
    have h := e.hasSum_iff.mpr hf
    refine h.congr_fun ?_
    intro k
    change (c k * ∏ i, x (σ i) ^ k i) =
      c (k ∘ σ.symm) * fourierMonomial x (k ∘ σ.symm)
    rw [hc, hperm]
  have hs (σ : Equiv.Perm (Fin n)) :
      HasSum (fun k => (c k * ∏ i, x (σ i) ^ k i) * weight σ) (f * weight σ) :=
    (hreindex σ).mul_right (weight σ)
  have hV : (Matrix.vandermonde x).det = ∑ σ, weight σ := by
    rw [Matrix.det_apply']
    rfl
  rw [hV, Finset.mul_sum]
  have h := hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (fun σ _ => hs σ)
  refine h.congr_fun ?_
  intro k
  unfold alternant
  rw [Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hfactor :
      (∏ i : Fin n, x (σ i) ^ (k i + (i.val : ℤ))) =
        (∏ i, x (σ i) ^ k i) * (∏ i : Fin n, x (σ i) ^ i.val) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [zpow_add₀ (hx (σ i)), zpow_natCast])
  simp only [Matrix.of_apply, hfactor]
  unfold weight signC
  ring

private theorem sort_exponents {n : ℕ} (d : Fin n → ℤ) (hd : Function.Injective d) :
    ∃ (m : ℤ) (parts : Fin n → ℕ) (σ : Equiv.Perm (Fin n)), Monotone parts ∧
      ∀ i, d i = m + (parts (σ i) : ℤ) + ((σ i).val : ℤ) := by
  classical
  let values : Finset ℤ := Finset.univ.image d
  have hcard : values.card = n := by
    simp [values, Finset.card_image_of_injective _ hd]
  let sorted := values.orderIsoOfFin hcard
  let toValues (i : Fin n) : ↥values := ⟨d i, Finset.mem_image_of_mem d (Finset.mem_univ i)⟩
  have hbij : Function.Bijective toValues := by
    constructor
    · intro i j hij
      exact hd (congrArg Subtype.val hij)
    · rintro ⟨y, hy⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, rfl⟩
  let σ := (Equiv.ofBijective toValues hbij).trans sorted.symm.toEquiv
  let g (i : Fin n) : ℤ := (sorted i : ℤ) - (i.val : ℤ)
  have hg : Monotone g := by
    cases n with
    | zero =>
      intro i
      exact Fin.elim0 i
    | succ n =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hlt : (sorted i.castSucc : ℤ) < (sorted i.succ : ℤ) :=
        sorted.strictMono i.castSucc_lt_succ
      dsimp [g]
      omega
  obtain ⟨m, hm⟩ := Finite.bddBelow_range g
  have hm' (i : Fin n) : m ≤ g i := hm (Set.mem_range_self i)
  let parts (i : Fin n) := (g i - m).toNat
  have hparts (i : Fin n) : (parts i : ℤ) = g i - m :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm' i))
  have hsort (i : Fin n) : (sorted (σ i) : ℤ) = d i := by
    change (sorted (sorted.symm (toValues i)) : ℤ) = d i
    rw [OrderIso.apply_symm_apply]
  refine ⟨m, parts, σ, ?_, ?_⟩
  · intro i j hij
    have h := hg hij
    have hi := hparts i
    have hj := hparts j
    omega
  · intro i
    rw [hparts]
    dsimp [g]
    rw [hsort]
    ring

private theorem alternant_shift {n : ℕ} (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0)
    (m : ℤ) (b : Fin n → ℤ) :
    alternant x (fun j => m + b j) = (∏ i, x i) ^ m * alternant x b := by
  unfold alternant
  simp_rw [zpow_add₀ (hx _)]
  rw [← Finset.prod_zpow]
  exact Matrix.det_mul_column (fun i => x i ^ m) (Matrix.of fun i j => x i ^ b j)

private theorem alternant_perm {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) :
    alternant x (b ∘ σ) = signC σ * alternant x b := by
  exact Matrix.det_permute' σ (Matrix.of fun i j => x i ^ b j)

private theorem quotient_formula {n : ℕ} (d : Fin n → ℤ) (hd : Function.Injective d) :
    ∃ (m : ℤ) (parts : Fin n → ℕ) (σ : Equiv.Perm (Fin n)), Monotone parts ∧
      (∀ i, d i = m + (parts (σ i) : ℤ) + ((σ i).val : ℤ)) ∧
      ∀ (x : Fin n → ℂ), (∀ i, x i ≠ 0) → Function.Injective x →
      alternant x d / (Matrix.vandermonde x).det =
        signC σ * (∏ i, x i) ^ m * schur x parts := by
  obtain ⟨m, parts, σ, hm, hsort⟩ := sort_exponents d hd
  refine ⟨m, parts, σ, hm, hsort, ?_⟩
  intro x hx _
  let b (i : Fin n) : ℤ := (parts i : ℤ) + (i.val : ℤ)
  have h : d = (fun i => m + b i) ∘ σ := by
    funext i
    simpa only [Function.comp_apply, b, ← add_assoc] using hsort i
  rw [h, alternant_perm, alternant_shift x hx]
  unfold schur
  change (signC σ * ((∏ i, x i) ^ m * alternant x b)) / (Matrix.vandermonde x).det =
    signC σ * (∏ i, x i) ^ m * (alternant x b / (Matrix.vandermonde x).det)
  simp only [div_eq_mul_inv, mul_assoc]

theorem expansion : type_of% @OMA.S_mo_470698.main := by
  constructor
  · intro n c hc x hx f hf
    have h := sum_alternants c hc x hx f hf
    refine ⟨h, fun hdist => ?_⟩
    have hV := Matrix.det_vandermonde_ne_zero_iff.mpr hdist
    have h' := h.div_const (Matrix.vandermonde x).det
    rw [mul_div_cancel_right₀ f hV] at h'
    exact h'.congr_fun (fun _ => (mul_div_assoc ..).symm)
  · intro n d
    refine ⟨?_, quotient_formula d⟩
    intro hd x
    have hrep : ∃ i j, d i = d j ∧ i ≠ j := by
      by_contra hn
      apply hd
      intro i j hij
      by_contra hne
      exact hn ⟨i, j, hij, hne⟩
    obtain ⟨i, j, hij, hne⟩ := hrep
    exact Matrix.det_zero_of_column_eq hne (fun k => by
      simp only [Matrix.of_apply, hij])

end OMA.P_mo_470698

theorem OMA.solution : type_of% @OMA.S_mo_470698.main :=
  OMA.P_mo_470698.expansion
