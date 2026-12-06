import OMAStatements.S_mo_26152

open OMA.S_mo_26152
open scoped BigOperators Matrix
open Matrix Finset Equiv

namespace OMA.P_mo_26152

lemma ordered {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    (∑ f : Fin d → Fin m, (A.submatrix f id).det * (B.submatrix f id).det) =
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * (Aᵀ * B).det := by
  classical
  let e (σ : Equiv.Perm (Fin d)) : ℝ := (Equiv.Perm.sign σ : ℤ)
  have base : (Aᵀ * B).det =
      ∑ f : Fin d → Fin m, (A.submatrix f id).det * ∏ i, B (f i) i := by
    conv_lhs => rw [Matrix.det_apply']
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.prod_univ_sum,
      Finset.mul_sum, Fintype.piFinset_univ]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Matrix.det_transpose (A.submatrix f id), Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    ring
  calc
    _ = ∑ σ : Equiv.Perm (Fin d), ∑ f : Fin d → Fin m,
        (A.submatrix f id).det * (e σ * ∏ i, B (f (σ i)) i) := by
      have H (f : Fin d → Fin m) : (B.submatrix f id).det =
          ∑ σ : Equiv.Perm (Fin d), e σ * ∏ i, B (f (σ i)) i := by
        simp [Matrix.det_apply', e]
      simp_rw [H, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ _σ : Equiv.Perm (Fin d), (Aᵀ * B).det := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [base]
      apply Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin m)))
      intro f
      have hdet : (A.submatrix (f ∘ σ) id).det =
          e σ * (A.submatrix f id).det := by
        exact Matrix.det_permute σ (A.submatrix f id)
      change _ = (A.submatrix (f ∘ σ) id).det * ∏ i, B (f (σ i)) i
      rw [hdet]
      ring
    _ = _ := by simp

lemma weighted {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (j : Fin d) :
    M.det ^ 2 * (M⁻¹ *ᵥ v) j = M.det * (M.updateCol j v).det := by
  by_cases h : M.det = 0
  · simp [h]
  · have H := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer M v (isUnit_iff_ne_zero.mpr h)) j
    rw [Matrix.cramer_apply] at H
    change M.det * (M⁻¹ *ᵥ v) j = _ at H
    rw [← H]
    ring

lemma wedge_sum {m : ℕ} (a b u v : Fin m → ℝ) :
    (∑ i, ∑ j, wedge a b i j * wedge u v i j) =
      2 * (dot a u * dot b v - dot a v * dot b u) := by
  classical
  unfold wedge dot
  have h (p q r s : Fin m → ℝ) :
      (∑ i, ∑ j, p i * q j * (r i * s j)) =
        (∑ i, p i * r i) * ∑ j, q j * s j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∑ i, ∑ j, ((a i * b j * (u i * v j) - a i * b j * (v i * u j)) -
        (b i * a j * (u i * v j) - b i * a j * (v i * u j))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, h]
      ring

lemma avg_eq {m : ℕ} (a b u v : Fin m → ℝ) :
    average a b u v = (2 * (dot a u * dot b v - dot a v * dot b u)) / mass a b := by
  unfold average
  congr 1
  rw [← wedge_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : wedge a b i j = 0
  · simp [h]
  · field_simp
    <;> ring

lemma mass_eq {m : ℕ} (a b : Fin m → ℝ) :
    mass a b = 2 * (dot a a * dot b b - dot a b * dot a b) := by
  unfold mass
  simp_rw [pow_two]
  rw [wedge_sum]
  congr 1
  have h : dot b a = dot a b := by simp [dot, mul_comm]
  rw [h]

lemma loss_expand {m : ℕ} (u y v : Fin m → ℝ) :
    loss (fun i => u i + v i) y =
      loss u y + 2 * (∑ i, (u i - y i) * v i) + dot v v := by
  unfold loss dot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end OMA.P_mo_26152

open OMA.P_mo_26152

theorem OMA.solution : type_of% @OMA.S_mo_26152.main := by
  constructor
  · intro m a b y hm
    dsimp only
    let p := average a b y b
    let q := average a b a y
    change ∀ s t : ℝ, loss (fun i => a i*p+b i*q) y ≤ _
    have symm (u v : Fin m → ℝ) : dot u v = dot v u := by simp [dot, mul_comm]
    have hp := avg_eq a b y b
    have hq := avg_eq a b a y
    rw [symm b y] at hp hq
    rw [symm b a] at hq
    have H := mass_eq a b
    have h1 : dot a a * p + dot a b * q = dot a y := by
      dsimp [p,q]
      rw [hp,hq]
      field_simp [ne_of_gt hm]
      rw [H]
      ring
    have h2 : dot a b * p + dot b b * q = dot y b := by
      dsimp [p,q]
      rw [hp,hq]
      field_simp [ne_of_gt hm]
      rw [H]
      ring
    have normal (z : Fin m → ℝ) :
        (∑ i, (a i*p+b i*q-y i)*z i) =
          dot a z*p + dot b z*q - dot y z := by
      unfold dot
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    intro s t
    have he := loss_expand (fun i => a i*p+b i*q) y (fun i => a i*(s-p)+b i*(t-q))
    have hz : (∑ i, (a i*p+b i*q-y i)*(a i*(s-p)+b i*(t-q))) = 0 := by
      calc
        _ = (∑ i, (a i*p+b i*q-y i)*a i)*(s-p) +
            (∑ i, (a i*p+b i*q-y i)*b i)*(t-q) := by
          simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [normal, normal, symm b a, symm y a]
          linear_combination (s-p)*h1 + (t-q)*h2
    rw [hz, mul_zero, add_zero] at he
    have heq : (fun i => a i*p+b i*q+(a i*(s-p)+b i*(t-q))) =
        (fun i => a i*s+b i*t) := by ext i; ring
    rw [heq] at he
    rw [he]
    have hn : 0 ≤ dot (fun i => a i*(s-p)+b i*(t-q)) (fun i => a i*(s-p)+b i*(t-q)) := by
      unfold dot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  constructor
  · intro m d A y h j
    classical
    let B := A.updateCol j y
    have hM : Aᵀ * B = (Aᵀ * A).updateCol j (Aᵀ *ᵥ y) := by
      ext i k
      by_cases hk : k = j <;>
        simp [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.updateCol_apply, hk]
    have hs (f : Fin d → Fin m) : B.submatrix f id =
        (A.submatrix f id).updateCol j (y ∘ f) := by
      ext i k
      simp [B, Matrix.updateCol_apply]
    have hn := ordered A B
    have hd := ordered A A
    simp_rw [hs, ← weighted] at hn
    simp_rw [← pow_two] at hd
    rw [hn,hd,hM]
    have hc : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hc]
    apply (eq_div_iff h).2
    have H := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer (Aᵀ*A) (Aᵀ *ᵥ y)
      (isUnit_iff_ne_zero.mpr h)) j
    rw [Matrix.cramer_apply] at H
    change (Aᵀ*A).det * _ = _ at H
    rw [mul_comm]
    exact H
  · intro m d A x y hn h
    have hp : prediction A (x+h) = fun i => prediction A x i + prediction A h i := by
      ext i
      simp [prediction, dot, mul_add, Finset.sum_add_distrib]
    have hz : (∑ i, (prediction A x i - y i) * prediction A h i) = 0 := by
      unfold prediction dot at *
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      simp_rw [← mul_assoc, ← Finset.sum_mul, hn j, zero_mul]
    rw [hp, loss_expand, hz, mul_zero, add_zero]
    refine ⟨rfl, ?_⟩
    intro k E hk hl he
    apply (le_div_iff₀ hk).2
    linarith
