import OMAStatements.S_mo_86444
import Mathlib

open OMA.S_mo_86444
open Matrix Filter Topology

namespace OMA.P_mo_86444

variable {h : ℕ}

lemma cyc0 (l : ℕ) (X : Matrix (Fin h) (Fin h) ℝ) : cyclicIsogenyMat l X 0 = 1 := by
  rw [cyclicIsogenyMat]

lemma cyc1 (l : ℕ) (X : Matrix (Fin h) (Fin h) ℝ) : cyclicIsogenyMat l X 1 = X := by
  rw [cyclicIsogenyMat]

lemma cyc2 (l : ℕ) (X : Matrix (Fin h) (Fin h) ℝ) :
    cyclicIsogenyMat l X 2 = X * X - ((l : ℝ) + 1) • 1 := by
  rw [cyclicIsogenyMat]

lemma cyc3 (l : ℕ) (X : Matrix (Fin h) (Fin h) ℝ) (k : ℕ) :
    cyclicIsogenyMat l X (k + 3) =
      X * cyclicIsogenyMat l X (k + 2) - (l : ℝ) • cyclicIsogenyMat l X (k + 1) := by
  rw [cyclicIsogenyMat]

lemma cyc_eig (l : ℕ) (X : Matrix (Fin h) (Fin h) ℝ) (z : Fin h → ℝ)
    (hz : X *ᵥ z = ((l : ℝ) + 1) • z) (k : ℕ) :
    cyclicIsogenyMat l X (k + 1) *ᵥ z = ((l : ℝ) ^ k * ((l : ℝ) + 1)) • z ∧
    cyclicIsogenyMat l X (k + 2) *ᵥ z = ((l : ℝ) ^ (k + 1) * ((l : ℝ) + 1)) • z := by
  induction k with
  | zero =>
    refine ⟨by rw [cyc1, hz]; simp, ?_⟩
    rw [cyc2, sub_mulVec, ← mulVec_mulVec, hz, mulVec_smul, hz, smul_mulVec, one_mulVec,
      smul_smul, ← sub_smul]
    congr 1; ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show k + 1 + 2 = k + 3 by ring, cyc3, sub_mulVec, ← mulVec_mulVec, ih.2, mulVec_smul, hz,
      smul_mulVec, ih.1, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring

lemma conj (l : ℕ) (A Di D : Matrix (Fin h) (Fin h) ℝ) (hDD : D * Di = 1) (hDD' : Di * D = 1) :
    ∀ k, Di * cyclicIsogenyMat l A k * D = cyclicIsogenyMat l (Di * A * D) k
  | 0 => by rw [cyc0, cyc0, Matrix.mul_one, hDD']
  | 1 => by rw [cyc1, cyc1]
  | 2 => by
    rw [cyc2, cyc2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hDD']
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D Di, hDD, Matrix.one_mul]
  | k + 3 => by
    rw [cyc3, cyc3, ← conj l A Di D hDD hDD' (k + 2), ← conj l A Di D hDD hDD' (k + 1)]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D Di, hDD, Matrix.one_mul]

lemma dd_nonneg (x : Fin h → ℝ) : 0 ≤ x ⬝ᵥ x := by
  unfold dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

noncomputable def nrm (x : Fin h → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

lemma nrm_nonneg (x : Fin h → ℝ) : 0 ≤ nrm x := Real.sqrt_nonneg _

lemma nrm_sq (x : Fin h → ℝ) : nrm x ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (dd_nonneg x)

lemma abs_le_of_sq_le' {β c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : β ^ 2 ≤ c ^ 2 * a * b) : |β| ≤ c * Real.sqrt a * Real.sqrt b := by
  have e : c ^ 2 * a * b = (c * Real.sqrt a * Real.sqrt b) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [e] at h
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this

lemma cs (x y : Fin h → ℝ) : |x ⬝ᵥ y| ≤ nrm x * nrm y := by
  have key : ∀ t : ℝ, 0 ≤ (x ⬝ᵥ x) * (t * t) + (2 * (x ⬝ᵥ y)) * t + (y ⬝ᵥ y) := by
    intro t
    have := dd_nonneg (t • x + y)
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm y x] at this
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  have h3 : (x ⬝ᵥ y) ^ 2 ≤ 1 ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by nlinarith
  have := abs_le_of_sq_le' zero_le_one (dd_nonneg x) (dd_nonneg y) h3
  rw [one_mul] at this
  exact this

lemma polar (S : Matrix (Fin h) (Fin h) ℝ) (u : Fin h → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hsym : ∀ x y, x ⬝ᵥ (S *ᵥ y) = (S *ᵥ x) ⬝ᵥ y)
    (hR : ∀ v, u ⬝ᵥ v = 0 → |v ⬝ᵥ (S *ᵥ v)| ≤ c * (v ⬝ᵥ v))
    (x y : Fin h → ℝ) (hx : u ⬝ᵥ x = 0) (hy : u ⬝ᵥ y = 0) :
    |x ⬝ᵥ (S *ᵥ y)| ≤ c * nrm x * nrm y := by
  have hyx : y ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (S *ᵥ y) := by rw [hsym, dotProduct_comm]
  have key : ∀ t : ℝ, 0 ≤ (2 * c * (x ⬝ᵥ x)) * (t * t) + (-4 * (x ⬝ᵥ (S *ᵥ y))) * t
      + 2 * c * (y ⬝ᵥ y) := by
    intro t
    have h1 := hR (t • x + y) (by rw [dotProduct_add, dotProduct_smul, hx, hy]; simp)
    have h2 := hR (t • x - y) (by rw [dotProduct_sub, dotProduct_smul, hx, hy]; simp)
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct,
      sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hyx, dotProduct_comm y x]
      at h1 h2
    rcases abs_le.mp h1 with ⟨_, h1b⟩
    rcases abs_le.mp h2 with ⟨h2a, _⟩
    nlinarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  have h3 : (x ⬝ᵥ (S *ᵥ y)) ^ 2 ≤ c ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by nlinarith
  exact abs_le_of_sq_le' hc (dd_nonneg x) (dd_nonneg y) h3

noncomputable def Yv (S : Matrix (Fin h) (Fin h) ℝ) (l : ℕ) (y : Fin h → ℝ) : ℕ → (Fin h → ℝ)
  | 0 => y
  | 1 => S *ᵥ y
  | k + 2 => S *ᵥ Yv S l y (k + 1) - (l : ℝ) • Yv S l y k

lemma Yv0 (S : Matrix (Fin h) (Fin h) ℝ) (l : ℕ) (y : Fin h → ℝ) : Yv S l y 0 = y := by
  rw [Yv]

lemma Yv1 (S : Matrix (Fin h) (Fin h) ℝ) (l : ℕ) (y : Fin h → ℝ) : Yv S l y 1 = S *ᵥ y := by
  rw [Yv]

lemma Yv2 (S : Matrix (Fin h) (Fin h) ℝ) (l : ℕ) (y : Fin h → ℝ) (k : ℕ) :
    Yv S l y (k + 2) = S *ᵥ Yv S l y (k + 1) - (l : ℝ) • Yv S l y k := by
  rw [Yv]

lemma Yv_orth (S : Matrix (Fin h) (Fin h) ℝ) (u : Fin h → ℝ) (l : ℕ)
    (hsym : ∀ x y, x ⬝ᵥ (S *ᵥ y) = (S *ᵥ x) ⬝ᵥ y) (hSu : S *ᵥ u = ((l : ℝ) + 1) • u)
    (y : Fin h → ℝ) (hy : u ⬝ᵥ y = 0) : ∀ k, u ⬝ᵥ Yv S l y k = 0
  | 0 => by rw [Yv0]; exact hy
  | 1 => by
    rw [Yv1, hsym, hSu, smul_dotProduct, hy, smul_zero]
  | k + 2 => by
    rw [Yv2, dotProduct_sub, dotProduct_smul, hsym, hSu, smul_dotProduct,
      Yv_orth S u l hsym hSu y hy (k + 1), Yv_orth S u l hsym hSu y hy k]
    simp

lemma Yv_J (S : Matrix (Fin h) (Fin h) ℝ) (l : ℕ)
    (hsym : ∀ x y, x ⬝ᵥ (S *ᵥ y) = (S *ᵥ x) ⬝ᵥ y) (y : Fin h → ℝ) : ∀ k : ℕ,
    Yv S l y (k + 1) ⬝ᵥ Yv S l y (k + 1) - Yv S l y (k + 1) ⬝ᵥ (S *ᵥ Yv S l y k)
      + (l : ℝ) * (Yv S l y k ⬝ᵥ Yv S l y k) = (l : ℝ) ^ (k + 1) * (y ⬝ᵥ y) := by
  intro k
  induction k with
  | zero =>
    rw [Yv1, Yv0]; ring
  | succ k ih =>
    have hPR := hsym (Yv S l y (k + 1)) (Yv S l y k)
    rw [Yv2]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (Yv S l y k) (S *ᵥ Yv S l y (k + 1))]
    linear_combination (l : ℝ) * ih + (l : ℝ) * hPR

lemma Yv_bound (S : Matrix (Fin h) (Fin h) ℝ) (u : Fin h → ℝ) (l : ℕ)
    (hsym : ∀ x y, x ⬝ᵥ (S *ᵥ y) = (S *ᵥ x) ⬝ᵥ y) (hSu : S *ᵥ u = ((l : ℝ) + 1) • u)
    (hR : ∀ v, u ⬝ᵥ v = 0 → |v ⬝ᵥ (S *ᵥ v)| ≤ 2 * Real.sqrt l * (v ⬝ᵥ v))
    (y : Fin h → ℝ) (hy : u ⬝ᵥ y = 0) :
    ∀ k : ℕ, nrm (Yv S l y k) ≤ ((k : ℝ) + 1) * Real.sqrt l ^ k * nrm y := by
  have hs0 : 0 ≤ Real.sqrt l := Real.sqrt_nonneg _
  have hss : Real.sqrt l ^ 2 = l := Real.sq_sqrt (Nat.cast_nonneg l)
  have step : ∀ k, nrm (Yv S l y (k + 1)) ≤
      Real.sqrt l * nrm (Yv S l y k) + Real.sqrt l ^ (k + 1) * nrm y := by
    intro k
    have hJ := Yv_J S l hsym y k
    have hβ := polar S u (2 * Real.sqrt l) (by positivity) hsym hR _ _
      (Yv_orth S u l hsym hSu y hy (k + 1)) (Yv_orth S u l hsym hSu y hy k)
    have hA := nrm_sq (Yv S l y (k + 1))
    have hB := nrm_sq (Yv S l y k)
    have hN := nrm_sq y
    have hb := (abs_le.mp hβ).2
    have e1 : Real.sqrt l ^ 2 * nrm (Yv S l y k) ^ 2 = (l : ℝ) * (Yv S l y k ⬝ᵥ Yv S l y k) := by
      rw [hss, hB]
    have e2 : (Real.sqrt l ^ (k + 1) * nrm y) ^ 2 = (l : ℝ) ^ (k + 1) * (y ⬝ᵥ y) := by
      rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, hss, hN]
    have hq : (nrm (Yv S l y (k + 1)) - Real.sqrt l * nrm (Yv S l y k)) ^ 2 ≤
        (Real.sqrt l ^ (k + 1) * nrm y) ^ 2 := by
      nlinarith
    have hM : 0 ≤ Real.sqrt l ^ (k + 1) * nrm y := by
      have := nrm_nonneg y; positivity
    have := Real.sqrt_le_sqrt hq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hM] at this
    linarith [le_abs_self (nrm (Yv S l y (k + 1)) - Real.sqrt l * nrm (Yv S l y k))]
  intro k
  induction k with
  | zero => rw [Yv0]; simp
  | succ k ih =>
    have hNy := nrm_nonneg y
    calc nrm (Yv S l y (k + 1)) ≤ Real.sqrt l * nrm (Yv S l y k) + Real.sqrt l ^ (k + 1) * nrm y :=
          step k
      _ ≤ Real.sqrt l * (((k : ℝ) + 1) * Real.sqrt l ^ k * nrm y) + Real.sqrt l ^ (k + 1) * nrm y := by
          gcongr
      _ = (((k + 1 : ℕ) : ℝ) + 1) * Real.sqrt l ^ (k + 1) * nrm y := by push_cast; ring

lemma T_Y (S : Matrix (Fin h) (Fin h) ℝ) (l : ℕ) (y : Fin h → ℝ) (k : ℕ) :
    cyclicIsogenyMat l S (k + 2) *ᵥ y = Yv S l y (k + 2) - Yv S l y k ∧
    cyclicIsogenyMat l S (k + 3) *ᵥ y = Yv S l y (k + 3) - Yv S l y (k + 1) := by
  induction k with
  | zero =>
    have e2 : cyclicIsogenyMat l S 2 *ᵥ y = Yv S l y 2 - Yv S l y 0 := by
      rw [cyc2, Yv2, Yv1, Yv0, sub_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec]
      module
    refine ⟨e2, ?_⟩
    rw [cyc3, sub_mulVec, ← mulVec_mulVec, smul_mulVec, e2, cyc1, Yv2 S l y 1, Yv1, Yv0,
      mulVec_sub]
    module
  | succ k ih =>
    have e1 : Yv S l y (k + 4) = S *ᵥ Yv S l y (k + 3) - (l : ℝ) • Yv S l y (k + 2) :=
      Yv2 S l y (k + 2)
    have e0 := Yv2 S l y k
    have c3 : cyclicIsogenyMat l S (k + 4) =
        S * cyclicIsogenyMat l S (k + 3) - (l : ℝ) • cyclicIsogenyMat l S (k + 2) :=
      cyc3 l S (k + 1)
    refine ⟨ih.2, ?_⟩
    show cyclicIsogenyMat l S (k + 4) *ᵥ y = Yv S l y (k + 4) - Yv S l y (k + 2)
    rw [c3, sub_mulVec, ← mulVec_mulVec, smul_mulVec, ih.1, ih.2, mulVec_sub, e1, e0]
    module

lemma T_bound (S : Matrix (Fin h) (Fin h) ℝ) (u : Fin h → ℝ) (l : ℕ) (hl : 1 ≤ (l : ℝ))
    (hsym : ∀ x y, x ⬝ᵥ (S *ᵥ y) = (S *ᵥ x) ⬝ᵥ y) (hSu : S *ᵥ u = ((l : ℝ) + 1) • u)
    (hR : ∀ v, u ⬝ᵥ v = 0 → |v ⬝ᵥ (S *ᵥ v)| ≤ 2 * Real.sqrt l * (v ⬝ᵥ v))
    (k : ℕ) (hk : 1 ≤ k) (x y : Fin h → ℝ) (hx : u ⬝ᵥ x = 0) (hy : u ⬝ᵥ y = 0) :
    |x ⬝ᵥ (cyclicIsogenyMat l S k *ᵥ y)| ≤ 2 * (k : ℝ) * Real.sqrt l ^ k * nrm x * nrm y ∧
      u ⬝ᵥ (cyclicIsogenyMat l S k *ᵥ y) = 0 := by
  have hYb := Yv_bound S u l hsym hSu hR y hy
  have hYo := Yv_orth S u l hsym hSu y hy
  have hs1 : 1 ≤ Real.sqrt l := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hl
  have hnx := nrm_nonneg x
  have hny := nrm_nonneg y
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases k with _ | k
  · have e : cyclicIsogenyMat l S (0 + 1) *ᵥ y = Yv S l y 1 := by rw [Yv1, zero_add, cyc1]
    rw [e]
    refine ⟨?_, hYo 1⟩
    have h1 := hYb 1
    calc |x ⬝ᵥ Yv S l y 1| ≤ nrm x * nrm (Yv S l y 1) := cs _ _
      _ ≤ nrm x * ((((1 : ℕ) : ℝ) + 1) * Real.sqrt l ^ 1 * nrm y) := by gcongr
      _ = 2 * (((0 + 1 : ℕ)) : ℝ) * Real.sqrt l ^ (0 + 1) * nrm x * nrm y := by push_cast; ring
  · have e := (T_Y S l y k).1
    rw [show k + 1 + 1 = k + 2 by ring, e]
    refine ⟨?_, by rw [dotProduct_sub, hYo, hYo, sub_zero]⟩
    have h1 := hYb (k + 2)
    have h2 := hYb k
    have c1 := cs x (Yv S l y (k + 2))
    have c2 := cs x (Yv S l y k)
    have hp : Real.sqrt l ^ k ≤ Real.sqrt l ^ (k + 2) := pow_le_pow_right₀ hs1 (by omega)
    have d1 : nrm x * nrm (Yv S l y (k + 2)) ≤
        nrm x * ((((k + 2 : ℕ) : ℝ) + 1) * Real.sqrt l ^ (k + 2) * nrm y) := by gcongr
    have d2 : nrm x * nrm (Yv S l y k) ≤ nrm x * (((k : ℝ) + 1) * Real.sqrt l ^ (k + 2) * nrm y) := by
      calc nrm x * nrm (Yv S l y k) ≤ nrm x * (((k : ℝ) + 1) * Real.sqrt l ^ k * nrm y) := by gcongr
        _ ≤ _ := by gcongr
    rw [dotProduct_sub]
    rcases abs_le.mp (c1.trans d1) with ⟨a1, a2⟩
    rcases abs_le.mp (c2.trans d2) with ⟨b1, b2⟩
    rw [abs_le]
    push_cast at a1 a2 b1 b2 ⊢
    constructor <;> nlinarith

end OMA.P_mo_86444

open OMA.P_mo_86444
theorem OMA.solution : type_of% @OMA.S_mo_86444.main := by
  intro h l hl w hw A hrow hdb hram
  have ha : ∀ i, 0 < Real.sqrt (w i) := fun i => Real.sqrt_pos.2 (hw i)
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hss : Real.sqrt l ^ 2 = (l : ℝ) := Real.sq_sqrt hl0
  have hs1 : 1 < Real.sqrt (l : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  set D : Matrix (Fin h) (Fin h) ℝ := diagonal (fun i => Real.sqrt (w i)) with hD
  set Di : Matrix (Fin h) (Fin h) ℝ := diagonal (fun i => (Real.sqrt (w i))⁻¹) with hDi
  have hDDi : D * Di = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (ha i).ne'
  have hDiD : Di * D = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (ha i).ne'
  have hS : symmBrandt w A = Di * A * D := by
    ext i j; simp [symmBrandt, hD, hDi, diagonal_mul, mul_diagonal]
  set S := symmBrandt w A with hSdef
  set u : Fin h → ℝ := fun i => (Real.sqrt (w i))⁻¹ with hu
  have hSsym : ∀ i j, S i j = S j i := by
    intro i j
    simp only [hSdef, symmBrandt, Matrix.of_apply]
    have hd := hdb i j
    have hwi : w i = Real.sqrt (w i) * Real.sqrt (w i) := (Real.mul_self_sqrt (hw i).le).symm
    have hwj : w j = Real.sqrt (w j) * Real.sqrt (w j) := (Real.mul_self_sqrt (hw j).le).symm
    have hAji : A j i = w j * ((w i)⁻¹ * A i j) := by
      rw [hd, ← mul_assoc, mul_inv_cancel₀ (hw j).ne', one_mul]
    have hAji' : A j i = (Real.sqrt (w j) * Real.sqrt (w j)) *
        (((Real.sqrt (w i))⁻¹ * (Real.sqrt (w i))⁻¹) * A i j) := by
      rw [hAji, Real.mul_self_sqrt (hw j).le, ← mul_inv, Real.mul_self_sqrt (hw i).le]
    rw [hAji']
    have := (ha i).ne'
    have := (ha j).ne'
    field_simp
  have hST : Sᵀ = S := by
    ext i j; rw [transpose_apply]; exact hSsym j i
  have hsym : ∀ x y, x ⬝ᵥ (S *ᵥ y) = (S *ᵥ x) ⬝ᵥ y := by
    intro x y; rw [dotProduct_mulVec, ← mulVec_transpose, hST]
  have hSu : S *ᵥ u = ((l : ℝ) + 1) • u := by
    funext i
    simp only [mulVec, dotProduct, hSdef, symmBrandt, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      hu]
    have : ∀ j, (Real.sqrt (w i))⁻¹ * A i j * Real.sqrt (w j) * (Real.sqrt (w j))⁻¹ =
        (Real.sqrt (w i))⁻¹ * A i j := fun j => by
      rw [mul_assoc, mul_inv_cancel₀ (ha j).ne', mul_one]
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.mul_sum, hrow i]; ring
  have hA1 : A *ᵥ (fun _ => (1 : ℝ)) = ((l : ℝ) + 1) • (fun _ => (1 : ℝ)) := by
    funext i; simp [mulVec, dotProduct, hrow i]
  have hR : ∀ v, u ⬝ᵥ v = 0 → |v ⬝ᵥ (S *ᵥ v)| ≤ 2 * Real.sqrt l * (v ⬝ᵥ v) := by
    intro v hv
    have e1 : ∑ i : Fin h, ∑ j : Fin h, v i * symmBrandt w A i j * v j = v ⬝ᵥ (S *ᵥ v) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, hSdef]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    have e2 : ∑ i : Fin h, v i ^ 2 = v ⬝ᵥ v := by simp [dotProduct, sq]
    have := hram v hv
    rwa [e1, e2] at this
  have hM : u ⬝ᵥ u = eichlerMass w := by
    unfold eichlerMass
    simp only [dotProduct, hu]
    apply Finset.sum_congr rfl; intro m _
    rw [← mul_inv, Real.mul_self_sqrt (hw m).le]
  have hMpos : ∀ j : Fin h, 0 < eichlerMass w := fun j =>
    Finset.sum_pos (fun i _ => inv_pos.2 (hw i)) ⟨j, Finset.mem_univ _⟩
  have hc_pos : ∀ k : ℕ, 0 < (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := fun k => by positivity
  -- clause 2
  have h2 : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin h,
      |cyclicIsogenyMat l A k i j / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) -
          eichlerStationary w j| ≤
        Real.sqrt (w i / w j) *
          (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1))) := by
    intro k hk i j
    have hMp := hMpos j
    set M := eichlerMass w with hMdef
    set c := (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) with hcdef
    have hcp : 0 < c := hc_pos k
    set T := cyclicIsogenyMat l S k with hTdef
    have hTu : T *ᵥ u = c • u := by
      rw [hTdef, hcdef]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simpa using (cyc_eig l S u hSu m).1
    have hconj : Di * cyclicIsogenyMat l A k * D = T := by
      rw [hTdef, conj l A Di D hDDi hDiD k, ← hS]
    have hN : cyclicIsogenyMat l A k = D * T * Di := by
      rw [← hconj]
      calc cyclicIsogenyMat l A k = (D * Di) * cyclicIsogenyMat l A k * (D * Di) := by
            rw [hDDi, Matrix.one_mul, Matrix.mul_one]
        _ = D * (Di * cyclicIsogenyMat l A k * D) * Di := by simp only [Matrix.mul_assoc]
    have hNij : cyclicIsogenyMat l A k i j = Real.sqrt (w i) * T i j * (Real.sqrt (w j))⁻¹ := by
      rw [hN, mul_diagonal, diagonal_mul]
    set v : Fin h → (Fin h → ℝ) := fun m => Pi.single m 1 - (u m / M) • u with hv
    have hvo : ∀ m, u ⬝ᵥ v m = 0 := by
      intro m
      simp only [hv, dotProduct_sub, dotProduct_smul, dotProduct_single, hM, smul_eq_mul]
      field_simp
      ring
    have hvn : ∀ m, nrm (v m) ≤ 1 := by
      intro m
      have h1 : v m ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hvo m
      have e : v m ⬝ᵥ v m = 1 - u m ^ 2 / M := by
        calc v m ⬝ᵥ v m = v m ⬝ᵥ (Pi.single m 1 - (u m / M) • u) := rfl
          _ = (v m) m - (u m / M) * (v m ⬝ᵥ u) := by
            rw [dotProduct_sub, dotProduct_single, dotProduct_smul, mul_one, smul_eq_mul]
          _ = 1 - u m ^ 2 / M := by
            rw [h1, mul_zero, sub_zero]
            simp only [hv, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
            ring
      unfold nrm
      rw [e, show (1 : ℝ) = Real.sqrt 1 by simp]
      apply Real.sqrt_le_sqrt
      have : 0 ≤ u m ^ 2 / M := by positivity
      linarith
    have he : ∀ m, Pi.single m (1 : ℝ) = v m + (u m / M) • u := by
      intro m; simp [hv]
    have hTb := T_bound S u l (by linarith) hsym hSu hR k hk (v i) (v j) (hvo i) (hvo j)
    set E := v i ⬝ᵥ (T *ᵥ v j) with hE
    have hTij : T i j = E + c * (u i * u j / M) := by
      have : T i j = Pi.single i (1 : ℝ) ⬝ᵥ (T *ᵥ Pi.single j 1) := by
        rw [single_dotProduct, mulVec_single]; simp
      have hvi : v i ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hvo i
      have hTb2 : u ⬝ᵥ (T *ᵥ v j) = 0 := hTb.2
      rw [this, he i, he j, mulVec_add, mulVec_smul, hTu]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hTb2, hM, hvi]
      rw [hE]
      field_simp
      ring
    have hEb : |E| ≤ 2 * (k : ℝ) * Real.sqrt l ^ k := by
      have := hTb.1
      have h1 := hvn i
      have h2 := hvn j
      have h3 := nrm_nonneg (v i)
      have h4 := nrm_nonneg (v j)
      have h5 : 0 ≤ 2 * (k : ℝ) * Real.sqrt l ^ k := by positivity
      calc |E| ≤ 2 * (k : ℝ) * Real.sqrt l ^ k * nrm (v i) * nrm (v j) := this
        _ ≤ 2 * (k : ℝ) * Real.sqrt l ^ k * 1 * 1 := by gcongr
        _ = _ := by ring
    have hwj : (w j)⁻¹ = (Real.sqrt (w j))⁻¹ * (Real.sqrt (w j))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (hw j).le]
    have key : cyclicIsogenyMat l A k i j / c - eichlerStationary w j =
        (Real.sqrt (w i) / Real.sqrt (w j)) * (E / c) := by
      rw [hNij, hTij]
      unfold eichlerStationary
      rw [← hMdef, hwj]
      simp only [hu]
      have := (ha i).ne'
      have := (ha j).ne'
      field_simp
      ring
    rw [key, Real.sqrt_div (hw i).le, abs_mul, abs_of_pos (div_pos (ha i) (ha j)), abs_div,
      abs_of_pos hcp]
    gcongr
  refine ⟨?_, h2, ?_⟩
  · intro k hk i
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := congrFun (cyc_eig l A _ hA1 m).1 i
    simpa [mulVec, dotProduct] using this
  · set g : ℕ → ℝ := fun k =>
      2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) with hg
    have hlim : Tendsto (fun k : ℕ => (k : ℝ) / Real.sqrt (l : ℝ) ^ k) atTop (𝓝 0) := by
      have := tendsto_pow_const_div_const_pow_of_one_lt 1 hs1
      simpa using this
    have hgt : Tendsto g atTop (𝓝 0) := by
      have h' := hlim.const_mul (2 * (l : ℝ) / ((l : ℝ) + 1))
      rw [mul_zero] at h'
      refine h'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [hg, Nat.add_sub_cancel]
      have hsp : 0 < Real.sqrt (l : ℝ) := by linarith
      generalize Real.sqrt (l : ℝ) = s at hsp hss ⊢
      rw [← hss]
      field_simp
      ring
    have hev : ∀ᶠ k in atTop, ∀ i j : Fin h,
        Real.sqrt (w i / w j) * g k < eichlerStationary w j := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      have h' := hgt.const_mul (Real.sqrt (w i / w j))
      rw [mul_zero] at h'
      exact h'.eventually (gt_mem_nhds (div_pos (inv_pos.2 (hw j)) (hMpos j)))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
    refine ⟨K, fun k hk i j => ?_⟩
    obtain ⟨h1, hk1⟩ := hK k hk
    have hb := (abs_le.mp (h2 k hk1 i j)).1
    have hlt := h1 i j
    have : 0 < cyclicIsogenyMat l A k i j / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) := by
      simp only [hg] at hlt
      linarith
    exact (div_pos_iff_of_pos_right (hc_pos k)).mp this
