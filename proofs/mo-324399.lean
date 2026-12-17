import OMAStatements.S_mo_324399
import Mathlib

open OMA.S_mo_324399

namespace OMA.P_mo_324399

def bz (m : ℕ) : Fin m → ℝ := fun i => if i.val = 0 then 1 else 0

def gmap {k : ℕ} (x : Fin (k+1) → ℝ) : Fin (k+1) → ℝ := fun i => 2 * x 0 * x i - bz (k+1) i

noncomputable def mu {k : ℕ} (x y : Fin (k+1) → ℝ) : Fin (k+1) → ℝ :=
  @ite _ (y = bz (k+1)) (Classical.propDecidable _) (gmap x) y

lemma bz_zero (k : ℕ) : bz (k+1) 0 = 1 := by simp [bz]

lemma bz_succ (k : ℕ) (i : Fin k) : bz (k+1) i.succ = 0 := by simp [bz]

lemma tp_zero {k : ℕ} (v : Fin (k+1) → ℝ) : tangentProj v 0 = 0 := by simp [tangentProj]

lemma tp_succ {k : ℕ} (v : Fin (k+1) → ℝ) (i : Fin k) : tangentProj v i.succ = v i.succ := by
  simp [tangentProj]

lemma gmap_bz (k : ℕ) : gmap (bz (k+1)) = bz (k+1) := by
  funext i
  refine Fin.cases (motive := fun i => gmap (bz (k+1)) i = bz (k+1) i) ?_ (fun j => ?_) i
  · simp only [gmap, bz_zero]; norm_num
  · simp only [gmap, bz_zero, bz_succ]; norm_num

lemma mu_left {k : ℕ} (y : Fin (k+1) → ℝ) : mu (bz (k+1)) y = y := by
  by_cases h : y = bz (k+1)
  · rw [mu, if_pos h, gmap_bz, h]
  · rw [mu, if_neg h]

lemma mu_right {k : ℕ} (x : Fin (k+1) → ℝ) : mu x (bz (k+1)) = gmap x := by
  rw [mu, if_pos rfl]

lemma ns_split {k : ℕ} (v x : Fin (k+1) → ℝ) (a c : ℝ) (h0 : v 0 = a)
    (hs : ∀ i : Fin k, v i.succ = c * x i.succ) :
    normSq v = a ^ 2 + c ^ 2 * ∑ i : Fin k, x i.succ * x i.succ := by
  unfold normSq dot
  rw [Fin.sum_univ_succ, h0, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [hs]; ring

lemma sphere_split {k : ℕ} (x : Fin (k+1) → ℝ) :
    normSq x = x 0 ^ 2 + ∑ i : Fin k, x i.succ * x i.succ := by
  rw [ns_split x x (x 0) 1 rfl (fun i => (one_mul _).symm)]; ring

lemma S_nonneg {k : ℕ} (x : Fin (k+1) → ℝ) : 0 ≤ ∑ i : Fin k, x i.succ * x i.succ :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

lemma gmap_sphere {k : ℕ} (x : Fin (k+1) → ℝ) (hx : normSq x = 1) : normSq (gmap x) = 1 := by
  have h1 := hx
  rw [sphere_split] at h1
  rw [ns_split (gmap x) x (2 * x 0 * x 0 - 1) (2 * x 0) ?_ ?_]
  · linear_combination (4 * x 0 ^ 2) * h1
  · simp only [gmap, bz_zero]
  · intro i; simp only [gmap, bz_succ]; ring

lemma gmap_iff {k : ℕ} (x : Fin (k+1) → ℝ) :
    gmap x = bz (k+1) ↔ x = bz (k+1) ∨ x = fun i => -bz (k+1) i := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [gmap, bz_zero] at h0
    have hs : ∀ i : Fin k, x i.succ = 0 := by
      intro i
      have h2 := congrFun h i.succ
      simp only [gmap, bz_succ] at h2
      have h3 : 2 * x 0 * x i.succ = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exfalso
        have : x 0 = 0 := by linarith
        rw [this] at h0; linarith
      · exact h4
    have hq : (x 0 - 1) * (x 0 + 1) = 0 := by linear_combination h0 / 2
    rcases mul_eq_zero.1 hq with h1 | h1
    · left
      funext i
      refine Fin.cases (motive := fun i => x i = bz (k+1) i) ?_ (fun j => ?_) i
      · rw [bz_zero]; linarith
      · rw [hs j, bz_succ]
    · right
      funext i
      refine Fin.cases (motive := fun i => x i = -bz (k+1) i) ?_ (fun j => ?_) i
      · rw [bz_zero]; linarith
      · rw [hs j, bz_succ]; norm_num
  · rintro (rfl | rfl)
    · exact gmap_bz k
    · funext i
      refine Fin.cases (motive := fun i => gmap (fun i => -bz (k+1) i) i = bz (k+1) i)
        ?_ (fun j => ?_) i
      · simp only [gmap, bz_zero]; norm_num
      · simp only [gmap, bz_zero, bz_succ]; norm_num

theorem key (m : ℕ) (hm : 0 < m) : ∃ μ : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ),
    (∀ x y, normSq x = 1 → normSq y = 1 → normSq (μ x y) = 1) ∧
    (∀ y, normSq y = 1 → (μ (bz m) y = bz m ↔ y = bz m)) ∧
    (∃ C₂ : ℝ, ∀ y, normSq y = 1 →
      normSq (fun i => μ (bz m) y i -
        (bz m i + (1:ℝ) * tangentProj (fun j => y j - bz m j) i)) ≤
        C₂ * (normSq (fun j => y j - bz m j)) ^ 2) ∧
    (∀ x, normSq x = 1 → (μ x (bz m) = bz m ↔ x = bz m ∨ x = fun i => -bz m i)) ∧
    (∃ C₁ : ℝ,
      (∀ x, normSq x = 1 →
        normSq (fun i => μ x (bz m) i -
          (bz m i + (2:ℝ) * tangentProj (fun j => x j - bz m j) i)) ≤
          C₁ * (normSq (fun j => x j - bz m j)) ^ 2) ∧
      (∀ x, normSq x = 1 →
        normSq (fun i => μ x (bz m) i -
          (bz m i + (-2:ℝ) * tangentProj (fun j => x j + bz m j) i)) ≤
          C₁ * (normSq (fun j => x j + bz m j)) ^ 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨mu, ?_, ?_, ⟨1, ?_⟩, ?_, ⟨4, ?_, ?_⟩⟩
  · intro x y hx hy
    by_cases h : y = bz (k+1)
    · rw [mu, if_pos h]; exact gmap_sphere x hx
    · rw [mu, if_neg h]; exact hy
  · intro y _
    rw [mu_left]
  · intro y hy
    have h1 := hy
    rw [sphere_split] at h1
    have hS := S_nonneg y
    rw [ns_split _ y (y 0 - 1) 0 ?_ ?_, ns_split _ y (y 0 - 1) 1 ?_ ?_]
    · have e : ∑ i : Fin k, y i.succ * y i.succ = 1 - y 0 ^ 2 := by linarith
      rw [e]
      nlinarith [sq_nonneg (1 - y 0)]
    · simp only [bz_zero]
    · intro i; simp only [bz_succ]; ring
    · simp only [mu_left, bz_zero, tp_zero]; ring
    · intro i; simp only [mu_left, bz_succ, tp_succ]; ring
  · intro x _
    rw [mu_right]; exact gmap_iff x
  · intro x hx
    have h1 := hx
    rw [sphere_split] at h1
    have hS := S_nonneg x
    rw [ns_split _ x (2 * x 0 * x 0 - 1 - 1) (2 * x 0 - 2) ?_ ?_,
      ns_split _ x (x 0 - 1) 1 ?_ ?_]
    · have e : ∑ i : Fin k, x i.succ * x i.succ = 1 - x 0 ^ 2 := by linarith
      rw [e]
      have ha : 0 ≤ 1 - x 0 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg ha ha) ha]
    · simp only [bz_zero]
    · intro i; simp only [bz_succ]; ring
    · simp only [mu_right, gmap, bz_zero, tp_zero]; ring
    · intro i; simp only [mu_right, gmap, bz_succ, tp_succ]; ring
  · intro x hx
    have h1 := hx
    rw [sphere_split] at h1
    have hS := S_nonneg x
    rw [ns_split _ x (2 * x 0 * x 0 - 1 - 1) (2 * x 0 + 2) ?_ ?_,
      ns_split _ x (x 0 + 1) 1 ?_ ?_]
    · have e : ∑ i : Fin k, x i.succ * x i.succ = 1 - x 0 ^ 2 := by linarith
      rw [e]
      have hb : 0 ≤ 1 + x 0 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg hb hb) hb]
    · simp only [bz_zero]
    · intro i; simp only [bz_succ]; ring
    · simp only [mu_right, gmap, bz_zero, tp_zero]; ring
    · intro i; simp only [mu_right, gmap, bz_succ, tp_succ]; ring

lemma ns_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ normSq x := by
  unfold normSq dot; exact
  Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

lemma ns_zero (m : ℕ) : normSq (fun _ : Fin m => (0:ℝ)) = 0 := by simp [normSq, dot]

lemma ns_div {m : ℕ} (x : Fin m → ℝ) (s : ℝ) :
    normSq (fun j => x j / s) = normSq x / s ^ 2 := by
  unfold normSq dot
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _; ring

lemma ns_mul {m : ℕ} (w : Fin m → ℝ) (c : ℝ) :
    normSq (fun i => c * w i) = c ^ 2 * normSq w := by
  unfold normSq dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

lemma unit_of {m : ℕ} (x : Fin m → ℝ) (hx : normSq x ≠ 0) :
    normSq (fun j => x j / Real.sqrt (normSq x)) = 1 := by
  rw [ns_div, Real.sq_sqrt (ns_nonneg x)]
  exact div_self hx

lemma f1_norm {m : ℕ} (μ : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hsph : ∀ x y, normSq x = 1 → normSq y = 1 → normSq (μ x y) = 1)
    (x y : Fin m → ℝ) :
    normSq (fun i => 2 * Real.sqrt (normSq x) * Real.sqrt (normSq y) *
      μ (fun j => x j / Real.sqrt (normSq x)) (fun j => y j / Real.sqrt (normSq y)) i) =
      4 * normSq x * normSq y := by
  rw [ns_mul]
  have hc : (2 * Real.sqrt (normSq x) * Real.sqrt (normSq y)) ^ 2 =
      4 * normSq x * normSq y := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (ns_nonneg x), Real.sq_sqrt (ns_nonneg y)]; ring
  rw [hc]
  by_cases hx : normSq x = 0
  · rw [hx]; ring
  by_cases hy : normSq y = 0
  · rw [hy]; ring
  rw [hsph _ _ (unit_of x hx) (unit_of y hy)]; ring

end OMA.P_mo_324399

open OMA.P_mo_324399 in
theorem OMA.solution : type_of% @OMA.S_mo_324399.main := by
  intro n hn
  obtain ⟨μ, hsph, hL, ⟨C₂, hC₂⟩, hR, ⟨C₁, hC1a, hC1b⟩⟩ := key (2 * n) (by omega)
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  have e1 : orientSign ((2:ℝ) ^ (2 * n - 1)) = 1 := by
    unfold orientSign; rw [if_pos (by positivity)]
  have e2 : orientSign ((-2:ℝ) ^ (2 * n - 1)) = -1 := by
    unfold orientSign
    have hp : (0:ℝ) < 2 ^ (2 * n - 1) := by positivity
    rw [hodd.neg_pow, if_neg (by linarith), if_pos (by linarith)]
  have e3 : orientSign ((1:ℝ) ^ (2 * n - 1)) = 1 := by
    unfold orientSign; rw [one_pow, if_pos one_pos]
  refine ⟨μ, fun p => (fun i => 2 * Real.sqrt (normSq p.1) * Real.sqrt (normSq p.2) *
      μ (fun j => p.1 j / Real.sqrt (normSq p.1)) (fun j => p.2 j / Real.sqrt (normSq p.2)) i,
      normSq p.1 - normSq p.2), 2, -2, 1, hsph, ?_, ?_, ?_, fun x y _ _ _ => rfl, ?_, hL,
      one_ne_zero, ⟨C₂, hC₂⟩, hR, by norm_num, by norm_num, ⟨C₁, hC1a, hC1b⟩, ?_⟩
  · intro x y h
    dsimp only
    rw [f1_norm μ hsph x y]
    linear_combination (normSq x + normSq y + 1) * h
  · intro y hy
    simp only [ns_zero, hy, Real.sqrt_zero, mul_zero, zero_mul, Prod.mk.injEq]
    norm_num
  · intro x hx
    simp only [ns_zero, hx, Real.sqrt_zero, mul_zero, zero_mul, Prod.mk.injEq]
    norm_num
  · intro x y h
    dsimp only
    rw [f1_norm μ hsph x y]
    constructor
    · linear_combination (normSq x + normSq y - 1) * h
    · linear_combination (normSq x + normSq y - 1) * h
  · rw [e1, e2, e3]; norm_num
