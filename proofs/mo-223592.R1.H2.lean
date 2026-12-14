import OMAReductions.R_mo_223592_R1

/-!
# Zero-Lie-product cyclic identity on unital `C*`-algebras (`mo-223592.R1.H2`)

We prove that for every unital `C*`-algebra `A` and every continuous bilinear functional
`φ : A →L[ℂ] StrongDual ℂ A` vanishing on commuting pairs (`a * b = b * a → φ a b = 0`),
the cyclic identity
  `φ (a * b) c + φ (b * c) a + φ (c * a) b = 0`
holds for all `a, b, c : A`.

Proof outline:
1. **Algebraic lemma**: For any `f, g, h : A` satisfying `f * g = g * f = g`,
   `f * h = h * f = 0`, and `g * h = h * g = 0`, setting `e = g + h`, the cyclic functional
   `cyc φ f (e * x * e) (e * y * e) = 0` for all `x, y : A`. This is proven purely
   algebraically by expanding `(e * x * e)` and `(e * y * e)` into four Peirce-like blocks
   and using commuting perturbations `f + u` (where `u = g * z * h` or `h * z * g`).
2. **Orthogonal sum norm bounds in `C*`-algebras**: If `y i` are pairwise orthogonal
   self-adjoint elements with `‖y i‖ ≤ C`, then `‖∑ i, y i‖ ≤ C` (via `‖s ^ (2^p)‖ = ‖s‖ ^ (2^p)`).
   Consequently, `‖∑ i, P i * B i * Q i‖ ≤ C` whenever `star (P i) * P j = 0`,
   `Q i * star (Q j) = 0` (`i ≠ j`), `‖P i‖, ‖Q i‖ ≤ 1`, and `‖B i‖ ≤ C`.
3. **Dyadic triangle decomposition and roots-of-unity averaging**: For `N = 2 ^ m`, the upper
   triangular sum `∑_{0 ≤ k ≤ j < N} F k j` splits into the diagonal plus `m` levels of
   disjoint rectangular blocks. Combined with orthogonal sum bounds and roots-of-unity
   averaging, this yields `O(m)` bounds for both operator sums `∑_{k ≤ j} P j * x * Q k`
   and bilinear sums `∑_{k ≤ j} φ (U k) (V j)`.
4. **Ramp-function partition of a self-adjoint element**: For `IsSelfAdjoint a`, set
   `M = 2 * (‖a‖ + 1)`, `N = 2 ^ m`, `Δ = 2 * M / N`, and `f_k = cfc (ramp ((· - s_k) / Δ)) a`.
   Telescoping gives `∑_{k < N} Δ • f_k = a + M • 1`, so
   `cyc φ a x y = Δ • ∑_{k < N} cyc φ f_k x y`. Subtracting `cyc φ f_k (e_k * x * e_k) (e_k * y * e_k) = 0`
   (with `e_k = 1 - r_k`, `r_k = f_{k-1} - f_{k+1}` having pairwise orthogonal residue classes mod 3)
   and applying the dyadic bounds shows `‖cyc φ a x y‖ ≤ (2 * M / 2 ^ m) * K * (m + 1) → 0`.
   Splitting a general `a` into self-adjoint real and imaginary parts concludes the proof.
-/

namespace OMA.P_mo_223592_R1_H2

open scoped BigOperators
open OMA.S_mo_223592 OMA.R_mo_223592_R1

/-! ### Part 1: Cyclic functional and the algebraic Peirce lemma -/

section AlgebraicLemma

variable {A : Type} [CStarAlgebra A]

private noncomputable def cyc (φ : A →L[ℂ] StrongDual ℂ A) (a b c : A) : ℂ :=
  φ (a * b) c + φ (b * c) a + φ (c * a) b

private lemma cyc_add_left (φ : A →L[ℂ] StrongDual ℂ A) (a₁ a₂ b c : A) :
    cyc φ (a₁ + a₂) b c = cyc φ a₁ b c + cyc φ a₂ b c := by
  simp only [cyc, add_mul, mul_add, map_add, FunLike.coe_add, Pi.add_apply]
  ring

private lemma cyc_smul_left (φ : A →L[ℂ] StrongDual ℂ A) (z : ℂ) (a b c : A) :
    cyc φ (z • a) b c = z * cyc φ a b c := by
  simp only [cyc, smul_mul_assoc, mul_smul_comm, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

private lemma cyc_sum_left {ι : Type*} (φ : A →L[ℂ] StrongDual ℂ A) (s : Finset ι)
    (a : ι → A) (b c : A) :
    cyc φ (∑ i ∈ s, a i) b c = ∑ i ∈ s, cyc φ (a i) b c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cyc]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, cyc_add_left, ih]

private lemma cyc_add_mid (φ : A →L[ℂ] StrongDual ℂ A) (a b₁ b₂ c : A) :
    cyc φ a (b₁ + b₂) c = cyc φ a b₁ c + cyc φ a b₂ c := by
  simp only [cyc, add_mul, mul_add, map_add, FunLike.coe_add, Pi.add_apply]
  ring

private lemma cyc_neg_mid (φ : A →L[ℂ] StrongDual ℂ A) (a b c : A) :
    cyc φ a (-b) c = -cyc φ a b c := by
  simp only [cyc, neg_mul, mul_neg, map_neg, FunLike.coe_neg, Pi.neg_apply]
  ring

private lemma cyc_sub_mid (φ : A →L[ℂ] StrongDual ℂ A) (a b₁ b₂ c : A) :
    cyc φ a (b₁ - b₂) c = cyc φ a b₁ c - cyc φ a b₂ c := by
  rw [sub_eq_add_neg, cyc_add_mid, cyc_neg_mid, sub_eq_add_neg]

private lemma cyc_add_right (φ : A →L[ℂ] StrongDual ℂ A) (a b c₁ c₂ : A) :
    cyc φ a b (c₁ + c₂) = cyc φ a b c₁ + cyc φ a b c₂ := by
  simp only [cyc, add_mul, mul_add, map_add, FunLike.coe_add, Pi.add_apply]
  ring

private lemma cyc_neg_right (φ : A →L[ℂ] StrongDual ℂ A) (a b c : A) :
    cyc φ a b (-c) = -cyc φ a b c := by
  simp only [cyc, neg_mul, mul_neg, map_neg, FunLike.coe_neg, Pi.neg_apply]
  ring

private lemma cyc_sub_right (φ : A →L[ℂ] StrongDual ℂ A) (a b c₁ c₂ : A) :
    cyc φ a b (c₁ - c₂) = cyc φ a b c₁ - cyc φ a b c₂ := by
  rw [sub_eq_add_neg, cyc_add_right, cyc_neg_right, sub_eq_add_neg]

private lemma cyc_one (φ : A →L[ℂ] StrongDual ℂ A)
    (hcomm : ∀ a b : A, a * b = b * a → φ a b = 0) (b c : A) :
    cyc φ 1 b c = 0 := by
  have hskew := skew_of_comm_zero φ hcomm
  have h1 : φ (b * c) 1 = 0 := hcomm (b * c) 1 (by simp)
  simp only [cyc, one_mul, mul_one, h1, add_zero, hskew b c]
  ring

/-- Core algebraic identity: if `f * g = g * f = g`, `f * h = h * f = 0`, and `g * h = h * g = 0`,
then `cyc φ f ((g + h) * x * (g + h)) ((g + h) * y * (g + h)) = 0`. -/
private lemma cyc_peirce_zero (φ : A →L[ℂ] StrongDual ℂ A)
    (hcomm : ∀ a b : A, a * b = b * a → φ a b = 0)
    (f g h : A)
    (hfg : f * g = g) (hgf : g * f = g)
    (hfh : f * h = 0) (hhf : h * f = 0)
    (hgh : g * h = 0) (hhg : h * g = 0)
    (x y : A) :
    cyc φ f ((g + h) * x * (g + h)) ((g + h) * y * (g + h)) = 0 := by
  have hskew := skew_of_comm_zero φ hcomm
  -- Helper properties for the four Peirce blocks
  have h11_l : ∀ z, f * (g * z * g) = g * z * g := fun z => by
    rw [← mul_assoc, ← mul_assoc, hfg]
  have h11_r : ∀ z, (g * z * g) * f = g * z * g := fun z => by
    rw [mul_assoc, hgf]
  have h10_l : ∀ z, f * (g * z * h) = g * z * h := fun z => by
    rw [← mul_assoc, ← mul_assoc, hfg]
  have h10_r : ∀ z, (g * z * h) * f = 0 := fun z => by
    rw [mul_assoc, hhf, mul_zero]
  have h01_l : ∀ z, f * (h * z * g) = 0 := fun z => by
    rw [← mul_assoc, ← mul_assoc, hfh, zero_mul, zero_mul]
  have h01_r : ∀ z, (h * z * g) * f = h * z * g := fun z => by
    rw [mul_assoc, hgf]
  have h00_l : ∀ z, f * (h * z * h) = 0 := fun z => by
    rw [← mul_assoc, ← mul_assoc, hfh, zero_mul, zero_mul]
  have h00_r : ∀ z, (h * z * h) * f = 0 := fun z => by
    rw [mul_assoc, hhf, mul_zero]
  -- Zero products between blocks
  have h11_00 : ∀ z w, (g * z * g) * (h * w * h) = 0 := fun z w => by
    calc (g * z * g) * (h * w * h) = g * z * (g * h) * w * h := by simp [mul_assoc]
      _ = 0 := by simp [hgh]
  have h00_11 : ∀ z w, (h * z * h) * (g * w * g) = 0 := fun z w => by
    calc (h * z * h) * (g * w * g) = h * z * (h * g) * w * g := by simp [mul_assoc]
      _ = 0 := by simp [hhg]
  have h10_10 : ∀ z w, (g * z * h) * (g * w * h) = 0 := fun z w => by
    calc (g * z * h) * (g * w * h) = g * z * (h * g) * w * h := by simp [mul_assoc]
      _ = 0 := by simp [hhg]
  have h01_01 : ∀ z w, (h * z * g) * (h * w * g) = 0 := fun z w => by
    calc (h * z * g) * (h * w * g) = h * z * (g * h) * w * g := by simp [mul_assoc]
      _ = 0 := by simp [hgh]
  have h10_11 : ∀ z w, (g * z * h) * (g * w * g) = 0 := fun z w => by
    calc (g * z * h) * (g * w * g) = g * z * (h * g) * w * g := by simp [mul_assoc]
      _ = 0 := by simp [hhg]
  have h00_10 : ∀ z w, (h * z * h) * (g * w * h) = 0 := fun z w => by
    calc (h * z * h) * (g * w * h) = h * z * (h * g) * w * h := by simp [mul_assoc]
      _ = 0 := by simp [hhg]
  have h11_01 : ∀ z w, (g * z * g) * (h * w * g) = 0 := fun z w => by
    calc (g * z * g) * (h * w * g) = g * z * (g * h) * w * g := by simp [mul_assoc]
      _ = 0 := by simp [hgh]
  have h01_00 : ∀ z w, (h * z * g) * (h * w * h) = 0 := fun z w => by
    calc (h * z * g) * (h * w * h) = h * z * (g * h) * w * h := by simp [mul_assoc]
      _ = 0 := by simp [hgh]
  -- Diagonal blocks commute with f
  have hcomm_11 : ∀ z, φ (g * z * g) f = 0 := fun z =>
    hcomm _ _ (by rw [h11_r, h11_l])
  have hcomm_00 : ∀ z, φ (h * z * h) f = 0 := fun z =>
    hcomm _ _ (by rw [h00_r, h00_l])
  -- The 4 nontrivial off-diagonal cases via commuting perturbations
  have case_11_10 : ∀ a b, cyc φ f (g * a * g) (g * b * h) = 0 := by
    intro a b
    set c := g * a * g
    set u := g * b * h
    have hcu_10 : c * u = g * (a * g * g * b) * h := by simp [c, u, mul_assoc]
    have hpert : (f + u) * (c + c * u) = (c + c * u) * (f + u) := by
      have hfc : f * c = c := h11_l a
      have hcf : c * f = c := h11_r a
      have huc : u * c = 0 := h10_11 b a
      have huf : u * f = 0 := h10_r b
      have huu : u * u = 0 := h10_10 b b
      calc (f + u) * (c + c * u)
          = f * c + f * c * u + u * c + u * c * u := by
            simp only [mul_add, add_mul, mul_assoc]; abel
        _ = c + c * u := by rw [hfc, huc, zero_mul, add_zero, add_zero]
        _ = c * f + c * u + c * (u * f) + c * (u * u) := by
            rw [hcf, huf, huu, mul_zero, add_zero, add_zero]
        _ = (c + c * u) * (f + u) := by
            simp only [mul_add, add_mul, mul_assoc]; abel
    have h0 := hcomm _ _ hpert
    simp only [map_add, FunLike.coe_add, Pi.add_apply] at h0
    have hfc0 : φ f c = 0 := hcomm f c (by rw [h11_l, h11_r])
    have hucu0 : φ u (c * u) = 0 := by
      rw [hcu_10]
      exact hcomm _ _ (by rw [h10_10, h10_10])
    simp only [hfc0, hucu0, zero_add, add_zero] at h0
    have hfc' : f * c = c := h11_l a
    have huf' : u * f = 0 := h10_r b
    have hcyc : cyc φ f c u = φ c u + φ (c * u) f := by
      simp [cyc, hfc', huf']
    rw [hcyc, hskew u c, hskew f (c * u)]
    linear_combination -h0
  have case_10_00 : ∀ a b, cyc φ f (g * a * h) (h * b * h) = 0 := by
    intro a b
    set u := g * a * h
    set d := h * b * h
    have hud_10 : u * d = g * (a * h * h * b) * h := by simp [u, d, mul_assoc]
    have hpert : (f + u) * (d - u * d) = (d - u * d) * (f + u) := by
      have hfd : f * d = 0 := h00_l b
      have hdf : d * f = 0 := h00_r b
      have hfu : f * u = u := h10_l a
      have huf : u * f = 0 := h10_r a
      have huu : u * u = 0 := h10_10 a a
      have hdu : d * u = 0 := h00_10 b a
      calc (f + u) * (d - u * d)
          = f * d - f * u * d + u * d - u * u * d := by
            simp only [mul_sub, add_mul, mul_assoc]; abel
        _ = 0 := by rw [hfd, hfu, huu, zero_mul, sub_zero, zero_sub, neg_add_cancel]
        _ = d * f + d * u - u * (d * f) - u * (d * u) := by
            rw [hdf, hdu, mul_zero, add_zero, sub_self, sub_zero]
        _ = (d - u * d) * (f + u) := by
            simp only [mul_add, sub_mul, mul_assoc]; abel
    have h0 := hcomm _ _ hpert
    simp only [map_add, map_sub, FunLike.coe_add, Pi.add_apply] at h0
    have hfd0 : φ f d = 0 := hcomm f d (by rw [h00_l, h00_r])
    have huud0 : φ u (u * d) = 0 := by
      rw [hud_10]
      exact hcomm _ _ (by rw [h10_10, h10_10])
    simp only [hfd0, huud0, zero_add, add_zero] at h0
    have hfu' : f * u = u := h10_l a
    have hdf' : d * f = 0 := h00_r b
    have hcyc : cyc φ f u d = φ u d + φ (u * d) f := by
      simp [cyc, hfu', hdf']
    rw [hcyc, hskew f (u * d)]
    linear_combination h0
  have case_01_11 : ∀ a b, cyc φ f (h * a * g) (g * b * g) = 0 := by
    intro a b
    set v := h * a * g
    set c := g * b * g
    have hvc_01 : v * c = h * (a * g * g * b) * g := by simp [v, c, mul_assoc]
    have hpert : (f + v) * (c + v * c) = (c + v * c) * (f + v) := by
      have hfc : f * c = c := h11_l b
      have hcf : c * f = c := h11_r b
      have hfv : f * v = 0 := h01_l a
      have hvf : v * f = v := h01_r a
      have hvv : v * v = 0 := h01_01 a a
      have hcv : c * v = 0 := h11_01 b a
      calc (f + v) * (c + v * c)
          = f * c + f * v * c + v * c + v * v * c := by
            simp only [mul_add, add_mul, mul_assoc]; abel
        _ = c + v * c := by rw [hfc, hfv, hvv, zero_mul, add_zero, add_zero]
        _ = c * f + c * v + v * (c * f) + v * (c * v) := by
            rw [hcf, hcv, mul_zero, add_zero, add_zero]
        _ = (c + v * c) * (f + v) := by
            simp only [mul_add, add_mul, mul_assoc]; abel
    have h0 := hcomm _ _ hpert
    simp only [map_add, FunLike.coe_add, Pi.add_apply] at h0
    have hfc0 : φ f c = 0 := hcomm f c (by rw [h11_l, h11_r])
    have hvvc0 : φ v (v * c) = 0 := by
      rw [hvc_01]
      exact hcomm _ _ (by rw [h01_01, h01_01])
    simp only [hfc0, hvvc0, zero_add, add_zero] at h0
    have hfv' : f * v = 0 := h01_l a
    have hcf' : c * f = c := h11_r b
    have hcyc : cyc φ f v c = φ (v * c) f + φ c v := by
      simp [cyc, hfv', hcf']
    rw [hcyc, hskew f (v * c), hskew v c]
    linear_combination -h0
  have case_00_01 : ∀ a b, cyc φ f (h * a * h) (h * b * g) = 0 := by
    intro a b
    set d := h * a * h
    set v := h * b * g
    have hdv_01 : d * v = h * (a * h * h * b) * g := by simp [d, v, mul_assoc]
    have hpert : (f + v) * (d - d * v) = (d - d * v) * (f + v) := by
      have hfd : f * d = 0 := h00_l a
      have hdf : d * f = 0 := h00_r a
      have hfv : f * v = 0 := h01_l b
      have hvf : v * f = v := h01_r b
      have hvv : v * v = 0 := h01_01 b b
      have hvd : v * d = 0 := h01_00 b a
      calc (f + v) * (d - d * v)
          = f * d - f * d * v + v * d - v * d * v := by
            simp only [mul_sub, add_mul, mul_assoc]; abel
        _ = 0 := by rw [hfd, hvd, zero_mul, sub_zero, add_zero, sub_zero]
        _ = d * f + d * v - d * (v * f) - d * (v * v) := by
            rw [hdf, hvf, hvv, mul_zero, zero_add, sub_self, sub_zero]
        _ = (d - d * v) * (f + v) := by
            simp only [mul_add, sub_mul, mul_assoc]; abel
    have h0 := hcomm _ _ hpert
    simp only [map_add, map_sub, FunLike.coe_add, Pi.add_apply] at h0
    have hfd0 : φ f d = 0 := hcomm f d (by rw [h00_l, h00_r])
    have hvdv0 : φ v (d * v) = 0 := by
      rw [hdv_01]
      exact hcomm _ _ (by rw [h01_01, h01_01])
    simp only [hfd0, hvdv0, zero_add, add_zero] at h0
    have hfd' : f * d = 0 := h00_l a
    have hvf' : v * f = v := h01_r b
    have hcyc : cyc φ f d v = φ (d * v) f + φ v d := by
      simp [cyc, hfd', hvf']
    rw [hcyc, hskew f (d * v)]
    linear_combination h0
  -- Remaining 12 cases (all immediate from commutativity and skew-symmetry)
  have case_11_11 : cyc φ f (g * x * g) (g * y * g) = 0 := by
    have hprod : (g * x * g) * (g * y * g) = g * (x * g * g * y) * g := by simp [mul_assoc]
    simp only [cyc, h11_l, h11_r, hprod, hcomm_11, add_zero, hskew (g * x * g) (g * y * g)]
    ring
  have case_11_01 : cyc φ f (g * x * g) (h * y * g) = 0 := by
    simp only [cyc, h11_l, h01_r, h11_01, map_zero, zero_apply, add_zero,
      hskew (g * x * g) (h * y * g)]
    ring
  have case_11_00 : cyc φ f (g * x * g) (h * y * h) = 0 := by
    have h0 : φ (g * x * g) (h * y * h) = 0 := hcomm _ _ (by rw [h11_00, h00_11])
    simp [cyc, h11_l, h00_r, h11_00, h0]
  have case_10_11 : cyc φ f (g * x * h) (g * y * g) = 0 := by
    simp only [cyc, h10_l, h11_r, h10_11, map_zero, zero_apply, add_zero,
      hskew (g * x * h) (g * y * g)]
    ring
  have case_10_10 : cyc φ f (g * x * h) (g * y * h) = 0 := by
    have h0 : φ (g * x * h) (g * y * h) = 0 := hcomm _ _ (by rw [h10_10, h10_10])
    simp [cyc, h10_l, h10_r, h10_10, h0]
  have case_10_01 : cyc φ f (g * x * h) (h * y * g) = 0 := by
    have hprod : (g * x * h) * (h * y * g) = g * (x * h * h * y) * g := by simp [mul_assoc]
    simp only [cyc, h10_l, h01_r, hprod, hcomm_11, add_zero, hskew (g * x * h) (h * y * g)]
    ring
  have case_01_10 : cyc φ f (h * x * g) (g * y * h) = 0 := by
    have hprod : (h * x * g) * (g * y * h) = h * (x * g * g * y) * h := by simp [mul_assoc]
    simp [cyc, h01_l, h10_r, hprod, hcomm_00]
  have case_01_01 : cyc φ f (h * x * g) (h * y * g) = 0 := by
    have h0 : φ (h * y * g) (h * x * g) = 0 := hcomm _ _ (by rw [h01_01, h01_01])
    simp [cyc, h01_l, h01_r, h01_01, h0]
  have case_01_00 : cyc φ f (h * x * g) (h * y * h) = 0 := by
    simp [cyc, h01_l, h00_r, h01_00]
  have case_00_11 : cyc φ f (h * x * h) (g * y * g) = 0 := by
    have h0 : φ (g * y * g) (h * x * h) = 0 := hcomm _ _ (by rw [h11_00, h00_11])
    simp [cyc, h00_l, h11_r, h00_11, h0]
  have case_00_10 : cyc φ f (h * x * h) (g * y * h) = 0 := by
    simp [cyc, h00_l, h10_r, h00_10]
  have case_00_00 : cyc φ f (h * x * h) (h * y * h) = 0 := by
    have hprod : (h * x * h) * (h * y * h) = h * (x * h * h * y) * h := by simp [mul_assoc]
    simp [cyc, h00_l, h00_r, hprod, hcomm_00]
  -- Expand `(g + h) * x * (g + h)` and `(g + h) * y * (g + h)` into 4 blocks each
  have hx : (g + h) * x * (g + h) =
      ((g * x * g + g * x * h) + h * x * g) + h * x * h := by
    simp only [add_mul, mul_add]; abel
  have hy : (g + h) * y * (g + h) =
      ((g * y * g + g * y * h) + h * y * g) + h * y * h := by
    simp only [add_mul, mul_add]; abel
  rw [hx, hy]
  simp only [cyc_add_mid, cyc_add_right,
    case_11_11, case_11_10 x y, case_11_01, case_11_00,
    case_10_11, case_10_10, case_10_01, case_10_00 x y,
    case_01_11 x y, case_01_10, case_01_01, case_01_00,
    case_00_11, case_00_10, case_00_01 x y, case_00_00, add_zero]

end AlgebraicLemma

/-! ### Part 2: Orthogonal sum norm bounds in a `C*`-algebra -/

section OrthogNormBounds

variable {A : Type} [CStarAlgebra A]

private lemma norm_pow_two_pow_of_isSelfAdjoint {s : A} (hs : IsSelfAdjoint s) (p : ℕ) :
    ‖s ^ (2 ^ p)‖ = ‖s‖ ^ (2 ^ p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hpow : s ^ (2 ^ (p + 1)) = s ^ (2 ^ p) * s ^ (2 ^ p) := by
      rw [pow_succ, mul_two, pow_add]
    have hsa : IsSelfAdjoint (s ^ (2 ^ p)) := hs.pow (2 ^ p)
    rw [hpow]
    calc ‖s ^ (2 ^ p) * s ^ (2 ^ p)‖
        = ‖star (s ^ (2 ^ p)) * s ^ (2 ^ p)‖ := by rw [hsa.star_eq]
      _ = ‖s ^ (2 ^ p)‖ * ‖s ^ (2 ^ p)‖ := CStarRing.norm_star_mul_self
      _ = ‖s‖ ^ (2 ^ p) * ‖s‖ ^ (2 ^ p) := by rw [ih]
      _ = ‖s‖ ^ (2 ^ (p + 1)) := by rw [← pow_add, ← mul_two, ← pow_succ]

private lemma sum_pow_of_pairwise_mul_zero {ι : Type*} (s : Finset ι) (y : ι → A)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i * y j = 0) :
    ∀ n : ℕ, 1 ≤ n → (∑ i ∈ s, y i) ^ n = ∑ i ∈ s, (y i) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← pow_succ']
    · intro j hj hji
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [pow_succ', ← mul_assoc, horth i hi j hj hji.symm, zero_mul]
    · intro hni
      exact absurd hi hni

/-- If `y i` are pairwise orthogonal self-adjoint elements of a `C*`-algebra with `‖y i‖ ≤ C`,
then `‖∑ i ∈ s, y i‖ ≤ C`. -/
private lemma norm_sum_of_orthog_selfAdjoint {ι : Type*} (s : Finset ι) (y : ι → A)
    {C : ℝ} (hC : 0 ≤ C)
    (hsa : ∀ i ∈ s, IsSelfAdjoint (y i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i * y j = 0)
    (hbound : ∀ i ∈ s, ‖y i‖ ≤ C) :
    ‖∑ i ∈ s, y i‖ ≤ C := by
  by_contra hgt
  push Not at hgt
  set S := ∑ i ∈ s, y i
  have hSsa : IsSelfAdjoint S := by
    show star S = S
    simp only [S, star_sum]
    exact Finset.sum_congr rfl fun i hi => (hsa i hi).star_eq
  by_cases hC0 : C = 0
  · subst hC0
    have hS0 : S = 0 := Finset.sum_eq_zero fun i hi =>
      norm_le_zero_iff.mp (hbound i hi)
    rw [hS0, norm_zero] at hgt
    exact lt_irrefl 0 hgt
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hratio : 1 < ‖S‖ / C := (one_lt_div hCpos).mpr hgt
    have hpow_le : ∀ p : ℕ, (‖S‖ / C) ^ (2 ^ p) ≤ (s.card : ℝ) := by
      intro p
      have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
      have hnorm : ‖S‖ ^ (2 ^ p) ≤ (s.card : ℝ) * C ^ (2 ^ p) := by
        calc ‖S‖ ^ (2 ^ p)
            = ‖S ^ (2 ^ p)‖ := (norm_pow_two_pow_of_isSelfAdjoint hSsa p).symm
          _ = ‖∑ i ∈ s, (y i) ^ (2 ^ p)‖ := by
              rw [sum_pow_of_pairwise_mul_zero s y horth (2 ^ p) h1]
          _ ≤ ∑ i ∈ s, ‖(y i) ^ (2 ^ p)‖ := norm_sum_le s _
          _ ≤ ∑ i ∈ s, ‖y i‖ ^ (2 ^ p) := Finset.sum_le_sum fun i _ => norm_pow_le' _ h1
          _ ≤ ∑ _i ∈ s, C ^ (2 ^ p) := Finset.sum_le_sum fun i hi =>
              pow_le_pow_left₀ (norm_nonneg _) (hbound i hi) _
          _ = (s.card : ℝ) * C ^ (2 ^ p) := by simp
      rw [div_pow, div_le_iff₀ (pow_pos hCpos _)]
      exact hnorm
    have htend := tendsto_pow_atTop_atTop_of_one_lt hratio
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (s.card : ℝ))
    have hle : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
    linarith [hN (2 ^ N) hle, hpow_le N]

/-- If `q i` are pairwise orthogonal self-adjoint elements with `‖q i‖ ≤ 1`,
then `‖∑ i ∈ s, c i • q i‖ ≤ C` whenever `‖c i‖ ≤ C`. -/
private lemma norm_sum_smul_of_orthog_selfAdjoint {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (q : ι → A) {C : ℝ} (hC : 0 ≤ C)
    (hsa : ∀ i ∈ s, IsSelfAdjoint (q i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i * q j = 0)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ C) :
    ‖∑ i ∈ s, c i • q i‖ ≤ C := by
  set z := ∑ i ∈ s, c i • q i
  have hstar_z : star z = ∑ i ∈ s, star (c i) • q i := by
    simp only [z, star_sum, star_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hsa i hi).star_eq]
  have hzz : star z * z = ∑ i ∈ s, (star (c i) * c i) • (q i * q i) := by
    rw [hstar_z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm]
    · intro j hj hji
      rw [smul_mul_smul_comm, horth i hi j hj hji.symm, smul_zero]
    · intro hni
      exact absurd hi hni
  have hle : ‖star z * z‖ ≤ C ^ 2 := by
    rw [hzz]
    refine norm_sum_of_orthog_selfAdjoint s _ (sq_nonneg C) ?_ ?_ ?_
    · intro i hi
      show star ((star (c i) * c i) • (q i * q i)) = (star (c i) * c i) • (q i * q i)
      rw [star_smul, star_mul, star_star, mul_comm, star_mul, (hsa i hi).star_eq]
    · intro i hi j hj hij
      rw [smul_mul_smul_comm]
      have hq0 : q i * q i * (q j * q j) = 0 := by
        calc q i * q i * (q j * q j) = q i * (q i * q j) * q j := by simp only [mul_assoc]
          _ = 0 := by rw [horth i hi j hj hij, mul_zero, zero_mul]
      rw [hq0, smul_zero]
    · intro i hi
      calc ‖(star (c i) * c i) • (q i * q i)‖
          = ‖star (c i) * c i‖ * ‖q i * q i‖ := norm_smul _ _
        _ ≤ (‖star (c i)‖ * ‖c i‖) * (‖q i‖ * ‖q i‖) :=
            mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _) (by positivity)
        _ = (‖c i‖ * ‖c i‖) * (‖q i‖ * ‖q i‖) := by rw [norm_star]
        _ ≤ (C * C) * (1 * 1) := by
            have hci := hc i hi
            have hqi := hq i hi
            have h1 : ‖c i‖ * ‖c i‖ ≤ C * C :=
              mul_le_mul hci hci (norm_nonneg _) hC
            have h2 : ‖q i‖ * ‖q i‖ ≤ 1 * 1 :=
              mul_le_mul hqi hqi (norm_nonneg _) zero_le_one
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = C ^ 2 := by ring
  have hsq : ‖z‖ * ‖z‖ ≤ C * C := by
    rw [← CStarRing.norm_star_mul_self, ← sq]
    exact hle
  nlinarith [norm_nonneg z]

/-- Bilateral orthogonal sum norm bound: if `star (P i) * P j = 0` and `Q i * star (Q j) = 0`
for `i ≠ j`, with `‖P i‖ ≤ 1`, `‖Q i‖ ≤ 1`, and `‖B i‖ ≤ C`, then
`‖∑ i ∈ s, P i * B i * Q i‖ ≤ C`. -/
private lemma norm_sum_mul_orthog {ι : Type*} (s : Finset ι)
    (P B Q : ι → A) {C : ℝ} (hC : 0 ≤ C)
    (hP_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → star (P i) * P j = 0)
    (hQ_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Q i * star (Q j) = 0)
    (hP : ∀ i ∈ s, ‖P i‖ ≤ 1)
    (hQ : ∀ i ∈ s, ‖Q i‖ ≤ 1)
    (hB : ∀ i ∈ s, ‖B i‖ ≤ C) :
    ‖∑ i ∈ s, P i * B i * Q i‖ ≤ C := by
  set z := ∑ i ∈ s, P i * B i * Q i
  have hstar_z : star z = ∑ i ∈ s, star (Q i) * star (B i) * star (P i) := by
    simp [z, star_sum, star_mul, mul_assoc]
  have hzz : star z * z =
      ∑ i ∈ s, star (Q i) * star (B i) * (star (P i) * P i) * B i * Q i := by
    rw [hstar_z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · simp only [mul_assoc]
    · intro j hj hji
      have h0 : star (P i) * P j = 0 := hP_orth i hi j hj hji.symm
      calc star (Q i) * star (B i) * star (P i) * (P j * B j * Q j)
          = star (Q i) * star (B i) * (star (P i) * P j) * B j * Q j := by
              simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul, zero_mul]
    · intro hni
      exact absurd hi hni
  have hle : ‖star z * z‖ ≤ C ^ 2 := by
    rw [hzz]
    refine norm_sum_of_orthog_selfAdjoint s _ (sq_nonneg C) ?_ ?_ ?_
    · intro i _
      show star (star (Q i) * star (B i) * (star (P i) * P i) * B i * Q i) = _
      simp [star_mul, mul_assoc]
    · intro i hi j hj hij
      have h0 : Q i * star (Q j) = 0 := hQ_orth i hi j hj hij
      calc (star (Q i) * star (B i) * (star (P i) * P i) * B i * Q i) *
           (star (Q j) * star (B j) * (star (P j) * P j) * B j * Q j)
          = star (Q i) * star (B i) * star (P i) * P i * B i *
            (Q i * star (Q j)) * star (B j) * star (P j) * P j * B j * Q j := by
              simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]
    · intro i hi
      have h1 : ‖star (Q i) * star (B i) * (star (P i) * P i) * B i * Q i‖ ≤
          ‖star (Q i)‖ * ‖star (B i)‖ * (‖star (P i)‖ * ‖P i‖) * ‖B i‖ * ‖Q i‖ := by
        calc ‖star (Q i) * star (B i) * (star (P i) * P i) * B i * Q i‖
            ≤ ‖star (Q i) * star (B i) * (star (P i) * P i) * B i‖ * ‖Q i‖ := norm_mul_le _ _
          _ ≤ (‖star (Q i) * star (B i) * (star (P i) * P i)‖ * ‖B i‖) * ‖Q i‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ ((‖star (Q i) * star (B i)‖ * ‖star (P i) * P i‖) * ‖B i‖) * ‖Q i‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ (((‖star (Q i)‖ * ‖star (B i)‖) * (‖star (P i)‖ * ‖P i‖)) * ‖B i‖) * ‖Q i‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _) (by positivity))
                  (norm_nonneg _))
                (norm_nonneg _)
      rw [norm_star, norm_star, norm_star] at h1
      have hPi := hP i hi
      have hQi := hQ i hi
      have hBi := hB i hi
      calc ‖star (Q i) * star (B i) * (star (P i) * P i) * B i * Q i‖
          ≤ ‖Q i‖ * ‖B i‖ * (‖P i‖ * ‖P i‖) * ‖B i‖ * ‖Q i‖ := h1
        _ ≤ 1 * C * (1 * 1) * C * 1 := by
            have hP2 : ‖P i‖ * ‖P i‖ ≤ 1 * 1 := mul_le_mul hPi hPi (norm_nonneg _) zero_le_one
            have hQB : ‖Q i‖ * ‖B i‖ ≤ 1 * C := mul_le_mul hQi hBi (norm_nonneg _) zero_le_one
            have h3 : ‖Q i‖ * ‖B i‖ * (‖P i‖ * ‖P i‖) ≤ 1 * C * (1 * 1) :=
              mul_le_mul hQB hP2 (by positivity) (by positivity)
            have h4 : ‖Q i‖ * ‖B i‖ * (‖P i‖ * ‖P i‖) * ‖B i‖ ≤ 1 * C * (1 * 1) * C :=
              mul_le_mul h3 hBi (norm_nonneg _) (by positivity)
            exact mul_le_mul h4 hQi (norm_nonneg _) (by positivity)
        _ = C ^ 2 := by ring
  have hsq : ‖z‖ * ‖z‖ ≤ C * C := by
    rw [← CStarRing.norm_star_mul_self, ← sq]
    exact hle
  nlinarith [norm_nonneg z]

end OrthogNormBounds

/-! ### Part 3: Roots of unity averaging and dyadic triangle decomposition -/

section DyadicAndAveraging

variable {A : Type} [CStarAlgebra A]

private noncomputable def rootOfUnity (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

private lemma norm_rootOfUnity (n : ℕ) : ‖rootOfUnity n‖ = 1 := by
  unfold rootOfUnity
  have hre : (2 * Real.pi * Complex.I / (n : ℂ)).re = 0 := by
    have : (2 * Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma rootOfUnity_pow_n {n : ℕ} (hn : 0 < n) : (rootOfUnity n) ^ n = 1 := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have harg : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hn0]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma rootOfUnity_orthog {n : ℕ} (hn : 0 < n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ∑ l ∈ Finset.range n, (rootOfUnity n) ^ (l * i) * (star (rootOfUnity n)) ^ (l * j) =
      if i = j then (n : ℂ) else 0 := by
  set ζ := rootOfUnity n
  have hnorm : ‖ζ‖ = 1 := norm_rootOfUnity n
  have hstar_mul : ζ * star ζ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hnorm]
    simp
  have hterm : ∀ l : ℕ, ζ ^ (l * i) * (star ζ) ^ (l * j) = (ζ ^ i * (star ζ) ^ j) ^ l := by
    intro l
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i l, mul_comm j l]
  simp_rw [hterm]
  set u := ζ ^ i * (star ζ) ^ j
  by_cases hij : i = j
  · subst hij
    have hu : u = 1 := by
      simp only [u, ← mul_pow, hstar_mul, one_pow]
    simp [hu]
  · simp only [if_neg hij]
    have hun : u ^ n = 1 := by
      have hζn : ζ ^ n = 1 := rootOfUnity_pow_n hn
      have hsζn : (star ζ) ^ n = 1 := by
        rw [← star_pow, hζn, star_one]
      calc u ^ n = (ζ ^ i) ^ n * ((star ζ) ^ j) ^ n := mul_pow _ _ _
        _ = (ζ ^ n) ^ i * ((star ζ) ^ n) ^ j := by
            rw [pow_right_comm ζ i n, pow_right_comm (star ζ) j n]
        _ = 1 := by rw [hζn, hsζn, one_pow, one_pow, mul_one]
    have hu1 : u ≠ 1 := by
      intro heq
      have hζdef : ζ = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := rfl
      have hstar_eq : star ζ = Complex.exp (-(2 * Real.pi * Complex.I / (n : ℂ))) := by
        rw [Complex.star_def, hζdef, ← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast]
        ring
      have hu_exp : u = Complex.exp ((((i : ℤ) - (j : ℤ) : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I / (n : ℂ))) := by
        change ζ ^ i * (star ζ) ^ j = _
        rw [hstar_eq, hζdef, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hu_exp, Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      have hratio : (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (n : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (n : ℂ) * (2 * Real.pi * Complex.I)
            = (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) := by ring
          _ = k * (2 * Real.pi * Complex.I) := hk
      have hint_c : (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) = ((k * (n : ℤ) : ℤ) : ℂ) := by
        rw [Int.cast_mul, Int.cast_natCast]
        exact (div_eq_iff hn0).mp hratio
      have hint : (i : ℤ) - (j : ℤ) = k * (n : ℤ) := Int.cast_injective hint_c
      have hlt1 : -(n : ℤ) < k * (n : ℤ) := by omega
      have hlt2 : k * (n : ℤ) < (n : ℤ) := by omega
      have hk_gt : -1 < k := by nlinarith
      have hk_lt : k < 1 := by nlinarith
      have hk0 : k = 0 := by omega
      rw [hk0, zero_mul] at hint
      omega
    have hgeom : (u - 1) * ∑ l ∈ Finset.range n, u ^ l = u ^ n - 1 := by
      rw [mul_comm]
      exact geom_sum_mul u n
    rw [hun, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hu1)

/-- Diagonal bilinear bound via roots-of-unity averaging. -/
private lemma norm_sum_diag_bilin (φ : A →L[ℂ] StrongDual ℂ A) {n : ℕ} (hn : 0 < n)
    (U V : ℕ → A) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hU : ∀ c : ℕ → ℂ, (∀ r < n, ‖c r‖ ≤ 1) → ‖∑ r ∈ Finset.range n, c r • U r‖ ≤ C₁)
    (hV : ∀ d : ℕ → ℂ, (∀ r < n, ‖d r‖ ≤ 1) → ‖∑ r ∈ Finset.range n, d r • V r‖ ≤ C₂) :
    ‖∑ r ∈ Finset.range n, φ (U r) (V r)‖ ≤ ‖φ‖ * C₁ * C₂ := by
  set ζ := rootOfUnity n
  have hnormζ : ‖ζ‖ = 1 := norm_rootOfUnity n
  have havg : (n : ℂ) * ∑ r ∈ Finset.range n, φ (U r) (V r) =
      ∑ l ∈ Finset.range n,
        φ (∑ r ∈ Finset.range n, ζ ^ (l * r) • U r)
          (∑ s ∈ Finset.range n, (star ζ) ^ (l * s) • V s) := by
    have hexp : ∀ l ∈ Finset.range n,
        φ (∑ r ∈ Finset.range n, ζ ^ (l * r) • U r)
          (∑ s ∈ Finset.range n, (star ζ) ^ (l * s) • V s) =
        ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
          (ζ ^ (l * r) * (star ζ) ^ (l * s)) * φ (U r) (V s) := by
      intro l _
      rw [map_sum φ, map_sum]
      simp only [sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl hexp]
    rw [Finset.sum_comm]
    calc (n : ℂ) * ∑ r ∈ Finset.range n, φ (U r) (V r)
        = ∑ r ∈ Finset.range n, (n : ℂ) * φ (U r) (V r) := Finset.mul_sum _ _ _
      _ = ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
            (if r = s then (n : ℂ) else 0) * φ (U r) (V s) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.sum_eq_single r]
          · simp
          · intro s _ hsr; simp [Ne.symm hsr]
          · intro hnr; exact absurd hr hnr
      _ = ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
            (∑ l ∈ Finset.range n, ζ ^ (l * r) * (star ζ) ^ (l * s)) * φ (U r) (V s) := by
          refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
          rw [rootOfUnity_orthog hn (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)]
      _ = ∑ r ∈ Finset.range n, ∑ l ∈ Finset.range n, ∑ s ∈ Finset.range n,
            (ζ ^ (l * r) * (star ζ) ^ (l * s)) * φ (U r) (V s) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
  have hbound_l : ∀ l ∈ Finset.range n,
      ‖φ (∑ r ∈ Finset.range n, ζ ^ (l * r) • U r)
        (∑ s ∈ Finset.range n, (star ζ) ^ (l * s) • V s)‖ ≤ ‖φ‖ * C₁ * C₂ := by
    intro l _
    have hU' : ‖∑ r ∈ Finset.range n, ζ ^ (l * r) • U r‖ ≤ C₁ :=
      hU _ fun r _ => by simp [norm_pow, hnormζ]
    have hV' : ‖∑ s ∈ Finset.range n, (star ζ) ^ (l * s) • V s‖ ≤ C₂ :=
      hV _ fun s _ => by simp [norm_pow, hnormζ]
    calc ‖φ (∑ r ∈ Finset.range n, ζ ^ (l * r) • U r)
            (∑ s ∈ Finset.range n, (star ζ) ^ (l * s) • V s)‖
        ≤ ‖φ (∑ r ∈ Finset.range n, ζ ^ (l * r) • U r)‖ *
          ‖∑ s ∈ Finset.range n, (star ζ) ^ (l * s) • V s‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖φ‖ * ‖∑ r ∈ Finset.range n, ζ ^ (l * r) • U r‖) *
          ‖∑ s ∈ Finset.range n, (star ζ) ^ (l * s) • V s‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖φ‖ * C₁) * C₂ :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hU' (norm_nonneg φ))
              hV' (norm_nonneg _) (by positivity)
  have hnorm_eq : (n : ℝ) * ‖∑ r ∈ Finset.range n, φ (U r) (V r)‖ ≤
      (n : ℝ) * (‖φ‖ * C₁ * C₂) := by
    calc (n : ℝ) * ‖∑ r ∈ Finset.range n, φ (U r) (V r)‖
        = ‖(n : ℂ) * ∑ r ∈ Finset.range n, φ (U r) (V r)‖ := by
            rw [norm_mul, Complex.norm_natCast]
      _ = ‖∑ l ∈ Finset.range n,
            φ (∑ r ∈ Finset.range n, ζ ^ (l * r) • U r)
              (∑ s ∈ Finset.range n, (star ζ) ^ (l * s) • V s)‖ := by rw [havg]
      _ ≤ ∑ l ∈ Finset.range n,
            ‖φ (∑ r ∈ Finset.range n, ζ ^ (l * r) • U r)
              (∑ s ∈ Finset.range n, (star ζ) ^ (l * s) • V s)‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ Finset.range n, (‖φ‖ * C₁ * C₂) := Finset.sum_le_sum hbound_l
      _ = (n : ℝ) * (‖φ‖ * C₁ * C₂) := by simp
  exact le_of_mul_le_mul_left hnorm_eq (Nat.cast_pos.mpr hn)

/-- Dyadic decomposition of the upper triangle `{(k, j) | 0 ≤ k ≤ j < 2 ^ m}` into
the diagonal plus `m` levels of pairwise disjoint rectangular blocks. -/
private lemma sum_triangle_dyadic {G : Type*} [AddCommMonoid G] :
    ∀ (m : ℕ) (F : ℕ → ℕ → G),
      ∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico k (2 ^ m), F k j =
        ∑ k ∈ Finset.range (2 ^ m), F k k +
        ∑ d ∈ Finset.range m, ∑ r ∈ Finset.range (2 ^ d),
          ∑ k ∈ Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)),
            ∑ j ∈ Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d)),
              F k j
  | 0, F => by simp
  | m + 1, F => by
    have hsplit_range : ∀ (f : ℕ → G),
        ∑ k ∈ Finset.range (2 ^ (m + 1)), f k =
          ∑ k ∈ Finset.range (2 ^ m), f k + ∑ k ∈ Finset.range (2 ^ m), f (2 ^ m + k) := by
      intro f
      rw [pow_succ, mul_two, Finset.sum_range_add]
    have hIco_shift : ∀ (a b c : ℕ) (f : ℕ → G),
        ∑ j ∈ Finset.Ico (c + a) (c + b), f j = ∑ j ∈ Finset.Ico a b, f (c + j) := by
      intro a b c f
      refine Finset.sum_bij (fun j _ => j - c) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro j hj
        refine ⟨c + j, ?_, by omega⟩
        simp only [Finset.mem_Ico] at hj ⊢
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        congr 1
        omega
    -- Split LHS into left-left, left-right (d = 0), and right-right triangles
    have hlhs : ∑ k ∈ Finset.range (2 ^ (m + 1)), ∑ j ∈ Finset.Ico k (2 ^ (m + 1)), F k j =
        (∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico k (2 ^ m), F k j) +
        (∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), F k j) +
        (∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico k (2 ^ m), F (2 ^ m + k) (2 ^ m + j)) := by
      rw [hsplit_range]
      have h1 : ∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico k (2 ^ (m + 1)), F k j =
          (∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico k (2 ^ m), F k j) +
          (∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), F k j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ 2 ^ m := Nat.le_of_lt (Finset.mem_range.mp hk)
        have hm2 : 2 ^ m ≤ 2 ^ (m + 1) := by
          rw [pow_succ]; omega
        rw [Finset.sum_Ico_consecutive _ hkm hm2]
      have h2 : ∑ k ∈ Finset.range (2 ^ m),
            ∑ j ∈ Finset.Ico (2 ^ m + k) (2 ^ (m + 1)), F (2 ^ m + k) j =
          ∑ k ∈ Finset.range (2 ^ m),
            ∑ j ∈ Finset.Ico k (2 ^ m), F (2 ^ m + k) (2 ^ m + j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
        rw [h2m, hIco_shift]
      rw [h1, h2]
    rw [hlhs, sum_triangle_dyadic m F, sum_triangle_dyadic m (fun k j => F (2 ^ m + k) (2 ^ m + j))]
    -- Peel off d = 0 on the RHS and reindex d' + 1
    rw [Finset.sum_range_succ']
    have hd0 : ∑ r ∈ Finset.range (2 ^ 0),
          ∑ k ∈ Finset.Ico (r * 2 ^ (m + 1 - 0)) (r * 2 ^ (m + 1 - 0) + 2 ^ (m + 1 - 1 - 0)),
            ∑ j ∈ Finset.Ico (r * 2 ^ (m + 1 - 0) + 2 ^ (m + 1 - 1 - 0))
              ((r + 1) * 2 ^ (m + 1 - 0)), F k j =
        ∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), F k j := by
      simp [Nat.Ico_zero_eq_range]
    have hdsucc : ∀ d ∈ Finset.range m,
        ∑ r ∈ Finset.range (2 ^ (d + 1)),
          ∑ k ∈ Finset.Ico (r * 2 ^ (m + 1 - (d + 1)))
            (r * 2 ^ (m + 1 - (d + 1)) + 2 ^ (m + 1 - 1 - (d + 1))),
            ∑ j ∈ Finset.Ico (r * 2 ^ (m + 1 - (d + 1)) + 2 ^ (m + 1 - 1 - (d + 1)))
              ((r + 1) * 2 ^ (m + 1 - (d + 1))), F k j =
        (∑ r ∈ Finset.range (2 ^ d),
          ∑ k ∈ Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)),
            ∑ j ∈ Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d)),
              F k j) +
        (∑ r ∈ Finset.range (2 ^ d),
          ∑ k ∈ Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)),
            ∑ j ∈ Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d)),
              F (2 ^ m + k) (2 ^ m + j)) := by
      intro d hd
      have hdm : d < m := Finset.mem_range.mp hd
      have hsub1 : m + 1 - (d + 1) = m - d := by omega
      have hsub2 : m + 1 - 1 - (d + 1) = m - 1 - d := by omega
      simp only [hsub1, hsub2]
      rw [pow_succ, mul_two, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hshift : (2 ^ d + r) * 2 ^ (m - d) = 2 ^ m + r * 2 ^ (m - d) := by
        rw [add_mul, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hdm)]
      have hshift2 : (2 ^ d + r + 1) * 2 ^ (m - d) = 2 ^ m + (r + 1) * 2 ^ (m - d) := by
        have : 2 ^ d + r + 1 = 2 ^ d + (r + 1) := by omega
        rw [this, add_mul, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hdm)]
      rw [hshift, hshift2, add_assoc (2 ^ m), hIco_shift]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hIco_shift]
    rw [hd0, Finset.sum_congr rfl hdsucc, Finset.sum_add_distrib, hsplit_range (fun k => F k k)]
    abel

/-- Dyadic operator norm bound for `∑_{0 ≤ k ≤ j < 2^m} P j * x * Q k`. -/
private lemma norm_sum_triangle_mul_orthog (m : ℕ) (P Q : ℕ → A) (x : A)
    (hP_orth : ∀ i < 2 ^ m, ∀ j < 2 ^ m, i ≠ j → star (P i) * P j = 0)
    (hQ_orth : ∀ i < 2 ^ m, ∀ j < 2 ^ m, i ≠ j → Q i * star (Q j) = 0)
    (hP_sum : ∀ s : Finset ℕ, (∀ i ∈ s, i < 2 ^ m) → ‖∑ i ∈ s, P i‖ ≤ 1)
    (hQ_sum : ∀ s : Finset ℕ, (∀ i ∈ s, i < 2 ^ m) → ‖∑ i ∈ s, Q i‖ ≤ 1) :
    ‖∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico k (2 ^ m), P j * x * Q k‖ ≤
      ((m : ℝ) + 1) * ‖x‖ := by
  rw [sum_triangle_dyadic m (fun k j => P j * x * Q k)]
  have hdiag : ‖∑ k ∈ Finset.range (2 ^ m), P k * x * Q k‖ ≤ ‖x‖ := by
    refine norm_sum_mul_orthog (Finset.range (2 ^ m)) P (fun _ => x) Q (norm_nonneg x)
      (fun i hi j hj hij => hP_orth i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij)
      (fun i hi j hj hij => hQ_orth i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij)
      (fun i hi => by simpa using hP_sum {i} (by simpa using Finset.mem_range.mp hi))
      (fun i hi => by simpa using hQ_sum {i} (by simpa using Finset.mem_range.mp hi))
      (fun _ _ => le_rfl)
  have hlevel : ∀ d ∈ Finset.range m,
      ‖∑ r ∈ Finset.range (2 ^ d),
        ∑ k ∈ Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)),
          ∑ j ∈ Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d)),
            P j * x * Q k‖ ≤ ‖x‖ := by
    intro d hd
    have hdm : d < m := Finset.mem_range.mp hd
    let L : ℕ → Finset ℕ := fun r =>
      Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d))
    let R : ℕ → Finset ℕ := fun r =>
      Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d))
    have hfact : ∀ r ∈ Finset.range (2 ^ d),
        ∑ k ∈ L r, ∑ j ∈ R r, P j * x * Q k =
          (∑ j ∈ R r, P j) * x * (∑ k ∈ L r, Q k) := by
      intro r _
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hfact]
    have hR_lt : ∀ r < 2 ^ d, ∀ j ∈ R r, j < 2 ^ m := by
      intro r hr j hj
      have hj2 : j < (r + 1) * 2 ^ (m - d) := (Finset.mem_Ico.mp hj).2
      have hr1 : r + 1 ≤ 2 ^ d := hr
      calc j < (r + 1) * 2 ^ (m - d) := hj2
        _ ≤ 2 ^ d * 2 ^ (m - d) := Nat.mul_le_mul_right _ hr1
        _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hdm)]
    have hL_lt : ∀ r < 2 ^ d, ∀ k ∈ L r, k < 2 ^ m := by
      intro r hr k hk
      have hk2 : k < r * 2 ^ (m - d) + 2 ^ (m - 1 - d) := (Finset.mem_Ico.mp hk).2
      have hle : 2 ^ (m - 1 - d) ≤ 2 ^ (m - d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hr1 : r + 1 ≤ 2 ^ d := hr
      calc k < r * 2 ^ (m - d) + 2 ^ (m - 1 - d) := hk2
        _ ≤ (r + 1) * 2 ^ (m - d) := by rw [add_mul, one_mul]; omega
        _ ≤ 2 ^ d * 2 ^ (m - d) := Nat.mul_le_mul_right _ hr1
        _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hdm)]
    have hR_disj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ j₁ ∈ R r₁, ∀ j₂ ∈ R r₂, j₁ ≠ j₂ := by
      intro r₁ r₂ hr j₁ hj₁ j₂ hj₂ hEq
      subst hEq
      have h1 := Finset.mem_Ico.mp hj₁
      have h2 := Finset.mem_Ico.mp hj₂
      have hpos : 0 < 2 ^ (m - d) := Nat.pos_of_ne_zero (by positivity)
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · have hmul : (r₁ + 1) * 2 ^ (m - d) ≤ r₂ * 2 ^ (m - d) :=
          Nat.mul_le_mul_right _ hlt
        exact absurd (lt_of_lt_of_le h1.2 (hmul.trans ((Nat.le_add_right _ _).trans h2.1)))
          (lt_irrefl _)
      · have hmul : (r₂ + 1) * 2 ^ (m - d) ≤ r₁ * 2 ^ (m - d) :=
          Nat.mul_le_mul_right _ hgt
        exact absurd (lt_of_lt_of_le h2.2 (hmul.trans ((Nat.le_add_right _ _).trans h1.1)))
          (lt_irrefl _)
    have hL_disj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ k₁ ∈ L r₁, ∀ k₂ ∈ L r₂, k₁ ≠ k₂ := by
      intro r₁ r₂ hr k₁ hk₁ k₂ hk₂ hEq
      subst hEq
      have h1 := Finset.mem_Ico.mp hk₁
      have h2 := Finset.mem_Ico.mp hk₂
      have hle : 2 ^ (m - 1 - d) ≤ 2 ^ (m - d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · have hmul : (r₁ + 1) * 2 ^ (m - d) ≤ r₂ * 2 ^ (m - d) := Nat.mul_le_mul_right _ hlt
        rw [add_mul, one_mul] at hmul
        linarith [h1.1, h1.2, h2.1, h2.2, hmul, hle]
      · have hmul : (r₂ + 1) * 2 ^ (m - d) ≤ r₁ * 2 ^ (m - d) := Nat.mul_le_mul_right _ hgt
        rw [add_mul, one_mul] at hmul
        linarith [h1.1, h1.2, h2.1, h2.2, hmul, hle]
    refine norm_sum_mul_orthog (Finset.range (2 ^ d))
      (fun r => ∑ j ∈ R r, P j) (fun _ => x) (fun r => ∑ k ∈ L r, Q k) (norm_nonneg x)
      ?_ ?_ ?_ ?_ (fun _ _ => le_rfl)
    · intro r₁ hr₁ r₂ hr₂ hne
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun j₁ hj₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
      exact hP_orth j₁ (hR_lt r₁ (Finset.mem_range.mp hr₁) j₁ hj₁)
        j₂ (hR_lt r₂ (Finset.mem_range.mp hr₂) j₂ hj₂) (hR_disj r₁ r₂ hne j₁ hj₁ j₂ hj₂)
    · intro r₁ hr₁ r₂ hr₂ hne
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun k₁ hk₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
      exact hQ_orth k₁ (hL_lt r₁ (Finset.mem_range.mp hr₁) k₁ hk₁)
        k₂ (hL_lt r₂ (Finset.mem_range.mp hr₂) k₂ hk₂) (hL_disj r₁ r₂ hne k₁ hk₁ k₂ hk₂)
    · intro r hr
      exact hP_sum (R r) (hR_lt r (Finset.mem_range.mp hr))
    · intro r hr
      exact hQ_sum (L r) (hL_lt r (Finset.mem_range.mp hr))
  calc ‖∑ k ∈ Finset.range (2 ^ m), P k * x * Q k +
        ∑ d ∈ Finset.range m, ∑ r ∈ Finset.range (2 ^ d),
          ∑ k ∈ Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)),
            ∑ j ∈ Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d)),
              P j * x * Q k‖
      ≤ ‖∑ k ∈ Finset.range (2 ^ m), P k * x * Q k‖ +
        ‖∑ d ∈ Finset.range m, ∑ r ∈ Finset.range (2 ^ d),
          ∑ k ∈ Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)),
            ∑ j ∈ Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d)),
              P j * x * Q k‖ := norm_add_le _ _
    _ ≤ ‖x‖ + ∑ d ∈ Finset.range m, ‖x‖ :=
        add_le_add hdiag ((norm_sum_le _ _).trans (Finset.sum_le_sum hlevel))
    _ = ((m : ℝ) + 1) * ‖x‖ := by simp; ring

/-- Flipped dyadic operator norm bound for `∑_{0 ≤ k ≤ j < 2^m} Q k * y * P j`. -/
private lemma norm_sum_triangle_mul_orthog_flip (m : ℕ) (P Q : ℕ → A) (y : A)
    (hQ_orth : ∀ i < 2 ^ m, ∀ j < 2 ^ m, i ≠ j → star (Q i) * Q j = 0)
    (hP_orth : ∀ i < 2 ^ m, ∀ j < 2 ^ m, i ≠ j → P i * star (P j) = 0)
    (hP_sum : ∀ s : Finset ℕ, (∀ i ∈ s, i < 2 ^ m) → ‖∑ i ∈ s, P i‖ ≤ 1)
    (hQ_sum : ∀ s : Finset ℕ, (∀ i ∈ s, i < 2 ^ m) → ‖∑ i ∈ s, Q i‖ ≤ 1) :
    ‖∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico k (2 ^ m), Q k * y * P j‖ ≤
      ((m : ℝ) + 1) * ‖y‖ := by
  have hstar : star (∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico k (2 ^ m), Q k * y * P j) =
      ∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico k (2 ^ m),
        (star (P j)) * (star y) * (star (Q k)) := by
    simp [star_sum, star_mul, mul_assoc]
  rw [← norm_star, hstar]
  have hbound := norm_sum_triangle_mul_orthog m (fun j => star (P j)) (fun k => star (Q k)) (star y)
    (fun i hi j hj hij => by simpa [star_star] using hP_orth i hi j hj hij)
    (fun i hi j hj hij => by simpa [star_star] using hQ_orth i hi j hj hij)
    (fun s hs => by rw [← star_sum, norm_star]; exact hP_sum s hs)
    (fun s hs => by rw [← star_sum, norm_star]; exact hQ_sum s hs)
  simpa [norm_star] using hbound

/-- Dyadic bilinear triangle bound: if `U` and `V` satisfy unconditional sum bounds `C₁` and `C₂`,
then `‖∑_{0 ≤ k ≤ j < 2^m} φ (U k) (V j)‖ ≤ (m + 1) * ‖φ‖ * C₁ * C₂`. -/
private lemma norm_sum_triangle_bilin (φ : A →L[ℂ] StrongDual ℂ A) (m : ℕ)
    (U V : ℕ → A) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hU : ∀ c : ℕ → ℂ, (∀ k < 2 ^ m, ‖c k‖ ≤ 1) →
      ‖∑ k ∈ Finset.range (2 ^ m), c k • U k‖ ≤ C₁)
    (hV : ∀ d : ℕ → ℂ, (∀ j < 2 ^ m, ‖d j‖ ≤ 1) →
      ‖∑ j ∈ Finset.range (2 ^ m), d j • V j‖ ≤ C₂) :
    ‖∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.Ico k (2 ^ m), φ (U k) (V j)‖ ≤
      ((m : ℝ) + 1) * (‖φ‖ * C₁ * C₂) := by
  classical
  rw [sum_triangle_dyadic m (fun k j => φ (U k) (V j))]
  have hdiag : ‖∑ k ∈ Finset.range (2 ^ m), φ (U k) (V k)‖ ≤ ‖φ‖ * C₁ * C₂ :=
    norm_sum_diag_bilin φ (Nat.pos_of_ne_zero (by positivity)) U V hC₁ hC₂ hU hV
  have hlevel : ∀ d ∈ Finset.range m,
      ‖∑ r ∈ Finset.range (2 ^ d),
        ∑ k ∈ Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)),
          ∑ j ∈ Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d)),
            φ (U k) (V j)‖ ≤ ‖φ‖ * C₁ * C₂ := by
    intro d hd
    have hdm : d < m := Finset.mem_range.mp hd
    let L : ℕ → Finset ℕ := fun r =>
      Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d))
    let R : ℕ → Finset ℕ := fun r =>
      Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d))
    have hfact : ∀ r ∈ Finset.range (2 ^ d),
        ∑ k ∈ L r, ∑ j ∈ R r, φ (U k) (V j) =
          φ (∑ k ∈ L r, U k) (∑ j ∈ R r, V j) := by
      intro r _
      rw [map_sum φ, map_sum]
      simp only [sum_apply]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hfact]
    have hL_sub : ∀ r ∈ Finset.range (2 ^ d), L r ⊆ Finset.range (2 ^ m) := by
      intro r hr k hk
      rw [Finset.mem_range]
      have hk2 : k < r * 2 ^ (m - d) + 2 ^ (m - 1 - d) := (Finset.mem_Ico.mp hk).2
      have hle : 2 ^ (m - 1 - d) ≤ 2 ^ (m - d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hr1 : r + 1 ≤ 2 ^ d := Finset.mem_range.mp hr
      calc k < r * 2 ^ (m - d) + 2 ^ (m - 1 - d) := hk2
        _ ≤ (r + 1) * 2 ^ (m - d) := by rw [add_mul, one_mul]; omega
        _ ≤ 2 ^ d * 2 ^ (m - d) := Nat.mul_le_mul_right _ hr1
        _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hdm)]
    have hR_sub : ∀ r ∈ Finset.range (2 ^ d), R r ⊆ Finset.range (2 ^ m) := by
      intro r hr j hj
      rw [Finset.mem_range]
      have hj2 : j < (r + 1) * 2 ^ (m - d) := (Finset.mem_Ico.mp hj).2
      have hr1 : r + 1 ≤ 2 ^ d := Finset.mem_range.mp hr
      calc j < (r + 1) * 2 ^ (m - d) := hj2
        _ ≤ 2 ^ d * 2 ^ (m - d) := Nat.mul_le_mul_right _ hr1
        _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hdm)]
    have hL_disj : Set.PairwiseDisjoint (↑(Finset.range (2 ^ d)) : Set ℕ) L := by
      intro r₁ _ r₂ _ hne
      change Disjoint (L r₁) (L r₂)
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      have h1 := Finset.mem_Ico.mp hk₁
      have h2 := Finset.mem_Ico.mp hk₂
      have hle : 2 ^ (m - 1 - d) ≤ 2 ^ (m - d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (r₁ + 1) * 2 ^ (m - d) ≤ r₂ * 2 ^ (m - d) := Nat.mul_le_mul_right _ hlt
        rw [add_mul, one_mul] at hmul; linarith [h1.1, h1.2, h2.1, h2.2, hmul, hle]
      · have hmul : (r₂ + 1) * 2 ^ (m - d) ≤ r₁ * 2 ^ (m - d) := Nat.mul_le_mul_right _ hgt
        rw [add_mul, one_mul] at hmul; linarith [h1.1, h1.2, h2.1, h2.2, hmul, hle]
    have hR_disj : Set.PairwiseDisjoint (↑(Finset.range (2 ^ d)) : Set ℕ) R := by
      intro r₁ _ r₂ _ hne
      change Disjoint (R r₁) (R r₂)
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      have h1 := Finset.mem_Ico.mp hj₁
      have h2 := Finset.mem_Ico.mp hj₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (r₁ + 1) * 2 ^ (m - d) ≤ r₂ * 2 ^ (m - d) := Nat.mul_le_mul_right _ hlt
        exact absurd (lt_of_lt_of_le h1.2 (hmul.trans ((Nat.le_add_right _ _).trans h2.1)))
          (lt_irrefl _)
      · have hmul : (r₂ + 1) * 2 ^ (m - d) ≤ r₁ * 2 ^ (m - d) := Nat.mul_le_mul_right _ hgt
        exact absurd (lt_of_lt_of_le h2.2 (hmul.trans ((Nat.le_add_right _ _).trans h1.1)))
          (lt_irrefl _)
    refine norm_sum_diag_bilin φ (Nat.pos_of_ne_zero (by positivity))
      (fun r => ∑ k ∈ L r, U k) (fun r => ∑ j ∈ R r, V j) hC₁ hC₂ ?_ ?_
    · intro c hc
      let c' : ℕ → ℂ := fun k =>
        if h : ∃ r ∈ Finset.range (2 ^ d), k ∈ L r then c (Classical.choose h) else 0
      have hrew : ∑ r ∈ Finset.range (2 ^ d), c r • ∑ k ∈ L r, U k =
          ∑ k ∈ Finset.range (2 ^ m), c' k • U k := by
        have hbiU : (Finset.range (2 ^ d)).biUnion L ⊆ Finset.range (2 ^ m) :=
          Finset.biUnion_subset.mpr hL_sub
        calc ∑ r ∈ Finset.range (2 ^ d), c r • ∑ k ∈ L r, U k
            = ∑ r ∈ Finset.range (2 ^ d), ∑ k ∈ L r, c' k • U k := by
              refine Finset.sum_congr rfl fun r hr => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hex : ∃ r' ∈ Finset.range (2 ^ d), k ∈ L r' := ⟨r, hr, hk⟩
              have heq : Classical.choose hex = r := by
                have hspec := Classical.choose_spec hex
                by_contra hne
                exact Finset.disjoint_left.mp
                  (hL_disj (Finset.mem_coe.mpr hspec.1) (Finset.mem_coe.mpr hr) hne) hspec.2 hk
              simp only [c', dif_pos hex, heq]
          _ = ∑ k ∈ (Finset.range (2 ^ d)).biUnion L, c' k • U k :=
              (Finset.sum_biUnion hL_disj).symm
          _ = ∑ k ∈ Finset.range (2 ^ m), c' k • U k := by
              refine Finset.sum_subset hbiU fun k _ hnot => ?_
              have hno : ¬ ∃ r ∈ Finset.range (2 ^ d), k ∈ L r := by
                simpa [Finset.mem_biUnion] using hnot
              simp only [c', dif_neg hno, zero_smul]
      rw [hrew]
      refine hU c' fun k _ => ?_
      by_cases hex : ∃ r ∈ Finset.range (2 ^ d), k ∈ L r
      · simp only [c', dif_pos hex]
        exact hc _ (Finset.mem_range.mp (Classical.choose_spec hex).1)
      · simp only [c', dif_neg hex, norm_zero]
        exact zero_le_one
    · intro e he
      let e' : ℕ → ℂ := fun j =>
        if h : ∃ r ∈ Finset.range (2 ^ d), j ∈ R r then e (Classical.choose h) else 0
      have hrew : ∑ r ∈ Finset.range (2 ^ d), e r • ∑ j ∈ R r, V j =
          ∑ j ∈ Finset.range (2 ^ m), e' j • V j := by
        have hbiV : (Finset.range (2 ^ d)).biUnion R ⊆ Finset.range (2 ^ m) :=
          Finset.biUnion_subset.mpr hR_sub
        calc ∑ r ∈ Finset.range (2 ^ d), e r • ∑ j ∈ R r, V j
            = ∑ r ∈ Finset.range (2 ^ d), ∑ j ∈ R r, e' j • V j := by
              refine Finset.sum_congr rfl fun r hr => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hex : ∃ r' ∈ Finset.range (2 ^ d), j ∈ R r' := ⟨r, hr, hj⟩
              have heq : Classical.choose hex = r := by
                have hspec := Classical.choose_spec hex
                by_contra hne
                exact Finset.disjoint_left.mp
                  (hR_disj (Finset.mem_coe.mpr hspec.1) (Finset.mem_coe.mpr hr) hne) hspec.2 hj
              simp only [e', dif_pos hex, heq]
          _ = ∑ j ∈ (Finset.range (2 ^ d)).biUnion R, e' j • V j :=
              (Finset.sum_biUnion hR_disj).symm
          _ = ∑ j ∈ Finset.range (2 ^ m), e' j • V j := by
              refine Finset.sum_subset hbiV fun j _ hnot => ?_
              have hno : ¬ ∃ r ∈ Finset.range (2 ^ d), j ∈ R r := by
                simpa [Finset.mem_biUnion] using hnot
              simp only [e', dif_neg hno, zero_smul]
      rw [hrew]
      refine hV e' fun j _ => ?_
      by_cases hex : ∃ r ∈ Finset.range (2 ^ d), j ∈ R r
      · simp only [e', dif_pos hex]
        exact he _ (Finset.mem_range.mp (Classical.choose_spec hex).1)
      · simp only [e', dif_neg hex, norm_zero]
        exact zero_le_one
  calc ‖∑ k ∈ Finset.range (2 ^ m), φ (U k) (V k) +
        ∑ d ∈ Finset.range m, ∑ r ∈ Finset.range (2 ^ d),
          ∑ k ∈ Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)),
            ∑ j ∈ Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d)),
              φ (U k) (V j)‖
      ≤ ‖∑ k ∈ Finset.range (2 ^ m), φ (U k) (V k)‖ +
        ‖∑ d ∈ Finset.range m, ∑ r ∈ Finset.range (2 ^ d),
          ∑ k ∈ Finset.Ico (r * 2 ^ (m - d)) (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)),
            ∑ j ∈ Finset.Ico (r * 2 ^ (m - d) + 2 ^ (m - 1 - d)) ((r + 1) * 2 ^ (m - d)),
              φ (U k) (V j)‖ := norm_add_le _ _
    _ ≤ ‖φ‖ * C₁ * C₂ + ∑ d ∈ Finset.range m, (‖φ‖ * C₁ * C₂) :=
        add_le_add hdiag ((norm_sum_le _ _).trans (Finset.sum_le_sum hlevel))
    _ = ((m : ℝ) + 1) * (‖φ‖ * C₁ * C₂) := by simp; ring

end DyadicAndAveraging

/-! ### Part 4: Ramp functions and continuous functional calculus -/

section RampFunctions

private def ramp (u : ℝ) : ℝ := min (max u 0) 1

private lemma continuous_ramp : Continuous ramp :=
  (continuous_id.max continuous_const).min continuous_const

private lemma ramp_nonneg (u : ℝ) : 0 ≤ ramp u :=
  le_min (le_max_right u 0) zero_le_one

private lemma ramp_le_one (u : ℝ) : ramp u ≤ 1 :=
  min_le_right _ 1

private lemma ramp_of_le_zero {u : ℝ} (hu : u ≤ 0) : ramp u = 0 := by
  unfold ramp
  rw [max_eq_right hu, min_eq_left zero_le_one]

private lemma ramp_of_one_le {u : ℝ} (hu : 1 ≤ u) : ramp u = 1 := by
  unfold ramp
  rw [max_eq_left (zero_le_one.trans hu), min_eq_right hu]

private lemma ramp_mono : Monotone ramp := fun _ _ h =>
  min_le_min_right 1 (max_le_max_right 0 h)

private lemma mul_ramp_div_eq_sub_max {Δ u : ℝ} (hΔ : 0 < Δ) :
    Δ * ramp (u / Δ) = max u 0 - max (u - Δ) 0 := by
  unfold ramp
  by_cases h0 : u ≤ 0
  · have h1 : u / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hΔ.le
    rw [max_eq_right h1, min_eq_left zero_le_one, mul_zero,
      max_eq_right h0, max_eq_right (by linarith), sub_self]
  · push Not at h0
    by_cases h1 : u ≤ Δ
    · have h1' : u / Δ ≤ 1 := (div_le_one hΔ).mpr h1
      rw [max_eq_left (div_nonneg h0.le hΔ.le), min_eq_left h1', mul_div_cancel₀ _ hΔ.ne',
        max_eq_left h0.le, max_eq_right (by linarith), sub_zero]
    · push Not at h1
      have h1' : 1 ≤ u / Δ := (one_le_div hΔ).mpr h1.le
      rw [max_eq_left (zero_le_one.trans h1'), min_eq_right h1', mul_one,
        max_eq_left h0.le, max_eq_left (by linarith)]
      ring

private noncomputable def fFun (M Δ : ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  ramp ((t - (-M + (k : ℝ) * Δ)) / Δ)

private lemma continuous_fFun (M Δ : ℝ) (k : ℤ) : Continuous (fFun M Δ k) :=
  continuous_ramp.comp (((continuous_id.sub continuous_const).div_const Δ))

private lemma fFun_nonneg (M Δ : ℝ) (k : ℤ) (t : ℝ) : 0 ≤ fFun M Δ k t :=
  ramp_nonneg _

private lemma fFun_le_one (M Δ : ℝ) (k : ℤ) (t : ℝ) : fFun M Δ k t ≤ 1 :=
  ramp_le_one _

private lemma fFun_anti {M Δ : ℝ} (hΔ : 0 < Δ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (t : ℝ) :
    fFun M Δ k₂ t ≤ fFun M Δ k₁ t := by
  apply ramp_mono
  apply div_le_div_of_nonneg_right _ hΔ.le
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Int.cast_le.mpr hk
  nlinarith

private lemma fFun_mul_next {M Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) (t : ℝ) :
    fFun M Δ k t * fFun M Δ (k + 1) t = fFun M Δ (k + 1) t := by
  by_cases h : t ≤ -M + ((k + 1 : ℤ) : ℝ) * Δ
  · have h0 : fFun M Δ (k + 1) t = 0 :=
      ramp_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le)
    rw [h0, mul_zero]
  · push Not at h
    have h1 : fFun M Δ k t = 1 := by
      apply ramp_of_one_le
      rw [one_le_div hΔ]
      push_cast at h
      linarith
    rw [h1, one_mul]

private lemma fFun_mul_one_sub_prev {M Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) (t : ℝ) :
    fFun M Δ k t * (1 - fFun M Δ (k - 1) t) = 0 := by
  by_cases h : t ≤ -M + (k : ℝ) * Δ
  · have h0 : fFun M Δ k t = 0 :=
      ramp_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le)
    rw [h0, zero_mul]
  · push Not at h
    have h1 : fFun M Δ (k - 1) t = 1 := by
      apply ramp_of_one_le
      rw [one_le_div hΔ]
      push_cast
      linarith
    rw [h1, sub_self, mul_zero]

private lemma fFun_next_mul_one_sub_prev {M Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) (t : ℝ) :
    fFun M Δ (k + 1) t * (1 - fFun M Δ (k - 1) t) = 0 := by
  rw [← fFun_mul_next hΔ k t, mul_assoc, mul_comm (fFun M Δ (k + 1) t), ← mul_assoc,
    fFun_mul_one_sub_prev hΔ k t, zero_mul]

private noncomputable def bFun (M Δ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  fFun M Δ j t - fFun M Δ (j + 1 : ℕ) t

private noncomputable def rFun (M Δ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  fFun M Δ ((k : ℤ) - 1) t - fFun M Δ ((k : ℤ) + 1) t

private lemma bFun_orthog {M Δ : ℝ} (hΔ : 0 < Δ) {j₁ j₂ : ℕ} (hj : j₁ + 2 ≤ j₂) (t : ℝ) :
    bFun M Δ j₁ t * bFun M Δ j₂ t = 0 := by
  unfold bFun
  by_cases h : t ≤ -M + (j₂ : ℝ) * Δ
  · have h0a : fFun M Δ j₂ t = 0 := by
      apply ramp_of_le_zero
      apply div_nonpos_of_nonpos_of_nonneg _ hΔ.le
      push_cast; linarith
    have h0b : fFun M Δ (j₂ + 1 : ℕ) t = 0 := by
      apply ramp_of_le_zero
      apply div_nonpos_of_nonpos_of_nonneg _ hΔ.le
      push_cast; linarith
    rw [h0a, h0b, sub_self, mul_zero]
  · push Not at h
    have hj' : (j₁ : ℝ) + 2 ≤ (j₂ : ℝ) := by exact_mod_cast hj
    have h1a : fFun M Δ j₁ t = 1 := by
      apply ramp_of_one_le
      rw [one_le_div hΔ]
      push_cast; nlinarith
    have h1b : fFun M Δ (j₁ + 1 : ℕ) t = 1 := by
      apply ramp_of_one_le
      rw [one_le_div hΔ]
      push_cast; nlinarith
    rw [h1a, h1b, sub_self, zero_mul]

private lemma rFun_orthog {M Δ : ℝ} (hΔ : 0 < Δ) {k₁ k₂ : ℕ} (hk : k₁ + 3 ≤ k₂) (t : ℝ) :
    rFun M Δ k₁ t * rFun M Δ k₂ t = 0 := by
  unfold rFun
  by_cases h : t ≤ -M + (((k₂ : ℤ) - 1 : ℤ) : ℝ) * Δ
  · have h0a : fFun M Δ ((k₂ : ℤ) - 1) t = 0 :=
      ramp_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le)
    have h0b : fFun M Δ ((k₂ : ℤ) + 1) t = 0 := by
      apply ramp_of_le_zero
      apply div_nonpos_of_nonpos_of_nonneg _ hΔ.le
      push_cast at h ⊢; linarith
    rw [h0a, h0b, sub_self, mul_zero]
  · push Not at h
    have hk' : (k₁ : ℝ) + 3 ≤ (k₂ : ℝ) := by exact_mod_cast hk
    push_cast at h
    have h1a : fFun M Δ ((k₁ : ℤ) - 1) t = 1 := by
      apply ramp_of_one_le
      rw [one_le_div hΔ]
      push_cast; nlinarith
    have h1b : fFun M Δ ((k₁ : ℤ) + 1) t = 1 := by
      apply ramp_of_one_le
      rw [one_le_div hΔ]
      push_cast; nlinarith
    rw [h1a, h1b, sub_self, zero_mul]

private lemma sum_delta_fFun_eq {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht1 : -M ≤ t) (ht2 : t ≤ M) :
    ∑ k ∈ Finset.range N, (2 * M / (N : ℝ)) * fFun M (2 * M / (N : ℝ)) k t = t + M := by
  set Δ : ℝ := 2 * M / (N : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΔ : 0 < Δ := div_pos (by linarith) hNpos
  have hterm : ∀ k : ℕ, Δ * fFun M Δ k t =
      max (t - (-M + (k : ℝ) * Δ)) 0 - max (t - (-M + ((k + 1 : ℕ) : ℝ) * Δ)) 0 := by
    intro k
    have h := mul_ramp_div_eq_sub_max (u := t - (-M + (k : ℝ) * Δ)) hΔ
    unfold fFun
    push_cast
    convert h using 3
    ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun k => max (t - (-M + (k : ℝ) * Δ)) 0) N]
  have hNΔ : (N : ℝ) * Δ = 2 * M := mul_div_cancel₀ (2 * M) hNpos.ne'
  simp only [Nat.cast_zero, zero_mul, add_zero, sub_neg_eq_add, hNΔ]
  rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]

private lemma sum_bFun_Ico {M Δ : ℝ} (N : ℕ) {k : ℕ} (hk : k ≤ N) (t : ℝ) :
    ∑ j ∈ Finset.Ico k N, bFun M Δ j t = fFun M Δ k t - fFun M Δ N t := by
  unfold bFun
  have h := Finset.sum_Ico_eq_sub (fun j => fFun M Δ j t - fFun M Δ (j + 1 : ℕ) t) hk
  rw [h]
  have h1 := Finset.sum_range_sub' (fun j : ℕ => fFun M Δ j t) N
  have h2 := Finset.sum_range_sub' (fun j : ℕ => fFun M Δ j t) k
  rw [h1, h2]
  ring

end RampFunctions

/-! ### Part 5: Combining the bounds for a self-adjoint element -/

section SelfAdjointProof

variable {A : Type} [CStarAlgebra A]

/-- Unconditional sum bound on a fixed residue class modulo 3. -/
private def UncondBound3 (m : ℕ) (P : ℕ → A) (C : ℝ) : Prop :=
  ∀ q < 3, ∀ c : ℕ → ℂ, (∀ k < 2 ^ m, ‖c k‖ ≤ 1) →
    ‖∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), c k • P k‖ ≤ C

/-- Helper: extend a sum over a filtered subset of `range (2^m)` to `range (2^m)` with indicator. -/
private lemma uncondBound3_indicator {m : ℕ} {P : ℕ → A} {C : ℝ} (hP : UncondBound3 m P C)
    (q : ℕ) (hq : q < 3) :
    ∀ c : ℕ → ℂ, (∀ k < 2 ^ m, ‖c k‖ ≤ 1) →
      ‖∑ k ∈ Finset.range (2 ^ m), c k • (if k % 3 = q then P k else 0)‖ ≤ C := by
  intro c hc
  have hrew : ∑ k ∈ Finset.range (2 ^ m), c k • (if k % 3 = q then P k else 0) =
      ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), c k • P k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [hrew]
  exact hP q hq c hc

private lemma uncondBound3_mul_left {m : ℕ} {P : ℕ → A} {C : ℝ} (w : A)
    (hP : UncondBound3 m P C) :
    UncondBound3 m (fun k => w * P k) (‖w‖ * C) := by
  intro q hq c hc
  have hrew : ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), c k • (w * P k) =
      w * ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), c k • P k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm]
  rw [hrew]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hP q hq c hc) (norm_nonneg w))

private lemma uncondBound3_mul_right {m : ℕ} {P : ℕ → A} {C : ℝ} (w : A)
    (hP : UncondBound3 m P C) :
    UncondBound3 m (fun k => P k * w) (C * ‖w‖) := by
  intro q hq c hc
  have hrew : ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), c k • (P k * w) =
      (∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), c k • P k) * w := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc]
  rw [hrew]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hP q hq c hc) (norm_nonneg w))

private lemma sum_mod3_decomp {G : Type*} [AddCommMonoid G] (N : ℕ) (f : ℕ → G) :
    ∑ k ∈ Finset.range N, f k =
      ∑ q ∈ Finset.range 3, ∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q), f k := by
  have h := Finset.sum_fiberwise_of_maps_to
    (s := Finset.range N) (t := Finset.range 3) (g := fun k => k % 3) (f := f)
    (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by norm_num)))
  exact h.symm

/-- Bound on `∑_{k < 2^m} φ (P k) (Q k)` given `UncondBound3` on both `P` and `Q`. -/
private lemma norm_sum_bilin_of_uncond3 (φ : A →L[ℂ] StrongDual ℂ A) (m : ℕ)
    (P Q : ℕ → A) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP : UncondBound3 m P C₁) (hQ : UncondBound3 m Q C₂) :
    ‖∑ k ∈ Finset.range (2 ^ m), φ (P k) (Q k)‖ ≤ 3 * (‖φ‖ * C₁ * C₂) := by
  rw [sum_mod3_decomp]
  calc ‖∑ q ∈ Finset.range 3,
        ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), φ (P k) (Q k)‖
      ≤ ∑ q ∈ Finset.range 3,
        ‖∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), φ (P k) (Q k)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _q ∈ Finset.range 3, (‖φ‖ * C₁ * C₂) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq3 : q < 3 := Finset.mem_range.mp hq
        have hrew : ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), φ (P k) (Q k) =
            ∑ k ∈ Finset.range (2 ^ m),
              φ (if k % 3 = q then P k else 0) (if k % 3 = q then Q k else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        rw [hrew]
        exact norm_sum_diag_bilin φ (Nat.pos_of_ne_zero (by positivity))
          (fun k => if k % 3 = q then P k else 0)
          (fun k => if k % 3 = q then Q k else 0) hC₁ hC₂
          (uncondBound3_indicator hP q hq3)
          (uncondBound3_indicator hQ q hq3)
    _ = 3 * (‖φ‖ * C₁ * C₂) := by norm_num

/-- Bound on `∑_{k < 2^m} φ (P k) y` (constant second argument) given `UncondBound3` on `P`. -/
private lemma norm_sum_bilin_const_right (φ : A →L[ℂ] StrongDual ℂ A) (m : ℕ)
    (P : ℕ → A) (y : A) {C₁ : ℝ} (hP : UncondBound3 m P C₁) :
    ‖∑ k ∈ Finset.range (2 ^ m), φ (P k) y‖ ≤ 3 * (‖φ‖ * C₁ * ‖y‖) := by
  rw [sum_mod3_decomp]
  calc ‖∑ q ∈ Finset.range 3,
        ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), φ (P k) y‖
      ≤ ∑ q ∈ Finset.range 3,
        ‖∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), φ (P k) y‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _q ∈ Finset.range 3, (‖φ‖ * C₁ * ‖y‖) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hsum : ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), φ (P k) y =
            φ (∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), (1 : ℂ) • P k) y := by
          simp [map_sum]
        rw [hsum]
        have hP1 := hP q (Finset.mem_range.mp hq) (fun _ => 1) (fun _ _ => by simp)
        calc ‖φ (∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), (1 : ℂ) • P k) y‖
            ≤ ‖φ (∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), (1 : ℂ) • P k)‖ * ‖y‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖φ‖ * ‖∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), (1 : ℂ) • P k‖) * ‖y‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg y)
          _ ≤ ‖φ‖ * C₁ * ‖y‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 (norm_nonneg φ)) (norm_nonneg y)
    _ = 3 * (‖φ‖ * C₁ * ‖y‖) := by norm_num

/-- Bound on `∑_{k < 2^m} φ x (Q k)` (constant first argument) given `UncondBound3` on `Q`. -/
private lemma norm_sum_bilin_const_left (φ : A →L[ℂ] StrongDual ℂ A) (m : ℕ)
    (x : A) (Q : ℕ → A) {C₂ : ℝ} (hQ : UncondBound3 m Q C₂) :
    ‖∑ k ∈ Finset.range (2 ^ m), φ x (Q k)‖ ≤ 3 * (‖φ‖ * ‖x‖ * C₂) := by
  rw [sum_mod3_decomp]
  calc ‖∑ q ∈ Finset.range 3,
        ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), φ x (Q k)‖
      ≤ ∑ q ∈ Finset.range 3,
        ‖∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), φ x (Q k)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _q ∈ Finset.range 3, (‖φ‖ * ‖x‖ * C₂) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hsum : ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), φ x (Q k) =
            φ x (∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), (1 : ℂ) • Q k) := by
          simp [map_sum]
        rw [hsum]
        have hQ1 := hQ q (Finset.mem_range.mp hq) (fun _ => 1) (fun _ _ => by simp)
        calc ‖φ x (∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), (1 : ℂ) • Q k)‖
            ≤ ‖φ x‖ * ‖∑ k ∈ (Finset.range (2 ^ m)).filter (fun k => k % 3 = q), (1 : ℂ) • Q k‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖φ‖ * ‖x‖) * C₂ :=
              mul_le_mul (ContinuousLinearMap.le_opNorm _ _) hQ1 (norm_nonneg _) (by positivity)
    _ = 3 * (‖φ‖ * ‖x‖ * C₂) := by norm_num

/-- Core proof of `cyc φ a x y = 0` for a self-adjoint element `a : A`. -/
private lemma cyc_eq_zero_of_isSelfAdjoint
    (φ : A →L[ℂ] StrongDual ℂ A)
    (hcomm : ∀ a b : A, a * b = b * a → φ a b = 0)
    (a : A) (ha : IsSelfAdjoint a) (x y : A) :
    cyc φ a x y = 0 := by
  have hskew := skew_of_comm_zero φ hcomm
  -- Handle trivial C*-algebra
  by_cases hnt : Nontrivial A
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : ∀ u v : A, φ u v = 0 := fun u v => hcomm u v (Subsingleton.elim _ _)
    simp [cyc, h0]
  have : Nontrivial A := hnt
  have h1norm : ‖(1 : A)‖ = 1 := CStarRing.norm_one
  have hspec_le : ∀ t ∈ spectrum ℝ a, |t| ≤ ‖a‖ := by
    intro t ht
    have h := spectrum.norm_le_norm_mul_of_mem ht
    rw [h1norm, mul_one, Real.norm_eq_abs] at h
    exact h
  set M : ℝ := 2 * (‖a‖ + 1)
  have hM : 0 < M := by positivity
  -- Main estimate for every `m ≥ 2`
  have hmain_bound : ∀ m : ℕ, 2 ≤ m →
      ‖cyc φ a x y‖ ≤ (2 * M / ((2 ^ m : ℕ) : ℝ)) *
        (1000 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖ + 1)) := by
    intro m hm
    set N : ℕ := 2 ^ m
    have hN_ge4 : 4 ≤ N := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      simpa [N] using this
    have hN_pos : 0 < N := by omega
    set Δ : ℝ := 2 * M / (N : ℝ)
    have hΔ : 0 < Δ := div_pos (by linarith) (Nat.cast_pos.mpr hN_pos)
    have hΔ_le : Δ ≤ M / 2 := by
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN_pos) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    -- Define the elements via continuous functional calculus on `a`
    let fE : ℤ → A := fun k => cfc (fFun M Δ k) a
    let gE : ℕ → A := fun k => fE ((k : ℤ) + 1)
    let hE : ℕ → A := fun k => 1 - fE ((k : ℤ) - 1)
    let eE : ℕ → A := fun k => gE k + hE k
    let rE : ℕ → A := fun k => cfc (rFun M Δ k) a
    let bE : ℕ → A := fun j => cfc (bFun M Δ j) a
    have hfE_sa : ∀ k : ℤ, IsSelfAdjoint (fE k) := fun k => by
      change star (cfc (fFun M Δ k) a) = cfc (fFun M Δ k) a
      rw [← cfc_star]
      simp
    have hfE_norm : ∀ k : ℤ, ‖fE k‖ ≤ 1 := fun k =>
      norm_cfc_le zero_le_one fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (fFun_nonneg M Δ k t)]
        exact fFun_le_one M Δ k t
    have hrE_sa : ∀ k : ℕ, IsSelfAdjoint (rE k) := fun k => by
      change star (cfc (rFun M Δ k) a) = cfc (rFun M Δ k) a
      rw [← cfc_star]
      simp
    have hrE_norm : ∀ k : ℕ, ‖rE k‖ ≤ 1 := fun k =>
      norm_cfc_le zero_le_one fun t _ => by
        have hnonneg : 0 ≤ rFun M Δ k t := sub_nonneg.mpr (fFun_anti hΔ (by omega) t)
        have hle1 : rFun M Δ k t ≤ 1 := by
          unfold rFun
          linarith [fFun_le_one M Δ ((k : ℤ) - 1) t, fFun_nonneg M Δ ((k : ℤ) + 1) t]
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact hle1
    have hbE_sa : ∀ j : ℕ, IsSelfAdjoint (bE j) := fun j => by
      change star (cfc (bFun M Δ j) a) = cfc (bFun M Δ j) a
      rw [← cfc_star]
      simp
    have hbE_norm : ∀ j : ℕ, ‖bE j‖ ≤ 1 := fun j =>
      norm_cfc_le zero_le_one fun t _ => by
        have hnonneg : 0 ≤ bFun M Δ j t := sub_nonneg.mpr (fFun_anti hΔ (by omega) t)
        have hle1 : bFun M Δ j t ≤ 1 := by
          unfold bFun
          linarith [fFun_le_one M Δ j t, fFun_nonneg M Δ (j + 1 : ℕ) t]
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact hle1
    have hcont_f : ∀ k : ℤ, ContinuousOn (fFun M Δ k) (spectrum ℝ a) :=
      fun k => (continuous_fFun M Δ k).continuousOn
    have hcont_r : ∀ k : ℕ, ContinuousOn (rFun M Δ k) (spectrum ℝ a) :=
      fun k => ((continuous_fFun M Δ _).sub (continuous_fFun M Δ _)).continuousOn
    have hcont_b : ∀ j : ℕ, ContinuousOn (bFun M Δ j) (spectrum ℝ a) :=
      fun j => ((continuous_fFun M Δ _).sub (continuous_fFun M Δ _)).continuousOn
    -- Commutation and orthogonality of `fE`, `rE`, `bE`
    have hfr_comm : ∀ k : ℕ, fE k * rE k = rE k * fE k := fun k => by
      simp only [fE, rE, ← cfc_mul (a := a) (hf := hcont_f _) (hg := hcont_r _),
        ← cfc_mul (a := a) (hf := hcont_r _) (hg := hcont_f _)]
      congr 1; ext t; ring
    have hrE_orth : ∀ k₁ k₂ : ℕ, k₁ % 3 = k₂ % 3 → k₁ ≠ k₂ → rE k₁ * rE k₂ = 0 := by
      intro k₁ k₂ hmod hne
      simp only [rE, ← cfc_mul (a := a) (hf := hcont_r _) (hg := hcont_r _)]
      have hzero : (fun t => rFun M Δ k₁ t * rFun M Δ k₂ t) = fun _ => 0 := by
        ext t
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact rFun_orthog hΔ (by omega) t
        · rw [mul_comm]; exact rFun_orthog hΔ (by omega) t
      rw [hzero, cfc_const_zero]
    have hbE_orth : ∀ j₁ j₂ : ℕ, j₁ % 2 = j₂ % 2 → j₁ ≠ j₂ → bE j₁ * bE j₂ = 0 := by
      intro j₁ j₂ hmod hne
      simp only [bE, ← cfc_mul (a := a) (hf := hcont_b _) (hg := hcont_b _)]
      have hzero : (fun t => bFun M Δ j₁ t * bFun M Δ j₂ t) = fun _ => 0 := by
        ext t
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact bFun_orthog hΔ (by omega) t
        · rw [mul_comm]; exact bFun_orthog hΔ (by omega) t
      rw [hzero, cfc_const_zero]
    -- `eE k = 1 - rE k`
    have heE_eq : ∀ k : ℕ, eE k = 1 - rE k := fun k => by
      have hr : rE k = fE ((k : ℤ) - 1) - fE ((k : ℤ) + 1) := by
        simp only [rE, fE]
        exact cfc_sub (f := fFun M Δ ((k : ℤ) - 1)) (g := fFun M Δ ((k : ℤ) + 1)) (a := a)
          (hf := hcont_f _) (hg := hcont_f _)
      simp only [eE, gE, hE, hr]
      abel
    -- Algebraic Peirce lemma applies to `(fE k, gE k, hE k)`
    have hpeirce : ∀ k : ℕ, cyc φ (fE k) (eE k * x * eE k) (eE k * y * eE k) = 0 := by
      intro k
      have h1 : hE k = cfc (fun t => 1 - fFun M Δ ((k : ℤ) - 1) t) a := by
        simp only [hE, fE]
        rw [cfc_sub (R := ℝ) (hf := continuousOn_const) (hg := hcont_f _), cfc_const_one ℝ a]
      have hcont_h : ContinuousOn (fun t => 1 - fFun M Δ ((k : ℤ) - 1) t) (spectrum ℝ a) :=
        continuousOn_const.sub (hcont_f _)
      have hfg : fE k * gE k = gE k := by
        simp only [fE, gE, ← cfc_mul (a := a) (hf := hcont_f _) (hg := hcont_f _)]
        congr 1; ext t; exact fFun_mul_next hΔ k t
      have hgf : gE k * fE k = gE k := by
        simp only [fE, gE, ← cfc_mul (a := a) (hf := hcont_f _) (hg := hcont_f _)]
        congr 1; ext t; rw [mul_comm]; exact fFun_mul_next hΔ k t
      have hfh : fE k * hE k = 0 := by
        rw [h1]
        simp only [fE, ← cfc_mul (a := a) (hf := hcont_f _) (hg := hcont_h)]
        have hz : (fun t => fFun M Δ k t * (1 - fFun M Δ ((k : ℤ) - 1) t)) = fun _ => 0 := by
          ext t; exact fFun_mul_one_sub_prev hΔ k t
        rw [hz, cfc_const_zero]
      have hhf : hE k * fE k = 0 := by
        rw [h1]
        simp only [fE, ← cfc_mul (a := a) (hf := hcont_h) (hg := hcont_f _)]
        have hz : (fun t => (1 - fFun M Δ ((k : ℤ) - 1) t) * fFun M Δ k t) = fun _ => 0 := by
          ext t; rw [mul_comm]; exact fFun_mul_one_sub_prev hΔ k t
        rw [hz, cfc_const_zero]
      have hgh : gE k * hE k = 0 := by
        rw [h1]
        simp only [gE, fE, ← cfc_mul (a := a) (hf := hcont_f _) (hg := hcont_h)]
        have hz : (fun t => fFun M Δ ((k : ℤ) + 1) t * (1 - fFun M Δ ((k : ℤ) - 1) t)) =
            fun _ => 0 := by
          ext t; exact fFun_next_mul_one_sub_prev hΔ k t
        rw [hz, cfc_const_zero]
      have hhg : hE k * gE k = 0 := by
        rw [h1]
        simp only [gE, fE, ← cfc_mul (a := a) (hf := hcont_h) (hg := hcont_f _)]
        have hz : (fun t => (1 - fFun M Δ ((k : ℤ) - 1) t) * fFun M Δ ((k : ℤ) + 1) t) =
            fun _ => 0 := by
          ext t; rw [mul_comm]; exact fFun_next_mul_one_sub_prev hΔ k t
        rw [hz, cfc_const_zero]
      exact cyc_peirce_zero φ hcomm (fE k) (gE k) (hE k) hfg hgf hfh hhf hgh hhg x y
    -- Telescoping identity: `fE k = ∑ j ∈ Ico k N, bE j` for `k < N`
    have hfE_eq_sum_bE : ∀ k < N, fE k = ∑ j ∈ Finset.Ico k N, bE j := by
      intro k hk
      simp only [fE, bE]
      rw [← cfc_sum (a := a) (hf := fun j _ => hcont_b j)]
      refine cfc_congr fun t ht => ?_
      have htabs : |t| ≤ ‖a‖ := hspec_le t ht
      have ht_le : t ≤ M / 2 := by
        have := (abs_le.mp htabs).2
        linarith
      have hfN : fFun M Δ N t = 0 := by
        apply ramp_of_le_zero
        apply div_nonpos_of_nonpos_of_nonneg _ hΔ.le
        have hNΔ : (N : ℝ) * Δ = 2 * M := mul_div_cancel₀ (2 * M) (Nat.cast_ne_zero.mpr hN_pos.ne')
        push_cast
        linarith
      rw [Finset.sum_apply, sum_bFun_Ico N (Nat.le_of_lt hk) t, hfN, sub_zero]
    -- Partition of `a + M • 1`: `∑ k ∈ range N, (Δ : ℂ) • fE k = a + (M : ℂ) • 1`
    have ha_sum : ∑ k ∈ Finset.range N, (Δ : ℂ) • fE k = a + (M : ℂ) • (1 : A) := by
      have hreal : ∑ k ∈ Finset.range N, Δ • fE k = a + M • (1 : A) := by
        have h1 : ∑ k ∈ Finset.range N, Δ • fE k =
            cfc (∑ k ∈ Finset.range N, fun t => Δ * fFun M Δ (k : ℤ) t) a := by
          rw [cfc_sum (f := fun (k : ℕ) (t : ℝ) => Δ * fFun M Δ (k : ℤ) t) (a := a)
            (hf := fun k _ => continuousOn_const.mul (hcont_f (k : ℤ)))]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [cfc_const_mul Δ (fFun M Δ (k : ℤ)) a]
        have h2 : cfc (∑ k ∈ Finset.range N, fun t => Δ * fFun M Δ k t) a =
            cfc (fun t : ℝ => t + M) a := by
          refine cfc_congr fun t ht => ?_
          rw [Finset.sum_apply]
          have htabs := abs_le.mp (hspec_le t ht)
          exact sum_delta_fFun_eq hM hN_pos (by linarith) (by linarith)
        rw [h1, h2,
          cfc_add (f := fun t : ℝ => t) (g := fun _ : ℝ => M) (a := a)
            (hf := continuousOn_id) (hg := continuousOn_const),
          cfc_id' ℝ a, cfc_const M a, Algebra.algebraMap_eq_smul_one]
      have hsmul : ∀ (r : ℝ) (z : A), (r : ℂ) • z = r • z := fun r z => by
        rw [Complex.coe_smul]
      simp_rw [hsmul]
      exact hreal
    -- Hence `cyc φ a x y = Δ • ∑ k < N, (cyc φ (fE k) x y - cyc φ (fE k) (eE k * x * eE k) (eE k * y * eE k))`
    have hcyc_a : cyc φ a x y =
        (Δ : ℂ) * ∑ k ∈ Finset.range N,
          (cyc φ (fE k) x y - cyc φ (fE k) (eE k * x * eE k) (eE k * y * eE k)) := by
      have h1 : cyc φ (a + (M : ℂ) • (1 : A)) x y = cyc φ a x y := by
        rw [cyc_add_left, cyc_smul_left, cyc_one φ hcomm, mul_zero, add_zero]
      rw [← h1, ← ha_sum, cyc_sum_left]
      simp_rw [cyc_smul_left, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [hpeirce k, sub_zero]
    -- Unconditional bounds for `rE` and its sandwiches
    have hr_uncond : UncondBound3 m rE 1 := by
      intro q hq c hc
      refine norm_sum_smul_of_orthog_selfAdjoint _ c rE zero_le_one
        (fun k _ => hrE_sa k)
        (fun k₁ hk₁ k₂ hk₂ hne => hrE_orth k₁ k₂
          (by rw [(Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2]) hne)
        (fun k _ => hrE_norm k)
        (fun k hk => hc k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
    have hfr_uncond : UncondBound3 m (fun k => fE k * rE k) 1 := by
      intro q hq c hc
      refine norm_sum_smul_of_orthog_selfAdjoint _ c (fun k => fE k * rE k) zero_le_one
        (fun k _ => by
          show star (fE k * rE k) = fE k * rE k
          rw [star_mul, (hrE_sa k).star_eq, (hfE_sa k).star_eq, hfr_comm k])
        (fun k₁ hk₁ k₂ hk₂ hne => by
          have h0 : rE k₁ * rE k₂ = 0 := hrE_orth k₁ k₂
            (by rw [(Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2]) hne
          calc (fE k₁ * rE k₁) * (fE k₂ * rE k₂)
              = fE k₁ * (rE k₁ * (rE k₂ * fE k₂)) := by rw [← hfr_comm k₂]; simp [mul_assoc]
            _ = fE k₁ * ((rE k₁ * rE k₂) * fE k₂) := by simp [mul_assoc]
            _ = 0 := by rw [h0, zero_mul, mul_zero])
        (fun k _ => (norm_mul_le _ _).trans (by
          calc ‖fE k‖ * ‖rE k‖ ≤ 1 * 1 :=
                mul_le_mul (hfE_norm k) (hrE_norm k) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1))
        (fun k hk => hc k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
    have hsandwich : ∀ (B : ℕ → A) {C_B : ℝ} (hCB : 0 ≤ C_B),
        (∀ k < N, ‖B k‖ ≤ C_B) →
        UncondBound3 m (fun k => rE k * B k * rE k) C_B := by
      intro B C_B hCB hB q hq c hc
      have hrew : ∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q),
            c k • (rE k * B k * rE k) =
          ∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q),
            (c k • rE k) * B k * rE k := by
        refine Finset.sum_congr rfl fun k _ => by simp
      rw [hrew]
      refine norm_sum_mul_orthog _ (fun k => c k • rE k) B rE hCB
        (fun i hi j hj hij => by
          rw [star_smul, (hrE_sa i).star_eq, smul_mul_smul_comm,
            hrE_orth i j (by rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hij,
            smul_zero])
        (fun i hi j hj hij => by
          rw [(hrE_sa j).star_eq,
            hrE_orth i j (by rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hij])
        (fun i hi => by
          rw [norm_smul]
          calc ‖c i‖ * ‖rE i‖ ≤ 1 * 1 :=
                mul_le_mul (hc i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
                  (hrE_norm i) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1)
        (fun i _ => hrE_norm i)
        (fun i hi => hB i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
    -- Unconditional bound for `bE` (split into even and odd indices)
    have hb_uncond : ∀ d : ℕ → ℂ, (∀ j < N, ‖d j‖ ≤ 1) →
        ‖∑ j ∈ Finset.range N, d j • bE j‖ ≤ 2 := by
      intro d hd
      have hsplit : ∑ j ∈ Finset.range N, d j • bE j =
          ∑ j ∈ (Finset.range N).filter (fun j => j % 2 = 0), d j • bE j +
          ∑ j ∈ (Finset.range N).filter (fun j => j % 2 = 1), d j • bE j := by
        have h := Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => j % 2 = 0)
          (fun j => d j • bE j)
        rw [← h]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_filter]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hsplit]
      have hpart : ∀ p : ℕ,
          ‖∑ j ∈ (Finset.range N).filter (fun j => j % 2 = p), d j • bE j‖ ≤ 1 := fun p =>
        norm_sum_smul_of_orthog_selfAdjoint _ d bE zero_le_one
          (fun j _ => hbE_sa j)
          (fun j₁ hj₁ j₂ hj₂ hne => hbE_orth j₁ j₂
            (by rw [(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]) hne)
          (fun j _ => hbE_norm j)
          (fun j hj => hd j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      calc ‖∑ j ∈ (Finset.range N).filter (fun j => j % 2 = 0), d j • bE j +
            ∑ j ∈ (Finset.range N).filter (fun j => j % 2 = 1), d j • bE j‖
          ≤ 1 + 1 := (norm_add_le _ _).trans (add_le_add (hpart 0) (hpart 1))
        _ = 2 := by norm_num
    -- Master bound for `∑ k < N, φ (P k) (w₁ * fE k * w₂)` given `UncondBound3 m P C_P`
    have hbilin_f_right : ∀ (P : ℕ → A) {C_P : ℝ} (hCP : 0 ≤ C_P),
        UncondBound3 m P C_P → ∀ w₁ w₂ : A,
        ‖∑ k ∈ Finset.range N, φ (P k) (w₁ * fE k * w₂)‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * C_P * (‖w₁‖ * ‖w₂‖)) := by
      intro P C_P hCP hP w₁ w₂
      have hV_uncond : ∀ d : ℕ → ℂ, (∀ j < N, ‖d j‖ ≤ 1) →
          ‖∑ j ∈ Finset.range N, d j • (w₁ * bE j * w₂)‖ ≤ 2 * (‖w₁‖ * ‖w₂‖) := by
        intro d hd
        have hrew : ∑ j ∈ Finset.range N, d j • (w₁ * bE j * w₂) =
            w₁ * (∑ j ∈ Finset.range N, d j • bE j) * w₂ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by simp
        rw [hrew]
        calc ‖w₁ * (∑ j ∈ Finset.range N, d j • bE j) * w₂‖
            ≤ ‖w₁‖ * ‖∑ j ∈ Finset.range N, d j • bE j‖ * ‖w₂‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ ‖w₁‖ * 2 * ‖w₂‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hb_uncond d hd) (norm_nonneg w₁)) (norm_nonneg w₂)
          _ = 2 * (‖w₁‖ * ‖w₂‖) := by ring
      rw [sum_mod3_decomp]
      calc ‖∑ q ∈ Finset.range 3,
            ∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q), φ (P k) (w₁ * fE k * w₂)‖
          ≤ ∑ q ∈ Finset.range 3,
            ‖∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q), φ (P k) (w₁ * fE k * w₂)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _q ∈ Finset.range 3,
            (((m : ℝ) + 1) * (‖φ‖ * C_P * (2 * (‖w₁‖ * ‖w₂‖)))) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq3 : q < 3 := Finset.mem_range.mp hq
            have hrew : ∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q),
                  φ (P k) (w₁ * fE k * w₂) =
                ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N,
                  φ (if k % 3 = q then P k else 0) (w₁ * bE j * w₂) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun k hk => ?_
              split_ifs with hkq
              · rw [hfE_eq_sum_bE k (Finset.mem_range.mp hk), Finset.mul_sum, Finset.sum_mul,
                  map_sum]
              · simp
            rw [hrew]
            exact norm_sum_triangle_bilin φ m
              (fun k => if k % 3 = q then P k else 0)
              (fun j => w₁ * bE j * w₂) hCP (by positivity)
              (uncondBound3_indicator hP q hq3) hV_uncond
        _ = 6 * ((m : ℝ) + 1) * (‖φ‖ * C_P * (‖w₁‖ * ‖w₂‖)) := by simp; ring
    -- Symmetrically, `∑ k < N, φ (w₁ * fE k * w₂) (Q k)` via skew-symmetry
    have hbilin_f_left : ∀ (Q : ℕ → A) {C_Q : ℝ} (hCQ : 0 ≤ C_Q),
        UncondBound3 m Q C_Q → ∀ w₁ w₂ : A,
        ‖∑ k ∈ Finset.range N, φ (w₁ * fE k * w₂) (Q k)‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * C_Q * (‖w₁‖ * ‖w₂‖)) := by
      intro Q C_Q hCQ hQ w₁ w₂
      have hflip : ∑ k ∈ Finset.range N, φ (w₁ * fE k * w₂) (Q k) =
          -(∑ k ∈ Finset.range N, φ (Q k) (w₁ * fE k * w₂)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [hskew (Q k)]
      rw [hflip, norm_neg]
      exact hbilin_f_right Q hCQ hQ w₁ w₂
    -- Dyadic unconditional bounds for `fE k * x * rE k` and `rE k * y * fE k`
    have hfxr_uncond : UncondBound3 m (fun k => fE k * x * rE k) (2 * ((m : ℝ) + 1) * ‖x‖) := by
      intro q hq c hc
      have hrew : ∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q),
            c k • (fE k * x * rE k) =
          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N,
            bE j * x * (if k % 3 = q then c k • rE k else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk => ?_
        split_ifs with hkq
        · rw [hfE_eq_sum_bE k (Finset.mem_range.mp hk), Finset.sum_mul, Finset.sum_mul,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp
        · simp
      rw [hrew]
      -- Split `bE j` into even and odd `j`
      let bEven : ℕ → A := fun j => if j % 2 = 0 then bE j else 0
      let bOdd : ℕ → A := fun j => if j % 2 = 1 then bE j else 0
      let Qk : ℕ → A := fun k => if k % 3 = q then c k • rE k else 0
      have hsplit : ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, bE j * x * Qk k =
          (∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, bEven j * x * Qk k) +
          (∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, bOdd j * x * Qk k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hbmod : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
        rcases hbmod with h0 | h1
        · simp [bEven, bOdd, h0]
        · simp [bEven, bOdd, h1]
      rw [hsplit]
      have hQ_orth : ∀ i < N, ∀ j < N, i ≠ j → Qk i * star (Qk j) = 0 := by
        intro i _ j _ hij
        simp only [Qk]
        split_ifs with hi hj
        · rw [star_smul, (hrE_sa j).star_eq, smul_mul_smul_comm,
            hrE_orth i j (by omega) hij, smul_zero]
        · simp
        · simp
        · simp
      have hQ_sum : ∀ s : Finset ℕ, (∀ i ∈ s, i < N) → ‖∑ i ∈ s, Qk i‖ ≤ 1 := by
        intro s hs
        have hrewQ : ∑ i ∈ s, Qk i = ∑ i ∈ s.filter (fun i => i % 3 = q), c i • rE i := by
          rw [Finset.sum_filter]
        rw [hrewQ]
        refine norm_sum_smul_of_orthog_selfAdjoint _ c rE zero_le_one
          (fun i _ => hrE_sa i)
          (fun i hi j hj hij => hrE_orth i j
            (by rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hij)
          (fun i _ => hrE_norm i)
          (fun i hi => hc i (hs i (Finset.mem_filter.mp hi).1))
      have hpar : ∀ (p : ℕ),
          ‖∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N,
            (if j % 2 = p then bE j else 0) * x * Qk k‖ ≤ ((m : ℝ) + 1) * ‖x‖ := by
        intro p
        refine norm_sum_triangle_mul_orthog m (fun j => if j % 2 = p then bE j else 0) Qk x
          ?_ hQ_orth ?_ hQ_sum
        · intro i _ j _ hij
          split_ifs with hi hj
          · rw [(hbE_sa i).star_eq, hbE_orth i j (by omega) hij]
          · simp
          · simp
          · simp
        · intro s _
          have hrewP : ∑ j ∈ s, (if j % 2 = p then bE j else 0) =
              ∑ j ∈ s.filter (fun j => j % 2 = p), (1 : ℂ) • bE j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          rw [hrewP]
          exact norm_sum_smul_of_orthog_selfAdjoint _ (fun _ => 1) bE zero_le_one
            (fun j _ => hbE_sa j)
            (fun i hi j hj hij => hbE_orth i j
              (by rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hij)
            (fun j _ => hbE_norm j)
            (fun _ _ => by simp)
      calc ‖(∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, bEven j * x * Qk k) +
            (∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, bOdd j * x * Qk k)‖
          ≤ ((m : ℝ) + 1) * ‖x‖ + ((m : ℝ) + 1) * ‖x‖ :=
            (norm_add_le _ _).trans (add_le_add (hpar 0) (hpar 1))
        _ = 2 * ((m : ℝ) + 1) * ‖x‖ := by ring
    have hryf_uncond : UncondBound3 m (fun k => rE k * y * fE k) (2 * ((m : ℝ) + 1) * ‖y‖) := by
      intro q hq c hc
      have hrew : ∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q),
            c k • (rE k * y * fE k) =
          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N,
            (if k % 3 = q then c k • rE k else 0) * y * bE j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk => ?_
        split_ifs with hkq
        · rw [hfE_eq_sum_bE k (Finset.mem_range.mp hk), Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp
        · simp
      rw [hrew]
      let bEven : ℕ → A := fun j => if j % 2 = 0 then bE j else 0
      let bOdd : ℕ → A := fun j => if j % 2 = 1 then bE j else 0
      let Qk : ℕ → A := fun k => if k % 3 = q then c k • rE k else 0
      have hsplit : ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, Qk k * y * bE j =
          (∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, Qk k * y * bEven j) +
          (∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, Qk k * y * bOdd j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hbmod : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
        rcases hbmod with h0 | h1
        · simp [bEven, bOdd, h0]
        · simp [bEven, bOdd, h1]
      rw [hsplit]
      have hQ_orth : ∀ i < N, ∀ j < N, i ≠ j → star (Qk i) * Qk j = 0 := by
        intro i _ j _ hij
        simp only [Qk]
        split_ifs with hi hj
        · rw [star_smul, (hrE_sa i).star_eq, smul_mul_smul_comm,
            hrE_orth i j (by omega) hij, smul_zero]
        · simp
        · simp
        · simp
      have hQ_sum : ∀ s : Finset ℕ, (∀ i ∈ s, i < N) → ‖∑ i ∈ s, Qk i‖ ≤ 1 := by
        intro s hs
        have hrewQ : ∑ i ∈ s, Qk i = ∑ i ∈ s.filter (fun i => i % 3 = q), c i • rE i := by
          rw [Finset.sum_filter]
        rw [hrewQ]
        refine norm_sum_smul_of_orthog_selfAdjoint _ c rE zero_le_one
          (fun i _ => hrE_sa i)
          (fun i hi j hj hij => hrE_orth i j
            (by rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hij)
          (fun i _ => hrE_norm i)
          (fun i hi => hc i (hs i (Finset.mem_filter.mp hi).1))
      have hpar : ∀ (p : ℕ),
          ‖∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N,
            Qk k * y * (if j % 2 = p then bE j else 0)‖ ≤ ((m : ℝ) + 1) * ‖y‖ := by
        intro p
        refine norm_sum_triangle_mul_orthog_flip m (fun j => if j % 2 = p then bE j else 0) Qk y
          hQ_orth ?_ ?_ hQ_sum
        · intro i _ j _ hij
          split_ifs with hi hj
          · rw [(hbE_sa j).star_eq, hbE_orth i j (by omega) hij]
          · simp
          · simp
          · simp
        · intro s _
          have hrewP : ∑ j ∈ s, (if j % 2 = p then bE j else 0) =
              ∑ j ∈ s.filter (fun j => j % 2 = p), (1 : ℂ) • bE j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          rw [hrewP]
          exact norm_sum_smul_of_orthog_selfAdjoint _ (fun _ => 1) bE zero_le_one
            (fun j _ => hbE_sa j)
            (fun i hi j hj hij => hbE_orth i j
              (by rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hij)
            (fun j _ => hbE_norm j)
            (fun _ _ => by simp)
      calc ‖(∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, Qk k * y * bEven j) +
            (∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, Qk k * y * bOdd j)‖
          ≤ ((m : ℝ) + 1) * ‖y‖ + ((m : ℝ) + 1) * ‖y‖ :=
            (norm_add_le _ _).trans (add_le_add (hpar 0) (hpar 1))
        _ = 2 * ((m : ℝ) + 1) * ‖y‖ := by ring
    -- Collect the 3 non-constant choices for `u_k` and `v_k`
    let U : Fin 3 → ℕ → A
      | ⟨0, _⟩ => fun k => rE k * x
      | ⟨1, _⟩ => fun k => x * rE k
      | ⟨2, _⟩ => fun k => rE k * x * rE k
    let V : Fin 3 → ℕ → A
      | ⟨0, _⟩ => fun k => rE k * y
      | ⟨1, _⟩ => fun k => y * rE k
      | ⟨2, _⟩ => fun k => rE k * y * rE k
    have hU_uncond : ∀ i : Fin 3, UncondBound3 m (U i) ‖x‖ := by
      intro i
      fin_cases i
      · simpa [U, one_mul] using uncondBound3_mul_right x hr_uncond
      · simpa [U, mul_one] using uncondBound3_mul_left x hr_uncond
      · exact hsandwich (fun _ => x) (norm_nonneg x) (fun _ _ => le_rfl)
    have hV_uncond : ∀ j : Fin 3, UncondBound3 m (V j) ‖y‖ := by
      intro j
      fin_cases j
      · simpa [V, one_mul] using uncondBound3_mul_right y hr_uncond
      · simpa [V, mul_one] using uncondBound3_mul_left y hr_uncond
      · exact hsandwich (fun _ => y) (norm_nonneg y) (fun _ _ => le_rfl)
    have hfU_uncond : ∀ i : Fin 3,
        UncondBound3 m (fun k => fE k * U i k) (2 * ((m : ℝ) + 1) * ‖x‖) := by
      intro i
      have hge1 : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      fin_cases i
      · intro q hq c hc
        have h := (uncondBound3_mul_right x hfr_uncond) q hq c hc
        have hrew : (fun k : ℕ => fE k * U 0 k) = fun k : ℕ => fE k * rE k * x := by
          ext k; simp [U, mul_assoc]
        change ‖∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q),
            c k • (fE k * U 0 k)‖ ≤ _
        rw [show (fun k : ℕ => c k • (fE k * U 0 k)) = fun k : ℕ => c k • (fE k * rE k * x) by
          ext k; rw [congrFun hrew k]]
        calc ‖∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q), c k • (fE k * rE k * x)‖
            ≤ 1 * ‖x‖ := h
          _ ≤ 2 * ((m : ℝ) + 1) * ‖x‖ := mul_le_mul_of_nonneg_right hge1 (norm_nonneg x)
      · have hrew : (fun k : ℕ => fE k * U 1 k) = fun k : ℕ => fE k * x * rE k := by
          ext k; simp [U, mul_assoc]
        change UncondBound3 m (fun k : ℕ => fE k * U 1 k) _
        rw [hrew]
        exact hfxr_uncond
      · intro q hq c hc
        have hrew : (fun k : ℕ => fE k * U 2 k) =
            fun k : ℕ => rE k * (fE k * x) * rE k := by
          ext k
          change fE k * (rE k * x * rE k) = rE k * (fE k * x) * rE k
          rw [← mul_assoc, ← mul_assoc, hfr_comm k]
          simp only [mul_assoc]
        change ‖∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q),
            c k • (fE k * U 2 k)‖ ≤ _
        rw [show (fun k : ℕ => c k • (fE k * U 2 k)) =
            fun k : ℕ => c k • (rE k * (fE k * x) * rE k) by
          ext k; rw [congrFun hrew k]]
        have h := (hsandwich (fun k => fE k * x) (norm_nonneg x) fun k _ =>
          (norm_mul_le _ _).trans (by
            calc ‖fE k‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hfE_norm k) (norm_nonneg x)
              _ = ‖x‖ := one_mul _)) q hq c hc
        exact h.trans (by nlinarith [norm_nonneg x])
    have hVf_uncond : ∀ j : Fin 3,
        UncondBound3 m (fun k => V j k * fE k) (2 * ((m : ℝ) + 1) * ‖y‖) := by
      intro j
      have hge1 : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      fin_cases j
      · have hrew : (fun k : ℕ => V 0 k * fE k) = fun k : ℕ => rE k * y * fE k := by
          ext k; simp [V, mul_assoc]
        change UncondBound3 m (fun k : ℕ => V 0 k * fE k) _
        rw [hrew]
        exact hryf_uncond
      · intro q hq c hc
        have hrew : (fun k : ℕ => V 1 k * fE k) = fun k : ℕ => y * (fE k * rE k) := by
          ext k; simp [V, mul_assoc, hfr_comm k]
        change ‖∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q),
            c k • (V 1 k * fE k)‖ ≤ _
        rw [show (fun k : ℕ => c k • (V 1 k * fE k)) =
            fun k : ℕ => c k • (y * (fE k * rE k)) by
          ext k; rw [congrFun hrew k]]
        have h := (uncondBound3_mul_left y hfr_uncond) q hq c hc
        calc ‖∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q), c k • (y * (fE k * rE k))‖
            ≤ ‖y‖ * 1 := h
          _ ≤ 2 * ((m : ℝ) + 1) * ‖y‖ := by nlinarith [norm_nonneg y]
      · intro q hq c hc
        have hrew : (fun k : ℕ => V 2 k * fE k) =
            fun k : ℕ => rE k * (y * fE k) * rE k := by
          ext k
          change rE k * y * rE k * fE k = rE k * (y * fE k) * rE k
          rw [mul_assoc (rE k * y), ← hfr_comm k, ← mul_assoc, ← mul_assoc, mul_assoc (rE k)]
        change ‖∑ k ∈ (Finset.range N).filter (fun k => k % 3 = q),
            c k • (V 2 k * fE k)‖ ≤ _
        rw [show (fun k : ℕ => c k • (V 2 k * fE k)) =
            fun k : ℕ => c k • (rE k * (y * fE k) * rE k) by
          ext k; rw [congrFun hrew k]]
        have h := (hsandwich (fun k => y * fE k) (norm_nonneg y) fun k _ =>
          (norm_mul_le _ _).trans (by
            calc ‖y‖ * ‖fE k‖ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left (hfE_norm k) (norm_nonneg y)
              _ = ‖y‖ := mul_one _)) q hq c hc
        exact h.trans (by nlinarith [norm_nonneg y])
    -- Product unconditional bounds
    have hUx_prod : ∀ i : Fin 3, UncondBound3 m (fun k => U i k * y) (‖x‖ * ‖y‖) := by
      intro i
      exact uncondBound3_mul_right y (hU_uncond i)
    have hxV_prod : ∀ j : Fin 3, UncondBound3 m (fun k => x * V j k) (‖x‖ * ‖y‖) := by
      intro j
      exact uncondBound3_mul_left x (hV_uncond j)
    have hUV_prod : ∀ i j : Fin 3, UncondBound3 m (fun k => U i k * V j k) (‖x‖ * ‖y‖) := by
      intro i j
      have hrmul : ∀ w : A, ∀ k < N, ‖rE k * w‖ ≤ ‖w‖ := fun w k _ =>
        (norm_mul_le _ _).trans (by
          calc ‖rE k‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hrE_norm k) (norm_nonneg w)
            _ = ‖w‖ := one_mul _)
      have hmulr : ∀ w : A, ∀ k < N, ‖w * rE k‖ ≤ ‖w‖ := fun w k _ =>
        (norm_mul_le _ _).trans (by
          calc ‖w‖ * ‖rE k‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (hrE_norm k) (norm_nonneg w)
            _ = ‖w‖ := mul_one _)
      fin_cases i <;> fin_cases j
      · have hrew : (fun k => U 0 k * V 0 k) =
            fun k => (rE k * x * rE k) * y := by ext k; simp [U, V, mul_assoc]
        rw [hrew]
        exact uncondBound3_mul_right y (hsandwich (fun _ => x) (norm_nonneg x) (fun _ _ => le_rfl))
      · have hrew : (fun k => U 0 k * V 1 k) =
            fun k => rE k * (x * y) * rE k := by ext k; simp [U, V, mul_assoc]
        rw [hrew]
        exact hsandwich (fun _ => x * y) (by positivity) (fun _ _ => norm_mul_le x y)
      · have hrew : (fun k => U 0 k * V 2 k) =
            fun k => rE k * (x * rE k * y) * rE k := by ext k; simp [U, V, mul_assoc]
        rw [hrew]
        exact hsandwich (fun k => x * rE k * y) (by positivity) fun k hk =>
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hmulr x k hk) (norm_nonneg y))
      · have hrew : (fun k => U 1 k * V 0 k) =
            fun k => (x * (rE k * 1 * rE k)) * y := by ext k; simp [U, V, mul_assoc]
        rw [hrew]
        simpa [mul_one] using uncondBound3_mul_right y
          (uncondBound3_mul_left x (hsandwich (fun _ => (1 : A)) zero_le_one
            (fun _ _ => by rw [h1norm])))
      · have hrew : (fun k => U 1 k * V 1 k) =
            fun k => x * (rE k * y * rE k) := by ext k; simp [U, V, mul_assoc]
        rw [hrew]
        exact uncondBound3_mul_left x (hsandwich (fun _ => y) (norm_nonneg y) (fun _ _ => le_rfl))
      · have hrew : (fun k => U 1 k * V 2 k) =
            fun k => x * (rE k * (rE k * y) * rE k) := by ext k; simp [U, V, mul_assoc]
        rw [hrew]
        exact uncondBound3_mul_left x (hsandwich (fun k => rE k * y) (norm_nonneg y) (hrmul y))
      · have hrew : (fun k => U 2 k * V 0 k) =
            fun k => (rE k * (x * rE k) * rE k) * y := by ext k; simp [U, V, mul_assoc]
        rw [hrew]
        exact uncondBound3_mul_right y (hsandwich (fun k => x * rE k) (norm_nonneg x) (hmulr x))
      · have hrew : (fun k => U 2 k * V 1 k) =
            fun k => rE k * (x * rE k * y) * rE k := by ext k; simp [U, V, mul_assoc]
        rw [hrew]
        exact hsandwich (fun k => x * rE k * y) (by positivity) fun k hk =>
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hmulr x k hk) (norm_nonneg y))
      · have hrew : (fun k => U 2 k * V 2 k) =
            fun k => rE k * ((x * rE k) * (rE k * y)) * rE k := by ext k; simp [U, V, mul_assoc]
        rw [hrew]
        exact hsandwich (fun k => (x * rE k) * (rE k * y)) (by positivity) fun k hk =>
          (norm_mul_le _ _).trans (mul_le_mul (hmulr x k hk) (hrmul y k hk)
            (norm_nonneg _) (norm_nonneg x))
    -- Now bound `∑ k < N, cyc φ (fE k) u_k v_k` for each of the three shapes:
    -- Shape A: `(U i k, y)`
    have hbound_Uy : ∀ i : Fin 3,
        ‖∑ k ∈ Finset.range N, cyc φ (fE k) (U i k) y‖ ≤
          18 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
      intro i
      simp only [cyc, Finset.sum_add_distrib]
      have h1 : ‖∑ k ∈ Finset.range N, φ (fE k * U i k) y‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
        have h := norm_sum_bilin_const_right φ m (fun k => fE k * U i k) y (hfU_uncond i)
        linarith
      have h2 : ‖∑ k ∈ Finset.range N, φ (U i k * y) (fE k)‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
        have h := hbilin_f_right (fun k => U i k * y) (by positivity) (hUx_prod i) 1 1
        simp only [one_mul, mul_one, h1norm] at h
        linarith
      have h3 : ‖∑ k ∈ Finset.range N, φ (y * fE k) (U i k)‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
        have h := hbilin_f_left (U i) (norm_nonneg x) (hU_uncond i) y 1
        simp only [mul_one, h1norm] at h
        linarith
      calc ‖(∑ k ∈ Finset.range N, φ (fE k * U i k) y +
              ∑ k ∈ Finset.range N, φ (U i k * y) (fE k)) +
            ∑ k ∈ Finset.range N, φ (y * fE k) (U i k)‖
          ≤ ‖∑ k ∈ Finset.range N, φ (fE k * U i k) y‖ +
            ‖∑ k ∈ Finset.range N, φ (U i k * y) (fE k)‖ +
            ‖∑ k ∈ Finset.range N, φ (y * fE k) (U i k)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 18 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by linarith
    -- Shape B: `(x, V j k)`
    have hbound_xV : ∀ j : Fin 3,
        ‖∑ k ∈ Finset.range N, cyc φ (fE k) x (V j k)‖ ≤
          18 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
      intro j
      simp only [cyc, Finset.sum_add_distrib]
      have h1 : ‖∑ k ∈ Finset.range N, φ (fE k * x) (V j k)‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
        have h := hbilin_f_left (V j) (norm_nonneg y) (hV_uncond j) 1 x
        simp only [one_mul, h1norm] at h
        linarith
      have h2 : ‖∑ k ∈ Finset.range N, φ (x * V j k) (fE k)‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
        have h := hbilin_f_right (fun k => x * V j k) (by positivity) (hxV_prod j) 1 1
        simp only [one_mul, mul_one, h1norm] at h
        linarith
      have h3 : ‖∑ k ∈ Finset.range N, φ (V j k * fE k) x‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
        have h := norm_sum_bilin_const_right φ m (fun k => V j k * fE k) x (hVf_uncond j)
        linarith
      calc ‖(∑ k ∈ Finset.range N, φ (fE k * x) (V j k) +
              ∑ k ∈ Finset.range N, φ (x * V j k) (fE k)) +
            ∑ k ∈ Finset.range N, φ (V j k * fE k) x‖
          ≤ ‖∑ k ∈ Finset.range N, φ (fE k * x) (V j k)‖ +
            ‖∑ k ∈ Finset.range N, φ (x * V j k) (fE k)‖ +
            ‖∑ k ∈ Finset.range N, φ (V j k * fE k) x‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 18 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by linarith
    -- Shape C: `(U i k, V j k)`
    have hbound_UV : ∀ i j : Fin 3,
        ‖∑ k ∈ Finset.range N, cyc φ (fE k) (U i k) (V j k)‖ ≤
          18 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
      intro i j
      simp only [cyc, Finset.sum_add_distrib]
      have h1 : ‖∑ k ∈ Finset.range N, φ (fE k * U i k) (V j k)‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
        have h := norm_sum_bilin_of_uncond3 φ m (fun k => fE k * U i k) (V j)
          (by positivity) (norm_nonneg y) (hfU_uncond i) (hV_uncond j)
        linarith
      have h2 : ‖∑ k ∈ Finset.range N, φ (U i k * V j k) (fE k)‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
        have h := hbilin_f_right (fun k => U i k * V j k) (by positivity) (hUV_prod i j) 1 1
        simp only [one_mul, mul_one, h1norm] at h
        linarith
      have h3 : ‖∑ k ∈ Finset.range N, φ (V j k * fE k) (U i k)‖ ≤
          6 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
        have h := norm_sum_bilin_of_uncond3 φ m (fun k => V j k * fE k) (U i)
          (by positivity) (norm_nonneg x) (hVf_uncond j) (hU_uncond i)
        linarith
      calc ‖(∑ k ∈ Finset.range N, φ (fE k * U i k) (V j k) +
              ∑ k ∈ Finset.range N, φ (U i k * V j k) (fE k)) +
            ∑ k ∈ Finset.range N, φ (V j k * fE k) (U i k)‖
          ≤ ‖∑ k ∈ Finset.range N, φ (fE k * U i k) (V j k)‖ +
            ‖∑ k ∈ Finset.range N, φ (U i k * V j k) (fE k)‖ +
            ‖∑ k ∈ Finset.range N, φ (V j k * fE k) (U i k)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 18 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by linarith
    -- Algebraic expansion of `cyc φ (fE k) x y - cyc φ (fE k) (eE k * x * eE k) (eE k * y * eE k)`
    -- into the 15 terms of shapes A, B, C
    have hdiff_k : ∀ k : ℕ,
        cyc φ (fE k) x y - cyc φ (fE k) (eE k * x * eE k) (eE k * y * eE k) =
          (cyc φ (fE k) (U 0 k) y + cyc φ (fE k) (U 1 k) y - cyc φ (fE k) (U 2 k) y) +
          (cyc φ (fE k) x (V 0 k) + cyc φ (fE k) x (V 1 k) - cyc φ (fE k) x (V 2 k)) -
          (cyc φ (fE k) (U 0 k) (V 0 k) + cyc φ (fE k) (U 0 k) (V 1 k) -
            cyc φ (fE k) (U 0 k) (V 2 k)) -
          (cyc φ (fE k) (U 1 k) (V 0 k) + cyc φ (fE k) (U 1 k) (V 1 k) -
            cyc φ (fE k) (U 1 k) (V 2 k)) +
          (cyc φ (fE k) (U 2 k) (V 0 k) + cyc φ (fE k) (U 2 k) (V 1 k) -
            cyc φ (fE k) (U 2 k) (V 2 k)) := by
      intro k
      have hx_eq : eE k * x * eE k = x - U 0 k - U 1 k + U 2 k := by
        rw [heE_eq k]
        simp only [U, sub_mul, mul_sub, one_mul, mul_one]
        abel
      have hy_eq : eE k * y * eE k = y - V 0 k - V 1 k + V 2 k := by
        rw [heE_eq k]
        simp only [V, sub_mul, mul_sub, one_mul, mul_one]
        abel
      rw [hx_eq, hy_eq]
      simp only [cyc_add_mid, cyc_sub_mid, cyc_add_right, cyc_sub_right]
      ring
    -- Sum and apply triangle inequality over the 15 terms (15 * 18 = 270 ≤ 1000)
    have hsum_bound : ‖∑ k ∈ Finset.range N,
        (cyc φ (fE k) x y - cyc φ (fE k) (eE k * x * eE k) (eE k * y * eE k))‖ ≤
        270 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by
      simp_rw [hdiff_k]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h0 := hbound_Uy 0
      have h1 := hbound_Uy 1
      have h2 := hbound_Uy 2
      have h3 := hbound_xV 0
      have h4 := hbound_xV 1
      have h5 := hbound_xV 2
      have h6 := hbound_UV 0 0
      have h7 := hbound_UV 0 1
      have h8 := hbound_UV 0 2
      have h9 := hbound_UV 1 0
      have h10 := hbound_UV 1 1
      have h11 := hbound_UV 1 2
      have h12 := hbound_UV 2 0
      have h13 := hbound_UV 2 1
      have h14 := hbound_UV 2 2
      calc ‖(((∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) y +
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) y -
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) y) +
              (∑ k ∈ Finset.range N, cyc φ (fE k) x (V 0 k) +
                ∑ k ∈ Finset.range N, cyc φ (fE k) x (V 1 k) -
                ∑ k ∈ Finset.range N, cyc φ (fE k) x (V 2 k))) -
              (∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 0 k) +
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 1 k) -
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 2 k))) -
              (∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 0 k) +
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 1 k) -
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 2 k)) +
              (∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 0 k) +
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 1 k) -
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 2 k))‖
          ≤ (‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) y‖ +
              ‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) y‖ +
              ‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) y‖) +
            (‖∑ k ∈ Finset.range N, cyc φ (fE k) x (V 0 k)‖ +
              ‖∑ k ∈ Finset.range N, cyc φ (fE k) x (V 1 k)‖ +
              ‖∑ k ∈ Finset.range N, cyc φ (fE k) x (V 2 k)‖) +
            (‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 0 k)‖ +
              ‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 1 k)‖ +
              ‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 2 k)‖) +
            (‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 0 k)‖ +
              ‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 1 k)‖ +
              ‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 2 k)‖) +
            (‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 0 k)‖ +
              ‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 1 k)‖ +
              ‖∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 2 k)‖) := by
            have h3t : ∀ a b c : ℂ, ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c =>
              (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            have h5t : ∀ a b c d e : ℂ, ‖((a + b) - c) - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
              intro a b c d e
              calc ‖((a + b) - c) - d + e‖
                  ≤ ‖((a + b) - c) - d‖ + ‖e‖ := norm_add_le _ _
                _ ≤ (‖(a + b) - c‖ + ‖d‖) + ‖e‖ := add_le_add (norm_sub_le _ _) le_rfl
                _ ≤ ((‖a + b‖ + ‖c‖) + ‖d‖) + ‖e‖ :=
                    add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
                _ ≤ ((‖a‖ + ‖b‖ + ‖c‖) + ‖d‖) + ‖e‖ :=
                    add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
                _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by ring
            have hstep5 := h5t
              (∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) y +
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) y -
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) y)
              (∑ k ∈ Finset.range N, cyc φ (fE k) x (V 0 k) +
                ∑ k ∈ Finset.range N, cyc φ (fE k) x (V 1 k) -
                ∑ k ∈ Finset.range N, cyc φ (fE k) x (V 2 k))
              (∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 0 k) +
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 1 k) -
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 2 k))
              (∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 0 k) +
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 1 k) -
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 2 k))
              (∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 0 k) +
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 1 k) -
                ∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 2 k))
            linarith [hstep5,
              h3t (∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) y)
                (∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) y)
                (∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) y),
              h3t (∑ k ∈ Finset.range N, cyc φ (fE k) x (V 0 k))
                (∑ k ∈ Finset.range N, cyc φ (fE k) x (V 1 k))
                (∑ k ∈ Finset.range N, cyc φ (fE k) x (V 2 k)),
              h3t (∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 0 k))
                (∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 1 k))
                (∑ k ∈ Finset.range N, cyc φ (fE k) (U 0 k) (V 2 k)),
              h3t (∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 0 k))
                (∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 1 k))
                (∑ k ∈ Finset.range N, cyc φ (fE k) (U 1 k) (V 2 k)),
              h3t (∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 0 k))
                (∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 1 k))
                (∑ k ∈ Finset.range N, cyc φ (fE k) (U 2 k) (V 2 k))]
        _ ≤ 270 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) := by linarith
    -- Multiply by `Δ`
    rw [hcyc_a, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
    have hle1000 : 270 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖) ≤
        1000 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖ + 1) := by
      have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hp : 0 ≤ ‖φ‖ * ‖x‖ * ‖y‖ := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left (hsum_bound.trans hle1000) hΔ.le
  -- Let `m → ∞` using `(m + 1) / 2 ^ m → 0`
  have hnorm_zero : ‖cyc φ a x y‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set K : ℝ := 2 * M * (1000 * (‖φ‖ * ‖x‖ * ‖y‖ + 1))
    have hK : 0 < K := by positivity
    -- For all `m ≥ 6`, `(m + 1) * (m + 1) ≤ 2 ^ m`, giving `‖cyc φ a x y‖ * (m + 1) ≤ K`
    have hquad : ∀ m : ℕ, 6 ≤ m → (m + 1) * (m + 1) ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [pow_succ]
        nlinarith
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (K / ‖cyc φ a x y‖)
    set m := max m₀ 6
    have hm6 : 6 ≤ m := le_max_right _ _
    have hm2 : 2 ≤ m := le_trans (by norm_num) hm6
    have hbm := hmain_bound m hm2
    have hq : ((m : ℝ) + 1) * ((m : ℝ) + 1) ≤ ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast hquad m hm6
    have h2pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hstep : ‖cyc φ a x y‖ ≤ K / ((m : ℝ) + 1) := by
      have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc ‖cyc φ a x y‖
          ≤ K * ((m : ℝ) + 1) / ((2 ^ m : ℕ) : ℝ) := by
            have : (2 * M / ((2 ^ m : ℕ) : ℝ)) *
                (1000 * ((m : ℝ) + 1) * (‖φ‖ * ‖x‖ * ‖y‖ + 1)) =
                K * ((m : ℝ) + 1) / ((2 ^ m : ℕ) : ℝ) := by
              simp only [K]; ring
            linarith
        _ ≤ K * ((m : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hq
        _ = K / ((m : ℝ) + 1) := by field_simp [hm1pos.ne']
    have hm_gt : K / ‖cyc φ a x y‖ < (m : ℝ) + 1 := by
      have : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left m₀ 6
      linarith
    have hcontra : K < ((m : ℝ) + 1) * ‖cyc φ a x y‖ := (div_lt_iff₀ hpos).mp hm_gt
    have hle_K : ‖cyc φ a x y‖ * ((m : ℝ) + 1) ≤ K := (le_div_iff₀ (by positivity)).mp hstep
    linarith
  exact norm_le_zero_iff.mp hnorm_zero

end SelfAdjointProof

/-! ### Part 6: Proof of `OMA.R_mo_223592_R1.H2` -/

theorem h2_proof : OMA.R_mo_223592_R1.H2 := by
  intro A _ φ hcomm a b c
  let a₁ : A := (2 : ℂ)⁻¹ • (a + star a)
  let a₂ : A := (2 * Complex.I : ℂ)⁻¹ • (a - star a)
  have ha₁ : IsSelfAdjoint a₁ := by
    change star a₁ = a₁
    simp only [a₁, star_smul, star_add, star_star, star_inv₀, Complex.star_def,
      map_ofNat, add_comm]
  have ha₂ : IsSelfAdjoint a₂ := by
    change star a₂ = a₂
    simp only [a₂, star_smul, star_sub, star_star, star_inv₀, star_mul, Complex.star_def,
      Complex.conj_I, map_ofNat]
    rw [← neg_sub a (star a), smul_neg, ← neg_smul]
    congr 1
    field_simp [Complex.I_ne_zero]
  have ha_eq : a = a₁ + Complex.I • a₂ := by
    simp only [a₁, a₂, smul_smul, smul_add, smul_sub]
    have hcoeff : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp [Complex.I_ne_zero]
    rw [hcoeff]
    have hsum : (2 : ℂ)⁻¹ • a + (2 : ℂ)⁻¹ • star a + ((2 : ℂ)⁻¹ • a - (2 : ℂ)⁻¹ • star a) =
        ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • a := by
      rw [add_smul]
      abel
    rw [hsum]
    have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = (1 : ℂ) := by norm_num
    rw [hhalf, one_smul]
  change cyc φ a b c = 0
  rw [ha_eq, cyc_add_left, cyc_smul_left φ Complex.I a₂ b c,
    cyc_eq_zero_of_isSelfAdjoint φ hcomm a₁ ha₁ b c,
    cyc_eq_zero_of_isSelfAdjoint φ hcomm a₂ ha₂ b c]
  ring

end OMA.P_mo_223592_R1_H2

theorem OMA.solution : OMA.R_mo_223592_R1.H2 :=
  OMA.P_mo_223592_R1_H2.h2_proof
