import OMAStatements.S_mo_125564

open OMA.S_mo_125564
open Finset

namespace OMA.P_mo_125564

theorem cross (x x' y y' : ℝ) :
    (2 * Real.cos (x - y')) * (2 * Real.cos (x' - y)) -
      (2 * Real.cos (x - y)) * (2 * Real.cos (x' - y')) =
    (2 * Real.sin (x' - x)) * (2 * Real.sin (y - y')) := by
  simp only [Real.cos_sub, Real.sin_sub]
  ring

theorem prodPairs {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∏ p : Fin n × Fin n, A p.1 p.2) = ∏ i, ∏ j, A i j := by
  rw [← Finset.univ_product_univ, Finset.prod_product]

theorem two (a b c d u v : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hm : b * c - a * d = u * v) :
    1 / a * (1 / d) - 1 / b * (1 / c) = u * v / ((a * b) * (c * d)) := by
  rw [← hm]
  field_simp <;> ring

theorem three (a b c d e f g h i x y z u v w : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hg : g ≠ 0) (hh : h ≠ 0) (hi : i ≠ 0)
    (h01 : b * d - a * e = x * u) (h12 : f * h - e * i = z * w)
    (hc1 : c * e - b * f = x * w) (hc2 : e * g - d * h = z * u)
    (h02 : c * g - a * i = y * v) :
    1 / a * (1 / e) * (1 / i) - 1 / a * (1 / f) * (1 / h)
      - 1 / b * (1 / d) * (1 / i) + 1 / b * (1 / f) * (1 / g)
      + 1 / c * (1 / d) * (1 / h) - 1 / c * (1 / e) * (1 / g) =
      (x * (y * z)) * (u * (v * w)) / ((a * b * c) * (d * e * f) * (g * h * i)) := by
  have hprod : (a * b * c) * (d * e * f) * (g * h * i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc)
      (mul_ne_zero (mul_ne_zero hd he) hf)) (mul_ne_zero (mul_ne_zero hg hh) hi)
  calc
    _ = (c * g * (b * d - a * e) * (f * h - e * i) -
        a * i * (c * e - b * f) * (e * g - d * h)) /
        ((a * b * c) * (d * e * f) * (g * h * i)) := by
      field_simp <;> ring
    _ = _ := by
      rw [h01, h12, hc1, hc2]
      congr 1
      calc
        _ = x * z * u * w * (c * g - a * i) := by ring
        _ = _ := by rw [h02]; ring

end OMA.P_mo_125564

open OMA.P_mo_125564

theorem OMA.solution : type_of% @OMA.S_mo_125564.main := by
  constructor
  · intro μ ν h
    let A (i j : Fin 2) := 2 * Real.cos (μ i - ν j)
    let U (i j : Fin 2) := 2 * Real.sin (μ j - μ i)
    let V (i j : Fin 2) := 2 * Real.sin (ν i - ν j)
    have hA (i j : Fin 2) : A i j ≠ 0 := mul_ne_zero (by norm_num) (h i j)
    have pairs : (univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2)) = {(0, 1)} := by
      decide +kernel
    change (Matrix.of (fun i j => 1 / A i j)).det =
      (∏ p ∈ univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2), U p.1 p.2) *
        (∏ p ∈ univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2), V p.1 p.2) /
        (∏ p : Fin 2 × Fin 2, A p.1 p.2)
    rw [Matrix.det_fin_two, pairs, prodPairs]
    simp only [Matrix.of_apply, prod_singleton, Fin.prod_univ_two]
    exact two _ _ _ _ _ _ (hA 0 0) (hA 0 1) (hA 1 0) (hA 1 1)
      (cross (μ 0) (μ 1) (ν 0) (ν 1))
  · intro μ ν h
    let A (i j : Fin 3) := 2 * Real.cos (μ i - ν j)
    let U (i j : Fin 3) := 2 * Real.sin (μ j - μ i)
    let V (i j : Fin 3) := 2 * Real.sin (ν i - ν j)
    have hA (i j : Fin 3) : A i j ≠ 0 := mul_ne_zero (by norm_num) (h i j)
    have pairs : (univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2)) =
        {(0, 1), (0, 2), (1, 2)} := by
      decide +kernel
    have hcross (i j k l : Fin 3) : A i l * A j k - A i k * A j l = U i j * V k l :=
      cross (μ i) (μ j) (ν k) (ν l)
    change (Matrix.of (fun i j => 1 / A i j)).det =
      (∏ p ∈ univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2), U p.1 p.2) *
        (∏ p ∈ univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2), V p.1 p.2) /
        (∏ p : Fin 3 × Fin 3, A p.1 p.2)
    rw [Matrix.det_fin_three, pairs, prodPairs]
    have p0 : ((0, 1) : Fin 3 × Fin 3) ∉ ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
      decide +kernel
    have p1 : ((0, 2) : Fin 3 × Fin 3) ∉ ({(1, 2)} : Finset (Fin 3 × Fin 3)) := by
      decide +kernel
    simp only [Matrix.of_apply, Fin.prod_univ_three, prod_insert p0, prod_insert p1,
      prod_singleton]
    exact three _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hA 0 0) (hA 0 1) (hA 0 2) (hA 1 0) (hA 1 1) (hA 1 2)
      (hA 2 0) (hA 2 1) (hA 2 2)
      (hcross 0 1 0 1) (hcross 1 2 1 2) (hcross 0 1 1 2) (hcross 1 2 0 1)
      (hcross 0 2 0 2)
