import OMAStatements.S_mo_134744
import Mathlib.Tactic

open OMA.S_mo_134744 QuadraticMap

namespace OMA.P_mo_134744

variable {K : Type*} [Field K]

@[simp] lemma sum₂ (w : Fin 2 → Kˣ) (x : Fin 2 → K) :
    weightedSumSquares K w x = (w 0 : K) * x 0 ^ 2 + (w 1 : K) * x 1 ^ 2 := by
  simp [Fin.sum_univ_succ, Units.smul_def, pow_two]

@[simp] lemma sum₃ (w : Fin 3 → Kˣ) (x : Fin 3 → K) :
    weightedSumSquares K w x =
      (w 0 : K) * x 0 ^ 2 + (w 1 : K) * x 1 ^ 2 + (w 2 : K) * x 2 ^ 2 := by
  simp [Fin.sum_univ_succ, Units.smul_def, pow_two, add_assoc]

@[simp] lemma sum₄ (w : Fin 4 → Kˣ) (x : Fin 4 → K) :
    weightedSumSquares K w x =
      (w 0 : K) * x 0 ^ 2 + (w 1 : K) * x 1 ^ 2 + (w 2 : K) * x 2 ^ 2 +
        (w 3 : K) * x 3 ^ 2 := by
  simp [Fin.sum_univ_succ, Units.smul_def, pow_two, add_assoc]

lemma zero₂ {x : Fin 2 → K} (h₀ : x 0 = 0) (h₁ : x 1 = 0) : x = 0 := by
  funext i
  fin_cases i <;> assumption

lemma zero₃ {x : Fin 3 → K} (h₀ : x 0 = 0) (h₁ : x 1 = 0) (h₂ : x 2 = 0) : x = 0 := by
  funext i
  fin_cases i <;> assumption

lemma zero₄ {x : Fin 4 → K} (h₀ : x 0 = 0) (h₁ : x 1 = 0) (h₂ : x 2 = 0)
    (h₃ : x 3 = 0) : x = 0 := by
  funext i
  fin_cases i <;> assumption

lemma binary (w : Fin 2 → Kˣ) :
    ¬ (weightedSumSquares K w).Anisotropic ↔ ∃ c : K, c ^ 2 = -((w 0 : K) * w 1) := by
  rw [not_anisotropic_iff_exists]
  have ha := Units.ne_zero (w 0)
  constructor
  · rintro ⟨x, hx, h⟩
    rw [sum₂] at h
    have hy : x 1 ≠ 0 := by
      intro hy
      have hx₀ : x 0 = 0 := by simpa [hy, ha] using h
      exact hx (zero₂ hx₀ hy)
    refine ⟨(w 0 : K) * x 0 / x 1, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hy)]
    linear_combination (w 0 : K) * h
  · rintro ⟨c, hc⟩
    refine ⟨![c, (w 0 : K)], fun h => ha (congrFun h 1), ?_⟩
    rw [sum₂]
    change (w 0 : K) * c ^ 2 + (w 1 : K) * (w 0 : K) ^ 2 = 0
    linear_combination (w 0 : K) * hc

lemma glue [DecidableEq K] (w : Fin 4 → Kˣ) (t : Kˣ) (x y : Fin 3 → K)
    (hx : x ≠ 0) (ex : weightedSumSquares K (ternLeft w t) x = 0)
    (hy : y ≠ 0) (ey : weightedSumSquares K (ternRight w t) y = 0) :
    glueTernarySolutions x y ≠ 0 ∧ weightedSumSquares K w (glueTernarySolutions x y) = 0 := by
  rw [sum₃] at ex ey
  simp [ternLeft, ternRight] at ex ey
  by_cases hx₂ : x 2 = 0
  · refine ⟨fun h => hx (zero₃ ?_ ?_ hx₂), ?_⟩
    · simpa [-weightedSumSquares_apply, glueTernarySolutions, hx₂] using congrFun h 0
    · simpa [-weightedSumSquares_apply, glueTernarySolutions, hx₂] using congrFun h 1
    · simpa [-weightedSumSquares_apply, glueTernarySolutions, hx₂] using ex
  by_cases hy₂ : y 2 = 0
  · refine ⟨fun h => hy (zero₃ ?_ ?_ hy₂), ?_⟩
    · simpa [-weightedSumSquares_apply, glueTernarySolutions, hx₂, hy₂] using congrFun h 2
    · simpa [-weightedSumSquares_apply, glueTernarySolutions, hx₂, hy₂] using congrFun h 3
    · simpa [-weightedSumSquares_apply, glueTernarySolutions, hx₂, hy₂] using ey
  refine ⟨fun h => hx (zero₃ ?_ ?_ ?_), ?_⟩
  · simpa [-weightedSumSquares_apply, glueTernarySolutions, hx₂, hy₂] using congrFun h 0
  · simpa [-weightedSumSquares_apply, glueTernarySolutions, hx₂, hy₂] using congrFun h 1
  · exact False.elim (hx₂ (by
      have h₀ : x 0 = 0 := by simpa [-weightedSumSquares_apply, glueTernarySolutions, hx₂, hy₂] using congrFun h 0
      have h₁ : x 1 = 0 := by simpa [-weightedSumSquares_apply, glueTernarySolutions, hx₂, hy₂] using congrFun h 1
      simpa [h₀, h₁, Units.ne_zero t] using ex))
  · simp [-weightedSumSquares_apply, glueTernarySolutions, hx₂, hy₂]
    linear_combination y 2 ^ 2 * ex + x 2 ^ 2 * ey

lemma split (w : Fin 4 → Kˣ) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ¬ (weightedSumSquares K (binLeft w)).Anisotropic ∨
      ¬ (weightedSumSquares K (binRight w)).Anisotropic ∨
      ∃ t : Kˣ, ¬ (weightedSumSquares K (ternLeft w t)).Anisotropic ∧
        ¬ (weightedSumSquares K (ternRight w t)).Anisotropic := by
  classical
  simp only [not_anisotropic_iff_exists]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [sum₄] at h
    let L := (w 0 : K) * x 0 ^ 2 + (w 1 : K) * x 1 ^ 2
    by_cases hL : L = 0
    · by_cases h₀ : x 0 = 0
      · by_cases h₁ : x 1 = 0
        · refine Or.inr (Or.inl ⟨![x 2, x 3], fun e => hx (zero₄ h₀ h₁
            (congrFun e 0) (congrFun e 1)), ?_⟩)
          simpa [-weightedSumSquares_apply, binRight, h₀, h₁] using h
        · exact Or.inl ⟨![x 0, x 1], fun e => h₁ (congrFun e 1), by simpa [-weightedSumSquares_apply, binLeft] using hL⟩
      · exact Or.inl ⟨![x 0, x 1], fun e => h₀ (congrFun e 0), by simpa [-weightedSumSquares_apply, binLeft] using hL⟩
    · refine Or.inr (Or.inr ⟨Units.mk0 L hL,
        ⟨![x 0, x 1, 1], fun e => one_ne_zero (congrFun e 2), ?_⟩,
        ⟨![x 2, x 3, 1], fun e => one_ne_zero (congrFun e 2), ?_⟩⟩)
      · simp [-weightedSumSquares_apply, ternLeft, L]
      · simp [-weightedSumSquares_apply, ternRight, L]
        linear_combination h
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩ | ⟨t, ⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩)
    · exact ⟨![x 0, x 1, 0, 0], fun e => hx (zero₂ (congrFun e 0) (congrFun e 1)),
        by simpa [-weightedSumSquares_apply, binLeft] using h⟩
    · exact ⟨![0, 0, x 0, x 1], fun e => hx (zero₂ (congrFun e 2) (congrFun e 3)),
        by simpa [-weightedSumSquares_apply, binRight] using h⟩
    · exact ⟨_, glue w t x y hx ex hy ey⟩

lemma squareReduction (w : Fin 4 → Kˣ) (c : Kˣ)
    (hc : (w 0 : K) * w 1 * w 2 * w 3 = (c : K) ^ 2) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ¬ (weightedSumSquares K (ternDrop3 w)).Anisotropic := by
  classical
  simp only [not_anisotropic_iff_exists]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [sum₄] at h
    let a : K := w 0
    let b : K := w 1
    let d : K := w 2
    let e : K := w 3
    let x := v 0
    let y := v 1
    let z := v 2
    let t := v 3
    let k := (c : K) / (a * b * d)
    let s := k * t
    let N := z ^ 2 + a * b * s ^ 2
    have ha : a ≠ 0 := Units.ne_zero _
    have hb : b ≠ 0 := Units.ne_zero _
    have hd : d ≠ 0 := Units.ne_zero _
    have hk : k ≠ 0 := div_ne_zero (Units.ne_zero _) (mul_ne_zero (mul_ne_zero ha hb) hd)
    change a * b * d * e = (c : K) ^ 2 at hc
    have he : d * (a * b) * k ^ 2 = e := by
      calc
        _ = (c : K) ^ 2 / (a * b * d) := by
          change d * (a * b) * ((c : K) / (a * b * d)) ^ 2 = _
          field_simp [ha, hb, hd] <;> ring
        _ = e := (div_eq_iff (mul_ne_zero (mul_ne_zero ha hb) hd)).2 (by rw [← hc]; ring)
    change a * x ^ 2 + b * y ^ 2 + d * z ^ 2 + e * t ^ 2 = 0 at h
    have hN : a * x ^ 2 + b * y ^ 2 + d * N = 0 := by
      dsimp [N, s]
      linear_combination h + t ^ 2 * he
    by_cases h₀ : N = 0
    · by_cases hxy : x = 0 ∧ y = 0
      · refine ⟨![z, a * s, 0], fun eq => ?_, ?_⟩
        · have hz : z = 0 := congrFun eq 0
          have hs : a * s = 0 := congrFun eq 1
          have ht : t = 0 := by simpa [s, ha, hk] using hs
          exact hv (zero₄ hxy.1 hxy.2 hz ht)
        · simp [-weightedSumSquares_apply, ternDrop3]
          change a * z ^ 2 + b * (a * s) ^ 2 = 0
          linear_combination a * h₀
      · refine ⟨![x, y, 0], fun eq => hxy ⟨congrFun eq 0, congrFun eq 1⟩, ?_⟩
        simpa [-weightedSumSquares_apply, ternDrop3, h₀, a, b] using hN
    · refine ⟨![x * z + b * y * s, y * z - a * x * s, N],
        fun eq => h₀ (congrFun eq 2), ?_⟩
      simp [-weightedSumSquares_apply, ternDrop3]
      change a * (x * z + b * y * s) ^ 2 + b * (y * z - a * x * s) ^ 2 + d * N ^ 2 = 0
      dsimp [N] at hN ⊢
      linear_combination (z ^ 2 + a * b * s ^ 2) * hN
  · rintro ⟨x, hx, h⟩
    exact ⟨![x 0, x 1, x 2, 0],
      fun eq => hx (zero₃ (congrFun eq 0) (congrFun eq 1) (congrFun eq 2)),
      by simpa [-weightedSumSquares_apply, ternDrop3] using h⟩

end OMA.P_mo_134744

open OMA.P_mo_134744

theorem OMA.solution : type_of% @OMA.S_mo_134744.main := by
  refine ⟨?_, ?_, @binary, @split, @glue, @squareReduction, ?_⟩
  · intro K V _ _ _ _ Q h hQ
    apply h
    apply LinearMap.BilinForm.separatingLeft_of_anisotropic
    rwa [toQuadraticMap_associated]
  · intro K V _ _ _ _ _ Q hd hQ
    have h := QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate' Q hQ
    rw [hd] at h
    obtain ⟨w, ⟨f⟩⟩ := h
    refine ⟨w, ⟨f⟩, not_congr ?_⟩
    constructor
    · intro h x hx
      have e : f.symm x = 0 := h _ (by simpa using hx)
      simpa using congrArg f e
    · intro h x hx
      have e : f x = 0 := h _ (by simpa using hx)
      simpa using congrArg f.symm e
  · intro K V _ _ _ Q v hv
    constructor
    · intro u
      rw [secantParam, sub_eq_add_neg, QuadraticMap.map_add (⇑Q), Q.map_neg,
        Q.map_smul, Q.map_smul, hv, polar_neg_right, polar_smul_left, polar_smul_right]
      simp only [smul_eq_mul, mul_zero, zero_add]
      ring
    · intro u hu hp
      refine ⟨-polar Q v u, neg_ne_zero.mpr hp, ?_⟩
      simp [secantParam, hu]
