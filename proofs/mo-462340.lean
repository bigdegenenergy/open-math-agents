import OMAStatements.S_mo_462340

open OMA.S_mo_462340
open Set MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_462340

lemma partialDeriv_zero_potential (a : ℝ) (q : Cover) :
    partialDeriv 0 (potential a) q = q 0 / 4 := by
  unfold partialDeriv potential
  have hfn : (fun t : ℝ =>
      (Function.update q 0 t 0 ^ 2 - Function.update q 0 t 1 ^ 2) / 8 +
        a * Function.update q 0 t 2 / 4) =
      (fun t : ℝ => (t ^ 2 - q 1 ^ 2) / 8 + a * q 2 / 4) := by
    funext t
    simp
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ => (t ^ 2 - q 1 ^ 2) / 8 + a * q 2 / 4) (q 0 / 4) (q 0) := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * q 0 ^ (2 - 1)) (q 0) := hasDerivAt_pow 2 (q 0)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - q 1 ^ 2) (2 * q 0 ^ (2 - 1) - 0) (q 0) :=
      h1.sub (hasDerivAt_const (q 0) (q 1 ^ 2))
    have h3 : HasDerivAt (fun t : ℝ => (t ^ 2 - q 1 ^ 2) / 8)
        ((2 * q 0 ^ (2 - 1) - 0) / 8) (q 0) := h2.div_const 8
    have h4 : HasDerivAt (fun t : ℝ => (t ^ 2 - q 1 ^ 2) / 8 + a * q 2 / 4)
        ((2 * q 0 ^ (2 - 1) - 0) / 8 + 0) (q 0) :=
      h3.add (hasDerivAt_const (q 0) (a * q 2 / 4))
    convert h4 using 1
    ring
  exact hd.deriv

lemma partialDeriv_one_potential (a : ℝ) (q : Cover) :
    partialDeriv 1 (potential a) q = -q 1 / 4 := by
  unfold partialDeriv potential
  have hfn : (fun t : ℝ =>
      (Function.update q 1 t 0 ^ 2 - Function.update q 1 t 1 ^ 2) / 8 +
        a * Function.update q 1 t 2 / 4) =
      (fun t : ℝ => (q 0 ^ 2 - t ^ 2) / 8 + a * q 2 / 4) := by
    funext t
    simp
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ => (q 0 ^ 2 - t ^ 2) / 8 + a * q 2 / 4) (-q 1 / 4) (q 1) := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * q 1 ^ (2 - 1)) (q 1) := hasDerivAt_pow 2 (q 1)
    have h2 : HasDerivAt (fun t : ℝ => q 0 ^ 2 - t ^ 2) (0 - 2 * q 1 ^ (2 - 1)) (q 1) :=
      (hasDerivAt_const (q 1) (q 0 ^ 2)).sub h1
    have h3 : HasDerivAt (fun t : ℝ => (q 0 ^ 2 - t ^ 2) / 8)
        ((0 - 2 * q 1 ^ (2 - 1)) / 8) (q 1) := h2.div_const 8
    have h4 : HasDerivAt (fun t : ℝ => (q 0 ^ 2 - t ^ 2) / 8 + a * q 2 / 4)
        ((0 - 2 * q 1 ^ (2 - 1)) / 8 + 0) (q 1) :=
      h3.add (hasDerivAt_const (q 1) (a * q 2 / 4))
    convert h4 using 1
    ring
  exact hd.deriv

lemma partialDeriv_two_potential (a : ℝ) (q : Cover) :
    partialDeriv 2 (potential a) q = a / 4 := by
  unfold partialDeriv potential
  have hfn : (fun t : ℝ =>
      (Function.update q 2 t 0 ^ 2 - Function.update q 2 t 1 ^ 2) / 8 +
        a * Function.update q 2 t 2 / 4) =
      (fun t : ℝ => (q 0 ^ 2 - q 1 ^ 2) / 8 + a * t / 4) := by
    funext t
    simp
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ => (q 0 ^ 2 - q 1 ^ 2) / 8 + a * t / 4) (a / 4) (q 2) := by
    have h1 : HasDerivAt (fun t : ℝ => a * t) (a * 1) (q 2) := (hasDerivAt_id (q 2)).const_mul a
    have h2 : HasDerivAt (fun t : ℝ => a * t / 4) (a * 1 / 4) (q 2) := h1.div_const 4
    have h3 : HasDerivAt (fun t : ℝ => (q 0 ^ 2 - q 1 ^ 2) / 8 + a * t / 4)
        (0 + a * 1 / 4) (q 2) :=
      (hasDerivAt_const (q 2) ((q 0 ^ 2 - q 1 ^ 2) / 8)).add h2
    convert h3 using 1
    ring
  exact hd.deriv

lemma partialDeriv_three_potential (a : ℝ) (q : Cover) :
    partialDeriv 3 (potential a) q = 0 := by
  unfold partialDeriv potential
  have hfn : (fun t : ℝ =>
      (Function.update q 3 t 0 ^ 2 - Function.update q 3 t 1 ^ 2) / 8 +
        a * Function.update q 3 t 2 / 4) =
      (fun _ : ℝ => (q 0 ^ 2 - q 1 ^ 2) / 8 + a * q 2 / 4) := by
    funext t
    simp
  rw [hfn]
  exact deriv_const (q 3) _

lemma partialDeriv_const_fn (i : Fin 4) (c : ℝ) (q : Cover) :
    partialDeriv i (fun _ => c) q = 0 := by
  unfold partialDeriv
  exact deriv_const (q i) c

lemma partialDeriv_coord_div (i j : Fin 4) (c : ℝ) (q : Cover) :
    partialDeriv i (fun p => p j / c) q = if i = j then 1 / c else 0 := by
  unfold partialDeriv
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, Function.update_self]
    have hd : HasDerivAt (fun t : ℝ => t / c) (1 / c) (q i) := (hasDerivAt_id (q i)).div_const c
    exact hd.deriv
  · simp only [h, ↓reduceIte]
    have hfn : (fun t : ℝ => Function.update q i t j / c) = (fun _ : ℝ => q j / c) := by
      funext t
      rw [Function.update_of_ne (Ne.symm h)]
    rw [hfn]
    exact deriv_const (q i) _

lemma partialDeriv_neg_coord_div (i j : Fin 4) (c : ℝ) (q : Cover) :
    partialDeriv i (fun p => -p j / c) q = if i = j then -1 / c else 0 := by
  unfold partialDeriv
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, Function.update_self]
    have hd : HasDerivAt (fun t : ℝ => -t / c) (-1 / c) (q i) :=
      (hasDerivAt_id (q i)).neg.div_const c
    exact hd.deriv
  · simp only [h, ↓reduceIte]
    have hfn : (fun t : ℝ => -Function.update q i t j / c) = (fun _ : ℝ => -q j / c) := by
      funext t
      rw [Function.update_of_ne (Ne.symm h)]
    rw [hfn]
    exact deriv_const (q i) _

lemma laplacian_potential (a : ℝ) (q : Cover) :
    laplacian (potential a) q = 0 := by
  unfold laplacian
  rw [Fin.sum_univ_four]
  have h0 : partialDeriv 0 (potential a) = fun p => p 0 / 4 :=
    funext (partialDeriv_zero_potential a)
  have h1 : partialDeriv 1 (potential a) = fun p => -p 1 / 4 :=
    funext (partialDeriv_one_potential a)
  have h2 : partialDeriv 2 (potential a) = fun _ => a / 4 :=
    funext (partialDeriv_two_potential a)
  have h3 : partialDeriv 3 (potential a) = fun _ => 0 :=
    funext (partialDeriv_three_potential a)
  rw [h0, h1, h2, h3]
  rw [partialDeriv_coord_div, partialDeriv_neg_coord_div, partialDeriv_const_fn,
    partialDeriv_const_fn]
  norm_num

lemma hessianSq_potential (a : ℝ) (q : Cover) :
    hessianSq (potential a) q = 1 / 8 := by
  unfold hessianSq
  have h0 : partialDeriv 0 (potential a) = fun p => p 0 / 4 :=
    funext (partialDeriv_zero_potential a)
  have h1 : partialDeriv 1 (potential a) = fun p => -p 1 / 4 :=
    funext (partialDeriv_one_potential a)
  have h2 : partialDeriv 2 (potential a) = fun _ => a / 4 :=
    funext (partialDeriv_two_potential a)
  have h3 : partialDeriv 3 (potential a) = fun _ => 0 :=
    funext (partialDeriv_three_potential a)
  simp only [Fin.sum_univ_four, h0, h1, h2, h3, partialDeriv_coord_div,
    partialDeriv_neg_coord_div, partialDeriv_const_fn, Fin.reduceEq, ↓reduceIte]
  norm_num

lemma gradientLength_potential (a : ℝ) (q : Cover) :
    gradientLength (potential a) q = Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) / 4 := by
  unfold gradientLength
  rw [Fin.sum_univ_four, partialDeriv_zero_potential, partialDeriv_one_potential,
    partialDeriv_two_potential, partialDeriv_three_potential]
  have hsum : (q 0 / 4) ^ 2 + (-q 1 / 4) ^ 2 + (a / 4) ^ 2 + 0 ^ 2 =
      (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) / 16 := by ring
  rw [hsum, Real.sqrt_div (by positivity), show Real.sqrt 16 = 4 by norm_num]

lemma hasDerivAt_sqrt_quad_div_four {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + c) / 4)
      (t / (4 * Real.sqrt (t ^ 2 + c))) t := by
  have hpos : 0 < t ^ 2 + c := by positivity
  have hs : Real.sqrt (t ^ 2 + c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c) (2 * t) t := by
    have hp := (hasDerivAt_pow 2 t).add (hasDerivAt_const t c)
    have hEq : (↑(2 : ℕ) : ℝ) * t ^ (2 - 1) + 0 = 2 * t := by norm_num
    rwa [hEq] at hp
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + c))
      (2 * t / (2 * Real.sqrt (t ^ 2 + c))) t :=
    h1.sqrt (ne_of_gt hpos)
  have h3 := h2.div_const 4
  have hEq : 2 * t / (2 * Real.sqrt (t ^ 2 + c)) / 4 = t / (4 * Real.sqrt (t ^ 2 + c)) := by
    field_simp
  rwa [hEq] at h3

lemma hasDerivAt_div_four_sqrt_quad {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x / (4 * Real.sqrt (x ^ 2 + c)))
      (c / (4 * Real.sqrt (t ^ 2 + c) ^ 3)) t := by
  have hpos : 0 < t ^ 2 + c := by positivity
  have hspos : 0 < Real.sqrt (t ^ 2 + c) := Real.sqrt_pos.mpr hpos
  have hs : Real.sqrt (t ^ 2 + c) ≠ 0 := ne_of_gt hspos
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c) (2 * t) t := by
    have hp := (hasDerivAt_pow 2 t).add (hasDerivAt_const t c)
    have hEq : (↑(2 : ℕ) : ℝ) * t ^ (2 - 1) + 0 = 2 * t := by norm_num
    rwa [hEq] at hp
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + c))
      (2 * t / (2 * Real.sqrt (t ^ 2 + c))) t :=
    h1.sqrt (ne_of_gt hpos)
  have hden : HasDerivAt (fun x : ℝ => 4 * Real.sqrt (x ^ 2 + c))
      (4 * (2 * t / (2 * Real.sqrt (t ^ 2 + c)))) t := h2.const_mul 4
  have hq := (hasDerivAt_id' t).div hden (mul_ne_zero (by norm_num) hs)
  have hsq : Real.sqrt (t ^ 2 + c) ^ 2 = t ^ 2 + c := Real.sq_sqrt (le_of_lt hpos)
  have hEq : (1 * (4 * Real.sqrt (t ^ 2 + c)) -
        t * (4 * (2 * t / (2 * Real.sqrt (t ^ 2 + c))))) /
        (4 * Real.sqrt (t ^ 2 + c)) ^ 2 =
      c / (4 * Real.sqrt (t ^ 2 + c) ^ 3) := by
    field_simp
    nlinarith [hsq]
  rwa [hEq] at hq

lemma partialDeriv_zero_gradLen {a : ℝ} (ha : 0 < a) (q : Cover) :
    partialDeriv 0 (gradientLength (potential a)) q =
      q 0 / (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2)) := by
  have hg : gradientLength (potential a) = fun p => Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + a ^ 2) / 4 :=
    funext (gradientLength_potential a)
  rw [hg]
  unfold partialDeriv
  have hfn : (fun t : ℝ => Real.sqrt (Function.update q 0 t 0 ^ 2 +
        Function.update q 0 t 1 ^ 2 + a ^ 2) / 4) =
      (fun t : ℝ => Real.sqrt (t ^ 2 + (q 1 ^ 2 + a ^ 2)) / 4) := by
    funext t
    simp [add_assoc]
  rw [hfn]
  have hd := hasDerivAt_sqrt_quad_div_four (c := q 1 ^ 2 + a ^ 2) (by positivity) (q 0)
  rw [hd.deriv, add_assoc]

lemma partialDeriv_one_gradLen {a : ℝ} (ha : 0 < a) (q : Cover) :
    partialDeriv 1 (gradientLength (potential a)) q =
      q 1 / (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2)) := by
  have hg : gradientLength (potential a) = fun p => Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + a ^ 2) / 4 :=
    funext (gradientLength_potential a)
  rw [hg]
  unfold partialDeriv
  have hfn : (fun t : ℝ => Real.sqrt (Function.update q 1 t 0 ^ 2 +
        Function.update q 1 t 1 ^ 2 + a ^ 2) / 4) =
      (fun t : ℝ => Real.sqrt (t ^ 2 + (q 0 ^ 2 + a ^ 2)) / 4) := by
    funext t
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]
    ring_nf
  rw [hfn]
  have hd := hasDerivAt_sqrt_quad_div_four (c := q 0 ^ 2 + a ^ 2) (by positivity) (q 1)
  rw [hd.deriv]
  congr 2
  ring

lemma partialDeriv_two_gradLen (a : ℝ) (q : Cover) :
    partialDeriv 2 (gradientLength (potential a)) q = 0 := by
  have hg : gradientLength (potential a) = fun p => Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + a ^ 2) / 4 :=
    funext (gradientLength_potential a)
  rw [hg]
  unfold partialDeriv
  have hfn : (fun t : ℝ => Real.sqrt (Function.update q 2 t 0 ^ 2 +
        Function.update q 2 t 1 ^ 2 + a ^ 2) / 4) =
      (fun _ : ℝ => Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) / 4) := by
    funext t
    simp
  rw [hfn]
  exact deriv_const (q 2) _

lemma partialDeriv_three_gradLen (a : ℝ) (q : Cover) :
    partialDeriv 3 (gradientLength (potential a)) q = 0 := by
  have hg : gradientLength (potential a) = fun p => Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + a ^ 2) / 4 :=
    funext (gradientLength_potential a)
  rw [hg]
  unfold partialDeriv
  have hfn : (fun t : ℝ => Real.sqrt (Function.update q 3 t 0 ^ 2 +
        Function.update q 3 t 1 ^ 2 + a ^ 2) / 4) =
      (fun _ : ℝ => Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) / 4) := by
    funext t
    simp
  rw [hfn]
  exact deriv_const (q 3) _

lemma laplacian_gradientLength_potential {a : ℝ} (ha : 0 < a) (q : Cover) :
    laplacian (gradientLength (potential a)) q =
      (q 0 ^ 2 + q 1 ^ 2 + 2 * a ^ 2) / (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 3) := by
  unfold laplacian
  rw [Fin.sum_univ_four]
  have h0 : partialDeriv 0 (gradientLength (potential a)) =
      fun p => p 0 / (4 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + a ^ 2)) :=
    funext (partialDeriv_zero_gradLen ha)
  have h1 : partialDeriv 1 (gradientLength (potential a)) =
      fun p => p 1 / (4 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + a ^ 2)) :=
    funext (partialDeriv_one_gradLen ha)
  have h2 : partialDeriv 2 (gradientLength (potential a)) = fun _ => 0 :=
    funext (partialDeriv_two_gradLen a)
  have h3 : partialDeriv 3 (gradientLength (potential a)) = fun _ => 0 :=
    funext (partialDeriv_three_gradLen a)
  rw [h0, h1, h2, h3, partialDeriv_const_fn, partialDeriv_const_fn]
  have hd0 : partialDeriv 0 (fun p : Cover => p 0 / (4 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + a ^ 2))) q =
      (q 1 ^ 2 + a ^ 2) / (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 3) := by
    unfold partialDeriv
    have hfn : (fun t : ℝ => Function.update q 0 t 0 /
          (4 * Real.sqrt (Function.update q 0 t 0 ^ 2 + Function.update q 0 t 1 ^ 2 + a ^ 2))) =
        (fun t : ℝ => t / (4 * Real.sqrt (t ^ 2 + (q 1 ^ 2 + a ^ 2)))) := by
      funext t
      simp [add_assoc]
    rw [hfn]
    have hd := hasDerivAt_div_four_sqrt_quad (c := q 1 ^ 2 + a ^ 2) (by positivity) (q 0)
    rw [hd.deriv, add_assoc]
  have hd1 : partialDeriv 1 (fun p : Cover => p 1 / (4 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + a ^ 2))) q =
      (q 0 ^ 2 + a ^ 2) / (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 3) := by
    unfold partialDeriv
    have hfn : (fun t : ℝ => Function.update q 1 t 1 /
          (4 * Real.sqrt (Function.update q 1 t 0 ^ 2 + Function.update q 1 t 1 ^ 2 + a ^ 2))) =
        (fun t : ℝ => t / (4 * Real.sqrt (t ^ 2 + (q 0 ^ 2 + a ^ 2)))) := by
      funext t
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]
      ring_nf
    rw [hfn]
    have hd := hasDerivAt_div_four_sqrt_quad (c := q 0 ^ 2 + a ^ 2) (by positivity) (q 1)
    rw [hd.deriv]
    congr 3
    ring
  rw [hd0, hd1]
  ring

lemma volume_cylinderBall_two_le {L : ℝ} (hL : 0 < L) :
    volume (cylinderBall L 2) ≤ ENNReal.ofReal (64 * L) := by
  let box : Fin 4 → Set ℝ := fun i =>
    match i with
    | 0 => Ioo (-2) 2
    | 1 => Ioo (-2) 2
    | 2 => Ioo (-2) 2
    | 3 => Ico (-L / 2) (L / 2)
  have hsub : cylinderBall L 2 ⊆ Set.univ.pi box := by
    intro q hq i _
    rcases hq with ⟨hq3, hnorm⟩
    have hq0 : q 0 ^ 2 < 4 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq1 : q 1 ^ 2 < 4 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq2 : q 2 ^ 2 < 4 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 3)]
    fin_cases i
    · change q 0 ∈ Ioo (-2) 2
      exact ⟨by nlinarith, by nlinarith⟩
    · change q 1 ∈ Ioo (-2) 2
      exact ⟨by nlinarith, by nlinarith⟩
    · change q 2 ∈ Ioo (-2) 2
      exact ⟨by nlinarith, by nlinarith⟩
    · exact hq3
  calc
    volume (cylinderBall L 2) ≤ volume (Set.univ.pi box) := measure_mono hsub
    _ = ∏ i : Fin 4, volume (box i) := MeasureTheory.volume_pi_pi box
    _ = volume (Ioo (-2 : ℝ) 2) * volume (Ioo (-2 : ℝ) 2) *
          volume (Ioo (-2 : ℝ) 2) * volume (Ico (-L / 2) (L / 2)) := by
      rw [Fin.prod_univ_four]
    _ = ENNReal.ofReal (2 - -2) * ENNReal.ofReal (2 - -2) *
          ENNReal.ofReal (2 - -2) * ENNReal.ofReal (L / 2 - -L / 2) := by
      rw [Real.volume_Ioo, Real.volume_Ico]
    _ = ENNReal.ofReal (64 * L) := by
      have h1 : (2 : ℝ) - -2 = 4 := by ring
      have h2 : L / 2 - -L / 2 = L := by ring
      rw [h1, h2]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

def dyadicBox (L a : ℝ) (k : ℕ) : Set Cover :=
  Set.univ.pi (fun i : Fin 4 =>
    match i with
    | 0 => Ico ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ (k + 1) * a)
    | 1 => Ico 0 ((2 : ℝ) ^ k * a)
    | 2 => Ico (-1 / 4 : ℝ) (1 / 4)
    | 3 => Ico (-L / 2) (L / 2))

lemma measurableSet_dyadicBox (L a : ℝ) (k : ℕ) : MeasurableSet (dyadicBox L a k) := by
  apply MeasurableSet.univ_pi
  intro i
  fin_cases i <;> exact measurableSet_Ico

lemma pairwiseDisjoint_dyadicBox {L a : ℝ} (ha : 0 < a) (N : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (dyadicBox L a) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro q hq₁ hq₂
  have hx₁ := hq₁ 0 (Set.mem_univ 0)
  have hx₂ := hq₂ 0 (Set.mem_univ 0)
  simp only [Set.mem_Ico] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt
    have hle : (2 : ℝ) ^ (k₁ + 1) * a ≤ (2 : ℝ) ^ k₂ * a :=
      mul_le_mul_of_nonneg_right hpow (le_of_lt ha)
    linarith
  · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hgt
    have hle : (2 : ℝ) ^ (k₂ + 1) * a ≤ (2 : ℝ) ^ k₁ * a :=
      mul_le_mul_of_nonneg_right hpow (le_of_lt ha)
    linarith

lemma dyadicBox_subset_cylinderBall {L a : ℝ} {N k : ℕ}
    (hL : 0 < L) (hLle : L ≤ 1 / 2) (ha : 0 < a) (hNa : (2 : ℝ) ^ N * a = 1 / 16) (hk : k < N) :
    dyadicBox L a k ⊆ cylinderBall L 1 := by
  intro q hq
  have hx := hq 0 (Set.mem_univ 0)
  have hy := hq 1 (Set.mem_univ 1)
  have hz := hq 2 (Set.mem_univ 2)
  have hw := hq 3 (Set.mem_univ 3)
  simp only [Set.mem_Ico] at hx hy hz
  refine ⟨hw, ?_⟩
  have hpow1 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
  have hpow0 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (le_of_lt hk)
  have h2k1 : (2 : ℝ) ^ (k + 1) * a ≤ 1 / 16 := by
    calc (2 : ℝ) ^ (k + 1) * a ≤ (2 : ℝ) ^ N * a := mul_le_mul_of_nonneg_right hpow1 (le_of_lt ha)
      _ = 1 / 16 := hNa
  have h2k : (2 : ℝ) ^ k * a ≤ 1 / 16 := by
    calc (2 : ℝ) ^ k * a ≤ (2 : ℝ) ^ N * a := mul_le_mul_of_nonneg_right hpow0 (le_of_lt ha)
      _ = 1 / 16 := hNa
  have hx0 : 0 ≤ q 0 := le_trans (by positivity) hx.1
  have hx2 : q 0 ^ 2 ≤ (1 / 16) ^ 2 := by nlinarith
  have hy2 : q 1 ^ 2 ≤ (1 / 16) ^ 2 := by nlinarith
  have hz2 : q 2 ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
  have hw2 : q 3 ^ 2 ≤ (1 / 4) ^ 2 := by
    simp only [Set.mem_Ico] at hw
    nlinarith
  nlinarith

lemma volume_dyadicBox {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (k : ℕ) :
    volume (dyadicBox L a k) = ENNReal.ofReal ((1 / 2) * (4 : ℝ) ^ k * a ^ 2 * L) := by
  unfold dyadicBox
  rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_four]
  simp only [Real.volume_Ico]
  have h0 : (2 : ℝ) ^ (k + 1) * a - (2 : ℝ) ^ k * a = (2 : ℝ) ^ k * a := by
    rw [pow_succ]
    ring
  have h1 : (2 : ℝ) ^ k * a - 0 = (2 : ℝ) ^ k * a := by ring
  have h2 : (1 / 4 : ℝ) - -1 / 4 = 1 / 2 := by ring
  have h3 : L / 2 - -L / 2 = L := by ring
  rw [h0, h1, h2, h3]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [← h4]
  ring

lemma laplacian_lower_on_dyadicBox {L a : ℝ} {p N k : ℕ}
    (hp : 2 ≤ p) (ha : 0 < a) (hNa : (2 : ℝ) ^ N * a = 1 / 16) (hk : k < N)
    {q : Cover} (hq : q ∈ dyadicBox L a k) :
    1 / (144 * (4 : ℝ) ^ k * a ^ 2) ≤ laplacian (gradientLength (potential a)) q ^ p := by
  rw [laplacian_gradientLength_potential ha]
  have hx := hq 0 (Set.mem_univ 0)
  have hy := hq 1 (Set.mem_univ 1)
  simp only [Set.mem_Ico] at hx hy
  have h2k_pos : 0 < (2 : ℝ) ^ k * a := by positivity
  have hx0 : 0 ≤ q 0 := le_trans (le_of_lt h2k_pos) hx.1
  have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h1le4k : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
  have hx2 : q 0 ^ 2 ≤ ((2 : ℝ) ^ (k + 1) * a) ^ 2 := by nlinarith
  have hy2 : q 1 ^ 2 ≤ ((2 : ℝ) ^ k * a) ^ 2 := by nlinarith
  have hrad : q 0 ^ 2 + q 1 ^ 2 + a ^ 2 ≤ (3 * ((2 : ℝ) ^ k * a)) ^ 2 := by
    have hpow : ((2 : ℝ) ^ (k + 1) * a) ^ 2 = 4 * ((2 : ℝ) ^ k * a) ^ 2 := by
      rw [pow_succ]
      ring
    have ha2 : a ^ 2 ≤ ((2 : ℝ) ^ k * a) ^ 2 := by
      have : ((2 : ℝ) ^ k * a) ^ 2 = (4 : ℝ) ^ k * a ^ 2 := by nlinarith [h4k]
      nlinarith [sq_nonneg a]
    nlinarith [hpow, ha2]
  have hs_le : Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ≤ 3 * ((2 : ℝ) ^ k * a) := by
    calc Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2)
        ≤ Real.sqrt ((3 * ((2 : ℝ) ^ k * a)) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = 3 * ((2 : ℝ) ^ k * a) := Real.sqrt_sq (by positivity)
  have hs_pos : 0 < Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 2 = q 0 ^ 2 + q 1 ^ 2 + a ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hlap_ge1 : 1 / (12 * ((2 : ℝ) ^ k * a)) ≤
      (q 0 ^ 2 + q 1 ^ 2 + 2 * a ^ 2) / (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 3) := by
    have hstep1 : 1 / (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2)) ≤
        (q 0 ^ 2 + q 1 ^ 2 + 2 * a ^ 2) / (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hsq, sq_nonneg a, hs_pos]
    have hstep2 : 1 / (12 * ((2 : ℝ) ^ k * a)) ≤
        1 / (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    exact le_trans hstep2 hstep1
  have h2k_le : (2 : ℝ) ^ k * a ≤ 1 / 32 := by
    have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
    have h1 : (2 : ℝ) ^ (k + 1) * a ≤ 1 / 16 := by
      calc (2 : ℝ) ^ (k + 1) * a ≤ (2 : ℝ) ^ N * a := mul_le_mul_of_nonneg_right hpow (le_of_lt ha)
        _ = 1 / 16 := hNa
    rw [pow_succ] at h1
    linarith
  have hge1 : (1 : ℝ) ≤ 1 / (12 * ((2 : ℝ) ^ k * a)) := by
    rw [one_le_div (by positivity)]
    linarith
  have hlap_ge_one : (1 : ℝ) ≤
      (q 0 ^ 2 + q 1 ^ 2 + 2 * a ^ 2) / (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 3) :=
    le_trans hge1 hlap_ge1
  calc
    1 / (144 * (4 : ℝ) ^ k * a ^ 2) = (1 / (12 * ((2 : ℝ) ^ k * a))) ^ 2 := by
      field_simp
      nlinarith [h4k]
    _ ≤ ((q 0 ^ 2 + q 1 ^ 2 + 2 * a ^ 2) /
          (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 3)) ^ 2 := by
      gcongr
    _ ≤ ((q 0 ^ 2 + q 1 ^ 2 + 2 * a ^ 2) /
          (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 3)) ^ p := by
      exact pow_le_pow_right₀ hlap_ge_one hp

end OMA.P_mo_462340

theorem OMA.solution : type_of% @OMA.S_mo_462340.main := by
  intro p hp ε hε
  let L : ℝ := min (1 / 2) (ε / 128)
  have hL_pos : 0 < L := lt_min (by norm_num) (by positivity)
  have hL_le : L ≤ 1 / 2 := min_le_left _ _
  have h64L_lt : 64 * L < ε := by
    have hL_eps : L ≤ ε / 128 := min_le_right _ _
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (288 / L)
  let a : ℝ := (1 / 16 : ℝ) / (2 : ℝ) ^ N
  have ha_pos : 0 < a := by positivity
  have hNa : (2 : ℝ) ^ N * a = 1 / 16 := by
    simp only [a]
    field_simp
  have ha_le : a ≤ 1 / 16 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have : (1 / 16 : ℝ) / (2 : ℝ) ^ N ≤ (1 / 16 : ℝ) / 1 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
    simpa [a] using this
  refine ⟨L, a, hL_pos, ha_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    exact OMA.P_mo_462340.laplacian_potential a q
  · intro q hq
    rw [OMA.P_mo_462340.gradientLength_potential]
    refine ⟨by positivity, ?_⟩
    have hnorm : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 < 2 ^ 2 := hq.2
    have hrad : q 0 ^ 2 + q 1 ^ 2 + a ^ 2 ≤ 16 := by
      nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
    have hsqrt : Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ≤ 4 := by
      calc Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt hrad
        _ = 4 := by norm_num
    linarith
  · have hbound : ∀ q ∈ cylinderBall L 2,
        ENNReal.ofReal |gradientLength (potential a) q - 1| ≤ 1 := by
      intro q hq
      rw [OMA.P_mo_462340.gradientLength_potential]
      have hpos : 0 ≤ Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) / 4 := by positivity
      have hnorm : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 < 2 ^ 2 := hq.2
      have hrad : q 0 ^ 2 + q 1 ^ 2 + a ^ 2 ≤ 16 := by
        nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
      have hsqrt : Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ≤ 4 := by
        calc Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt hrad
          _ = 4 := by norm_num
      have habs : |Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) / 4 - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      calc ENNReal.ofReal |Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) / 4 - 1|
          ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal habs
        _ = 1 := ENNReal.ofReal_one
    have hmeas : MeasurableSet (cylinderBall L 2) := by
      have h1 : MeasurableSet {q : Cover | q 3 ∈ Ico (-L / 2) (L / 2)} :=
        measurableSet_Ico.preimage (measurable_pi_apply 3)
      have h2 : MeasurableSet {q : Cover | q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 < 2 ^ 2} :=
        measurableSet_lt (by fun_prop) measurable_const
      exact h1.inter h2
    calc
      ∫⁻ q in cylinderBall L 2, ENNReal.ofReal |gradientLength (potential a) q - 1|
          ≤ ∫⁻ _ in cylinderBall L 2, (1 : ℝ≥0∞) := by
        apply setLIntegral_mono' hmeas
        exact hbound
      _ = volume (cylinderBall L 2) := by
        rw [setLIntegral_const, one_mul]
      _ ≤ ENNReal.ofReal (64 * L) := OMA.P_mo_462340.volume_cylinderBall_two_le hL_pos
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr h64L_lt
  · have hbound : ∀ q : Cover, ENNReal.ofReal (hessianSq (potential a) q ^ p) ≤ 1 := by
      intro q
      rw [OMA.P_mo_462340.hessianSq_potential]
      have hle : (1 / 8 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc ENNReal.ofReal ((1 / 8 : ℝ) ^ p) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hle
        _ = 1 := ENNReal.ofReal_one
    calc
      ∫⁻ q in cylinderBall L 2, ENNReal.ofReal (hessianSq (potential a) q ^ p)
          ≤ ∫⁻ _ in cylinderBall L 2, (1 : ℝ≥0∞) := lintegral_mono hbound
      _ = volume (cylinderBall L 2) := by
        rw [setLIntegral_const, one_mul]
      _ ≤ ENNReal.ofReal (64 * L) := OMA.P_mo_462340.volume_cylinderBall_two_le hL_pos
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr h64L_lt
  · have hunion : (⋃ k ∈ Finset.range N, OMA.P_mo_462340.dyadicBox L a k) ⊆ cylinderBall L 1 := by
      intro q hq
      simp only [Set.mem_iUnion, Finset.mem_range] at hq
      rcases hq with ⟨k, hk, hqk⟩
      exact OMA.P_mo_462340.dyadicBox_subset_cylinderBall hL_pos hL_le ha_pos hNa hk hqk
    have hterm : ∀ k ∈ Finset.range N,
        ENNReal.ofReal (L / 288) ≤
          ∫⁻ q in OMA.P_mo_462340.dyadicBox L a k,
            ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p) := by
      intro k hk
      have hk' : k < N := Finset.mem_range.mp hk
      have hconst :
          ∫⁻ _ in OMA.P_mo_462340.dyadicBox L a k,
            ENNReal.ofReal (1 / (144 * (4 : ℝ) ^ k * a ^ 2)) ≤
          ∫⁻ q in OMA.P_mo_462340.dyadicBox L a k,
            ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p) := by
        apply setLIntegral_mono' (OMA.P_mo_462340.measurableSet_dyadicBox L a k)
        intro q hq
        exact ENNReal.ofReal_le_ofReal
          (OMA.P_mo_462340.laplacian_lower_on_dyadicBox hp ha_pos hNa hk' hq)
      rw [setLIntegral_const, OMA.P_mo_462340.volume_dyadicBox hL_pos ha_pos k,
        ← ENNReal.ofReal_mul (by positivity)] at hconst
      have hmul : 1 / (144 * (4 : ℝ) ^ k * a ^ 2) * ((1 / 2) * (4 : ℝ) ^ k * a ^ 2 * L) =
          L / 288 := by
        have h4ne : (4 : ℝ) ^ k ≠ 0 := by positivity
        have hane : a ^ 2 ≠ 0 := by positivity
        field_simp
        ring
      rw [hmul] at hconst
      exact hconst
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((N : ℝ) * (L / 288)) := by
        apply ENNReal.ofReal_le_ofReal
        have hNL : 288 ≤ (N : ℝ) * L := (div_le_iff₀ hL_pos).mp hN
        linarith
      _ = ∑ _ ∈ Finset.range N, ENNReal.ofReal (L / 288) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ ≤ ∑ k ∈ Finset.range N,
            ∫⁻ q in OMA.P_mo_462340.dyadicBox L a k,
              ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p) :=
        Finset.sum_le_sum hterm
      _ = ∫⁻ q in ⋃ k ∈ Finset.range N, OMA.P_mo_462340.dyadicBox L a k,
            ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p) := by
        symm
        exact lintegral_biUnion_finset
          (OMA.P_mo_462340.pairwiseDisjoint_dyadicBox ha_pos N)
          (fun k _ => OMA.P_mo_462340.measurableSet_dyadicBox L a k) _
      _ ≤ ∫⁻ q in cylinderBall L 1,
            ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p) :=
        lintegral_mono_set hunion
  · have hupper : ∀ q : Cover,
        ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p) ≤
          ENNReal.ofReal ((1 / (2 * a)) ^ p) := by
      intro q
      apply ENNReal.ofReal_le_ofReal
      rw [OMA.P_mo_462340.laplacian_gradientLength_potential ha_pos]
      have hs_pos : 0 < Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hs_ge : a ≤ Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) := by
        calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq (le_of_lt ha_pos)).symm
          _ ≤ Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      have hsq : Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 2 = q 0 ^ 2 + q 1 ^ 2 + a ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hlap_le : (q 0 ^ 2 + q 1 ^ 2 + 2 * a ^ 2) /
            (4 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + a ^ 2) ^ 3) ≤ 1 / (2 * a) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hsq, hs_ge, hs_pos, sq_nonneg (q 0), sq_nonneg (q 1)]
      exact pow_le_pow_left₀ (by positivity) hlap_le p
    have hsub12 : cylinderBall L 1 ⊆ cylinderBall L 2 := by
      intro q hq
      exact ⟨hq.1, by linarith [hq.2]⟩
    have hvol_lt : volume (cylinderBall L 1) < ⊤ := by
      calc volume (cylinderBall L 1)
          ≤ volume (cylinderBall L 2) := measure_mono hsub12
        _ ≤ ENNReal.ofReal (64 * L) := OMA.P_mo_462340.volume_cylinderBall_two_le hL_pos
        _ < ⊤ := ENNReal.ofReal_lt_top
    calc
      ∫⁻ q in cylinderBall L 1,
          ENNReal.ofReal (laplacian (gradientLength (potential a)) q ^ p)
          ≤ ∫⁻ _ in cylinderBall L 1, ENNReal.ofReal ((1 / (2 * a)) ^ p) :=
        lintegral_mono hupper
      _ = ENNReal.ofReal ((1 / (2 * a)) ^ p) * volume (cylinderBall L 1) :=
        setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt
