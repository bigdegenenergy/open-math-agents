import OMAStatements.S_mo_267016
import Mathlib

open OMA.S_mo_267016
open scoped BigOperators

namespace OMA.P_mo_267016

lemma range_sum (k : Nat) (f : Nat → Rat) :
    sumRange k f = ∑ i ∈ Finset.range (k + 1), f i := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange, Finset.sum_range_succ, ih]

lemma fin_sum (n : Nat) (f : Fin n → Rat) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma leading (f : FPS) (hf : f 0 = 0) (m : Nat) :
    (∀ k < m, fpsPow f m k = 0) ∧ fpsPow f m m = f 1 ^ m := by
  induction m with
  | zero => exact ⟨fun k hk => (Nat.not_lt_zero k hk).elim, by simp [fpsPow]⟩
  | succ m ih =>
    constructor
    · intro k hk
      simp only [fpsPow, fpsMul, range_sum]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases h : i = 0
      · simp [h, hf]
      · have hi' := Finset.mem_range.mp hi
        rw [ih.1 (k-i) (by omega), mul_zero]
    · simp only [fpsPow, fpsMul, range_sum]
      rw [Finset.sum_eq_single 1]
      · rw [show m + 1 - 1 = m by omega, ih.2, pow_succ']
      · intro i hi hi1
        by_cases h : i = 0
        · simp [h, hf]
        · have hi' := Finset.mem_range.mp hi
          rw [ih.1 (m+1-i) (by omega), mul_zero]
      · simp

lemma spanZeroCoord {n : Nat} {S : (Fin n → Rat) → Prop} {u : Fin n → Rat}
    (i : Fin n) (hs : ∀ v, S v → v i = 0) (hu : InSpan S u) : u i = 0 := by
  obtain ⟨k, c, vs, hv, he⟩ := hu
  simpa [fin_sum, fun j => hs (vs j) (hv j)] using he i

def line (a : Rat) : FPS := fun k => if k = 1 then a else 0

@[simp] lemma line_zero : line 0 = fun _ => 0 := by funext k; simp [line]

@[simp] lemma mul_series_zero (f : FPS) (k : Nat) : fpsMul f (fun _ => 0) k = 0 := by
  simp [fpsMul, range_sum]

lemma lineProduct (a b : Rat) (k : Nat) :
    fpsMul (line a) (line b) k = if k = 2 then a * b else 0 := by
  cases k with
  | zero => simp [fpsMul, sumRange, line]
  | succ k =>
    rw [fpsMul, range_sum, Finset.sum_eq_single 1]
    · simp [line, show k + 1 - 1 = 1 ↔ k + 1 = 2 by omega]
    · intro i _ hi
      simp [line, hi]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim

lemma cusp (x y : FPS) (hx : x 0 = 0) (hy : y 0 = 0)
    (h : ∀ k, fpsMul y y k = fpsMul x (fpsMul x x) k) : x 1 = 0 ∧ y 1 = 0 := by
  have h2 := h 2
  norm_num [fpsMul, sumRange, hx, hy] at h2
  have h3 := h 3
  norm_num [fpsMul, sumRange, hx, hy, h2] at h3
  exact ⟨h3, h2⟩

lemma smoothLine {n : Nat} (v : Fin n → Rat) (hv : ∃ i, v i ≠ 0) :
    IsSmoothArcAtOrigin (fun i => line (v i)) := by
  simpa [IsSmoothArcAtOrigin, line] using hv

lemma quadricLine (v : Fin 3 → Rat) (hv : ∃ i, v i ≠ 0)
    (he : v 0 * v 1 = v 2 * v 2) :
    ∃ γ : Arc 3, IsSmoothArcAtOrigin γ ∧ onQuadricCone γ ∧ arcTangent γ = v := by
  refine ⟨fun i => line (v i), smoothLine v hv, ?_, ?_⟩
  · intro k
    simp [lineProduct, he]
  · funext i
    simp [arcTangent, line]

lemma whitneyLine (v : Fin 3 → Rat) (hv : ∃ i, v i ≠ 0)
    (h0 : v 0 = 0) (h12 : v 1 = 0 ∨ v 2 = 0) :
    ∃ γ : Arc 3, IsSmoothArcAtOrigin γ ∧ onWhitney γ ∧ arcTangent γ = v := by
  refine ⟨fun i => line (v i), smoothLine v hv, ?_, ?_⟩
  · intro k
    rcases h12 with h1 | h2
    · have hz : fpsMul (line (v 1)) (line (v 1)) = fun _ => 0 := by
        funext j
        simp [lineProduct, h1]
      change fpsMul (line (v 0)) (line (v 0)) k =
        fpsMul (fpsMul (line (v 1)) (line (v 1))) (line (v 2)) k
      rw [hz]
      simp [h0, fpsMul, range_sum]
    · simp [h0, h2]
  · funext i
    simp [arcTangent, line]

end OMA.P_mo_267016

open OMA.P_mo_267016

theorem OMA.solution : type_of% @OMA.S_mo_267016.main := by
  have lead (n m : Nat) (a : Fin n → Rat) (γ : Arc n) (h : ∀ i, γ i 0 = 0) :
      (∀ k < m, fpsPow (fpsLin a γ) m k = 0) ∧
      fpsPow (fpsLin a γ) m m = linEval a (arcTangent γ) ^ m :=
    leading _ (by simp [fpsLin, linEval, fin_sum, h]) m
  refine ⟨⟨lead, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n m hm a r ha hr hspan
    obtain ⟨i, hi⟩ := ha
    obtain ⟨k, c, vs, hv, he⟩ := hspan
    have hz (j : Fin k) : linEval a (vs j) = 0 := by
      obtain ⟨γ, hs, hγ, heq⟩ := hv j
      rw [← heq]
      have hp := hγ m
      rw [fpsAdd, (lead n m a γ hs.1).2, hr γ m hs.1 le_rfl, add_zero] at hp
      exact (pow_eq_zero_iff (by omega)).mp hp
    simp only [linEval, fin_sum] at hz
    have hsum : ∑ i, a i * a i = 0 := calc
      _ = ∑ i, ∑ j, c j * (a i * vs j i) := by
        apply Finset.sum_congr rfl
        intro l _
        conv_lhs => rw [show a l * a l = a l * sumFin k (fun j => c j * vs j l) by
          exact congrArg (a l * ·) (he l)]
        simp only [fin_sum, Finset.mul_sum, mul_left_comm (a l)]
      _ = ∑ j, c j * (∑ i, a i * vs j i) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = 0 := by simp [hz]
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (a j))).mp
      hsum i (Finset.mem_univ i)
    exact hi ((mul_eq_zero.mp hs).elim id id)
  · intro d a r hr v
    by_cases hv : ∃ i, v i ≠ 0
    · let γ : Arc (d + 1) := fun i k => if h : i.val < d then line (v ⟨i.val, h⟩) k
        else fpsAdd (fpsLin a (fun j => line (v j))) (r v) k
      refine ⟨1, fun _ => 1, fun _ => arcTangent γ, fun _ => ⟨γ, v, ⟨?_, ?_⟩, ?_, rfl⟩, ?_⟩
      · intro i
        simp [γ, line, fpsAdd, fpsLin, linEval, fin_sum, (hr v).1]
      · obtain ⟨i, hi⟩ := hv
        exact ⟨⟨i.val, by omega⟩, by simpa [γ, i.isLt, line] using hi⟩
      · intro k
        simp [γ, show ¬ d < d by omega, Fin.isLt]
      · intro i
        simp [fin_sum, arcTangent, γ, line, fpsAdd, fpsLin, (hr v).2]
    · push_neg at hv
      refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
      intro i
      simp [sumFin, hv, linEval, fin_sum]
  · intro u
    refine ⟨3, ![u 0 - u 2, u 1 - u 2, u 2], ![![1,0,0], ![0,1,0], ![1,1,1]], ?_, ?_⟩
    · intro j
      fin_cases j
      · exact quadricLine ![1,0,0] ⟨0, by decide⟩ (by change (1 : Rat) * 0 = 0 * 0; norm_num)
      · exact quadricLine ![0,1,0] ⟨1, by decide⟩ (by change (0 : Rat) * 1 = 0 * 0; norm_num)
      · exact quadricLine ![1,1,1] ⟨0, by decide⟩ (by change (1 : Rat) * 1 = 1 * 1; norm_num)
    · intro i
      fin_cases i <;> simp [fin_sum, Fin.sum_univ_succ]
  · rintro ⟨γ, hs, hc⟩
    obtain ⟨hx, hy⟩ := cusp _ _ (hs.1 0) (hs.1 1) hc
    obtain ⟨i, hi⟩ := hs.2
    fin_cases i
    · exact hi hx
    · exact hi hy
  · refine ⟨fun i => line (![0,0,1] i), smoothLine _ ⟨2, by decide⟩, ?_, ?_⟩
    · intro k
      simp [lineProduct, fpsMul, range_sum]
    · norm_num [arcTangent, line] <;> decide
  · intro γ hs hc
    exact cusp _ _ (hs.1 0) (hs.1 1) hc
  · intro h
    have hz := spanZeroCoord 0 (fun v ⟨γ, hs, hc, he⟩ =>
      he ▸ (cusp _ _ (hs.1 0) (hs.1 1) hc).1) h
    norm_num at hz
  · intro u
    constructor
    · apply spanZeroCoord 0
      rintro v ⟨γ, hs, hc, rfl⟩
      have h2 := hc 2
      have h0 := hs.1 0
      have h1 := hs.1 1
      have hz := hs.1 2
      norm_num [fpsMul, sumRange, h0, h1, hz] at h2
      exact h2
    · intro hu
      refine ⟨2, ![u 1, u 2], ![![0,1,0], ![0,0,1]], ?_, ?_⟩
      · intro j
        fin_cases j
        · exact whitneyLine ![0,1,0] ⟨1, by decide⟩ (by decide) (Or.inr (by decide))
        · exact whitneyLine ![0,0,1] ⟨2, by decide⟩ (by decide) (Or.inl (by decide))
      · intro i
        fin_cases i <;> simp [fin_sum, Fin.sum_univ_succ, hu]
