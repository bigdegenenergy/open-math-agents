import OMAStatements.S_mo_471304
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

open OMA.S_mo_471304
open scoped Matrix BigOperators

namespace OMA.P_mo_471304

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

noncomputable def centered {r : ℕ} (A : Mat r) : Mat r :=
  A - (A.trace / (r : ℂ)) • (1 : Mat r)

lemma centered_mul_trace {r : ℕ} (hr : (r : ℂ) ≠ 0) (A B : Mat r) :
    (r : ℂ) * (centered A * centered B).trace =
      (r : ℂ) * (A * B).trace - A.trace * B.trace := by
  simp only [centered, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    mul_one, one_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

lemma centered_adj {r : ℕ} (A : Mat r) :
    centered Aᴴ = (centered A)ᴴ := by
  simp only [centered, Matrix.trace_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_div₀, star_natCast]

def entrySum {r : ℕ} (A : Mat r) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

lemma entrySum_nonneg {r : ℕ} (A : Mat r) : 0 ≤ entrySum A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j)

lemma entrySum_zero {r : ℕ} (A : Mat r) : entrySum A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    apply Complex.normSq_eq_zero.mp
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg fun l _ => Complex.normSq_nonneg (A k l))).mp h
      i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => Complex.normSq_nonneg (A i l))).mp hi
      j (Finset.mem_univ j)
  · rintro rfl
    simp [entrySum]

lemma adj_trace {r : ℕ} (A : Mat r) : (A * Aᴴ).trace = (entrySum A : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    entrySum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Complex.mul_conj (A i j)

lemma flat_iff_comm {r : ℕ} (hr : (r : ℂ) ≠ 0) (A : Mat r) :
    A = (A.trace / (r : ℂ)) • (1 : Mat r) ↔ ∀ X : Mat r, A * X - X * A = 0 := by
  constructor
  · intro h X
    conv_lhs => rw [h]
    simp
  · intro h
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
      (fun i j => (sub_eq_zero.mp (h (Matrix.single i j 1))).symm)
    have hA : A = c • (1 : Mat r) := by
      rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [hA]
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      mul_div_cancel_right₀ _ hr]

end OMA.P_mo_471304

open OMA.P_mo_471304

theorem OMA.solution : type_of% @OMA.S_mo_471304.main := by
  intro r n hr R hAdj lam hEinstein
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let S : Mat r := ∑ a : Fin n, R a a
  have hS : S = (lam : ℂ) • (1 : Mat r) := hEinstein
  have hdiag : ((r : ℂ) * ∑ a : Fin n, ∑ b : Fin n, (R a a * R b b).trace) -
      (∑ a : Fin n, ∑ b : Fin n, (R a a).trace * (R b b).trace) = 0 := by
    have hmul : (S * S).trace = ∑ a : Fin n, ∑ b : Fin n, (R a a * R b b).trace := by
      dsimp [S]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
      rw [Finset.sum_comm]
    have htrace : S.trace * S.trace = ∑ a : Fin n, ∑ b : Fin n,
        (R a a).trace * (R b b).trace := by
      simp only [S, Matrix.trace_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [← hmul, ← htrace, hS]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    ring
  let f : Fin n → Fin n → ℝ := fun a b => entrySum (centered (R a b))
  let total : ℝ := ∑ a : Fin n, ∑ b : Fin n, f a b
  have hf : ∀ a b, 0 ≤ f a b := fun a b => entrySum_nonneg _
  have hterm (a b : Fin n) :
      (r : ℂ) * (R a b * R b a).trace - (R a b).trace * (R b a).trace =
        (r : ℂ) * (f a b : ℂ) := by
    rw [← centered_mul_trace hrC, hAdj a b, centered_adj, adj_trace]
  have hformula : lubkeIntegrand R = ((-(r : ℝ) * total : ℝ) : ℂ) := by
    unfold lubkeIntegrand
    rw [hdiag, zero_sub]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, hterm]
    simp only [total, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast,
      Complex.ofReal_sum, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
  refine ⟨⟨by simp [hformula], ?_⟩, ?_, ?_⟩
  · simpa only [hformula, Complex.ofReal_re] using
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrR.le)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hf a b) :
          -(r : ℝ) * total ≤ 0)
  · have hsum : total = 0 ↔ ∀ a b, f a b = 0 := by
      simp only [total, Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => Finset.sum_nonneg fun b _ => hf a b),
        Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hf _ b), Finset.mem_univ, true_implies]
    rw [hformula, ← Complex.ofReal_zero, Complex.ofReal_inj,
      mul_eq_zero, neg_eq_zero, or_iff_right hrR.ne', hsum]
    simp only [f, entrySum_zero, centered, sub_eq_zero]
  · exact ⟨fun h a b => (flat_iff_comm hrC _).mp (h a b),
      fun h a b => (flat_iff_comm hrC _).mpr (h a b)⟩
