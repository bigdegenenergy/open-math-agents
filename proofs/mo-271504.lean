import OMAStatements.S_mo_271504
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_271504
open scoped Matrix

namespace OMA.P_mo_271504

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

noncomputable def forward (A : Mat ℝ) : Mat ℂ :=
  let a : ℂ := ⟨(A 0 0 + A 1 1) / 2, (A 1 0 - A 0 1) / 2⟩
  let b : ℂ := ⟨(A 0 0 - A 1 1) / 2, (A 1 0 + A 0 1) / 2⟩
  !![a, b; star b, star a]

def backward (B : Mat ℂ) : Mat ℝ :=
  !![(B 0 0).re + (B 0 1).re, (B 0 1).im - (B 0 0).im;
     (B 0 1).im + (B 0 0).im, (B 0 0).re - (B 0 1).re]

theorem forward_det (A : Mat ℝ) : (forward A).det = (A.det : ℂ) := by
  apply Complex.ext <;>
    simp [forward, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.star_def] <;> ring

theorem forward_mul (A C : Mat ℝ) : forward (A * C) = forward A * forward C := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [forward, Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring

theorem backward_forward (A : Mat ℝ) : backward (forward A) = A := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [forward, backward] <;> ring

theorem forward_backward (B : Mat ℂ)
    (hc : B 1 0 = star (B 0 1)) (hd : B 1 1 = star (B 0 0)) :
    forward (backward B) = B := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [forward, backward, hc, hd, Complex.star_def] <;> ring

theorem form_sq : hermForm * hermForm = (1 : Mat ℂ) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hermForm, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem form_condition (B : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    B ∈ SU11 ↔ hermForm * B.1ᴴ * hermForm = B.1.adjugate := by
  change B.1ᴴ * hermForm * B.1 = hermForm ↔
    hermForm * B.1ᴴ * hermForm = B.1.adjugate
  have hi : B.1 * B.1.adjugate = 1 := by
    rw [Matrix.mul_adjugate, B.2, one_smul]
  have hj : B.1.adjugate * B.1 = 1 := by
    rw [Matrix.adjugate_mul, B.2, one_smul]
  constructor
  · intro h
    calc
      hermForm * B.1ᴴ * hermForm =
          hermForm * (B.1ᴴ * hermForm * B.1) * B.1.adjugate := by
            simp only [Matrix.mul_assoc, hi, Matrix.mul_one]
      _ = B.1.adjugate := by rw [h, form_sq, Matrix.one_mul]
  · intro h
    have hh := congrArg (fun M : Mat ℂ => hermForm * (M * B.1)) h
    simpa only [← Matrix.mul_assoc, form_sq, Matrix.one_mul,
      show hermForm * B.1.adjugate * B.1 = hermForm by
        rw [Matrix.mul_assoc, hj, Matrix.mul_one]] using hh

theorem conjugate_form (B : Mat ℂ) :
    hermForm * Bᴴ * hermForm =
      !![star (B 0 0), -star (B 1 0); -star (B 0 1), star (B 1 1)] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hermForm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

theorem membership (B : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    B ∈ SU11 ↔ B.1 1 0 = star (B.1 0 1) ∧ B.1 1 1 = star (B.1 0 0) := by
  rw [form_condition, conjugate_form, Matrix.adjugate_fin_two]
  constructor
  · intro h
    exact ⟨by simpa using (congrArg (fun M : Mat ℂ => M 1 0) h).symm,
      by simpa using (congrArg (fun M : Mat ℂ => M 0 0) h).symm⟩
  · rintro ⟨hc, hd⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hc, hd]

noncomputable def toSU (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : SU11 := by
  let B : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨forward A.1, by rw [forward_det, A.2, Complex.ofReal_one]⟩
  exact ⟨B, (membership B).2 ⟨rfl, rfl⟩⟩

theorem toSU_bijective : Function.Bijective toSU := by
  constructor
  · intro A C h
    apply Subtype.ext
    have hh := congrArg (fun B : SU11 => backward B.1.1) h
    change backward (forward A.1) = backward (forward C.1) at hh
    simpa only [backward_forward] using hh
  · intro B
    obtain ⟨hc, hd⟩ := (membership B.1).1 B.2
    have h := forward_backward B.1.1 hc hd
    have hdet := congrArg Matrix.det h
    rw [forward_det, B.1.2] at hdet
    have hr := congrArg Complex.re hdet
    have hdReal : (backward B.1.1).det = 1 := by simpa using hr
    refine ⟨⟨backward B.1.1, hdReal⟩, Subtype.ext (Subtype.ext ?_)⟩
    exact h

end OMA.P_mo_271504

theorem OMA.solution : type_of% @OMA.S_mo_271504.main := by
  open OMA.P_mo_271504 in
  exact ⟨MulEquiv.ofBijective
    ({ toFun := toSU
       map_mul' := fun A B => Subtype.ext (Subtype.ext (forward_mul A.1 B.1)) } :
      Matrix.SpecialLinearGroup (Fin 2) ℝ →ₙ* SU11) toSU_bijective⟩
