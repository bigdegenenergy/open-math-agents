import OMAStatements.S_mo_43280
import Mathlib

open OMA.S_mo_43280
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_43280.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S M _ _ _ _ ρ ι _ s e he ho hs
    have hsum : ∑ i ∈ s, ρ (e i) = 1 := by
      rw [← map_sum, hs, map_one]
    refine ⟨?_, ?_, hsum, ?_⟩
    · intro i hi
      rw [← map_mul, he i hi]
    · intro i hi j hj hij
      rw [← map_mul, ho i hi j hj hij, map_zero]
    · intro m
      rw [← Finset.sum_smul, hsum, one_smul]
  · intro H _ β B hB P hsame hdiff hcomm i v
    classical
    let x : ∀ k, H k := fun k => if h : i = k then h ▸ v else 0
    have hx : x i = v := by simp [x]
    calc
      β i v = β i (P i x i) := by rw [hsame, hx]
      _ = B (P i x) (i + 1) := (hB (P i x) i).symm
      _ = P i (B x) (i + 1) := by rw [hcomm]
      _ = 0 := hdiff i (i + 1) (B x) (by omega)
  · intro R _ deg heven
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨k, hk⟩ := heven e
      omega
    · intro x hx
      rw [hx]
      norm_num
  · intro a b p ha hb
    simpa [ha, hb] using Polynomial.sub_dvd_eval_sub a b p
  · rintro ⟨p, hp₂, hp₄⟩
    have h := Polynomial.sub_dvd_eval_sub 2 4 p
    rw [hp₂, hp₄] at h
    norm_num at h
  · refine ⟨C (1 / 3 : ℚ) * (X - C 2) * (X - C 4),
      C (-1 / 2 : ℚ) * (X - C 1) * (X - C 4),
      C (1 / 6 : ℚ) * (X - C 1) * (X - C 2), ?_, ?_⟩
    · have h₂ : C (1 / 3 : ℚ) = C (1 / 6 : ℚ) * 2 := by
        rw [← C_ofNat 2, ← C_mul]
        norm_num
      have h₃ : C (-1 / 2 : ℚ) = -(C (1 / 6 : ℚ) * 3) := by
        rw [← C_ofNat 3, ← C_mul, ← map_neg]
        norm_num
      rw [h₂, h₃]
      simp only [map_one, C_ofNat]
      calc
        _ = C (1 / 6 : ℚ) * 6 := by ring
        _ = 1 := by
          rw [← C_ofNat 6, ← C_mul]
          norm_num
    · norm_num
