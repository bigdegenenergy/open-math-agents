import OMAStatements.S_mo_331881
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_331881

theorem OMA.solution : type_of% @OMA.S_mo_331881.main := by
  intro A L _ _ _ act bracket _ hsub hmul hsmul hdiag hskew hleib hanchor hjac ω f
  have skew (V W : L) : d1 act bracket ω V W = -d1 act bracket ω W V := by
    unfold d1
    rw [hskew V W, map_neg]
    ring
  have smul_right (g : A) (V W : L) :
      d1 act bracket ω V (g • W) = g * d1 act bracket ω V W := by
    unfold d1
    simp only [hleib, map_add, map_smul, smul_eq_mul, hmul, hsmul]
    ring
  refine ⟨?_, skew, smul_right, ?_, ?_, ?_⟩
  · intro V
    simp [d1, hdiag]
  · intro g V W
    rw [skew (g • V) W, smul_right, skew W V]
    ring
  · intro V W
    rw [hanchor, sub_self]
  · intro U V W
    have hj := hjac U V W
    have huw : bracket W U = -bracket U W := hskew W U
    have hneg : bracket V (-bracket U W) = -bracket V (bracket U W) := by
      have heq := hleib V (-1 : A) (bracket U W)
      have hone : act V 1 = 0 := by
        have h := hmul V 1 1
        simp only [one_mul, mul_one] at h
        linear_combination -h
      have hmone : act V (-1) = 0 := by
        have hz : act V 0 = 0 := by simpa using hsub V (1 : A) 1
        simpa [hz, hone] using hsub V (0 : A) 1
      simpa [hmone] using heq
    rw [huw, hneg] at hj
    have hj' := congrArg (fun x : L => ω x) hj
    simp only [map_add, map_neg, map_zero] at hj'
    unfold d2 d1
    simp only [hsub, hanchor]
    rw [hskew (bracket U V) W, hskew (bracket U W) V, hskew (bracket V W) U]
    simp only [map_neg]
    linear_combination -hj'
