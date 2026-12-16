import OMAStatements.S_mo_304781
import Mathlib.Tactic

open OMA.S_mo_304781

theorem OMA.solution : type_of% @OMA.S_mo_304781.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ L ha hb hc
    simp only [frickePoly, lambdaToTrace]
    field_simp
    ring
  · intro L ha hb hc
    simp only [lambdaToTrace]
    refine ⟨?_, ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (L.b - L.c), mul_pos ha ha]
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (L.c - L.a), mul_pos hb hb]
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (L.a - L.b), mul_pos hc hc]
  · intro F _ L ha hb hc hB hs
    obtain ⟨a, b, c⟩ := L
    simp only at ha hb hc hB hs
    have hyz : (a * a + b * b + c * c) / (c * a) * ((a * a + b * b + c * c) / (c * a)) +
        (a * a + b * b + c * c) / (a * b) * ((a * a + b * b + c * c) / (a * b)) ≠ 0 := by
      have : (a * a + b * b + c * c) / (c * a) * ((a * a + b * b + c * c) / (c * a)) +
        (a * a + b * b + c * c) / (a * b) * ((a * a + b * b + c * c) / (a * b)) =
          (a * a + b * b + c * c) ^ 2 * (b * b + c * c) / (a ^ 2 * b ^ 2 * c ^ 2) := by
        field_simp
        try ring
      rw [this]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hs) hB) (by positivity)
    have hx : (a * a + b * b + c * c) / (b * c) ≠ 0 := div_ne_zero hs (mul_ne_zero hb hc)
    have hB2 : b ^ 2 + c ^ 2 ≠ 0 := by rw [pow_two, pow_two]; exact hB
    have hs2 : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by rw [pow_two, pow_two, pow_two]; exact hs
    simp only [lambdaToTrace, mutateT1, mutateA1, TraceTriple.mk.injEq, LambdaTriple.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, trivial, trivial⟩, ⟨?_, trivial, trivial⟩⟩
    · field_simp
      try ring
    · field_simp
      try ring
    · field_simp
      try ring
    · field_simp
    · field_simp
      try ring
    · exact div_div_cancel₀ hB
    · exact div_div_cancel₀ hyz
  · intro F _ L ha hb hc
    obtain ⟨a, b, c⟩ := L
    simp only at ha hb hc
    simp only [shearFromLambda, lambdaToTrace]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      try ring
    · field_simp
      try ring
    · field_simp
      try ring
  · intro F _ T hT
    obtain ⟨x, y, z⟩ := T
    simp only [frickePoly] at hT
    simp only [frickePoly, dehnTwist1, TraceTriple.mk.injEq]
    refine ⟨?_, fun hy => ⟨trivial, trivial, ?_⟩⟩
    · linear_combination hT
    · field_simp
      linear_combination -hT
  · intro F _ L ha hb hB
    obtain ⟨a, b, c⟩ := L
    simp only at ha hb hB
    have hB2 : b ^ 2 + c ^ 2 ≠ 0 := by rw [pow_two, pow_two]; exact hB
    simp only [mutateA1, mutateA2]
    field_simp
    ring
