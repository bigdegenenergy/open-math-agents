import OMAStatements.S_mo_466032

open OMA.S_mo_466032

namespace OMA.P_mo_466032

private theorem c2_cases (a : G) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem c2_double : (1 : G) + 1 = 0 := by decide

private theorem halfPeriod_add_self : halfPeriod + halfPeriod = 0 := by
  rw [halfPeriod, ← AddCircle.coe_add]
  convert AddCircle.coe_period (1 : ℝ) using 2
  norm_num

private theorem halfPeriod_ne_zero : halfPeriod ≠ 0 := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have h : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  intro he
  have hx := (AddCircle.coe_eq_zero_iff_of_mem_Ico h).mp he
  norm_num at hx

private theorem twoTorsion (a : Coeff) (ha : a + a = 0) : a = 0 ∨ a = halfPeriod := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) a
  rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at ha
  obtain ⟨n, hn⟩ := ha
  have he : (n : ℝ) = x + x := by simpa [zsmul_eq_mul] using hn
  have hlo : (0 : ℝ) ≤ n := by linarith [hx.1]
  have hhi : (n : ℝ) < 2 := by linarith [hx.2]
  have hnlo : 0 ≤ n := by exact_mod_cast hlo
  have hnhi : n < 2 := by exact_mod_cast hhi
  have hc : n = 0 ∨ n = 1 := by omega
  rcases hc with rfl | rfl
  · have h : x = 0 := by push_cast at he; linarith
    subst x
    exact Or.inl (AddCircle.coe_zero 1)
  · have h : x = 1 / 2 := by push_cast at he; linarith
    subst x
    exact Or.inr rfl

private theorem generator_cocycle : IsThreeCocycle generator := by
  intro a b c d
  rcases c2_cases a with rfl | rfl <;>
    rcases c2_cases b with rfl | rfl <;>
    rcases c2_cases c with rfl | rfl <;>
    rcases c2_cases d with rfl | rfl <;>
    simp [generator, c2_double, halfPeriod_add_self]

private theorem generator_not_boundary :
    ¬ ∃ f : G → G → Coeff, BorelTwo f ∧ ∀ a b c, generator a b c = deltaTwo f a b c := by
  rintro ⟨f, _, hf⟩
  have h01 : f 0 1 = f 0 0 := by
    apply sub_eq_zero.mp
    simpa [generator, deltaTwo] using (hf 0 0 1).symm
  have h10 : f 0 0 = f 1 0 := by
    apply sub_eq_zero.mp
    simpa [generator, deltaTwo] using (hf 1 0 0).symm
  apply halfPeriod_ne_zero
  simpa [generator, deltaTwo, c2_double, h01, h10] using hf 1 1 1

private theorem generator_spans (w : G → G → G → Coeff) (hw : IsThreeCocycle w) :
    ∃ (n : ℤ) (f : G → G → Coeff), BorelTwo f ∧
      ∀ a b c, w a b c = n • generator a b c + deltaTwo f a b c := by
  have h000 : w 0 0 0 = 0 := by simpa using hw 0 0 0 0
  have h010 : w 0 1 0 = 0 := by simpa using hw 0 0 1 0
  have h011 : w 0 1 1 = -w 0 0 1 := by
    apply sub_eq_zero.mp
    convert hw 0 0 1 1 using 1
    simp only [zero_add, c2_double, h000]
    abel
  have h110 : w 1 1 0 = -w 1 0 0 := by
    apply sub_eq_zero.mp
    convert hw 1 1 0 0 using 1
    simp only [add_zero, c2_double, h000]
    abel
  have h101 : w 1 0 1 = w 0 0 1 + w 1 0 0 := by
    apply sub_eq_zero.mp
    convert congrArg Neg.neg (hw 1 0 0 1) using 1
    · simp only [zero_add, add_zero]
      abel
    · exact neg_zero.symm
  let r := w 1 1 1 + w 0 0 1 + w 1 0 0
  have hr : r + r = 0 := by
    convert hw 1 1 1 1 using 1
    simp only [r, c2_double, h011, h110, h101]
    abel
  have hmultiple : ∃ n : ℤ, r = n • halfPeriod := by
    rcases twoTorsion r hr with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  obtain ⟨n, hn⟩ := hmultiple
  let f (a b : G) : Coeff :=
    if a = 0 then (if b = 0 then 0 else w 0 0 1)
    else (if b = 0 then -w 1 0 0 else 0)
  refine ⟨n, f, measurable_of_countable _, ?_⟩
  intro a b c
  rcases c2_cases a with rfl | rfl <;>
    rcases c2_cases b with rfl | rfl <;>
    rcases c2_cases c with rfl | rfl <;>
    simp [generator, deltaTwo, f, c2_double, h000, h010, h011, h110, h101, ← hn, r] <;>
    abel

end OMA.P_mo_466032

theorem OMA.solution : type_of% @OMA.S_mo_466032.main := by
  open OMA.P_mo_466032 in
  exact ⟨measurable_of_countable _, generator_cocycle, generator_not_boundary,
    fun w _ hw => generator_spans w hw⟩
