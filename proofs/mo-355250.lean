import OMAStatements.S_mo_355250

open OMA.S_mo_355250

namespace OMA.P_mo_355250

def A := ℚ × ℚ × ℚ × ℚ

def mk (a b c d : ℚ) : A := (a,b,c,d)
def p (x : A) : ℚ := (show ℚ × ℚ × ℚ × ℚ from x).1
def q (x : A) : ℚ := (show ℚ × ℚ × ℚ × ℚ from x).2.1
def r (x : A) : ℚ := (show ℚ × ℚ × ℚ × ℚ from x).2.2.1
def s (x : A) : ℚ := (show ℚ × ℚ × ℚ × ℚ from x).2.2.2

theorem eq4 {x y : A} (h₀ : p x = p y) (h₁ : q x = q y)
    (h₂ : r x = r y) (h₃ : s x = s y) : x = y :=
  Prod.ext h₀ (Prod.ext h₁ (Prod.ext h₂ h₃))

instance : AddCommGroup A := inferInstanceAs (AddCommGroup (ℚ × ℚ × ℚ × ℚ))
instance : Module ℚ A := inferInstanceAs (Module ℚ (ℚ × ℚ × ℚ × ℚ))

def times (x y : A) : A :=
  mk (p x * p y) (p x * q y + q x * p y)
    (p x * r y + r x * p y) (p x * s y + q x * r y + 2 * r x * q y + s x * p y)

@[simp] theorem p_mk (a b c d : ℚ) : p (mk a b c d) = a := rfl
@[simp] theorem q_mk (a b c d : ℚ) : q (mk a b c d) = b := rfl
@[simp] theorem r_mk (a b c d : ℚ) : r (mk a b c d) = c := rfl
@[simp] theorem s_mk (a b c d : ℚ) : s (mk a b c d) = d := rfl

@[simp] theorem p_add (x y : A) : p (x+y) = p x+p y := rfl
@[simp] theorem q_add (x y : A) : q (x+y) = q x+q y := rfl
@[simp] theorem r_add (x y : A) : r (x+y) = r x+r y := rfl
@[simp] theorem s_add (x y : A) : s (x+y) = s x+s y := rfl
@[simp] theorem p_zero : p (0 : A) = 0 := rfl
@[simp] theorem q_zero : q (0 : A) = 0 := rfl
@[simp] theorem r_zero : r (0 : A) = 0 := rfl
@[simp] theorem s_zero : s (0 : A) = 0 := rfl
@[simp] theorem p_smul (a : ℚ) (x : A) : p (a • x) = a * p x := rfl
@[simp] theorem q_smul (a : ℚ) (x : A) : q (a • x) = a * q x := rfl
@[simp] theorem r_smul (a : ℚ) (x : A) : r (a • x) = a * r x := rfl
@[simp] theorem s_smul (a : ℚ) (x : A) : s (a • x) = a * s x := rfl

instance : Ring A where
  mul := times
  one := mk 1 0 0 0
  mul_assoc x y z := by
    change times (times x y) z = times x (times y z)
    apply eq4 <;> simp [times] <;> ring
  one_mul x := by
    change times (mk 1 0 0 0) x = x
    apply eq4 <;> simp [times]
  mul_one x := by
    change times x (mk 1 0 0 0) = x
    apply eq4 <;> simp [times]
  left_distrib x y z := by
    change times x (y+z) = times x y + times x z
    apply eq4 <;> simp [times] <;> ring
  right_distrib x y z := by
    change times (x+y) z = times x z + times y z
    apply eq4 <;> simp [times] <;> ring
  zero_mul x := by
    change times 0 x = 0
    apply eq4 <;> simp [times]
  mul_zero x := by
    change times x 0 = 0
    apply eq4 <;> simp [times]

instance : Algebra ℚ A := Algebra.ofModule (by
  intro a x y
  change times (a • x) y = a • times x y
  apply eq4 <;> simp [times] <;> ring) (by
  intro a x y
  change times x (a • y) = a • times x y
  apply eq4 <;> simp [times] <;> ring)

instance : Module.Finite ℚ A :=
  inferInstanceAs (Module.Finite ℚ (ℚ × ℚ × ℚ × ℚ))

instance : Nontrivial A := inferInstanceAs (Nontrivial (ℚ × ℚ × ℚ × ℚ))

theorem unit_of_p (x : A) (h : p x ≠ 0) : IsUnit x := by
  apply isUnit_iff_exists.mpr
  let y := mk (1 / p x) (-q x / p x^2) (-r x / p x^2)
    (3 * q x * r x / p x^3 - s x / p x^2)
  refine ⟨y, ?_, ?_⟩
  · change times x y = mk 1 0 0 0
    apply eq4 <;> simp [times, y] <;> field_simp <;> ring
  · change times y x = mk 1 0 0 0
    apply eq4 <;> simp [times, y] <;> field_simp <;> ring

theorem localA : IsLocalRing A := by
  constructor
  intro x y h
  have H := congrArg p h
  change p x + p y = 1 at H
  by_cases hx : p x = 0
  · right
    apply unit_of_p
    rw [hx, zero_add] at H
    rw [H]
    norm_num
  · exact Or.inl (unit_of_p x hx)

def trace : A →ₗ[ℚ] ℚ where
  toFun := s
  map_add' := s_add
  map_smul' := s_smul

theorem kernel_ideal (I : Submodule Aᵐᵒᵖ A)
    (h : ∀ x ∈ I, trace x = 0) : I = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have H₀ := h x hx
  have H₁ := h _ (I.smul_mem (MulOpposite.op (mk 0 0 0 1)) hx)
  have H₂ := h _ (I.smul_mem (MulOpposite.op (mk 0 0 1 0)) hx)
  have H₃ := h _ (I.smul_mem (MulOpposite.op (mk 0 1 0 0)) hx)
  change s x = 0 at H₀
  change s (times x (mk 0 0 0 1)) = 0 at H₁
  change s (times x (mk 0 0 1 0)) = 0 at H₂
  change s (times x (mk 0 1 0 0)) = 0 at H₃
  simp [times] at H₁ H₂ H₃
  rw [Submodule.mem_bot]
  apply eq4
  · simpa using H₁
  · simpa using H₂
  · simp; linarith
  · simpa using H₀

end OMA.P_mo_355250

open OMA.P_mo_355250

theorem OMA.solution : type_of% @OMA.S_mo_355250.main := by
  refine ⟨A, inferInstance, inferInstance, inferInstance, trace, localA, kernel_ideal,
    mk 0 1 1 0, mk 0 (-1) 2 0, ?_, ?_⟩
  · change s (times (mk 0 1 1 0) (mk 0 (-1) 2 0)) = 0
    norm_num [times]
  · change s (times (mk 0 (-1) 2 0) (mk 0 1 1 0)) ≠ 0
    norm_num [times]
