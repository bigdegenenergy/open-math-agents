import OMAStatements.S_mo_235569

open OMA.S_mo_235569

namespace OMA.P_mo_235569

lemma inner_iff (A : Type) [Ring A] (α β : A ≃+* A) :
    (∃ f : A ≃+ A,
      (∀ a x : A, f (a * x) = a * f x) ∧
      (∀ x b : A, f (x * α b) = f x * β b)) ↔
    (∃ u : Aˣ, ∀ b : A, β b = (↑u⁻¹ : A) * α b * (u : A)) := by
  constructor
  · rintro ⟨f, hl, hr⟩
    have hf (x : A) : f x = x * f 1 := by
      simpa only [mul_one] using hl x 1
    obtain ⟨v, hv⟩ := f.surjective 1
    rw [hf v] at hv
    have huv : f 1 * v = 1 := by
      apply f.injective
      rw [hf (f 1 * v), mul_assoc, hv, mul_one]
    let u : Aˣ := ⟨f 1, v, huv, hv⟩
    refine ⟨u, fun b => ?_⟩
    have hb := hr 1 b
    rw [one_mul, hf (α b)] at hb
    change β b = v * α b * f 1
    rw [mul_assoc, hb, ← mul_assoc, hv, one_mul]
  · rintro ⟨u, hu⟩
    let f : A ≃+ A :=
      { toFun := fun x => x * (u : A)
        invFun := fun x => x * (↑u⁻¹ : A)
        left_inv := fun x => by simpa only [mul_assoc, u.mul_inv, mul_one]
        right_inv := fun x => by simpa only [mul_assoc, u.inv_mul, mul_one]
        map_add' := fun x y => add_mul x y (u : A) }
    refine ⟨f, ?_, ?_⟩
    · intro a x
      exact mul_assoc a x (u : A)
    · intro x b
      change x * α b * (u : A) = x * (u : A) * β b
      have hb : α b * (u : A) = (u : A) * β b := by
        rw [hu b, ← mul_assoc (u : A) ((↑u⁻¹ : A) * α b) (u : A),
          u.mul_inv_cancel_left]
      rw [mul_assoc, hb, mul_assoc x (u : A) (β b)]

end OMA.P_mo_235569

theorem OMA.solution : type_of% @OMA.S_mo_235569.main := by
  intro A _ α β
  refine ⟨OMA.P_mo_235569.inner_iff A α β, ?_, ?_⟩
  · simpa only [RingEquiv.refl_apply] using
      OMA.P_mo_235569.inner_iff A (RingEquiv.refl A) α
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x c y
      change x * α c * α y = x * α (c * y)
      rw [map_mul, mul_assoc]
    · intro a x y
      exact mul_assoc a x (α y)
    · intro x y b
      change x * α (y * β b) = x * α y * α (β b)
      rw [map_mul, mul_assoc]
    · intro M _ B hB
      let g : A →+ M :=
        { toFun := fun z => B z 1
          map_zero' := congrArg (fun h : A →+ M => h 1) B.map_zero
          map_add' := fun x y => congrArg (fun h : A →+ M => h 1) (B.map_add x y) }
      refine ⟨g, ?_, ?_⟩
      · intro x y
        change B (x * α y) 1 = B x y
        simpa only [mul_one] using hB x y 1
      · intro g' hg'
        apply AddMonoidHom.ext
        intro z
        change g' z = B z 1
        simpa only [map_one, mul_one] using hg' z 1
