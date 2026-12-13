import OMAStatements.S_mo_75941

open OMA.S_mo_75941

theorem OMA.solution : type_of% @OMA.S_mo_75941.main := by
  intro G α _ N hN ϑ hclass
  let c (g : G) (x : N) : N :=
    ⟨g * x.val * g⁻¹, hN.conj_mem x.val x.property g⟩
  have c_one (x : N) : c 1 x = x := by
    apply Subtype.ext
    change (1 : G) * x.val * (1 : G)⁻¹ = x.val
    simp
  have c_mul (g k : G) (x : N) : c (g * k) x = c g (c k x) := by
    apply Subtype.ext
    change g * k * x.val * (g * k)⁻¹ = g * (k * x.val * k⁻¹) * g⁻¹
    simp only [mul_inv_rev, mul_assoc]
  let I : Subgroup G :=
    { carrier := {g | ∀ x : N, ϑ (c g x) = ϑ x}
      one_mem' := fun x => congrArg ϑ (c_one x)
      mul_mem' := by
        intro g k hg hk x
        change ϑ (c (g * k) x) = ϑ x
        rw [c_mul, hg (c k x), hk x]
      inv_mem' := by
        intro g hg x
        change ϑ (c g⁻¹ x) = ϑ x
        have h := hg (c g⁻¹ x)
        rw [← c_mul, mul_inv_cancel, c_one] at h
        exact h.symm }
  refine ⟨I, fun _ => Iff.rfl, ?_⟩
  intro g hg
  change ∀ x : N, ϑ (c g x) = ϑ x
  intro x
  exact hclass x ⟨g, hg⟩
