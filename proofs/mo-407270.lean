import OMAStatements.S_mo_407270

open OMA.S_mo_407270

namespace OMA.P_mo_407270

open CategoryTheory

theorem memb (A : LocalData) (x : A.Z) : x ∈ boundaries A ↔ ∃ h, A.d h = x := Iff.rfl

def eqv (A : LocalData) : loops A ≃* (H0 A)ˣ :=
  (Aut.unitsEndEquivAut _).symm.trans (Units.mapEquiv (SingleObj.toEnd (H0 A)).symm)

theorem eqv_coe (A : LocalData) (p : loops A) : ((eqv A p : (H0 A)ˣ) : H0 A) = underlying A p :=
  rfl

theorem cls_eq_iff (A : LocalData) (x y : A.Z) : cls A x = cls A y ↔ ∃ h, A.d h = x - y := by
  rw [Ideal.Quotient.eq, memb]

end OMA.P_mo_407270

open OMA.P_mo_407270 in
theorem OMA.solution : type_of% @OMA.S_mo_407270.main := by
  refine ⟨fun A => ⟨eqv A, fun a => ?_⟩, fun A B f hb hs => ?_⟩
  · constructor
    · rintro ⟨p, hp⟩
      set u := eqv A p
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := boundaries A) ((u⁻¹ : (H0 A)ˣ) : H0 A)
      have e1 : cls A (a * b) = cls A 1 := by
        rw [map_mul, map_one]
        change cls A a * Ideal.Quotient.mk (boundaries A) b = 1
        rw [hb, ← hp]
        exact u.mul_inv
      have e2 : cls A (b * a) = cls A 1 := by
        rw [map_mul, map_one]
        change Ideal.Quotient.mk (boundaries A) b * cls A a = 1
        rw [hb, ← hp]
        exact u.inv_mul
      obtain ⟨h, hh⟩ := (cls_eq_iff A _ _).1 e1
      obtain ⟨k, hk⟩ := (cls_eq_iff A _ _).1 e2
      exact ⟨b, h, k, hh, hk⟩
    · rintro ⟨b, h, k, hh, hk⟩
      have h1 : cls A a * cls A b = 1 := by
        rw [← map_mul, ← map_one (cls A)]
        exact (cls_eq_iff A _ _).2 ⟨h, hh⟩
      have h2 : cls A b * cls A a = 1 := by
        rw [← map_mul, ← map_one (cls A)]
        exact (cls_eq_iff A _ _).2 ⟨k, hk⟩
      let u : (H0 A)ˣ := ⟨cls A a, cls A b, h1, h2⟩
      exact ⟨(eqv A).symm u, by rw [MulEquiv.apply_symm_apply]⟩
  · let φ : H0 A →+* H0 B := Ideal.Quotient.lift (boundaries A) ((cls B).comp f) (fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact (hb x).1 hx)
    have hφ : ∀ x, φ (cls A x) = cls B (f x) := fun x => rfl
    have hbij : Function.Bijective φ := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [hφ, Ideal.Quotient.eq_zero_iff_mem] at hq
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact (hb x).2 hq
      · intro q
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨x, h, hh⟩ := hs y
        refine ⟨cls A x, ?_⟩
        rw [hφ]
        exact ((cls_eq_iff B _ _).2 ⟨h, hh⟩).symm
    let ψ : H0 A ≃+* H0 B := RingEquiv.ofBijective φ hbij
    refine ⟨(eqv A).trans ((Units.mapEquiv ψ.toMulEquiv).trans (eqv B).symm), fun p a hp => ?_⟩
    rw [← eqv_coe, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
      Units.coe_mapEquiv, eqv_coe, hp]
    exact hφ a
