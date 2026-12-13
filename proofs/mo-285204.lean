import OMAStatements.S_mo_285204

open OMA.S_mo_285204

namespace OMA.P_mo_285204

theorem diagonal {X : Type} (H : CommHopfType X) (x : X) :
    H.Δ x = (x, x) :=
  Prod.ext (H.counit_left x) (H.counit_right x)

theorem eq_of_fields {X : Type} (H K : CommHopfType X)
    (hm : H.m = K.m) (he : H.e = K.e) (hs : H.S = K.S) : H = K := by
  have hd : H.Δ = K.Δ := funext fun x => (diagonal H x).trans (diagonal K x).symm
  have hε : H.ε = K.ε := funext fun _ => Subsingleton.elim _ _
  cases H
  cases K
  cases hm
  cases he
  cases hd
  cases hε
  cases hs
  rfl

end OMA.P_mo_285204

open OMA.P_mo_285204

theorem OMA.solution : type_of% @OMA.S_mo_285204.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    refine ⟨(fun x => (x, x), fun _ => PUnit.unit), ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    intro p hp
    exact Prod.ext (funext fun x => Prod.ext (hp.1 x) (hp.2 x))
      (funext fun _ => Subsingleton.elim _ _)
  · intro X H
    refine ⟨diagonal H, ?_⟩
    let g : CommGroup X :=
      { mul := H.m
        one := H.e
        inv := H.S
        mul_assoc := H.mul_assoc
        mul_comm := H.mul_comm
        one_mul := H.one_mul
        mul_one := H.mul_one
        inv_mul_cancel := by
          intro x
          change H.m (H.S x) x = H.e
          simpa only [H.counit_left, H.counit_right] using H.antipode_left x }
    exact ⟨g, fun _ _ => rfl, rfl, fun _ => rfl⟩
  · intro X inst
    let H : CommHopfType X :=
      { m := (· * ·)
        e := 1
        Δ := fun x => (x, x)
        ε := fun _ => PUnit.unit
        S := (·⁻¹)
        mul_assoc := mul_assoc
        mul_comm := mul_comm
        one_mul := one_mul
        mul_one := mul_one
        counit_left := fun _ => rfl
        counit_right := fun _ => rfl
        antipode_left := inv_mul_cancel
        antipode_right := mul_inv_cancel }
    refine ⟨H, ⟨fun _ _ => rfl, rfl⟩, ?_⟩
    intro K hK
    refine eq_of_fields K H (funext fun x => funext (hK.1 x)) hK.2 ?_
    funext x
    apply eq_inv_of_mul_eq_one_left
    rw [← hK.1, ← hK.2]
    simpa only [K.counit_left, K.counit_right] using K.antipode_left x
