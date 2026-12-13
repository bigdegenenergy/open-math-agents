import OMAStatements.S_mo_136616

open OMA.S_mo_136616

namespace OMA.P_mo_136616

def scale {k : Type} [Field k] (a : k) : DualNumber k →ₐ[k] DualNumber k :=
  DualNumber.lift
    ⟨(Algebra.ofId k (DualNumber k), TrivSqZeroExt.inr a),
      TrivSqZeroExt.inr_mul_inr k a a, fun _ => Commute.all _ _⟩

theorem scale_eps {k : Type} [Field k] (a : k) :
    scale a DualNumber.eps = TrivSqZeroExt.inr a :=
  DualNumber.lift_apply_eps _

theorem map_eps_sq {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (f : DualNumber k →ₐ[k] S) :
    f DualNumber.eps * f DualNumber.eps = 0 := by
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

def tangentEquiv (k : Type) [Field k] : (DualNumber k →ₐ[k] DualNumber k) ≃ k where
  toFun f := (f DualNumber.eps).snd
  invFun := scale
  left_inv f := by
    apply DualNumber.algHom_ext
    rw [scale_eps]
    have h := congrArg TrivSqZeroExt.fst (map_eps_sq f)
    have hfst : (f DualNumber.eps).fst = 0 :=
      (mul_eq_zero.mp h).elim id id
    exact TrivSqZeroExt.ext hfst.symm rfl
  right_inv a := by
    change (scale a DualNumber.eps).snd = a
    rw [scale_eps, TrivSqZeroExt.snd_inr]

end OMA.P_mo_136616

open OMA.P_mo_136616

theorem OMA.solution : type_of% @OMA.S_mo_136616.main := by
  intro k _
  refine ⟨?_, inferInstance, ⟨tangentEquiv k⟩, ?_⟩
  · intro S _ _ _ f
    have hz : f DualNumber.eps = 0 :=
      eq_zero_of_pow_eq_zero (n := 2) (by simpa only [pow_two] using map_eps_sq f)
    refine ⟨hz, DualNumber.algHom_ext ?_⟩
    change f DualNumber.eps = algebraMap k S (0 : k)
    rw [hz, map_zero]
  · rintro ⟨e⟩
    let fromField := (tangentEquiv k).symm.trans e.symm
    exact zero_ne_one (fromField.injective (Subsingleton.elim (fromField 0) (fromField 1)))
