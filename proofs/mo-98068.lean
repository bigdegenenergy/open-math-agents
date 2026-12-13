import OMAStatements.S_mo_98068
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Nilpotent.Basic

open OMA.S_mo_98068

namespace OMA.P_mo_98068

theorem reduced_of_complements (R : Type) [CommRing R]
    (h : OMA.S_mo_98068.IsSemisimpleRing R) : IsReduced R := by
  constructor
  intro x hx
  let I : Ideal R := Ideal.span {x}
  obtain ⟨J, hInf, hSup⟩ := h I
  have hOne : (1 : R) ∈ I ⊔ J := by rw [hSup]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hOne
  have product_zero (y : R) (hy : y ∈ I) : y * b = 0 := by
    have hMem : y * b ∈ I ⊓ J := ⟨I.mul_mem_right b hy, J.mul_mem_left y hb⟩
    rw [hInf] at hMem
    exact Ideal.mem_bot.mp hMem
  have haIdem : IsIdempotentElem a := by
    change a * a = a
    simpa [mul_add, product_zero a ha] using congrArg (a * ·) hab
  have haNil : IsNilpotent a := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (show a ∈ Ideal.span {x} from ha)
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by rw [← hc, mul_pow, hn, mul_zero]⟩
  have haZero := IsIdempotentElem.eq_zero_of_isNilpotent haIdem haNil
  have hbOne : b = 1 := by simpa [haZero] using hab
  simpa [hbOne] using product_zero x (Ideal.mem_span_singleton_self x)

end OMA.P_mo_98068

theorem OMA.solution : type_of% @OMA.S_mo_98068.main := by
  refine ⟨OMA.P_mo_98068.reduced_of_complements, ?_⟩
  intro k R _ _ _ _
  refine ⟨OMA.P_mo_98068.reduced_of_complements R, ?_⟩
  intro h I
  letI : IsReduced R := h
  letI : IsArtinianRing R := IsArtinianRing.of_finite k R
  letI : _root_.IsSemisimpleRing R := IsArtinianRing.isSemisimpleRing_of_isReduced R
  obtain ⟨J, hJ⟩ := exists_isCompl (I : Submodule R R)
  exact ⟨J, hJ.disjoint.eq_bot, hJ.codisjoint.eq_top⟩
