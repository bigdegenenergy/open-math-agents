import OMAStatements.S_mo_295657

open OMA.S_mo_295657 LaurentPolynomial

namespace OMA.P_mo_295657

lemma coeff_toLaurent_zero {B : Type} [CommRing B] (p : Polynomial B) :
    (Polynomial.toLaurent p).coeff 0 = p.coeff 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  change (p.toFinsupp.coeff.mapDomain Nat.castEmbedding) (Nat.castEmbedding 0) = _
  rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective, Polynomial.toFinsupp_apply]

lemma frame_iff (B : Type) [CommRing B] (u : B) :
    HasFrame u ↔ u ^ 2 = 1 := by
  constructor
  · rintro ⟨f, g, _, hg, hfg, hnode⟩
    have hc := congrArg (fun p : LaurentPolynomial B => p.coeff 0) hfg
    simp only [invert_apply, neg_zero, coeff_toLaurent_zero] at hc
    have hu : IsUnit (g.coeff 0) := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact hg.map (Polynomial.evalRingHom 0)
    apply hu.mul_left_inj.mp
    simpa only [one_mul] using hnode.symm.trans hc
  · intro h
    exact ⟨1, 1, isUnit_one, isUnit_one, by simp, by simp [h]⟩

end OMA.P_mo_295657

open OMA.P_mo_295657

theorem OMA.solution : type_of% @OMA.S_mo_295657.main := by
  refine ⟨frame_iff, ?_⟩
  intro K _ hK
  dsimp only
  let t : LaurentPolynomial K := T 1
  let I : Ideal (LaurentPolynomial K) := Ideal.span {(t - 1)^2}
  change IsDomain (LaurentPolynomial K) ∧ IsUnit t ∧
    (∀ J : Ideal (LaurentPolynomial K), HasFrame (Ideal.Quotient.mk J t) ↔ I ≤ J) ∧
    Ideal.Quotient.mk I (t - 1) ≠ 0 ∧ (Ideal.Quotient.mk I (t - 1))^2 = 0
  refine ⟨inferInstance, isUnit_T 1, ?_, ?_, ?_⟩
  · intro J
    have hTwo : (1 : LaurentPolynomial K) + 1 = 0 := by
      simpa only [map_add, map_one, map_zero] using congrArg (C (R := K)) hK
    have hsquare : (t - 1)^2 = t^2 - 1 := by
      calc
        (t - 1)^2 = t^2 - 1 + (1 + 1) * (1 - t) := by ring
        _ = _ := by rw [hTwo, zero_mul, add_zero]
    rw [frame_iff, show I = Ideal.span {(t - 1)^2} from rfl,
      Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
      hsquare, map_sub, map_pow, map_one, sub_eq_zero]
  · rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    intro hx
    change t - 1 ∈ Ideal.span {(t - 1)^2} at hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx
    have hne : t - 1 ≠ 0 := by
      intro h
      have hc := congrArg (fun p : LaurentPolynomial K => p.coeff 1) (sub_eq_zero.mp h)
      change (T 1 : LaurentPolynomial K).coeff 1 = (1 : LaurentPolynomial K).coeff 1 at hc
      change (T 1 : LaurentPolynomial K).coeff 1 = (T 0 : LaurentPolynomial K).coeff 1 at hc
      simp only [T_apply, if_pos rfl, if_neg (by decide : (0 : ℤ) ≠ 1)] at hc
      exact one_ne_zero hc
    have hc : 1 = (t - 1) * a := by
      apply mul_left_cancel₀ hne
      calc
        (t - 1) * 1 = t - 1 := mul_one _
        _ = (t - 1)^2 * a := ha
        _ = (t - 1) * ((t - 1) * a) := by rw [pow_two, mul_assoc]
    let e : LaurentPolynomial K →+* K := eval₂ (RingHom.id K) 1
    have he : e (t - 1) = 0 := by
      change eval₂ (RingHom.id K) 1 (T 1 - 1) = 0
      simp [eval₂_T]
    have habs := congrArg e hc
    rw [map_one, map_mul, he, zero_mul] at habs
    exact one_ne_zero habs
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
