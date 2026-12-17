import OMAStatements.S_mo_492716

namespace OMA.P_mo_492716

open MvPolynomial CategoryTheory AlgebraicGeometry
open OMA.S_mo_492716

universe u

private theorem graphIdeal_specialize {k L : Type u} [Field k] [Field L]
    (f : k →+* L) {r m N q : ℕ}
    (b : Module.Basis (Fin N ⊕ Fin q) k (Forms k r m))
    (a : Fin N × Fin q → L) (i : Fin (r + 1)) :
    Ideal.map (MvPolynomial.map (pointMap f a)) (universalIdeal b i) = graphIdeal b f a i := by
  let s : ChartRing i (Parameters k N q) →+* ChartRing i L :=
    MvPolynomial.map (pointMap f a)
  have hd : s.comp (dehom C i) = dehom f i := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [dehom, s, pointMap]
    · intro j
      by_cases h : j = i <;> simp [dehom, s, h]
  have hdehom (p : MvPolynomial (Fin (r + 1)) k) :
      s (dehom C i p) = dehom f i p := RingHom.congr_fun hd p
  have hparameter (j : Fin N × Fin q) : s (C (X j)) = C (a j) := by
    simp [s, pointMap]
  change Ideal.map s (universalIdeal b i) = _
  unfold universalIdeal graphIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext j
  simp only [Function.comp_apply, map_add, map_sum, map_mul, hdehom, hparameter]

private theorem quotient_polynomial_pushout
    {A B : Type u} {σ : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (I : Ideal (MvPolynomial σ A)) (J : Ideal (MvPolynomial σ B))
    (h : Ideal.map (MvPolynomial.map g) I = J) :
    IsPushout
      (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp MvPolynomial.C))
      (CommRingCat.ofHom g)
      (CommRingCat.ofHom (Ideal.quotientMap J (MvPolynomial.map g)
        (Ideal.map_le_iff_le_comap.mp h.le)))
      (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp MvPolynomial.C)) := by
  let qi := Ideal.Quotient.mk I
  let qj := Ideal.Quotient.mk J
  let t := Ideal.quotientMap J (MvPolynomial.map g)
    (Ideal.map_le_iff_le_comap.mp h.le)
  apply IsPushout.mk'
  · apply CommRingCat.hom_ext
    exact RingHom.ext fun x => by
      change t (qi (C x)) = qj (C (g x))
      simp [t, qi, qj]
  · intro T l l' hl hr
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro b
      exact congrArg (fun m => m.hom b) hr
    · intro j
      have eq := congrArg (fun m => m.hom (qi (X j))) hl
      change l.hom (t (qi (X j))) = l'.hom (t (qi (X j))) at eq
      simpa [t, qi, qj] using eq
  · intro T l r comm
    let ev : MvPolynomial σ B →+* T := eval₂Hom r.hom (fun j => l.hom (qi (X j)))
    have he : ev.comp (MvPolynomial.map g) = l.hom.comp qi := by
      apply MvPolynomial.ringHom_ext
      · intro a
        have eq := congrArg (fun m => m.hom a) comm
        change l.hom (qi (C a)) = r.hom (g a) at eq
        simpa [ev] using eq.symm
      · intro j
        simp [ev]
    have hzero : ∀ p ∈ J, ev p = 0 := by
      have hz : J ≤ RingHom.ker ev := by
        rw [← h, Ideal.map_le_iff_le_comap]
        intro p hp
        change (ev.comp (MvPolynomial.map g)) p = 0
        rw [he, RingHom.comp_apply]
        simp [qi, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact fun p hp => hz hp
    let d := Ideal.Quotient.lift J ev hzero
    refine ⟨CommRingCat.ofHom d, ?_, ?_⟩
    · apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro p
      change d (t (qi p)) = l.hom (qi p)
      simpa [d, t, qi] using RingHom.congr_fun he p
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      change d (qj (C b)) = r.hom b
      simp [d, qj, ev]

end OMA.P_mo_492716

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_492716.main := by
  intro k L _ _ f r m N q b a i
  have h := OMA.P_mo_492716.graphIdeal_specialize f b a i
  refine ⟨h, ?_⟩
  have hs := OMA.P_mo_492716.quotient_polynomial_pushout
    (OMA.S_mo_492716.pointMap f a) (OMA.S_mo_492716.universalIdeal b i)
    (OMA.S_mo_492716.graphIdeal b f a i) h
  exact AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _ hs
