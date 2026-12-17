import OMAStatements.S_mo_373619

namespace OMA.P_mo_373619

open OMA.S_mo_373619

private lemma conic_degree {R : Type} [CommRing R] [Nontrivial R] (s : Fin 8 → R) :
    Polynomial.IsMonicOfDegree (conic s) 2 :=
  Polynomial.isMonicOfDegree_add_add_two _ _

private lemma conic_specialization {K A : Type} [CommRing K] [CommRing A]
    (f : K →+* A) (s : Fin 8 → A) :
    (conic (R := Params K) MvPolynomial.X).map
        (MvPolynomial.map (MvPolynomial.eval₂Hom f s)) = conic s := by
  simp [conic]

private lemma section_specialization {K A : Type} [CommRing K] [CommRing A]
    (f : K →+* A) (s : Fin 8 → A) (F : MvPolynomial (Fin 4) K) :
    (planeSection MvPolynomial.C MvPolynomial.X F).map
        (MvPolynomial.map (MvPolynomial.eval₂Hom f s)) = planeSection f s F := by
  let m : PlanePoly (Params K) →+* PlanePoly A :=
    Polynomial.mapRingHom (MvPolynomial.map (MvPolynomial.eval₂Hom f s))
  change m (planeSection MvPolynomial.C MvPolynomial.X F) = planeSection f s F
  unfold planeSection
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr
  · ext c
    simp [m, scalar]
  · funext i
    fin_cases i <;> simp [m, planeCoords, scalar, u, v]
  · rfl

private lemma factors_iff_ker {R A : Type} [CommRing R] [CommRing A]
    (I : Ideal R) (e : R →+* A) :
    (∃! g : (R ⧸ I) →+* A, g.comp (Ideal.Quotient.mk I) = e) ↔ I ≤ RingHom.ker e := by
  constructor
  · rintro ⟨g, hg, _⟩ p hp
    have h := RingHom.congr_fun hg p
    change g (Ideal.Quotient.mk I p) = e p at h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero] at h
    exact RingHom.mem_ker.mpr h.symm
  · intro h
    let vanish : ∀ p : R, p ∈ I → e p = 0 :=
      fun p hp => RingHom.mem_ker.mp (h hp)
    refine ⟨Ideal.Quotient.lift I e vanish, Ideal.Quotient.lift_comp_mk I e vanish, ?_⟩
    intro g hg
    apply Ideal.Quotient.ringHom_ext
    exact hg.trans (Ideal.Quotient.lift_comp_mk I e vanish).symm

private lemma remainder_iff_ker {K A : Type} [Field K] [CommRing A]
    (f : K →+* A) (s : Fin 8 → A) (F : MvPolynomial (Fin 4) K) :
    (chartRemainder F).map (MvPolynomial.map (MvPolynomial.eval₂Hom f s)) = 0 ↔
      chartIdeal F ≤ RingHom.ker (MvPolynomial.eval₂Hom f s) := by
  let e := MvPolynomial.eval₂Hom f s
  change (chartRemainder F).map (MvPolynomial.map e) = 0 ↔ chartIdeal F ≤ RingHom.ker e
  rw [chartIdeal, Ideal.span_le]
  have hdeg : (chartRemainder F).degree < (2 : WithBot ℕ) := by
    let q := conic (R := Params K) MvPolynomial.X
    have hq := conic_degree (R := Params K) MvPolynomial.X
    have hqdeg : q.degree = (2 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hq.monic.ne_zero, hq.natDegree_eq]
      rfl
    unfold chartRemainder
    exact (Polynomial.degree_modByMonic_lt _ hq.monic).trans_eq hqdeg
  constructor
  · intro h p hp
    rcases hp with ⟨⟨i, j⟩, rfl⟩
    apply RingHom.mem_ker.mpr
    have hz := congrArg (fun r : PlanePoly A => (r.coeff i.val).coeff j) h
    simpa only [Polynomial.coeff_map, MvPolynomial.coeff_map, Polynomial.coeff_zero,
      MvPolynomial.coeff_zero] using hz
  · intro h
    ext1 n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < 2
    · apply MvPolynomial.ext
      intro j
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
      exact RingHom.mem_ker.mp (h ⟨(⟨n, hn⟩, j), rfl⟩)
    · have hn' : (2 : WithBot ℕ) ≤ (n : WithBot ℕ) := by
        exact_mod_cast Nat.le_of_not_gt hn
      rw [Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_le hn'), map_zero]

end OMA.P_mo_373619

open OMA.S_mo_373619 OMA.P_mo_373619 in
theorem OMA.solution : type_of% @OMA.S_mo_373619.main := by
  intro K _ _ δ F _ _ A _ f s
  have hq := (conic_degree (R := Params K) MvPolynomial.X).monic
  have hspecial :
      (chartRemainder F).map (MvPolynomial.map (MvPolynomial.eval₂Hom f s)) =
        (planeSection f s F).modByMonic (conic s) := by
    unfold chartRemainder
    rw [Polynomial.map_modByMonic _ hq, conic_specialization, section_specialization]
  have hq' : (conic s).Monic := by
    rw [← conic_specialization f s]
    exact hq.map _
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hq', ← hspecial,
    remainder_iff_ker, factors_iff_ker]
