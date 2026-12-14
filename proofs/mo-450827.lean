import OMAStatements.S_mo_450827

open OMA.S_mo_450827

theorem OMA.solution : type_of% @OMA.S_mo_450827.main := by
  intro k A _ _ _ I p hker hnil
  letI : Nontrivial A := p.toRingHom.domain_nontrivial
  have hmem (x : A) : x ∈ I ↔ p x = 0 := by
    rw [← hker]
    exact RingHom.mem_ker
  have hn (x : A) : x ∈ nonunits A ↔ x ∈ I := by
    change ¬ IsUnit x ↔ x ∈ I
    refine ⟨fun hx => ?_, fun hx => (hnil x hx).not_isUnit⟩
    by_contra hxi
    have hp : p x ≠ 0 := fun hz => hxi ((hmem x).2 hz)
    have hy : x - algebraMap k A (p x) ∈ I := by
      apply (hmem _).2
      rw [map_sub, p.commutes]
      simp
    have hu : IsUnit (algebraMap k A (p x)) :=
      (isUnit_iff_ne_zero.mpr hp).map (algebraMap k A)
    apply hx
    simpa only [sub_add_cancel] using
      (hnil _ hy).isUnit_add_right_of_commute hu (Commute.all _ _)
  letI hloc : IsLocalRing A := IsLocalRing.of_nonunits_add fun x y hx hy =>
    (hn (x + y)).2 (I.add_mem ((hn x).1 hx) ((hn y).1 hy))
  exact ⟨hloc, Ideal.ext fun x => (IsLocalRing.mem_maximalIdeal x).trans (hn x)⟩
