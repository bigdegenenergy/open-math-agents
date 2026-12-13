import OMAStatements.S_mo_153495

open OMA.S_mo_153495

theorem OMA.solution : type_of% @OMA.S_mo_153495.main := by
  have injects (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
      Function.Injective
        (fun (r : R) (n : ℕ) =>
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r) := by
    intro x y h
    have hzero : x - y ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n :=
      Ideal.mem_iInf.mpr fun n =>
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mp (congrFun h n)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top, Ideal.mem_bot] at hzero
    exact sub_eq_zero.mp hzero
  have endo_id (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (φ : R →+* R)
      (h : ∀ (n : ℕ) (r : R),
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) (φ r) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r) :
      φ = RingHom.id R := by
    apply RingHom.ext
    intro r
    exact injects R (funext fun n => h n r)
  refine ⟨injects, endo_id, ?_⟩
  intro R _ _ _ _ φ ψ h hcomp
  rw [endo_id R φ h] at hcomp
  apply IsFractionRing.ringHom_ext (A := R)
  intro r
  exact RingHom.congr_fun hcomp r
