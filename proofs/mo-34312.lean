import OMAStatements.S_mo_34312

open OMA.S_mo_34312 LieAlgebra

namespace OMA.P_mo_34312

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [LieRing M] [LieAlgebra K M]

def projection (A : LieIdeal K L) : L →ₗ⁅K⁆ L ⧸ A :=
  { A.toSubmodule.mkQ with
    map_lie' := fun {x y} => LieSubmodule.Quotient.mk_bracket A x y }

theorem projection_surj (A : LieIdeal K L) : Function.Surjective (projection A) :=
  LieSubmodule.Quotient.surjective_mk' A

theorem projection_ker (A : LieIdeal K L) : (projection A).ker = A := by
  ext x
  rw [LieHom.mem_ker]
  exact LieSubmodule.Quotient.mk_eq_zero' (N := A)

theorem map_derived (f : L →ₗ⁅K⁆ M) (hf : Function.Surjective f) (A : LieIdeal K L)
    (n : ℕ) :
    (derivedSeriesOfIdeal K L n A).map f = derivedSeriesOfIdeal K M n (A.map f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [derivedSeriesOfIdeal_succ, LieIdeal.map_bracket_eq f hf, ih]

theorem solvable_of_solvable_image (f : L →ₗ⁅K⁆ M) (hf : Function.Surjective f)
    (A : LieIdeal K L) [IsSolvable f.ker] [IsSolvable (A.map f)] : IsSolvable A := by
  obtain ⟨a, ha⟩ := IsSolvable.solvable K f.ker
  obtain ⟨b, hb⟩ := IsSolvable.solvable K (A.map f)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at ha hb
  have h : derivedSeriesOfIdeal K L b A ≤ f.ker := by
    rw [← LieIdeal.map_eq_bot_iff, map_derived f hf, hb]
  apply IsSolvable.mk (R := K) (k := a + b)
  rw [LieIdeal.derivedSeries_eq_bot_iff, derivedSeriesOfIdeal_add, eq_bot_iff, ← ha]
  exact derivedSeriesOfIdeal_mono h a

theorem solvable_image (f : L →ₗ⁅K⁆ M) (hf : Function.Surjective f)
    (A : LieIdeal K L) [IsSolvable A] : IsSolvable (A.map f) := by
  obtain ⟨a, ha⟩ := IsSolvable.solvable K A
  rw [LieIdeal.derivedSeries_eq_bot_iff] at ha
  apply IsSolvable.mk (R := K) (k := a)
  rw [LieIdeal.derivedSeries_eq_bot_iff, ← map_derived f hf, ha, LieIdeal.map_eq_bot_iff]
  exact bot_le

end OMA.P_mo_34312

open OMA.P_mo_34312

theorem OMA.solution : type_of% @OMA.S_mo_34312.main := by
  intro K _ _ L _ _ _ I hzero hstep
  have hmem (k : ℕ) (x : L) :
      x ∈ I (k + 1) ↔ projection (I k) x ∈ LieIdeal.killingCompl K (L ⧸ I k) ⊤ := by
    rw [hstep, LieIdeal.mem_killingCompl]
    constructor
    · intro h y _
      obtain ⟨z, rfl⟩ := projection_surj (I k) y
      change LieModule.traceForm K (L ⧸ I k) (L ⧸ I k) _ _ = 0
      rw [LieModule.traceForm_comm]
      exact h z
    · intro h y
      change LieModule.traceForm K (L ⧸ I k) (L ⧸ I k) _ _ = 0
      rw [LieModule.traceForm_comm]
      exact h (projection (I k) y) (LieSubmodule.mem_top _)
  have hmono : Monotone I := monotone_nat_of_le_succ fun k x hx => by
    apply (hstep k x).2
    rw [(LieSubmodule.Quotient.mk_eq_zero' (N := I k)).2 hx]
    simp
  have hsolv (k : ℕ) : IsSolvable (I k) := by
    induction k with
    | zero =>
      rw [hzero]
      infer_instance
    | succ k ih =>
      let f := projection (I k)
      haveI : Module.Finite K (L ⧸ I k) :=
        Module.Finite.of_surjective f.toLinearMap (projection_surj (I k))
      haveI : IsSolvable f.ker := by
        change IsSolvable (projection (I k)).ker
        rwa [projection_ker]
      haveI : IsSolvable ((I (k + 1)).map f) := by
        apply (LieIdeal.solvable_iff_le_radical K _ _).2
        refine le_trans ?_ (killingCompl_top_le_radical K (L ⧸ I k))
        exact LieIdeal.map_le_iff_le_comap.mpr fun x hx => (hmem k x).1 hx
      exact solvable_of_solvable_image f (projection_surj (I k)) _
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition (⟨I, hmono⟩ : ℕ →o LieIdeal K L)
  change ∀ m, N ≤ m → I N = I m at hN
  let f := projection (I N)
  haveI : Module.Finite K (L ⧸ I N) :=
    Module.Finite.of_surjective f.toLinearMap (projection_surj (I N))
  have hstable := hN (N + 1) (Nat.le_succ N)
  haveI : IsKilling K (L ⧸ I N) := by
    constructor
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x, rfl⟩ := projection_surj (I N) y
    have hx := (hmem N x).2 hy
    rw [← hstable] at hx
    exact (LieSubmodule.mem_bot _).2 ((LieSubmodule.Quotient.mk_eq_zero' (N := I N)).2 hx)
  haveI : HasTrivialRadical K (L ⧸ I N) := inferInstance
  have hrad : I N = radical K L := by
    apply le_antisymm ((LieIdeal.solvable_iff_le_radical K _ _).1 (hsolv N))
    haveI : IsSolvable ((radical K L).map f) := solvable_image f (projection_surj (I N)) _
    have hbot : (radical K L).map f = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable _
    have hle := LieIdeal.map_eq_bot_iff.mp hbot
    change radical K L ≤ (projection (I N)).ker at hle
    rwa [projection_ker] at hle
  exact ⟨N, fun m hm => (hN m hm).symm.trans hrad, inferInstance⟩
