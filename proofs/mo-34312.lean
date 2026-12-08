import OMAStatements.S_mo_34312

open OMA.S_mo_34312

namespace OMA.P_mo_34312

open LieAlgebra

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]

lemma qsurj (I : LieIdeal k L) : Function.Surjective (qhom k L I) :=
  LieSubmodule.Quotient.surjective_mk' I

lemma qker (I : LieIdeal k L) : (qhom k L I).ker = I := by
  ext x
  rw [LieHom.mem_ker]
  exact LieSubmodule.Quotient.mk_eq_zero I

lemma map_derived {M : Type*} [LieRing M] [LieAlgebra k M]
    (f : L →ₗ⁅k⁆ M) (hf : Function.Surjective f) (I : LieIdeal k L) (n : ℕ) :
    (derivedSeriesOfIdeal k L n I).map f = derivedSeriesOfIdeal k M n (I.map f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ,
      LieIdeal.map_bracket_eq f hf, ih]

lemma solvable_map {M : Type*} [LieRing M] [LieAlgebra k M]
    (f : L →ₗ⁅k⁆ M) (hf : Function.Surjective f) (I : LieIdeal k L)
    [IsSolvable I] : IsSolvable (I.map f) := by
  obtain ⟨n, hn⟩ := IsSolvable.solvable k I
  apply IsSolvable.mk (R := k) (k := n)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn ⊢
  rw [← map_derived f hf I n, hn, LieIdeal.map_eq_bot_iff]
  exact bot_le

lemma solvable_preimage (I : LieIdeal k L) (J : LieIdeal k (L ⧸ I))
    [IsSolvable I] [IsSolvable J] : IsSolvable (J.comap (qhom k L I)) := by
  let f := qhom k L I
  let A := J.comap f
  have hm : A.map f = J := by
    rw [LieIdeal.map_comap_eq (f.isIdealMorphism_of_surjective (qsurj I)),
      f.idealRange_eq_top_of_surjective (qsurj I), top_inf_eq]
  obtain ⟨a, ha⟩ := IsSolvable.solvable k I
  obtain ⟨b, hb⟩ := IsSolvable.solvable k J
  rw [LieIdeal.derivedSeries_eq_bot_iff] at ha hb
  have hle : derivedSeriesOfIdeal k L b A ≤ I := by
    rw [← qker I, ← LieIdeal.map_eq_bot_iff, map_derived f (qsurj I) A b, hm, hb]
  apply IsSolvable.mk (R := k) (k := a + b)
  rw [LieIdeal.derivedSeries_eq_bot_iff, derivedSeriesOfIdeal_add, ← le_bot_iff, ← ha]
  exact derivedSeriesOfIdeal_mono hle a

lemma seq_solvable [Module.Finite k L] (n : ℕ) : IsSolvable (kseq k L n) := by
  induction n with
  | zero =>
    rw [kseq]
    infer_instance
  | succ n ih =>
    let I := kseq k L n
    let J := LieIdeal.killingCompl k (L ⧸ I) ⊤
    haveI : IsSolvable J :=
      (LieIdeal.solvable_iff_le_radical k (L ⧸ I) J).2 (killingCompl_top_le_radical k (L ⧸ I))
    exact solvable_preimage I J

lemma seq_mono : Monotone (kseq k L) := by
  apply monotone_nat_of_le_succ
  intro n
  let I := kseq k L n
  change I ≤ (LieIdeal.killingCompl k (L ⧸ I) ⊤).comap (qhom k L I)
  calc
    I = (qhom k L I).ker := (qker I).symm
    _ ≤ _ := LieHom.ker_le_comap _ _

lemma radical_of_fixed [Module.Finite k L] (I : LieIdeal k L)
    (hsol : IsSolvable I)
    (hfix : (LieIdeal.killingCompl k (L ⧸ I) ⊤).comap (qhom k L I) = I) :
    I = radical k L := by
  let f := qhom k L I
  let J := LieIdeal.killingCompl k (L ⧸ I) ⊤
  have heq : J = ⊥ := by
    have h : (J.comap f).map f = J := by
      rw [LieIdeal.map_comap_eq (f.isIdealMorphism_of_surjective (qsurj I)),
        f.idealRange_eq_top_of_surjective (qsurj I), top_inf_eq]
    rw [← h, hfix, LieIdeal.map_eq_bot_iff, qker]
  letI : IsKilling k (L ⧸ I) := ⟨heq⟩
  haveI : IsSolvable ((radical k L).map f) := solvable_map f (qsurj I) (radical k L)
  have hh : (radical k L).map f = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable _
  rw [LieIdeal.map_eq_bot_iff, qker] at hh
  exact le_antisymm ((LieIdeal.solvable_iff_le_radical k L I).1 hsol) hh

end OMA.P_mo_34312

open OMA.P_mo_34312

theorem OMA.solution : type_of% @OMA.S_mo_34312.main := by
  intro k L _ _ _ _ _
  obtain ⟨N, hN⟩ :=
    (wellFoundedGT_iff_monotone_chain_condition (α := LieIdeal k L)).1
      inferInstance ⟨kseq k L, seq_mono⟩
  have he : kseq k L (N+1) = kseq k L N := (hN (N+1) (Nat.le_succ N)).symm
  have hr := radical_of_fixed (kseq k L N) (seq_solvable N) he
  exact ⟨N, fun n hn => (hN n hn).symm.trans hr⟩
