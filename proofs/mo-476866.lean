import OMAStatements.S_mo_476866
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.KrullDimension.Field

open OMA.S_mo_476866

namespace OMA.P_mo_476866

theorem freeQuotComm (R : Type) [CommRing R] (ι : Type)
    (I : TwoSidedIdeal (FreeAlgebra R ι))
    (h : ∀ a b : ι,
      FreeAlgebra.ι R a * FreeAlgebra.ι R b - FreeAlgebra.ι R b * FreeAlgebra.ι R a ∈ I)
    (x y : (TwoSidedIdeal.orderIsoRingCon I).Quotient) : x * y = y * x := by
  let q := I.ringCon.mkₐ (α := R)
  have hg (a b : ι) : Commute (q (FreeAlgebra.ι R a)) (q (FreeAlgebra.ι R b)) := by
    unfold Commute SemiconjBy
    rw [← map_mul, ← map_mul]
    exact Quotient.sound ((I.rel_iff _ _).2 (h a b))
  obtain ⟨x, rfl⟩ := I.ringCon.mkₐ_surjective (α := R) x
  obtain ⟨y, rfl⟩ := I.ringCon.mkₐ_surjective (α := R) y
  change Commute (q x) (q y)
  have hc (r : R) (z : FreeAlgebra R ι) :
      Commute (q (algebraMap R (FreeAlgebra R ι) r)) (q z) := by
    rw [q.commutes]
    exact Algebra.commutes _ _
  revert y
  induction x using FreeAlgebra.induction with
  | grade0 r => exact hc r
  | grade1 a =>
    intro y
    induction y using FreeAlgebra.induction with
    | grade0 r => exact (hc r _).symm
    | grade1 b => exact hg a b
    | mul b c hb hc => simpa only [map_mul] using hb.mul_right hc
    | add b c hb hc => simpa only [map_add] using hb.add_right hc
  | mul a b ha hb => intro y; simpa only [map_mul] using (ha y).mul_left (hb y)
  | add a b ha hb => intro y; simpa only [map_add] using (ha y).add_left (hb y)

noncomputable def symEquiv (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial.symmetricSubalgebra (Fin n) R :=
  MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)

theorem symProps (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (MvPolynomial.symmetricSubalgebra (Fin n) R) ∧
    Algebra.FinitePresentation R (MvPolynomial.symmetricSubalgebra (Fin n) R) ∧
    ringKrullDim (MvPolynomial.symmetricSubalgebra (Fin n) R) = ringKrullDim R + n := by
  let e := symEquiv R n
  refine ⟨isNoetherianRing_of_ringEquiv _ e.toRingEquiv,
    Algebra.FinitePresentation.equiv e, ?_⟩
  rw [← e.toRingEquiv.ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    Nat.card_fin]

theorem locDimLE {A : Type} [CommRing A] (d : A) :
    ringKrullDim (Localization.Away d) ≤ ringKrullDim A := by
  let e := IsLocalization.primeSpectrumOrderIso (Submonoid.powers d) (Localization.Away d)
  exact Order.krullDim_le_of_strictMono _ ((Subtype.strictMono_coe _).comp e.strictMono)

theorem locDimGE {k A : Type} [Field k] [CommRing A] [Algebra k A] {m : ℕ}
    (e : MvPolynomial (Fin m) k ≃ₐ[k] A) (d : A) (j : Fin m)
    (hd : e.symm d = MvPolynomial.X j) :
    (m : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away d) := by
  classical
  let P := MvPolynomial (Fin m) k
  let ev (i : ℕ) : P →ₐ[k] P :=
    MvPolynomial.aeval fun a : Fin m => if a.val < i then 1 else MvPolynomial.X a
  let f (i : ℕ) : A →+* P := ((ev i).comp e.symm.toAlgHom).toRingHom
  let p (i : ℕ) : PrimeSpectrum A := ⟨RingHom.ker (f i), RingHom.ker_isPrime (f i)⟩
  have he (i : ℕ) (a : Fin m) :
      ev i (MvPolynomial.X a) = if a.val < i then 1 else MvPolynomial.X a :=
    MvPolynomial.aeval_X _ _
  have hx (a : Fin m) : (MvPolynomial.X a : P) ≠ 1 := by
    intro h
    have h' := congrArg MvPolynomial.constantCoeff h
    simpa using h'
  have hstep (i : Fin m) : p i.val < p (i.val + 1) := by
    have hcomp : (ev (i.val + 1)).comp (ev i.val) = ev (i.val + 1) := by
      ext a
      simp only [AlgHom.comp_apply, he]
      split
      · rename_i ha
        rw [if_pos (by omega), map_one]
      · rw [he]
    refine lt_of_le_not_ge (fun a ha => ?_) (fun h => ?_)
    · change f i.val a = 0 at ha
      change f (i.val + 1) a = 0
      change ev (i.val + 1) (e.symm a) = 0
      rw [← hcomp]
      change ev (i.val + 1) (f i.val a) = 0
      rw [ha, map_zero]
    · have hm : e (MvPolynomial.X i - 1) ∈ (p (i.val + 1)).asIdeal := by
        change ev (i.val + 1) (e.symm (e (MvPolynomial.X i - 1))) = 0
        simp [he]
      have hn := h hm
      change ev i.val (e.symm (e (MvPolynomial.X i - 1))) = 0 at hn
      exact hx i (by simpa [he, sub_eq_zero] using hn)
  have hdis (i : ℕ) : Disjoint (Submonoid.powers d : Set A) (p i).asIdeal := by
    refine Set.disjoint_left.mpr ?_
    intro x hx' hm
    obtain ⟨r, rfl⟩ := (Submonoid.mem_powers_iff x d).mp hx'
    change f i (d ^ r) = 0 at hm
    rw [map_pow] at hm
    have hu : f i d ≠ 0 := by
      change ev i (e.symm d) ≠ 0
      rw [hd, he]
      split
      · exact one_ne_zero
      · exact MvPolynomial.X_ne_zero j
    exact (pow_ne_zero _ hu) hm
  let loc := IsLocalization.primeSpectrumOrderIso (Submonoid.powers d) (Localization.Away d)
  let l : LTSeries (PrimeSpectrum (Localization.Away d)) :=
    ⟨m, fun i => loc.symm ⟨p i.val, hdis i.val⟩,
      fun i => loc.symm.strictMono (show p i.val < p (i.val + 1) from hstep i)⟩
  exact Order.LTSeries.length_le_krullDim l

end OMA.P_mo_476866

open OMA.P_mo_476866 in
theorem OMA.solution : type_of% @OMA.S_mo_476866.main := by
  refine ⟨freeQuotComm, symProps, ?_, ?_⟩
  · intro R _ _ n
    obtain ⟨hn, hf, hd⟩ := symProps R (n + 1)
    letI := hn
    letI := hf
    refine ⟨inferInstance, inferInstance, ?_⟩
    exact (locDimLE (detChar R n)).trans_eq hd
  · intro k _ n
    have hu := (locDimLE (detChar k n)).trans_eq (symProps k (n + 1)).2.2
    rw [ringKrullDim_eq_zero_of_field, zero_add] at hu
    refine le_antisymm hu (locDimGE (symEquiv k (n + 1)) _ (Fin.last n) ?_)
    exact MvPolynomial.esymmAlgEquiv_symm_apply k
      (Fintype.card_fin (n + 1)) (Fin.last n)
