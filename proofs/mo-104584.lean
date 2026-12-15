import OMAStatements.S_mo_104584
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Algebraic.Integral

open OMA.S_mo_104584

theorem OMA.solution : type_of% @OMA.S_mo_104584.main := by
  intro k F ι _ _ _ A hfg hflat hcover
  have hfield (i : ι) : IsField (A i) := by
    letI : Module.FaithfullyFlat (A i) F := hflat i
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro a ha
    have hne : algebraMap (A i) F a ≠ 0 := by
      intro h
      apply ha
      exact Subtype.ext h
    have hu : IsUnit (algebraMap (A i) F a) := isUnit_iff_ne_zero.mpr hne
    exact isUnit_iff_exists_inv.mp (IsUnit.of_map (algebraMap (A i) F) a hu)
  refine ⟨hfield, ⟨?_⟩⟩
  intro x
  obtain ⟨i, hx⟩ := hcover x
  letI : Field (A i) := (hfield i).toField
  letI : Algebra.FiniteType k (A i) := (Subalgebra.fg_iff_finiteType (A i)).mp (hfg i)
  letI : Module.Finite k (A i) := finite_of_finite_type_of_isJacobsonRing k (A i)
  exact (IsAlgebraic.of_finite (R := k) (⟨x, hx⟩ : A i)).algHom (A i).val
