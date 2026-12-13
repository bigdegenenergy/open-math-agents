import OMAStatements.S_mo_102013
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_102013

namespace OMA.P_mo_102013

abbrev cr (C : CommRingData) : CommRing C.R :=
  letI : Add C.R := ⟨C.add⟩
  letI : Mul C.R := ⟨C.mul⟩
  letI : Neg C.R := ⟨C.neg⟩
  letI : Zero C.R := ⟨C.zero⟩
  letI : One C.R := ⟨C.one⟩
  CommRing.ofMinimalAxioms C.add_assoc C.zero_add
    (fun a => (C.add_comm _ _).trans (C.add_neg_cancel a))
    C.mul_assoc C.mul_comm C.one_mul C.left_distrib

theorem cadd (C : CommRingData) (a b : C.R) :
    letI := cr C; C.add a b = a + b := rfl
theorem cmul (C : CommRingData) (a b : C.R) :
    letI := cr C; C.mul a b = a * b := rfl
theorem cneg (C : CommRingData) (a : C.R) :
    letI := cr C; C.neg a = -a := rfl
theorem czero (C : CommRingData) : letI := cr C; C.zero = (0 : C.R) := rfl
theorem cone (C : CommRingData) : letI := cr C; C.one = (1 : C.R) := rfl

theorem unitChart {R : Type} [CommRing R] {x y z v : R}
    (h : x*x = y*z) (hu : y*v = 1) :
    -(y * -(x*v)) = x ∧ y * (-(x*v) * -(x*v)) = z ∧
    (∀ t, -(y*t) = x → t = -(x*v)) := by
  have hv : x*v*x*v = z*v := by
    linear_combination v^2 * h + z*v * hu
  refine ⟨by linear_combination x * hu, ?_, ?_⟩
  · linear_combination y * hv + z * hu
  · intro t ht
    linear_combination -v * ht - t * hu

end OMA.P_mo_102013

open OMA.P_mo_102013

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_102013.main := by
  intro C
  letI := cr C
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro x y z
    refine ⟨C.add_neg_cancel x, ⟨?_, ?_⟩⟩
    · intro H
      have h := H 0 0
      simp only [mat2Mul, sl2Mat, OnNilpCone2, cadd, cmul, cneg, czero] at h ⊢
      linear_combination h
    · intro h i j
      fin_cases i <;> fin_cases j <;>
        simp only [mat2Mul, sl2Mat, OnNilpCone2, cadd, cmul, cneg, czero] at h ⊢
      all_goals first | (ring; done) | linear_combination h
  · intro y t
    constructor
    · simp only [springerProj0, OnNilpCone2, cmul, cneg]
      ring
    · intro i
      fin_cases i <;> simp [springerProj0, mat2Vec, sl2Mat, cadd, cmul, cneg, cone, czero] <;> ring
  · intro z s
    constructor
    · simp only [springerProj1, OnNilpCone2, cmul, cneg]
      ring
    · intro i
      fin_cases i <;> simp [springerProj1, mat2Vec, sl2Mat, cadd, cmul, cneg, cone, czero] <;> ring
  · intro y z s t h
    simp only [springerProj0, springerProj1, Prod.mk.injEq, cmul, cneg, cone] at h ⊢
    have hsq : (s*t)^2 = 1 := by rw [h, one_pow]
    have forward (hz : z = y*(t*t)) : y = z*(s*s) := by
      linear_combination -(s*s)*hz - y*hsq
    refine ⟨⟨forward, fun hy => ?_⟩, fun hz => ⟨?_, forward hz, hz.symm⟩⟩
    · linear_combination -(t*t)*hy - z*hsq
    · linear_combination s*hz + y*t*h
  · intro y t
    simp [springerProj0, InBl0ChartY, cmul, cneg]
  · intro x y z X Z h
    simp only [InBl0ChartY, cmul] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [OnNilpCone2, springerProj0, cmul, cneg] <;> ring
  · intro z s
    simp [springerProj1, InBl0ChartZ, cmul, cneg]
  · intro x y z X Y h
    simp only [InBl0ChartZ, cmul] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [OnNilpCone2, springerProj1, cmul, cneg] <;> ring
  · intro x y z Y Z h
    simp only [InBl0ChartX, InBl0ChartY, InBl0ChartZ, OnNilpCone2, cmul, cone] at h ⊢
    obtain ⟨rfl, rfl, h⟩ := h
    refine ⟨?_, ⟨?_, ?_, trivial⟩, ⟨?_, ?_, trivial⟩⟩
    all_goals first | linear_combination -(x*x)*h | linear_combination -x*h |
      linear_combination -x*Z*h | linear_combination -x*Y*h
  · intro y t
    simp [springerProj0, cmul, cneg, czero, Prod.mk.injEq]
    exact ⟨fun h => h.2.1, fun h => by simp [h]⟩
  · intro z s
    simp [springerProj1, cmul, cneg, czero, Prod.mk.injEq]
    exact ⟨fun h => h.2.2, fun h => by simp [h]⟩
  · intro x y z v h hu
    simp only [OnNilpCone2, springerProj0, Prod.mk.injEq, true_and, cmul, cneg, cone] at *
    obtain ⟨hx, hz, ht⟩ := unitChart h hu
    exact ⟨⟨hx, hz⟩, fun y' t ⟨he, rfl, _⟩ => ⟨rfl, ht t he⟩⟩
  · intro x y z v h hu
    simp only [OnNilpCone2, springerProj1, Prod.mk.injEq, and_true, cmul, cneg, cone] at *
    obtain ⟨hx, hy, ht⟩ := unitChart (show x*x = z*y by rw [mul_comm z y, h]) hu
    exact ⟨⟨hx, hy⟩, fun z' s ⟨he, _, rfl⟩ => ⟨rfl, ht s he⟩⟩
  · intro x y z v h hu
    simp only [OnNilpCone2, cmul, cneg, cone] at *
    have hs : (x*v)^2 = 1 := by rw [hu, one_pow]
    have hy : y*(z*(v*v)) = 1 := by linear_combination hs - v^2*h
    have hz : z*(y*(v*v)) = 1 := by linear_combination hy
    refine ⟨hy, hz, ?_, (unitChart h hy).2.1.symm⟩
    linear_combination (x*v)^2*hy + hs
  · simp [sl3MinNilp, cadd, czero]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [mat3Mul, sl3MinNilp, cadd, cmul, czero, cone]
  · intro a
    refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
      simp [mat3Vec, sl3MinNilp, sl3FlagLine, cadd, cmul, cneg, czero, cone]
  · intro a b hab l H
    have h0 := H 0
    have h1 := H 1
    simp [sl3FlagLine, cmul, cone] at h0 h1
    exact hab (by simpa [← h0] using h1)
  · intro h
    simp only [sl3MinNilp, cmul, czero, cone] at *
    refine ⟨by simpa using h, ?_, ?_⟩
    · intro l H
      have h0 := H 0
      have h1 := H 1
      simp [sl3FlagLine, cmul, cone, czero] at h0 h1
      exact h (h0.trans h1.symm)
    · intro Z H i j
      simpa using (H i j).symm
  · intro S m k g v f u hg hf hv
    letI := cr S
    simp only [OMA.S_mo_102013.IsRegular, cmul, cone] at *
    have he (i : Fin m) : (u i*v)*f k = f i := by
      rw [hf k, hf i]
      linear_combination (g*u i)*hv
    refine ⟨he, fun r hr i => ?_⟩
    have hi := hr i
    rw [hf k, hf i] at hi
    have hh : r i * u k = u i := hg _ _ (by linear_combination hi)
    linear_combination v*hh - r i*hv
