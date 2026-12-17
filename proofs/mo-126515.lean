import OMAStatements.S_mo_126515
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.AlgebraicGeometry.Limits

open OMA.S_mo_126515

namespace OMA.P_mo_126515

open AlgebraicGeometry CategoryTheory DirectSum

universe u

lemma spec_finite {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A] (a : A) :
    (spectrum ℂ a).Finite := by
  apply (Module.End.finite_spectrum (Algebra.lmul ℂ A a)).subset
  intro c hc
  rw [spectrum.mem_iff] at hc ⊢
  intro hu
  apply hc
  have h : algebraMap ℂ (Module.End ℂ A) c - Algebra.lmul ℂ A a
      = Algebra.lmul ℂ A (algebraMap ℂ A c - a) := by
    rw [map_sub, AlgHom.commutes]
  rw [h] at hu
  obtain ⟨w, hw⟩ := hu
  have h2 := congrArg (fun F : Module.End ℂ A => F 1) w.val_inv
  change w.val (w.inv 1) = 1 at h2
  rw [hw] at h2
  have h3 : (algebraMap ℂ A c - a) * (w.inv 1) = 1 := by rw [sub_mul]; simpa using h2
  exact ⟨⟨_, _, h3, by rw [mul_comm]; exact h3⟩, rfl⟩

lemma limit_unit {A : ℕ → Type u} [∀ n, CommRing (A n)] [∀ n, Algebra ℂ (A n)]
    {R : Type u} [CommRing R] [Algebra ℂ R]
    (f : ∀ n, A (n + 1) →ₐ[ℂ] A n) (p : ∀ n, R →ₐ[ℂ] A n) (hp : IsTowerLimit f p)
    (r : R) (hr : ∀ n, IsUnit (p n r)) : IsUnit r := by
  obtain ⟨y, hy⟩ := hp.2.2 (fun n => (((hr n).unit⁻¹ : (A n)ˣ) : A n)) (by
    intro n
    symm
    apply Units.inv_eq_of_mul_eq_one_left
    rw [IsUnit.unit_spec, ← hp.1 r n, ← map_mul, (hr (n + 1)).val_inv_mul, map_one])
  have : y * r = 1 := hp.2.1 _ _ (fun n => by
    rw [map_mul, hy, map_one, (hr n).val_inv_mul])
  exact ⟨⟨r, y, by rw [mul_comm]; exact this, this⟩, rfl⟩

lemma exists_good (S : ℕ → Set ℂ) (hS : ∀ n, (S n).Finite) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ n, c ∉ S n := by
  by_contra h
  push_neg at h
  apply not_countable_complex
  have hsub : (Set.univ : Set ℂ) ⊆ {0} ∪ ⋃ n, S n := by
    intro c _
    by_cases hc : c = 0
    · simp [hc]
    · obtain ⟨n, hn⟩ := h c hc
      exact Or.inr (Set.mem_iUnion.2 ⟨n, hn⟩)
  exact ((Set.countable_singleton (0 : ℂ)).union
    (Set.countable_iUnion fun n => (hS n).countable)).mono hsub

lemma nil_of_unit {R : Type*} [CommRing R] [Algebra ℂ R] (𝒜 : ℕ → Submodule ℂ R)
    [GradedAlgebra 𝒜] {x : R} {d : ℕ} (hx : x ∈ 𝒜 d) (hd : 0 < d) {c : ℂ}
    (hu : IsUnit (algebraMap ℂ R c - x)) : IsNilpotent x := by
  classical
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  set a := algebraMap ℂ R c with ha
  have ha0 : a ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 c
  have H : ∀ m, a * (decompose 𝒜 y m : R) - (if d ≤ m then x * (decompose 𝒜 y (m - d) : R)
      else 0) = (decompose 𝒜 (1 : R) m : R) := by
    intro m
    have := congrArg (GradedRing.proj 𝒜 m) hy
    rw [sub_mul, map_sub, GradedRing.proj_apply, GradedRing.proj_apply,
      GradedRing.proj_apply, coe_decompose_mul_of_left_mem_of_le 𝒜 ha0 (Nat.zero_le m),
      Nat.sub_zero, coe_decompose_mul_of_left_mem 𝒜 m hx] at this
    exact this
  have key : ∀ k : ℕ, a ^ (k + 1) * (decompose 𝒜 y (k * d) : R) = x ^ k := by
    intro k
    induction k with
    | zero =>
      have h0 := H 0
      rw [if_neg (by omega), sub_zero,
        decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)] at h0
      rw [Nat.zero_mul]; simpa using h0
    | succ k ih =>
      have h1 := H ((k + 1) * d)
      rw [if_pos (by nlinarith), decompose_of_mem_ne 𝒜 (SetLike.one_mem_graded 𝒜)
        (by positivity), sub_eq_zero] at h1
      have e : (k + 1) * d - d = k * d := by rw [Nat.succ_mul, Nat.add_sub_cancel]
      rw [e] at h1
      calc a ^ (k + 1 + 1) * (decompose 𝒜 y ((k + 1) * d) : R)
          = a ^ (k + 1) * (a * (decompose 𝒜 y ((k + 1) * d) : R)) := by ring
        _ = a ^ (k + 1) * (x * (decompose 𝒜 y (k * d) : R)) := by rw [h1]
        _ = x * (a ^ (k + 1) * (decompose 𝒜 y (k * d) : R)) := by ring
        _ = x ^ (k + 1) := by rw [ih]; ring
  set N := (decompose 𝒜 y).support.sup id
  refine ⟨N + 1, ?_⟩
  have hz : decompose 𝒜 y ((N + 1) * d) = 0 := by
    rw [← DFinsupp.notMem_support_iff]
    intro hm
    have := Finset.le_sup (f := id) hm
    simp only [id] at this
    nlinarith
  rw [← key (N + 1), hz]
  simp

lemma nil_key {A : ℕ → Type u} [∀ n, CommRing (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, FiniteDimensional ℂ (A n)]
    {R : Type u} [CommRing R] [Algebra ℂ R]
    (f : ∀ n, A (n + 1) →ₐ[ℂ] A n) (p : ∀ n, R →ₐ[ℂ] A n) (hp : IsTowerLimit f p)
    (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜] {x : R} {d : ℕ} (hx : x ∈ 𝒜 d)
    (hd : 0 < d) : IsNilpotent x := by
  obtain ⟨c, -, hc⟩ := exists_good (fun n => spectrum ℂ (p n x)) (fun n => spec_finite _)
  apply nil_of_unit 𝒜 hx hd (c := c)
  apply limit_unit f p hp
  intro n
  have := hc n
  rw [spectrum.mem_iff, not_not] at this
  rw [map_sub, AlgHom.commutes]
  exact this

lemma proj_empty {A : ℕ → Type u} [∀ n, CommRing (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, FiniteDimensional ℂ (A n)]
    {R : Type u} [CommRing R] [Algebra ℂ R]
    (f : ∀ n, A (n + 1) →ₐ[ℂ] A n) (p : ∀ n, R →ₐ[ℂ] A n) (hp : IsTowerLimit f p)
    (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜] : IsEmpty (Proj 𝒜) := by
  refine ⟨fun P => ?_⟩
  let P' : ProjectiveSpectrum 𝒜 := P
  apply P'.not_irrelevant_le
  intro r hr
  refine HomogeneousIdeal.mem_iff.1 ?_
  rw [P'.asHomogeneousIdeal.isHomogeneous.mem_iff]
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hr
    rw [hr]
    exact zero_mem _
  · obtain ⟨k, hk⟩ := nil_key f p hp 𝒜 (SetLike.coe_mem (decompose 𝒜 r i)) hi
    exact P'.isPrime.mem_of_pow_mem k (by rw [hk]; exact zero_mem _)

end OMA.P_mo_126515

theorem OMA.solution : type_of% @OMA.S_mo_126515.main := by
  intro A B _ _ _ _ _ _ f g R S _ _ _ _ p q T e 𝒜 _ ℬ _ hp hq _ _ _ _ _
  haveI := OMA.P_mo_126515.proj_empty f p hp 𝒜
  haveI := OMA.P_mo_126515.proj_empty g q hq ℬ
  exact ⟨CategoryTheory.Limits.IsInitial.uniqueUpToIso
    (AlgebraicGeometry.isInitialOfIsEmpty (X := AlgebraicGeometry.Proj 𝒜))
    (AlgebraicGeometry.isInitialOfIsEmpty (X := AlgebraicGeometry.Proj ℬ))⟩
