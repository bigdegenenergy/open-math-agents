import OMAStatements.S_mo_281949

open OMA.S_mo_281949

namespace OMA.P_mo_281949
open Polynomial

theorem reesMap_mem {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (I : Ideal R)
    (p : rees I) : ((p : R[X]).map f) ∈ rees (I.map f) := by
  intro n
  rw [coeff_map, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem f (p.2 n)

noncomputable def reesMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (I : Ideal R) :
    rees I →+* rees (I.map f) :=
  ((mapRingHom f).comp (rees I).subtype).codRestrict _ (reesMap_mem f I)

theorem reesMap_surj {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (I : Ideal R) : Function.Surjective (reesMap f I) := by
  intro p
  have h : ∀ n, ∃ a, a ∈ I ^ n ∧ f a = (p : S[X]).coeff n := by
    intro n
    have := p.2 n
    rw [← Ideal.map_pow] at this
    exact (Ideal.mem_map_iff_of_surjective f hf).1 this
  choose g hg1 hg2 using h
  let P : R[X] := ∑ n ∈ (p : S[X]).support, monomial n (g n)
  have hP : ∀ k, P.coeff k = if k ∈ (p : S[X]).support then g k else 0 := by
    intro k
    simp only [P, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨⟨P, ?_⟩, ?_⟩
  · intro k
    rw [hP k]
    split_ifs
    · exact hg1 k
    · exact zero_mem _
  · apply Subtype.ext
    ext k
    change (P.map f).coeff k = _
    rw [coeff_map, hP k]
    split_ifs with hk
    · exact hg2 k
    · rw [map_zero]
      exact (notMem_support_iff.mp hk).symm

end OMA.P_mo_281949

open OMA.P_mo_281949 in
theorem OMA.solution : type_of% @OMA.S_mo_281949.main := by
  intro R _ _ I x _ q m
  let J := Ideal.map (constants (Ideal.map q I)) (Ideal.map q m)
  let φ : rees I →+* Fiber (Ideal.map q I) (Ideal.map q m) :=
    (Ideal.Quotient.mk J).comp (reesMap q I)
  have hφ : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp (reesMap_surj q Ideal.Quotient.mk_surjective I)
  have H : ∀ a : rees I, a ∈ Ideal.map (constants I) m → φ a = 0 := by
    intro a ha
    have hle : Ideal.map (constants I) m ≤ RingHom.ker φ := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have e : reesMap q I (constants I r) = constants (Ideal.map q I) (q r) := by
        apply Subtype.ext
        change ((Polynomial.C r).map q) = Polynomial.C (q r)
        rw [Polynomial.map_C]
      change Ideal.Quotient.mk J (reesMap q I (constants I r)) = 0
      rw [e, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem q hr)
    exact hle ha
  let ψ : Fiber I m →+* Fiber (Ideal.map q I) (Ideal.map q m) :=
    Ideal.Quotient.lift (Ideal.map (constants I) m) φ H
  exact ringKrullDim_le_of_surjective ψ
    (Ideal.Quotient.lift_surjective_of_surjective _ H hφ)
