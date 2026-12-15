import OMAStatements.S_mo_291502

namespace OMA.R_mo_291502_R1

open TensorProduct
open scoped BigOperators

-- Credit: @bigdegenenergy

/-- The field case of universal openness, and irreducibility over finitely generated primes.
The latter includes the generic fiber of every domain. Neither part requires coherence. -/
def H1 : Prop :=
  (∀ (K : Type) [Field K] (B : Type) [CommRing B] [Algebra K B],
    IsOpenMap (PrimeSpectrum.comap (algebraMap B (B ⊗[K] PowerSeries K)))) ∧
  (∀ (A : Type) [CommRing A] (p : PrimeSpectrum A), p.asIdeal.FG →
    IsIrreducible (PrimeSpectrum.comap (algebraMap A (PowerSeries A)) ⁻¹' {p}))

/-- The openness remainder: images of principal opens after base change from a coherent
ring that is not a field. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A], OMA.S_mo_291502.IsCoherentRing A → ¬ IsField A →
    ∀ (B : Type) [CommRing B] [Algebra A B] (f : B ⊗[A] PowerSeries A),
      IsOpen (PrimeSpectrum.comap (algebraMap B (B ⊗[A] PowerSeries A)) ''
        (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (B ⊗[A] PowerSeries A))))

/-- The connectedness remainder: fibers over primes that are not finitely generated. -/
def H3 : Prop :=
  ∀ (A : Type) [CommRing A], OMA.S_mo_291502.IsCoherentRing A →
    ∀ p : PrimeSpectrum A, ¬ p.asIdeal.FG →
      IsConnected (PrimeSpectrum.comap (algebraMap A (PowerSeries A)) ⁻¹' {p})

/-- The coefficientwise quotient kernel is contained in every point of the fiber: using a
fixed finite generating family, coefficientwise linear combinations assemble into one finite
linear combination of power series. -/
theorem quotient_kernel_le_of_fg {A : Type} [CommRing A]
    (p : PrimeSpectrum A) (hp : p.asIdeal.FG) (q : PrimeSpectrum (PowerSeries A))
    (hq : PrimeSpectrum.comap (algebraMap A (PowerSeries A)) q = p) :
    RingHom.ker (PowerSeries.map (Ideal.Quotient.mk p.asIdeal)) ≤ q.asIdeal := by
  classical
  obtain ⟨d, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hp
  change Ideal.span (Set.range g) = p.asIdeal at hg
  intro f hf
  have hf0 := RingHom.mem_ker.mp hf
  have hc (n : ℕ) : PowerSeries.coeff n f ∈ Ideal.span (Set.range g) := by
    rw [hg, ← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
    rw [hf0, map_zero]
  choose c hc using fun n => Ideal.mem_span_range_iff_exists_fun.mp (hc n)
  have hsum : (∑ i : Fin d, PowerSeries.mk (fun n => c n i) * PowerSeries.C (g i)) = f := by
    apply PowerSeries.ext
    intro n
    simpa only [map_sum, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk] using hc n
  rw [← hsum]
  apply q.asIdeal.sum_mem
  intro i _
  apply q.asIdeal.mul_mem_left
  have hi : g i ∈ p.asIdeal := hg ▸ Ideal.subset_span (Set.mem_range_self i)
  rw [← hq] at hi
  exact hi

/-- The kernel of coefficientwise reduction is a prime lying over `p` and specializing to
every point of its fiber. -/
private theorem irreducible_fiber_of_fg {A : Type} [CommRing A]
    (p : PrimeSpectrum A) (hp : p.asIdeal.FG) :
    IsIrreducible (PrimeSpectrum.comap (algebraMap A (PowerSeries A)) ⁻¹' {p}) := by
  letI : p.asIdeal.IsPrime := p.isPrime
  let f := PowerSeries.map (Ideal.Quotient.mk p.asIdeal)
  let z := PrimeSpectrum.comap f (⊥ : PrimeSpectrum (PowerSeries (A ⧸ p.asIdeal)))
  have hz : PrimeSpectrum.comap (algebraMap A (PowerSeries A)) z = p := by
    apply PrimeSpectrum.ext
    ext a
    change f (PowerSeries.C a) ∈ (⊥ : PrimeSpectrum (PowerSeries (A ⧸ p.asIdeal))).asIdeal ↔
      a ∈ p.asIdeal
    have hfC : f (PowerSeries.C a) = PowerSeries.C (Ideal.Quotient.mk p.asIdeal a) := by
      apply PowerSeries.ext
      intro n
      by_cases hn : n = 0 <;> simp [f, PowerSeries.coeff_C, hn]
    rw [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot, hfC, ← Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      simpa only [PowerSeries.constantCoeff_C, map_zero] using
        congrArg PowerSeries.constantCoeff h
    · intro h
      rw [h, map_zero]
  have hzmem : z ∈ PrimeSpectrum.comap (algebraMap A (PowerSeries A)) ⁻¹' {p} :=
    Set.mem_singleton_iff.mpr hz
  have hle (q : PrimeSpectrum (PowerSeries A))
      (hq : q ∈ PrimeSpectrum.comap (algebraMap A (PowerSeries A)) ⁻¹' {p}) : z ≤ q := by
    change z.asIdeal ≤ q.asIdeal
    dsimp only [z]
    rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot, ← RingHom.ker_eq_comap_bot]
    exact quotient_kernel_le_of_fg p hp q (Set.mem_singleton_iff.mp hq)
  refine ⟨⟨z, hzmem⟩, ?_⟩
  intro U V hU hV hneU hneV
  obtain ⟨u, hu, huU⟩ := hneU
  obtain ⟨v, hv, hvV⟩ := hneV
  exact ⟨z, hzmem, ((PrimeSpectrum.le_iff_specializes z u).mp (hle u hu)).mem_open hU huU,
    ((PrimeSpectrum.le_iff_specializes z v).mp (hle v hv)).mem_open hV hvV⟩

/-- The special cases are unconditional. -/
theorem proved_special_cases : H1 := by
  constructor
  · intro K _ B _ _
    exact PrimeSpectrum.isOpenMap_comap_algebraMap_tensorProduct_of_field
  · intro A _ p hp
    exact irreducible_fiber_of_fg p hp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_291502.main := by
  classical
  intro h1 h2 h3 A _ hA
  constructor
  · intro B _ _
    by_cases hK : IsField A
    · letI : Field A := hK.toField
      exact h1.1 A B
    · apply PrimeSpectrum.isTopologicalBasis_basic_opens.isOpenMap_iff.mpr
      rintro _ ⟨f, rfl⟩
      exact h2 A hA hK B f
  · intro p
    by_cases hp : p.asIdeal.FG
    · exact (h1.2 A p hp).isConnected
    · exact h3 A hA p hp

end OMA.R_mo_291502_R1
