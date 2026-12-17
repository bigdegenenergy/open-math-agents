import OMAStatements.S_mo_461286

open OMA.S_mo_461286
open Filter Set
open scoped Topology

namespace OMA.P_mo_461286

private lemma exists_nonselfinverse :
    ∃ χ : DirichletCharacter ℂ 5, χ.IsPrimitive ∧ χ ≠ χ⁻¹ := by
  have h4 : (4 : ZMod 5) ≠ 1 := by decide
  obtain ⟨χ, hχ⟩ :=
    DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ h4
  have h2unit : IsUnit (2 : ZMod 5) :=
    (ZMod.isUnit_prime_iff_not_dvd Nat.prime_two).mpr (by decide)
  have h4unit : IsUnit (4 : ZMod 5) := by
    rw [show (4 : ZMod 5) = 2 * 2 by decide]
    exact h2unit.mul h2unit
  have hn : χ ≠ 1 := by
    intro h
    exact hχ (h ▸ MulChar.one_apply h4unit)
  have h5 : Nat.Prime 5 := by decide
  have hprim : χ.IsPrimitive := by
    rcases (Nat.dvd_prime h5).mp χ.conductor_dvd_level with h | h
    · exact (hn ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h)).elim
    · exact h
  refine ⟨χ, hprim, ?_⟩
  intro h
  have hprod : χ * χ = 1 := by calc
    χ * χ = χ * χ⁻¹ := congrArg (χ * ·) h
    _ = 1 := mul_inv_cancel _
  apply hχ
  have he := congrArg (fun ψ : DirichletCharacter ℂ 5 => ψ (2 : ZMod 5)) hprod
  change (χ * χ) (2 : ZMod 5) = (1 : DirichletCharacter ℂ 5) (2 : ZMod 5) at he
  rw [MulChar.mul_apply, MulChar.one_apply h2unit, ← map_mul] at he
  exact he

private def rankOne (χ : DirichletCharacter ℂ 5) (h : χ.IsPrimitive) : HeckeCharacter :=
  ⟨5, by decide, χ, h, 0⟩

private def primeFive : Nat.Primes := ⟨5, by decide⟩

private lemma not_dvd_five {p : Nat.Primes} (hp : p ∉ ({primeFive} : Finset Nat.Primes)) :
    ¬ (p : ℕ) ∣ 5 := by
  intro hd
  exact hp (Finset.mem_singleton.mpr (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq p.property primeFive.property).mp hd)))

private lemma noTwist (D : HigherRankData) (χ : DirichletCharacter ℂ 5)
    (h : χ.IsPrimitive) (hi : χ⁻¹.IsPrimitive) (hne : χ ≠ χ⁻¹) :
    NoTwist D (n := 0) (m := 0) (rankOne χ h) (rankOne χ⁻¹ hi) := by
  intro e t he
  cases e
  have hc := congrArg
    (fun ψ : HeckeCharacter => (⟨ψ.conductor, ψ.character⟩ : Σ N, DirichletCharacter ℂ N)) he
  exact hne (Sigma.mk.inj_iff.mp hc).2.eq

private lemma rankOne_hasProd (D : HigherRankData) (χ : DirichletCharacter ℂ 5)
    (h : χ.IsPrimitive) (hi : χ⁻¹.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun p : {p : Nat.Primes // p ∉ ({primeFive} : Finset Nat.Primes)} =>
        localFactor D (n := 0) (m := 0) (rankOne χ h) (rankOne χ⁻¹ hi) p.val s)
      (DirichletCharacter.LFunctionTrivChar 5 s) := by
  classical
  let f (p : Nat.Primes) := (1 - (1 : DirichletCharacter ℂ 5) p * (p : ℂ) ^ (-s))⁻¹
  have hf : HasProd f (DirichletCharacter.LFunctionTrivChar 5 s) := by
    rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries _ hs]
    exact DirichletCharacter.LSeries_eulerProduct_hasProd (1 : DirichletCharacter ℂ 5) hs
  have hrest : HasProd (fun p : {p : Nat.Primes // p ∉ ({primeFive} : Finset Nat.Primes)} =>
      f p.val) (DirichletCharacter.LFunctionTrivChar 5 s) := by
    apply hasProd_subtype_iff_of_mulSupport_subset
      (s := {p : Nat.Primes | p ∉ ({primeFive} : Finset Nat.Primes)}) _ |>.mpr hf
    intro p hp hbad
    have hp5 : p = primeFive := by simpa using hbad
    subst p
    apply hp
    change f primeFive = 1
    have hnonunit : ¬ IsUnit ((primeFive : ℕ) : ZMod 5) :=
      fun hu => (ZMod.isUnit_prime_iff_not_dvd primeFive.property).mp hu (dvd_refl 5)
    have hzero : (1 : DirichletCharacter ℂ 5) ((primeFive : ℕ) : ZMod 5) = 0 :=
      MulChar.map_nonunit _ hnonunit
    change (1 - (1 : DirichletCharacter ℂ 5) ((primeFive : ℕ) : ZMod 5) *
      (primeFive : ℂ) ^ (-s))⁻¹ = 1
    rw [hzero, zero_mul, sub_zero, inv_one]
  apply hrest.congr_fun
  intro p
  let a : ZMod 5 := (p.val : ℕ)
  let q : ℂ := (p.val : ℕ)
  change (∏ i : Fin 1, ∏ j : Fin 1,
    (1 - (χ a * q ^ (-(0 : ℂ))) * (χ⁻¹ a * q ^ (-(0 : ℂ))) * q ^ (-s)))⁻¹ =
    (1 - (1 : DirichletCharacter ℂ 5) a * q ^ (-s))⁻¹
  simp only [Fin.prod_univ_one, neg_zero, Complex.cpow_zero, mul_one]
  rw [← MulChar.mul_apply, mul_inv_cancel]

private lemma meromorphicZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  by_cases h : s = 1
  · subst s
    have h₀ : MeromorphicAt completedRiemannZeta₀ (1 : ℂ) :=
      (differentiable_completedZeta₀.analyticAt 1).meromorphicAt
    have hg : MeromorphicAt (fun z => (Complex.Gammaℝ z)⁻¹) (1 : ℂ) :=
      (Complex.differentiable_Gammaℝ_inv.analyticAt 1).meromorphicAt
    have hΛ : MeromorphicAt completedRiemannZeta (1 : ℂ) := by
      simp_rw [show completedRiemannZeta =
        (fun z => completedRiemannZeta₀ z - 1 / z - 1 / (1 - z)) from
        funext completedRiemannZeta_eq]
      fun_prop
    refine (hΛ.mul hg).congr ?_
    filter_upwards [nhdsWithin_le_nhds
      (continuousAt_id.eventually_ne (show (1 : ℂ) ≠ 0 by norm_num))] with z hz
    change completedRiemannZeta z * (Complex.Gammaℝ z)⁻¹ = riemannZeta z
    rw [riemannZeta_def_of_ne_zero (show z ≠ 0 from hz), div_eq_mul_inv]
  · exact (analyticOn_riemannZeta s (mem_compl_singleton_iff.mpr h)).meromorphicAt

private lemma meromorphicTriv : MeromorphicOn (DirichletCharacter.LFunctionTrivChar 5)
    (Set.univ : Set ℂ) := by
  intro s _
  have hpow : Differentiable ℂ (fun z : ℂ => (5 : ℂ) ^ (-z)) :=
    (differentiable_neg : Differentiable ℂ (fun z : ℂ => -z)).const_cpow
      (.inl (by norm_num))
  have heuler : AnalyticAt ℂ (fun z : ℂ => 1 - (5 : ℂ) ^ (-z)) s :=
    analyticAt_const.sub (hpow.analyticAt s)
  refine (heuler.meromorphicAt.mul (meromorphicZeta s)).congr ?_
  have hs : ∀ᶠ z in 𝓝[≠] s, z ≠ (1 : ℂ) := by
    by_cases h : s = 1
    · subst s
      exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (continuousAt_id.eventually_ne h)
  filter_upwards [hs] with z hz
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz,
    (show Nat.Prime 5 by decide).primeFactors, Finset.prod_singleton]
  norm_num

private lemma not_analyticAt_one :
    ¬ AnalyticAt ℂ (DirichletCharacter.LFunctionTrivChar 5) 1 := by
  intro h
  have h₀ : Tendsto (fun s : ℂ => (s - 1) * DirichletCharacter.LFunctionTrivChar 5 s)
      (𝓝[≠] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℂ => (s - 1) * DirichletCharacter.LFunctionTrivChar 5 s) 1 :=
      (continuousAt_id.sub continuousAt_const).mul h.continuousAt
    simpa using hc.continuousWithinAt.tendsto
  have hres := DirichletCharacter.LFunctionTrivChar_residue_one (N := 5)
  rw [(show Nat.Prime 5 by decide).primeFactors, Finset.prod_singleton] at hres
  have he := tendsto_nhds_unique h₀ hres
  norm_num at he

theorem refute (D : HigherRankData) : ¬ Claim D := by
  intro h
  obtain ⟨χ, hχ, hne⟩ := exists_nonselfinverse
  have hi : χ⁻¹.IsPrimitive := χ.conductor_inv.trans hχ
  apply not_analyticAt_one
  apply h (n := 0) (m := 0) (rankOne χ hχ) (rankOne χ⁻¹ hi)
    (noTwist D χ hχ hi hne) {primeFive} _ (DirichletCharacter.LFunctionTrivChar 5) _ 1
  · exact Complex.one_re
  · intro p hp
    exact ⟨not_dvd_five hp, not_dvd_five hp⟩
  · exact ⟨meromorphicTriv, 1, fun _ hs => rankOne_hasProd D χ hχ hi hs⟩

end OMA.P_mo_461286

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461286.main) := by
  intro h
  let D : HigherRankData :=
    { classes := fun _ => Empty
      twist := fun {_} _ a => a
      unramified := fun {_} _ _ => False
      satake := fun {_} _ _ _ => 1 }
  exact OMA.P_mo_461286.refute D (h D)
