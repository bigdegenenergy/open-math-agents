import OMAStatements.S_mo_389735

-- Credit: @bigdegenenergy

open IsLocalRing

namespace OMAProof389735

theorem decomp {O : Type*} [CommRing O] (g N : ℕ) (s : MvPowerSeries (Fin g) O) :
    ∃ (p : MvPolynomial (Fin g) O) (q : Fin g → MvPowerSeries (Fin g) O),
      s = (p : MvPowerSeries (Fin g) O) + ∑ i, MvPowerSeries.X i ^ (N + 1) * q i := by
  classical
  have key : ∀ T : Finset (Fin g), ∃ q : Fin g → MvPowerSeries (Fin g) O,
      ∀ m : Fin g →₀ ℕ, (∃ i ∈ T, N < m i) →
        MvPowerSeries.coeff m (s - ∑ i, MvPowerSeries.X i ^ (N + 1) * q i) = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, fun m ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)⟩
    | insert j T hj ih =>
      obtain ⟨q, hq⟩ := ih
      set u := s - ∑ i, MvPowerSeries.X i ^ (N + 1) * q i with hu
      let ulow : MvPowerSeries (Fin g) O :=
        fun m => if m j < N + 1 then MvPowerSeries.coeff m u else 0
      have hcl : ∀ m, MvPowerSeries.coeff m ulow =
          if m j < N + 1 then MvPowerSeries.coeff m u else 0 := fun m => rfl
      have hd : MvPowerSeries.X j ^ (N + 1) ∣ u - ulow := by
        rw [MvPowerSeries.X_pow_dvd_iff]
        intro m hm
        rw [map_sub, hcl, if_pos hm, sub_self]
      obtain ⟨w, hw⟩ := hd
      refine ⟨fun i => q i + if i = j then w else 0, ?_⟩
      have hsum : s - ∑ i, MvPowerSeries.X i ^ (N + 1) * (q i + if i = j then w else 0)
          = ulow := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [← hw]
        rw [hu]; ring
      intro m hm
      rw [hsum, hcl]
      obtain ⟨i, hi, hmi⟩ := hm
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · rw [if_neg (by omega)]
      · rw [hq m ⟨i, hiT, hmi⟩, ite_self]
  obtain ⟨q, hq⟩ := key Finset.univ
  let n : Fin g →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => N)
  refine ⟨MvPowerSeries.trunc' O n (s - ∑ i, MvPowerSeries.X i ^ (N + 1) * q i), q, ?_⟩
  have : ((MvPowerSeries.trunc' O n (s - ∑ i, MvPowerSeries.X i ^ (N + 1) * q i) :
      MvPolynomial (Fin g) O) : MvPowerSeries (Fin g) O)
      = s - ∑ i, MvPowerSeries.X i ^ (N + 1) * q i := by
    ext m
    rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc']
    split_ifs with h
    · rfl
    · symm
      apply hq
      rw [Finsupp.le_def] at h
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, Finset.mem_univ _, by simpa [n] using hi⟩
  rw [this]; ring

end OMAProof389735

open MvPowerSeries.WithPiTopology in
theorem OMA.solution : type_of% @OMA.S_mo_389735.main := by
  intro O _ _ _ _ R _ _ _ _ _ _ g X _ _ _ _ _ _ hfin hact
  classical
  have hRfin : Module.Finite R X := by
    obtain ⟨G, hG⟩ := hfin.fg_top
    refine ⟨⟨G, ?_⟩⟩
    rw [eq_top_iff]
    rintro x -
    have hx : x ∈ Submodule.span (MvPowerSeries (Fin g) O) (G : Set X) := by
      rw [hG]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul s y _ hy =>
      obtain ⟨r, hr⟩ := hact s
      rw [hr]; exact Submodule.smul_mem _ r hy
  refine ⟨hRfin, ?_⟩
  have hr : ∀ i : Fin g, ∃ r : R, r ∈ maximalIdeal R ∧
      ∀ x : X, (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • x = r • x := by
    intro i
    by_cases hX : Subsingleton X
    · exact ⟨0, zero_mem _, fun x => Subsingleton.elim _ _⟩
    obtain ⟨r, hr⟩ := hact (MvPowerSeries.X i)
    refine ⟨r, ?_, hr⟩
    by_contra hrm
    have hu : IsUnit r := by
      by_contra h
      exact hrm ((IsLocalRing.mem_maximalIdeal r).mpr h)
    apply hX
    have htop : (⊤ : Submodule (MvPowerSeries (Fin g) O) X) ≤
        Ideal.span {(MvPowerSeries.X i : MvPowerSeries (Fin g) O)} • ⊤ := by
      intro x _
      obtain ⟨v, hv⟩ := hu
      have : x = (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • ((↑v⁻¹ : R) • x) := by
        rw [hr, ← hv, smul_smul, Units.mul_inv, one_smul]
      rw [this]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    have hjac : Ideal.span {(MvPowerSeries.X i : MvPowerSeries (Fin g) O)} ≤
        Ideal.jacobson (⊥ : Ideal (MvPowerSeries (Fin g) O)) := by
      rw [Ideal.span_le]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [SetLike.mem_coe, Ideal.mem_jacobson_bot]
      intro z
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ ⊤ hfin.fg_top htop hjac
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ (⊤ : Submodule (MvPowerSeries (Fin g) O) X) := Submodule.mem_top
    have hb : b ∈ (⊤ : Submodule (MvPowerSeries (Fin g) O) X) := Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at ha hb
    rw [ha, hb]
  choose r hrm hrx using hr
  letI : WithIdeal R := ⟨maximalIdeal R⟩
  letI : WithIdeal O := ⟨⊥⟩
  have hcomp : CompleteSpace R ∧ T2Space R :=
    (IsAdic.isAdicComplete_iff (I := maximalIdeal R) rfl).mp inferInstance
  haveI := hcomp.1
  haveI := hcomp.2
  have hφ : Continuous (algebraMap O R) := by
    refine (WithIdeal.uniformContinuous_of_map_le ?_).continuous
    rw [show (WithIdeal.i : Ideal O) = ⊥ from rfl, Ideal.map_bot]
    exact bot_le
  have ha : MvPowerSeries.HasEval r :=
    ⟨fun i => WithIdeal.isTopologicallyNilpotent_of_mem (hrm i),
      by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot⟩
  let ι0 := MvPowerSeries.eval₂Hom hφ ha
  have hι0X : ∀ i, ι0 (MvPowerSeries.X i) = r i := by
    intro i
    simp [ι0, MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]
  have hι0C : ∀ a, ι0 (MvPowerSeries.C a) = algebraMap O R a := by
    intro a
    simp [ι0, MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_C]
  let ι : MvPowerSeries (Fin g) O →ₐ[O] R :=
    { ι0 with
      commutes' := fun a => by
        have : algebraMap O (MvPowerSeries (Fin g) O) a = MvPowerSeries.C a := by
          simp [MvPowerSeries.algebraMap_apply]
        change ι0 (algebraMap O (MvPowerSeries (Fin g) O) a) = _
        rw [this, hι0C] }
  have hιX : ∀ i, ι (MvPowerSeries.X i) = r i := hι0X
  have hιC : ∀ a, ι (MvPowerSeries.C a) = algebraMap O R a := hι0C
  refine ⟨ι, ?_⟩
  have hXpow : ∀ (i : Fin g) (k : ℕ) (y : X),
      (MvPowerSeries.X i ^ k : MvPowerSeries (Fin g) O) • y = r i ^ k • y := by
    intro i k
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; simp only [pow_succ, mul_smul, hrx, ih]
  have hpoly : ∀ (p : MvPolynomial (Fin g) O) (y : X),
      (p : MvPowerSeries (Fin g) O) • y = ι p • y := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro y
      rw [MvPolynomial.coe_C, hιC, algebraMap_smul]
      have : (MvPowerSeries.C a : MvPowerSeries (Fin g) O)
          = algebraMap O (MvPowerSeries (Fin g) O) a := by
        simp [MvPowerSeries.algebraMap_apply]
      rw [this, algebraMap_smul]
    | add p q hp hq =>
      intro y
      rw [MvPolynomial.coe_add, map_add, add_smul, add_smul, hp, hq]
    | mul_X p i hp =>
      intro y
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, mul_smul, mul_smul, hrx, hp,
        hιX]
  intro s x
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := R) (M := X) (maximalIdeal R)
    (maximalIdeal.isMaximal R).ne_top
  rw [← sub_eq_zero]
  have hmem : s • x - ι s • x ∈ (⨅ i : ℕ, (maximalIdeal R ^ i • ⊤ : Submodule R X)) := by
    rw [Submodule.mem_iInf]
    intro N
    obtain ⟨p, q, hs⟩ := OMAProof389735.decomp g N s
    rw [hs, add_smul, map_add, add_smul, hpoly, add_sub_add_left_eq_sub, Finset.sum_smul,
      map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    rw [mul_smul, hXpow, map_mul, map_pow, hιX, mul_smul, ← smul_sub]
    exact Submodule.smul_mem_smul
      (Ideal.pow_le_pow_right (Nat.le_succ N) (Ideal.pow_mem_pow (hrm i) (N + 1)))
      Submodule.mem_top
  rw [hK] at hmem
  exact (Submodule.mem_bot R).mp hmem
