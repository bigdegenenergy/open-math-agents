import OMAStatements.S_mo_395289

open OMA.S_mo_395289

namespace OMA.P_mo_395289

noncomputable section

lemma parameterPowersInjective (p : ℕ) [Fact p.Prime] :
    Function.Injective (power (parameter p)) := by
  have hv : (parameter p : Base p) =
      algebraMap (Polynomial ℤ) (Base p) Polynomial.X := IsUnit.unit_spec _
  have hinj : Function.Injective (algebraMap (Polynomial ℤ) (Base p)) :=
    IsLocalization.injective (Base p) (residueIdeal p).primeCompl_le_nonZeroDivisors
  have horder : orderOf (parameter p) = 0 := by
    rw [orderOf_eq_zero_iff']
    intro n hn h
    have hval := congrArg (fun u : (Base p)ˣ => (u : Base p)) h
    change (parameter p : Base p) ^ n = 1 at hval
    have hx : (Polynomial.X : Polynomial ℤ) ^ n = 1 := hinj (by
      simpa only [map_pow, map_one, hv] using hval)
    have hz : n = 0 := by
      simpa using congrArg Polynomial.natDegree hx
    exact hn.ne' hz
  intro m n h
  exact (injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp horder))
    (Units.ext h)

variable {R : Type} [CommRing R] {v : Rˣ}

lemma qBinom_above (v : Rˣ) (n k : ℕ) (h : n < k) : qBinom v n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [qBinom, ih (k + 1) (by omega), ih k (by omega), mul_zero, mul_zero, add_zero]

lemma qBinom_diagonal (v : Rˣ) (n : ℕ) : qBinom v n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qBinom, qBinom_above v n (n + 1) (by omega), ih]
    simp [power]

lemma finite_degrees_iff (f : ℕ → Torus v →ₗ[R] R) :
    (∃ g : PBWDual v, ∀ i, g i = f i) ↔
      ∃ N : ℕ, ∀ (r : ℕ), N ≤ r → ∀ (i : ℕ) (a : Torus v),
        qBinom v (i + r) r * f (i + r) a = 0 := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨N, hN⟩ := g.support.bddAbove
    refine ⟨N + 1, ?_⟩
    intro r hr i a
    have hz : g (i + r) = 0 := Finsupp.notMem_support_iff.mp fun hi => by
      have hle : i + r ≤ N := hN hi
      omega
    rw [← hg, hz, LinearMap.zero_apply, mul_zero]
  · rintro ⟨N, hN⟩
    have hz (i : ℕ) (hi : N ≤ i) : f i = 0 := by
      ext a
      simpa only [zero_add, qBinom_diagonal, one_mul, LinearMap.zero_apply] using hN i hi 0 a
    refine ⟨Finsupp.onFinset (Finset.range N) f ?_, fun i => Finsupp.onFinset_apply⟩
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge (fun h => hi (hz i h)))

lemma weight_shift (m s : ℤ) (t : Torus v) :
    atWeight v m (shift v s t) = atWeight v (m + s) t := by
  obtain ⟨t, ht⟩ := t
  rfl

lemma coinduced_value {m : ℤ} {f : PBWDual v} (hf : f ∈ coinduced v m)
    (i : ℕ) (a : Torus v) :
    f i a = atWeight v m a * f i 1 := by
  simpa only [mul_one] using hf i a 1

def degreeVector (v : Rˣ) (m : ℤ) (i : ℕ) (r : R) : PBWDual v :=
  Finsupp.single i (r • (atWeight v m).toLinearMap)

lemma degreeVector_apply (m : ℤ) (i j : ℕ) (r : R) (a : Torus v) :
    degreeVector v m i r j a = if j = i then r * atWeight v m a else 0 := by
  by_cases h : j = i
  · subst j
    simp [degreeVector, smul_eq_mul]
  · simp [degreeVector, h]

lemma degreeVector_coinduced (m : ℤ) (i : ℕ) (r : R) :
    degreeVector v m i r ∈ coinduced v m := by
  intro j t a
  by_cases h : j = i
  · subst j
    simp [degreeVector_apply, mul_left_comm]
  · simp [degreeVector_apply, h]

lemma degreeVector_rightWeight (m : ℤ) (i : ℕ) (r : R) :
    degreeVector v m i r ∈ rightWeight v (m + 2 * (i : ℤ)) := by
  intro j t a
  by_cases h : j = i
  · subst j
    simp [degreeVector_apply, weight_shift, mul_left_comm, mul_comm]
  · simp [degreeVector_apply, h]

lemma coinduced_le_restrictedDual (m : ℤ) : coinduced v m ≤ restrictedDual v := by
  intro f hf
  have hsum : f.sum (fun i _ => degreeVector v m i (f i 1)) = f := by
    calc
      _ = f.sum Finsupp.single := by
        apply Finsupp.sum_congr
        intro i hi
        unfold degreeVector
        apply congrArg (Finsupp.single i)
        ext a
        simpa only [LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, mul_comm]
          using (coinduced_value hf i a).symm
      _ = f := f.sum_single
  rw [← hsum]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.mem_iSup_of_mem (m + 2 * (i : ℤ)) (degreeVector_rightWeight m i (f i 1))

lemma coinduced_eq_leftWeight (m : ℤ) :
    coinduced v m = restrictedDual v ⊓ leftWeight v (-m) := by
  rw [leftWeight, neg_neg]
  exact (inf_eq_right.mpr (coinduced_le_restrictedDual m)).symm

variable [IsDomain R]

lemma degree_eq_zero_of_weight_ne (hv : Function.Injective (power v)) {m w : ℤ}
    {f : PBWDual v} (hl : f ∈ coinduced v m) (hr : f ∈ rightWeight v w)
    (i : ℕ) (hne : m + 2 * (i : ℤ) ≠ w) : f i = 0 := by
  have h := hr i (K v) 1
  rw [one_mul, coinduced_value hl i (shift v (2 * (i : ℤ)) (K v)), weight_shift] at h
  change power v (m + 2 * (i : ℤ)) * f i 1 = power v w * f i 1 at h
  have hmul : (power v (m + 2 * (i : ℤ)) - power v w) * f i 1 = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact h
  have hz : f i 1 = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (fun he => hne (hv he)))
  ext a
  rw [coinduced_value hl, hz, mul_zero]
  rfl

def weightLine (hv : Function.Injective (power v)) (m : ℤ) (i : ℕ) :
    ↥(coinduced v m ⊓ rightWeight v (m + 2 * (i : ℤ))) ≃ₗ[R] R where
  toFun f := (f : PBWDual v) i 1
  invFun r := ⟨degreeVector v m i r, degreeVector_coinduced m i r, degreeVector_rightWeight m i r⟩
  left_inv f := by
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    ext a
    change degreeVector v m i ((f : PBWDual v) i 1) j a = (f : PBWDual v) j a
    by_cases h : j = i
    · subst j
      rw [degreeVector_apply, if_pos rfl, coinduced_value f.property.1 i a, mul_comm]
    · have hz : (f : PBWDual v) j = 0 :=
        degree_eq_zero_of_weight_ne hv f.property.1 f.property.2 j (by omega)
      simp [degreeVector_apply, h, hz]
  right_inv r := by
    change degreeVector v m i r i 1 = r
    simp [degreeVector_apply]
  map_add' f g := by
    change ((f : PBWDual v) + (g : PBWDual v)) i 1 = _
    simp
  map_smul' r f := by
    change (r • (f : PBWDual v)) i 1 = _
    simp

lemma no_other_weight (hv : Function.Injective (power v)) (m w : ℤ)
    (h : ¬ ∃ i : ℕ, w = m + 2 * (i : ℤ)) :
    coinduced v m ⊓ rightWeight v w = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have hz : f = 0 := by
    apply Finsupp.ext
    intro i
    exact degree_eq_zero_of_weight_ne hv hf.1 hf.2 i (fun he => h ⟨i, he.symm⟩)
  simp [hz]

end

end OMA.P_mo_395289

open OMA.P_mo_395289

theorem OMA.solution : type_of% @OMA.S_mo_395289.main := by
  intro p hp hp2 m
  letI : Fact p.Prime := ⟨hp⟩
  exact ⟨coinduced_eq_leftWeight m,
    fun i => ⟨weightLine (parameterPowersInjective p) m i⟩,
    fun w hw => no_other_weight (parameterPowersInjective p) m w hw⟩
