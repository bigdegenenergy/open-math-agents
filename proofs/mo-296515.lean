import OMAStatements.S_mo_296515

open OMA.S_mo_296515
open Polynomial
open scoped BigOperators

namespace OMA.P_mo_296515

lemma lattice_injective {n : ℕ} : Function.Injective (@lattice n) := by
  intro x y h
  ext i
  have hi : (x i : ℝ) = (y i : ℝ) := congrFun h i
  exact Int.cast_injective hi

lemma lattice_smul_nat {n : ℕ} (c : ℕ) (v : Lattice n) :
    (c : ℝ) • lattice v = lattice (c • v) := by
  ext i
  simp [lattice]

lemma latticePoints_finite {n m : ℕ} (Q : Fin m → Set (Point n)) (v : Fin m → Lattice n)
    (w : Fin m → ℕ) (hQ : ∀ i, IsCompact (Q i)) :
    (latticePoints Q v w).Finite := by
  let f : (Fin m → Point n) → Point n := fun y => ∑ i, (w i : ℝ) • (y i - lattice (v i))
  have hf : Continuous f := by
    refine continuous_finset_sum _ fun i _ => ?_
    exact (continuous_const (y := (w i : ℝ))).smul
      ((continuous_apply (A := fun _ : Fin m => Point n) i).sub continuous_const)
  have hK : IsCompact (f '' Set.univ.pi Q) := (isCompact_univ_pi hQ).image hf
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hK.isBounded
  let N : ℤ := ⌈max R 0⌉
  have hRN : R ≤ (N : ℝ) := (le_max_left R 0).trans (Int.le_ceil _)
  have hsub : latticePoints Q v w ⊆ Set.univ.pi (fun _ : Fin n => (Finset.Icc (-N) N : Set ℤ)) := by
    intro x hx r _
    rcases hx with ⟨y, hy, hxy⟩
    have hmem : lattice x ∈ Metric.closedBall (0 : Point n) R := hR ⟨y, fun i _ => hy i, hxy.symm⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hcoord : |(x r : ℝ)| ≤ R := by
      have h1 : ‖(x r : ℝ)‖ ≤ ‖lattice x‖ := norm_le_pi_norm (lattice x) r
      simpa [Real.norm_eq_abs] using h1.trans hmem
    have hcoordN : |(x r : ℝ)| ≤ (N : ℝ) := hcoord.trans hRN
    rw [abs_le] at hcoordN
    have hlo : -N ≤ x r := by exact_mod_cast hcoordN.1
    have hhi : x r ≤ N := by exact_mod_cast hcoordN.2
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  exact (Set.Finite.pi fun _ => (Finset.Icc (-N) N).finite_toSet).subset hsub

lemma latticePoints_ncard_eq {n m : ℕ} (Q : Fin m → Set (Point n)) (v : Fin m → Lattice n)
    (w : Fin m → ℕ) :
    (latticePoints Q v w).ncard = (latticePoints Q (fun _ => 0) w).ncard := by
  let s : Lattice n := ∑ i, w i • v i
  have himg : (fun x => x + s) '' latticePoints Q v w = latticePoints Q (fun _ => 0) w := by
    ext z
    constructor
    · rintro ⟨x, ⟨y, hy, hxy⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      rw [map_add, hxy]
      have hs : lattice s = ∑ i, (w i : ℝ) • lattice (v i) := by
        simp [s, map_sum, lattice_smul_nat]
      rw [hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_sub]
    · rintro ⟨y, hy, hzy⟩
      refine ⟨z - s, ⟨y, hy, ?_⟩, sub_add_cancel z s⟩
      rw [map_sub, hzy]
      have hs : lattice s = ∑ i, (w i : ℝ) • lattice (v i) := by
        simp [s, map_sum, lattice_smul_nat]
      rw [hs, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_sub]
  rw [← himg, Set.ncard_image_of_injective _ (add_left_injective s)]

lemma latticePoints_ray_mono {n m : ℕ} (Q : Fin m → Set (Point n)) (v : Fin m → Lattice n)
    (hconv : ∀ i, Convex ℝ (Q i)) (hv : ∀ i, lattice (v i) ∈ Q i)
    (k : Fin m → ℤ) (j : ℕ) :
    latticePoints Q v (ray k j) ⊆ latticePoints Q v (ray k (j + 1)) := by
  intro x hx
  rcases hx with ⟨y, hy, hxy⟩
  let t : ℝ := (j : ℝ) / ((j : ℝ) + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hle : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have : t ≤ 1 := (div_le_one hpos).mpr hle
    linarith
  let y' : Fin m → Point n := fun i =>
    if 0 ≤ k i then y i else (1 - t) • lattice (v i) + t • y i
  refine ⟨y', fun i => ?_, ?_⟩
  · by_cases hi : 0 ≤ k i
    · simp [y', hi, hy i]
    · simp only [y', hi, ↓reduceIte]
      exact hconv i (hv i) (hy i) ht1 ht0 (by ring)
  · rw [hxy]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 ≤ k i
    · simp [y', ray, hi]
    · simp only [y', ray, hi, ↓reduceIte]
      ext r
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, t]
      have hne : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring

lemma shell_ncard_succ {n m : ℕ} (Q : Fin m → Set (Point n)) (v : Fin m → Lattice n)
    (hQ : ∀ i, IsCompact (Q i)) (hconv : ∀ i, Convex ℝ (Q i)) (hv : ∀ i, lattice (v i) ∈ Q i)
    (k : Fin m → ℤ) (j : ℕ) :
    ((shell Q v k (j + 1)).ncard : ℚ) =
      ((latticePoints Q v (ray k (j + 1))).ncard : ℚ) -
      ((latticePoints Q v (ray k j)).ncard : ℚ) := by
  have hsub := latticePoints_ray_mono Q v hconv hv k j
  have hfin := latticePoints_finite Q v (ray k (j + 1)) hQ
  have hle : (latticePoints Q v (ray k j)).ncard ≤ (latticePoints Q v (ray k (j + 1))).ncard :=
    Set.ncard_le_ncard hsub hfin
  have hdiff : (shell Q v k (j + 1)).ncard =
      (latticePoints Q v (ray k (j + 1))).ncard - (latticePoints Q v (ray k j)).ncard := by
    simpa [shell] using Set.ncard_diff hsub (hfin.subset hsub)
  rw [hdiff, Nat.cast_sub hle]

noncomputable def fwdDiff (f : Polynomial ℚ) : Polynomial ℚ :=
  f.comp (Polynomial.X + 1) - f

lemma fwdDiff_eval (f : Polynomial ℚ) (x : ℚ) :
    (fwdDiff f).eval x = f.eval (x + 1) - f.eval x := by
  simp [fwdDiff, Polynomial.eval_comp]

lemma fwdDiff_add (f g : Polynomial ℚ) : fwdDiff (f + g) = fwdDiff f + fwdDiff g := by
  simp only [fwdDiff, Polynomial.add_comp]
  ring

lemma fwdDiff_C_mul (c : ℚ) (f : Polynomial ℚ) :
    fwdDiff (Polynomial.C c * f) = Polynomial.C c * fwdDiff f := by
  simp only [fwdDiff, Polynomial.mul_comp, Polynomial.C_comp]
  ring

lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    fwdDiff (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fwdDiff]
  | insert a s ha ih => rw [Finset.sum_insert ha, fwdDiff_add, ih, Finset.sum_insert ha]

lemma fwdDiff_X_pow_natDegree_le (k d : ℕ) (hk : k ≤ d + 1) :
    (fwdDiff (Polynomial.X ^ k)).natDegree ≤ d := by
  cases k with
  | zero => simp [fwdDiff]
  | succ k =>
    have hpow : (Polynomial.X + 1 : Polynomial ℚ) ^ (k + 1) - Polynomial.X ^ (k + 1) =
        ∑ i ∈ Finset.range (k + 1),
          Polynomial.C (((k + 1).choose i : ℚ)) * Polynomial.X ^ i := by
      rw [add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Polynomial.C_eq_natCast]
    have hfd : fwdDiff (Polynomial.X ^ (k + 1)) =
        ∑ i ∈ Finset.range (k + 1),
          Polynomial.C (((k + 1).choose i : ℚ)) * Polynomial.X ^ i := by
      simpa [fwdDiff, Polynomial.pow_comp] using hpow
    rw [hfd]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun i hi => ?_⟩
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : (Polynomial.C (((k + 1).choose i : ℚ)) * Polynomial.X ^ i).natDegree ≤ i := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    dsimp only [Function.comp_apply]
    omega

lemma fwdDiff_natDegree_zero (f : Polynomial ℚ) (hf : f.natDegree = 0) :
    fwdDiff f = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hf]
  simp [fwdDiff]

lemma fwdDiff_natDegree_le (f : Polynomial ℚ) (d : ℕ) (hf : f.natDegree ≤ d + 1) :
    (fwdDiff f).natDegree ≤ d := by
  have hsum : f = ∑ k ∈ Finset.range (d + 2), Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' f (d + 2) (Nat.lt_succ_of_le hf)]
    refine Finset.sum_congr rfl fun k _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
  rw [hsum, fwdDiff_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun k hk => ?_⟩
  dsimp only [Function.comp_apply]
  rw [fwdDiff_C_mul]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact fwdDiff_X_pow_natDegree_le k d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

lemma fwdDiff_iterate_eq_zero :
    ∀ d (f : Polynomial ℚ), f.natDegree ≤ d → fwdDiff^[d + 1] f = 0
  | 0, f, hf => by
    simpa using fwdDiff_natDegree_zero f (Nat.le_zero.mp hf)
  | d + 1, f, hf => by
    rw [Function.iterate_succ_apply]
    exact fwdDiff_iterate_eq_zero d (fwdDiff f) (fwdDiff_natDegree_le f d hf)

lemma fwdDiff_iterate_eval_alt :
    ∀ n (f : Polynomial ℚ) (x : ℚ),
      (-1 : ℚ) ^ n * (fwdDiff^[n] f).eval x =
        ∑ r ∈ Finset.range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * f.eval (x + r)
  | 0, f, x => by simp
  | n + 1, f, x => by
    rw [Function.iterate_succ_apply, pow_succ', neg_one_mul, neg_mul,
      fwdDiff_iterate_eval_alt n (fwdDiff f) x]
    simp_rw [fwdDiff_eval]
    have hsplit :
        -(∑ r ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ r * (n.choose r : ℚ) * (f.eval (x + r + 1) - f.eval (x + r))) =
        (∑ r ∈ Finset.range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * f.eval (x + r)) +
        (∑ r ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (r + 1) * (n.choose r : ℚ) * f.eval (x + ((r + 1 : ℕ) : ℚ))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have harg : x + ((r + 1 : ℕ) : ℚ) = x + (r : ℚ) + 1 := by push_cast; ring
      rw [harg, pow_succ']
      ring
    rw [hsplit]
    rw [Finset.sum_range_succ' (fun r => (-1 : ℚ) ^ r * (n.choose r : ℚ) * f.eval (x + r)) n]
    rw [Finset.sum_range_succ
      (fun r => (-1 : ℚ) ^ (r + 1) * (n.choose r : ℚ) * f.eval (x + ((r + 1 : ℕ) : ℚ))) n]
    rw [Finset.sum_range_succ' (fun r => (-1 : ℚ) ^ r * ((n + 1).choose r : ℚ) * f.eval (x + r)) (n + 1)]
    rw [Finset.sum_range_succ
      (fun r => (-1 : ℚ) ^ (r + 1) * ((n + 1).choose (r + 1) : ℚ) * f.eval (x + ((r + 1 : ℕ) : ℚ))) n]
    have hmid :
        (∑ r ∈ Finset.range n,
            (-1 : ℚ) ^ (r + 1) * (n.choose (r + 1) : ℚ) * f.eval (x + ((r + 1 : ℕ) : ℚ))) +
        (∑ r ∈ Finset.range n,
            (-1 : ℚ) ^ (r + 1) * (n.choose r : ℚ) * f.eval (x + ((r + 1 : ℕ) : ℚ))) =
        ∑ r ∈ Finset.range n,
            (-1 : ℚ) ^ (r + 1) * ((n + 1).choose (r + 1) : ℚ) * f.eval (x + ((r + 1 : ℕ) : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hch : ((n + 1).choose (r + 1) : ℚ) = (n.choose r : ℚ) + (n.choose (r + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ n r
      rw [hch]
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero, add_zero,
      pow_zero, one_mul] at hmid ⊢
    linarith

lemma poly_eval_neg_one (f : Polynomial ℚ) (d : ℕ) (hf : f.natDegree ≤ d) :
    f.eval (-1) =
      ∑ j ∈ Finset.range (d + 1),
        (-1 : ℚ) ^ j * ((d + 1).choose (j + 1) : ℚ) * f.eval (j : ℚ) := by
  have hzero : (-1 : ℚ) ^ (d + 1) * (fwdDiff^[d + 1] f).eval (-1) = 0 := by
    rw [fwdDiff_iterate_eq_zero d f hf]
    simp
  rw [fwdDiff_iterate_eval_alt (d + 1) f (-1)] at hzero
  rw [Finset.sum_range_succ'] at hzero
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, pow_zero, one_mul,
    add_zero] at hzero
  have hsum :
      ∑ j ∈ Finset.range (d + 1),
        (-1 : ℚ) ^ (j + 1) * ((d + 1).choose (j + 1) : ℚ) * f.eval (-1 + ((j + 1 : ℕ) : ℚ)) =
      -(∑ j ∈ Finset.range (d + 1),
        (-1 : ℚ) ^ j * ((d + 1).choose (j + 1) : ℚ) * f.eval (j : ℚ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (-1 : ℚ) + ((j + 1 : ℕ) : ℚ) = (j : ℚ) := by push_cast; ring
    rw [hj, pow_succ']
    ring
  rw [hsum] at hzero
  linarith

lemma telescope_choose_sum (d : ℕ) (a b : ℕ → ℚ)
    (ha0 : a 0 = b 0) (has : ∀ j, a (j + 1) = b (j + 1) - b j) :
    ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (d.choose j : ℚ) * a j =
      ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * ((d + 1).choose (j + 1) : ℚ) * b j := by
  rw [Finset.sum_range_succ' (fun j => (-1 : ℚ) ^ j * (d.choose j : ℚ) * a j) d]
  simp_rw [ha0, has]
  have hsplit :
      ∑ j ∈ Finset.range d, (-1 : ℚ) ^ (j + 1) * (d.choose (j + 1) : ℚ) * (b (j + 1) - b j) =
      (∑ j ∈ Finset.range d, (-1 : ℚ) ^ (j + 1) * (d.choose (j + 1) : ℚ) * b (j + 1)) +
      (∑ j ∈ Finset.range d, (-1 : ℚ) ^ j * (d.choose (j + 1) : ℚ) * b j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    ring
  rw [hsplit]
  have h1 :
      (∑ j ∈ Finset.range d, (-1 : ℚ) ^ (j + 1) * (d.choose (j + 1) : ℚ) * b (j + 1)) +
        (-1 : ℚ) ^ 0 * (d.choose 0 : ℚ) * b 0 =
      ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (d.choose j : ℚ) * b j := by
    rw [Finset.sum_range_succ' (fun j => (-1 : ℚ) ^ j * (d.choose j : ℚ) * b j) d]
  have h2 :
      ∑ j ∈ Finset.range d, (-1 : ℚ) ^ j * (d.choose (j + 1) : ℚ) * b j =
      ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (d.choose (j + 1) : ℚ) * b j := by
    rw [Finset.sum_range_succ]
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)]
  have hcomb :
      (∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (d.choose j : ℚ) * b j) +
      (∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (d.choose (j + 1) : ℚ) * b j) =
      ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * ((d + 1).choose (j + 1) : ℚ) * b j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hch : ((d + 1).choose (j + 1) : ℚ) = (d.choose j : ℚ) + (d.choose (j + 1) : ℚ) := by
      exact_mod_cast Nat.choose_succ_succ d j
    rw [hch]
    ring
  linarith

lemma restrict_eval {m : ℕ} (P : MvPolynomial (Fin m) ℚ) (k : Fin m → ℤ) (t : ℚ) :
    (restrict P k).eval t = MvPolynomial.eval (fun i => (rayPoly k i).eval t) P := by
  unfold restrict
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C (rayPoly k) P) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℚ := by
    ext q
    simp
  rw [hcomp]
  rfl

lemma restrict_eval_neg_one {m : ℕ} (P : MvPolynomial (Fin m) ℚ) (k : Fin m → ℤ) :
    (restrict P k).eval (-1) = MvPolynomial.eval (fun i => (k i : ℚ)) P := by
  rw [restrict_eval]
  have harg : (fun i => (rayPoly k i).eval (-1)) = (fun i => (k i : ℚ)) := by
    ext i
    unfold rayPoly
    split_ifs <;> simp
  rw [harg]

lemma restrict_eval_nat {m : ℕ} (P : MvPolynomial (Fin m) ℚ) (k : Fin m → ℤ) (j : ℕ) :
    (restrict P k).eval (j : ℚ) = MvPolynomial.eval (fun i => (ray k j i : ℚ)) P := by
  rw [restrict_eval]
  have harg : (fun i => (rayPoly k i).eval (j : ℚ)) = (fun i => (ray k j i : ℚ)) := by
    ext i
    unfold rayPoly ray
    split_ifs with hi
    · rw [Polynomial.eval_C]
      exact_mod_cast (Int.toNat_of_nonneg hi).symm
    · push Not at hi
      have hneg : 0 ≤ -k i := by linarith
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_mul]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hneg).symm
  rw [harg]

theorem shellFormula_proof : ShellFormula := by
  intro n m Q v hQ hconv hv P hP k d hd
  rw [← restrict_eval_neg_one P k, poly_eval_neg_one (restrict P k) d hd]
  let a : ℕ → ℚ := fun j => ((shell Q v k j).ncard : ℚ)
  let b : ℕ → ℚ := fun j => (restrict P k).eval (j : ℚ)
  have hb : ∀ j, b j = ((latticePoints Q v (ray k j)).ncard : ℚ) := by
    intro j
    simp only [b, restrict_eval_nat, hP (ray k j), latticePoints_ncard_eq Q v (ray k j)]
  have ha0 : a 0 = b 0 := by
    simp [a, shell, hb 0]
  have has : ∀ j, a (j + 1) = b (j + 1) - b j := by
    intro j
    rw [hb (j + 1), hb j]
    exact shell_ncard_succ Q v hQ hconv hv k j
  exact (telescope_choose_sum d a b ha0 has).symm

lemma reflected_isCompact {n m : ℕ} (Q : Fin m → Set (Point n))
    (hQ : ∀ i, IsCompact (Q i)) (k : Fin m → ℤ) :
    ∀ i, IsCompact (reflected Q k i) := by
  intro i
  unfold reflected
  split_ifs
  · exact (hQ i).image continuous_neg
  · exact hQ i

lemma signedPoints_false_eq {n m : ℕ} (Q : Fin m → Set (Point n)) (k : Fin m → ℤ) :
    signedPoints Q k (fun _ => false) =
      latticePoints (reflected Q k) (fun _ => 0) (fun i => (k i).natAbs) := by
  ext x
  simp only [signedPoints, latticePoints, Bool.false_eq_true, ↓reduceIte, map_zero, sub_zero,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨fun i => if k i < 0 then -y i else y i, fun i => ?_, ?_⟩
    · unfold reflected
      dsimp only
      split_ifs with hi
      · exact ⟨y i, hy i, rfl⟩
      · exact hy i
    · rw [hxy]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      split_ifs with hi
      · have habs : ((k i).natAbs : ℝ) = -(k i : ℝ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_lt hi), Int.cast_neg]
        rw [habs, smul_neg, neg_smul, neg_neg]
      · push Not at hi
        have habs : ((k i).natAbs : ℝ) = (k i : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hi]
        rw [habs]
  · rintro ⟨z, hz, hxz⟩
    refine ⟨fun i => if k i < 0 then -z i else z i, fun i => ?_, ?_⟩
    · have hzi := hz i
      unfold reflected at hzi
      dsimp only
      split_ifs with hi
      · simp only [hi, ↓reduceIte] at hzi
        rcases hzi with ⟨y, hy, hyz⟩
        rw [← hyz]
        simpa using hy
      · simp only [hi, ↓reduceIte] at hzi
        exact hzi
    · rw [hxz]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      split_ifs with hi
      · have habs : ((k i).natAbs : ℝ) = -(k i : ℝ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_lt hi), Int.cast_neg]
        rw [habs, smul_neg, neg_smul]
      · push Not at hi
        have habs : ((k i).natAbs : ℝ) = (k i : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hi]
        rw [habs]

lemma signedPoints_subset_false {n m : ℕ} (Q : Fin m → Set (Point n)) (k : Fin m → ℤ)
    (opened : Fin m → Bool) :
    signedPoints Q k opened ⊆ signedPoints Q k (fun _ => false) := by
  rintro x ⟨y, hy, hxy⟩
  refine ⟨y, fun i => ?_, hxy⟩
  have hyi := hy i
  cases h : opened i
  · simpa [h] using hyi
  · simp only [h, ↓reduceIte] at hyi
    exact intrinsicInterior_subset hyi

theorem reflectedFormula_proof : ReflectedFormula := by
  intro n m Q hQ k opened R hR
  have hfin_false : (signedPoints Q k (fun _ => false)).Finite := by
    rw [signedPoints_false_eq]
    exact latticePoints_finite (reflected Q k) (fun _ => 0) (fun i => (k i).natAbs)
      (reflected_isCompact Q hQ k)
  have hsub := signedPoints_subset_false Q k opened
  have hEq : ((signedPoints Q k (fun _ => false)).ncard : ℚ) =
      MvPolynomial.eval (fun i => ((k i).natAbs : ℚ)) R := by
    rw [signedPoints_false_eq, hR (fun i => (k i).natAbs)]
  refine ⟨hfin_false.subset hsub, ?_, hEq⟩
  rw [← hEq]
  exact_mod_cast Set.ncard_le_ncard hsub hfin_false

lemma square_convexHull (a : ℕ) (ha : 0 < a) (i : Fin 2) :
    ∃ V : Finset (Lattice 2), convexHull ℝ (lattice '' (V : Set (Lattice 2))) = square a i := by
  let v00 : Lattice 2 := ![0, 0]
  let v10 : Lattice 2 := ![(a : ℤ), 0]
  let v01 : Lattice 2 := ![0, (a : ℤ)]
  let v11 : Lattice 2 := ![(a : ℤ), (a : ℤ)]
  refine ⟨{v00, v10, v01, v11}, ?_⟩
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_pi fun _ _ => convex_Icc _ _)
    rintro _ ⟨v, hv, rfl⟩ r _
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> fin_cases r <;>
      simp [v00, v10, v01, v11, lattice]
  · intro x hx
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hx0 : 0 ≤ x 0 ∧ x 0 ≤ (a : ℝ) := hx 0 (Set.mem_univ _)
    have hx1 : 0 ≤ x 1 ∧ x 1 ≤ (a : ℝ) := hx 1 (Set.mem_univ _)
    let s : ℝ := x 0 / (a : ℝ)
    let t : ℝ := x 1 / (a : ℝ)
    have hs0 : 0 ≤ s := div_nonneg hx0.1 haR.le
    have hs1 : 0 ≤ 1 - s := by linarith [(div_le_one haR).mpr hx0.2]
    have ht0 : 0 ≤ t := div_nonneg hx1.1 haR.le
    have ht1 : 0 ≤ 1 - t := by linarith [(div_le_one haR).mpr hx1.2]
    have hm00 : lattice v00 ∈ convexHull ℝ (lattice '' ({v00, v10, v01, v11} : Set (Lattice 2))) :=
      subset_convexHull ℝ _ ⟨v00, by simp, rfl⟩
    have hm10 : lattice v10 ∈ convexHull ℝ (lattice '' ({v00, v10, v01, v11} : Set (Lattice 2))) :=
      subset_convexHull ℝ _ ⟨v10, by simp, rfl⟩
    have hm01 : lattice v01 ∈ convexHull ℝ (lattice '' ({v00, v10, v01, v11} : Set (Lattice 2))) :=
      subset_convexHull ℝ _ ⟨v01, by simp, rfl⟩
    have hm11 : lattice v11 ∈ convexHull ℝ (lattice '' ({v00, v10, v01, v11} : Set (Lattice 2))) :=
      subset_convexHull ℝ _ ⟨v11, by simp, rfl⟩
    have hp0 : (1 - s) • lattice v00 + s • lattice v10 ∈
        convexHull ℝ (lattice '' ({v00, v10, v01, v11} : Set (Lattice 2))) :=
      convex_convexHull ℝ _ hm00 hm10 hs1 hs0 (by ring)
    have hp1 : (1 - s) • lattice v01 + s • lattice v11 ∈
        convexHull ℝ (lattice '' ({v00, v10, v01, v11} : Set (Lattice 2))) :=
      convex_convexHull ℝ _ hm01 hm11 hs1 hs0 (by ring)
    have hpt : (1 - t) • ((1 - s) • lattice v00 + s • lattice v10) +
        t • ((1 - s) • lattice v01 + s • lattice v11) ∈
        convexHull ℝ (lattice '' ({v00, v10, v01, v11} : Set (Lattice 2))) :=
      convex_convexHull ℝ _ hp0 hp1 ht1 ht0 (by ring)
    have heq : (1 - t) • ((1 - s) • lattice v00 + s • lattice v10) +
        t • ((1 - s) • lattice v01 + s • lattice v11) = x := by
      ext r
      fin_cases r <;> simp [v00, v10, v01, v11, lattice, s, t] <;> field_simp [haR.ne'] <;> ring
    rw [heq] at hpt
    simpa using hpt

lemma square_interior_subset (a : ℕ) (i : Fin 2) :
    Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (0 : ℝ) (a : ℝ)) ⊆ interior (square a i) := by
  refine interior_maximal (fun x hx r hr => Set.Ioo_subset_Icc_self (hx r hr)) ?_
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

lemma square_interior_nonempty (a : ℕ) (ha : 0 < a) (i : Fin 2) :
    (interior (square a i)).Nonempty := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  refine ⟨fun _ => (a : ℝ) / 2, square_interior_subset a i ?_⟩
  intro r _
  constructor <;> linarith

lemma square_affineSpan_top (a : ℕ) (ha : 0 < a) (i : Fin 2) :
    affineSpan ℝ (square a i) = ⊤ := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  let p0 : Point 2 := ![0, 0]
  let p1 : Point 2 := ![(a : ℝ), 0]
  let p2 : Point 2 := ![0, (a : ℝ)]
  have hp0 : p0 ∈ square a i := by intro r _; fin_cases r <;> simp [p0]
  have hp1 : p1 ∈ square a i := by intro r _; fin_cases r <;> simp [p1]
  have hp2 : p2 ∈ square a i := by intro r _; fin_cases r <;> simp [p2]
  rw [eq_top_iff]
  intro x _
  have hv1 : p1 -ᵥ p0 ∈ (affineSpan ℝ (square a i)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hp1 hp0
  have hv2 : p2 -ᵥ p0 ∈ (affineSpan ℝ (square a i)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hp2 hp0
  have hv : (x 0 / (a : ℝ)) • (p1 -ᵥ p0) + (x 1 / (a : ℝ)) • (p2 -ᵥ p0) ∈
      (affineSpan ℝ (square a i)).direction :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ _ hp0)
  have heq : ((x 0 / (a : ℝ)) • (p1 -ᵥ p0) + (x 1 / (a : ℝ)) • (p2 -ᵥ p0)) +ᵥ p0 = x := by
    ext r
    fin_cases r <;> simp [p0, p1, p2] <;> field_simp [haR.ne']
  rw [heq] at hmem
  exact hmem

lemma square_intrinsicInterior (a : ℕ) (ha : 0 < a) (i : Fin 2) :
    intrinsicInterior ℝ (square a i) = Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (0 : ℝ) (a : ℝ)) := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases mem_intrinsicInterior.mp hx with ⟨y, hy, rfl⟩
    rcases mem_interior.mp hy with ⟨V, hVsub, hVopen, hyV⟩
    rcases isOpen_induced_iff.mp hVopen with ⟨U, hUopen, rfl⟩
    have hUsub : U ⊆ square a i := by
      intro z hzU
      have hzspan : z ∈ affineSpan ℝ (square a i) := by
        rw [square_affineSpan_top a ha i]
        trivial
      exact hVsub (a := ⟨z, hzspan⟩) hzU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen (y : Point 2) hyV
    intro r _
    have hxr : 0 ≤ (y : Point 2) r ∧ (y : Point 2) r ≤ (a : ℝ) :=
      hUsub hyV r (Set.mem_univ _)
    refine ⟨lt_of_le_of_ne hxr.1 ?_, lt_of_le_of_ne hxr.2 ?_⟩
    · intro h0
      let z : Point 2 := Function.update (y : Point 2) r (-(ε / 2))
      have hzball : z ∈ Metric.ball (y : Point 2) ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro j
        by_cases hj : j = r
        · subst hj
          simp [z, ← h0, Real.dist_eq, abs_of_pos hε]
          linarith
        · simp [z, hj, hε]
      have hz := hUsub (hball hzball) r (Set.mem_univ _)
      simp [z] at hz
      linarith
    · intro ha'
      let z : Point 2 := Function.update (y : Point 2) r ((a : ℝ) + ε / 2)
      have hzball : z ∈ Metric.ball (y : Point 2) ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro j
        by_cases hj : j = r
        · subst hj
          simp [z, ha', Real.dist_eq, abs_of_pos hε]
          linarith
        · simp [z, hj, hε]
      have hz := hUsub (hball hzball) r (Set.mem_univ _)
      simp [z] at hz
      linarith
  · exact (square_interior_subset a i).trans interior_subset_intrinsicInterior

lemma ncard_box (L U : ℤ) (hLU : L ≤ U) :
    ({x : Lattice 2 | ∀ r : Fin 2, L ≤ x r ∧ x r ≤ U}).ncard = ((U + 1 - L).toNat) ^ 2 := by
  have hset : ({x : Lattice 2 | ∀ r : Fin 2, L ≤ x r ∧ x r ≤ U} : Set (Lattice 2)) =
      ((Fintype.piFinset (fun _ : Fin 2 => Finset.Icc L U) : Finset (Lattice 2)) : Set (Lattice 2)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  rw [hset, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp [Int.card_Icc, pow_two]

lemma counts_square (a : ℕ) :
    Counts (square a)
      ((MvPolynomial.C (a : ℚ) * (MvPolynomial.X 0 + MvPolynomial.X 1) + 1) ^ 2) := by
  intro w
  have hset : latticePoints (square a) (fun _ => 0) w =
      {x : Lattice 2 | ∀ r : Fin 2, 0 ≤ x r ∧ x r ≤ (((w 0 + w 1) * a : ℕ) : ℤ)} := by
    ext x
    simp only [latticePoints, map_zero, sub_zero, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hxy⟩ r
      have hr : (x r : ℝ) = (w 0 : ℝ) * y 0 r + (w 1 : ℝ) * y 1 r := by
        have := congrFun hxy r
        simpa [lattice, Fin.sum_univ_two] using this
      have hy0 : 0 ≤ y 0 r ∧ y 0 r ≤ (a : ℝ) := hy 0 r (Set.mem_univ _)
      have hy1 : 0 ≤ y 1 r ∧ y 1 r ≤ (a : ℝ) := hy 1 r (Set.mem_univ _)
      have hlo : (0 : ℝ) ≤ (x r : ℝ) := by
        rw [hr]
        nlinarith
      have hhi : (x r : ℝ) ≤ ((((w 0 + w 1) * a : ℕ) : ℤ) : ℝ) := by
        rw [hr]
        push_cast
        nlinarith
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · intro hx
      by_cases hw : w 0 + w 1 = 0
      · have hw0 : w 0 = 0 := Nat.eq_zero_of_add_eq_zero_right hw
        have hw1 : w 1 = 0 := Nat.eq_zero_of_add_eq_zero_left hw
        refine ⟨fun _ _ => 0, fun _ _ _ => ⟨le_rfl, Nat.cast_nonneg _⟩, ?_⟩
        ext r
        have hxr := hx r
        simp only [hw0, hw1, add_zero, zero_mul, Nat.cast_zero] at hxr
        have hxr0 : x r = 0 := by omega
        simp [lattice, Fin.sum_univ_two, hw0, hw1, hxr0]
      · have hwpos : (0 : ℝ) < (w 0 : ℝ) + (w 1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
        refine ⟨fun _ r => (x r : ℝ) / ((w 0 : ℝ) + (w 1 : ℝ)), fun _ r _ => ?_, ?_⟩
        · have hxr := hx r
          have hlo : (0 : ℝ) ≤ (x r : ℝ) := by exact_mod_cast hxr.1
          have hhi : (x r : ℝ) ≤ ((w 0 : ℝ) + (w 1 : ℝ)) * (a : ℝ) := by
            have h2 : (x r : ℝ) ≤ ((((w 0 + w 1) * a : ℕ) : ℤ) : ℝ) := by exact_mod_cast hxr.2
            push_cast at h2
            exact h2
          exact ⟨div_nonneg hlo hwpos.le, (div_le_iff₀ hwpos).mpr (by linarith)⟩
        · ext r
          simp only [lattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_two,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hwpos.ne']
  rw [hset, ncard_box 0 ((((w 0 + w 1) * a : ℕ) : ℤ)) (by positivity)]
  have htoNat : ((((w 0 + w 1) * a : ℕ) : ℤ) + 1 - 0).toNat = (w 0 + w 1) * a + 1 := by omega
  rw [htoNat]
  simp only [map_pow, map_add, map_mul, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X]
  push_cast
  ring

lemma signedPoints_square_closed (a : ℕ) (opened : Fin 2 → Bool)
    (h0 : opened 0 = false) (h1 : opened 1 = false) :
    (signedPoints (square a) mixed opened).ncard = (2 * a + 1) ^ 2 := by
  have hset : signedPoints (square a) mixed opened =
      {x : Lattice 2 | ∀ r : Fin 2, -(a : ℤ) ≤ x r ∧ x r ≤ (a : ℤ)} := by
    ext x
    simp only [signedPoints, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hxy⟩ r
      have hy0 : y 0 ∈ square a 0 := by simpa [h0] using hy 0
      have hy1 : y 1 ∈ square a 1 := by simpa [h1] using hy 1
      have hr : (x r : ℝ) = y 0 r - y 1 r := by
        have := congrFun hxy r
        simpa [lattice, mixed, Fin.sum_univ_two, sub_eq_add_neg] using this
      have h0r : 0 ≤ y 0 r ∧ y 0 r ≤ (a : ℝ) := hy0 r (Set.mem_univ _)
      have h1r : 0 ≤ y 1 r ∧ y 1 r ≤ (a : ℝ) := hy1 r (Set.mem_univ _)
      have hlo : -(a : ℝ) ≤ (x r : ℝ) := by linarith
      have hhi : (x r : ℝ) ≤ (a : ℝ) := by linarith
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · intro hx
      let y0 : Point 2 := fun r => if 0 ≤ x r then (x r : ℝ) else 0
      let y1 : Point 2 := fun r => if 0 ≤ x r then 0 else -(x r : ℝ)
      refine ⟨![y0, y1], fun i => ?_, ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, h0, Bool.false_eq_true, ↓reduceIte,
            Matrix.cons_val_zero]
          intro r _
          have hxr := hx r
          simp only [y0]
          split_ifs with h
          · exact ⟨by exact_mod_cast h, by exact_mod_cast hxr.2⟩
          · exact ⟨le_rfl, Nat.cast_nonneg a⟩
        · simp only [Fin.mk_one, Fin.isValue, h1, Bool.false_eq_true, ↓reduceIte,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
          intro r _
          have hxr := hx r
          simp only [y1]
          split_ifs with h
          · exact ⟨le_rfl, Nat.cast_nonneg a⟩
          · push Not at h
            have h1' : (0 : ℝ) ≤ -(x r : ℝ) := by exact_mod_cast (by omega : 0 ≤ -x r)
            have h2' : -(x r : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : -x r ≤ (a : ℤ))
            exact ⟨h1', h2'⟩
      · ext r
        simp only [lattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mixed, Fin.sum_univ_two,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Int.cast_one, Int.cast_neg, one_mul, neg_mul, y0, y1]
        split_ifs <;> ring
  rw [hset, ncard_box (-(a : ℤ)) (a : ℤ) (by omega)]
  have htoNat : ((a : ℤ) + 1 - -(a : ℤ)).toNat = 2 * a + 1 := by omega
  rw [htoNat]

lemma signedPoints_square_open (a : ℕ) (ha : 0 < a) (opened : Fin 2 → Bool)
    (hopen : opened 0 = true ∨ opened 1 = true) :
    (signedPoints (square a) mixed opened).ncard = (2 * a - 1) ^ 2 := by
  have hset : signedPoints (square a) mixed opened =
      {x : Lattice 2 | ∀ r : Fin 2, -((a : ℤ) - 1) ≤ x r ∧ x r ≤ (a : ℤ) - 1} := by
    ext x
    simp only [signedPoints, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hxy⟩ r
      have hr : (x r : ℝ) = y 0 r - y 1 r := by
        have := congrFun hxy r
        simpa [lattice, mixed, Fin.sum_univ_two, sub_eq_add_neg] using this
      have hy0_cl : y 0 ∈ square a 0 := by
        have h := hy 0
        cases h0 : opened 0 <;> simp only [h0, ↓reduceIte] at h
        · exact h
        · exact intrinsicInterior_subset h
      have hy1_cl : y 1 ∈ square a 1 := by
        have h := hy 1
        cases h1 : opened 1 <;> simp only [h1, ↓reduceIte] at h
        · exact h
        · exact intrinsicInterior_subset h
      have h0cl : 0 ≤ y 0 r ∧ y 0 r ≤ (a : ℝ) := hy0_cl r (Set.mem_univ _)
      have h1cl : 0 ≤ y 1 r ∧ y 1 r ≤ (a : ℝ) := hy1_cl r (Set.mem_univ _)
      have hstrict : -(a : ℝ) < (x r : ℝ) ∧ (x r : ℝ) < (a : ℝ) := by
        rcases hopen with h0 | h1
        · have hy0_op := hy 0
          simp only [h0, ↓reduceIte, square_intrinsicInterior a ha 0] at hy0_op
          have h0op : 0 < y 0 r ∧ y 0 r < (a : ℝ) := hy0_op r (Set.mem_univ _)
          constructor <;> linarith
        · have hy1_op := hy 1
          simp only [h1, ↓reduceIte, square_intrinsicInterior a ha 1] at hy1_op
          have h1op : 0 < y 1 r ∧ y 1 r < (a : ℝ) := hy1_op r (Set.mem_univ _)
          constructor <;> linarith
      have hlo : -(a : ℤ) < x r := by exact_mod_cast hstrict.1
      have hhi : x r < (a : ℤ) := by exact_mod_cast hstrict.2
      omega
    · intro hx
      let y0 : Point 2 := fun r => ((x r : ℝ) + (a : ℝ)) / 2
      let y1 : Point 2 := fun r => ((a : ℝ) - (x r : ℝ)) / 2
      have hy0_op : y0 ∈ Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (0 : ℝ) (a : ℝ)) := by
        intro r _
        have hxr := hx r
        have hlo : -(a : ℝ) < (x r : ℝ) := by exact_mod_cast (by omega : -(a : ℤ) < x r)
        have hhi : (x r : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : x r < (a : ℤ))
        simp only [y0, Set.mem_Ioo]
        constructor <;> linarith
      have hy1_op : y1 ∈ Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (0 : ℝ) (a : ℝ)) := by
        intro r _
        have hxr := hx r
        have hlo : -(a : ℝ) < (x r : ℝ) := by exact_mod_cast (by omega : -(a : ℤ) < x r)
        have hhi : (x r : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : x r < (a : ℤ))
        simp only [y1, Set.mem_Ioo]
        constructor <;> linarith
      refine ⟨![y0, y1], fun i => ?_, ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          cases h0 : opened 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact fun r hr => Set.Ioo_subset_Icc_self (hy0_op r hr)
          · simp only [↓reduceIte, square_intrinsicInterior a ha 0]
            exact hy0_op
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
          cases h1 : opened 1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact fun r hr => Set.Ioo_subset_Icc_self (hy1_op r hr)
          · simp only [↓reduceIte, square_intrinsicInterior a ha 1]
            exact hy1_op
      · ext r
        simp only [lattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mixed, Fin.sum_univ_two,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Int.cast_one, Int.cast_neg, one_mul, neg_mul, y0, y1]
        ring
  rw [hset, ncard_box (-((a : ℤ) - 1)) ((a : ℤ) - 1) (by omega)]
  have htoNat : (((a : ℤ) - 1) + 1 - -((a : ℤ) - 1)).toNat = 2 * a - 1 := by omega
  rw [htoNat]

theorem mixedCounterexample_proof : MixedCounterexample := by
  refine ⟨fun a ha i => ⟨square_convexHull a ha i, square_interior_nonempty a ha i⟩, ?_⟩
  let P : MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.C (1 : ℚ) * (MvPolynomial.X 0 + MvPolynomial.X 1) + 1) ^ 2
  let R : MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.C (2 : ℚ) * (MvPolynomial.X 0 + MvPolynomial.X 1) + 1) ^ 2
  refine ⟨P, R, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [P] using counts_square 1
  · simpa [R] using counts_square 2
  · simp [P, mixed]
  · simp [R, mixed]
  · intro opened
    cases h0 : opened 0 <;> cases h1 : opened 1
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simpa using signedPoints_square_closed 1 opened h0 h1,
             by simpa using signedPoints_square_closed 2 opened h0 h1⟩
    · simp only [Bool.false_or, ↓reduceIte]
      exact ⟨by simpa using signedPoints_square_open 1 (by omega) opened (Or.inr h1),
             by simpa using signedPoints_square_open 2 (by omega) opened (Or.inr h1)⟩
    · simp only [Bool.true_or, ↓reduceIte]
      exact ⟨by simpa using signedPoints_square_open 1 (by omega) opened (Or.inl h0),
             by simpa using signedPoints_square_open 2 (by omega) opened (Or.inl h0)⟩
    · simp only [Bool.or_self, ↓reduceIte]
      exact ⟨by simpa using signedPoints_square_open 1 (by omega) opened (Or.inl h0),
             by simpa using signedPoints_square_open 2 (by omega) opened (Or.inl h0)⟩

end OMA.P_mo_296515

theorem OMA.solution : type_of% @OMA.S_mo_296515.main :=
  ⟨OMA.P_mo_296515.shellFormula_proof,
   OMA.P_mo_296515.reflectedFormula_proof,
   OMA.P_mo_296515.mixedCounterexample_proof⟩
