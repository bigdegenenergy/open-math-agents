import OMAStatements.S_mo_376590

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_376590_R1

open scoped BigOperators
open OMA.S_mo_376590 (ComparisonSpace)

universe u

/-- Hilbert case, expressed using a Euclidean linear isometry so that the
hypothesis concerns the given norm on `X`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
      Module.finrank ℝ X = n → Nonempty (X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) →
      ∃ T : X ≃L[ℝ] (EuclideanSpace ℝ (Fin (n / 2)) ×
          PiLp 1 (fun _ : Fin (n - n / 2) => ℝ)),
        ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
          Real.sqrt 2 * Real.sqrt n

/-- The remaining geometric input: Euclidean block coordinates with bounded
analysis in both blocks, a Euclidean synthesis estimate on the first block,
and uniformly bounded individual coordinate vectors on the second block. -/
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ), 0 < n →
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
      Module.finrank ℝ X = n → ¬ Nonempty (X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) →
      ∃ S : (EuclideanSpace ℝ (Fin (n / 2)) ×
          EuclideanSpace ℝ (Fin (n - n / 2))) ≃ₗ[ℝ] X,
        (∀ z, ‖z‖ ≤ A * ‖S z‖) ∧
        (∀ x, ‖S (x, 0)‖ ≤ A * Real.sqrt n * ‖x‖) ∧
        (∀ j, ‖S (0, EuclideanSpace.single j 1)‖ ≤ A)

theorem block_norms {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (w : PiLp 1 (fun _ : ι => ℝ))
    (h : ∀ i, v i = w i) :
    ‖v‖ ≤ ‖w‖ ∧ ‖w‖ ≤ Real.sqrt (Fintype.card ι) * ‖v‖ := by
  rw [PiLp.norm_eq_of_L1]
  simp_rw [← h]
  constructor
  · apply (Real.le_sqrt_of_sq_le (x := ‖v‖) ?_).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  · simpa [EuclideanSpace.norm_eq, mul_comm] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι => 1) (fun i => ‖v i‖)

private theorem op_product {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃L[ℝ] F) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∀ x, ‖T x‖ ≤ a * ‖x‖)
    (hg : ∀ y, ‖T.symm y‖ ≤ b * ‖y‖) :
    ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤ a * b := by
  exact mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ ha hf)
    (ContinuousLinearMap.opNorm_le_bound _ hb hg) (norm_nonneg _) ha

private theorem hilbert_bound_aux (n : ℕ) (hn : 0 < n) (X : Type u)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hi : Nonempty (X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) :
    ∃ T : X ≃L[ℝ] ComparisonSpace n,
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
        Real.sqrt 2 * Real.sqrt n := by
  obtain ⟨I⟩ := hi
  let m := n / 2
  let k := n - m
  let E := EuclideanSpace ℝ (Fin m)
  let F := EuclideanSpace ℝ (Fin k)
  let G := PiLp 1 (fun _ : Fin k => ℝ)
  have hmk : m + k = n := Nat.add_sub_of_le (Nat.div_le_self _ _)
  let reindex : Fin n ≃ Fin m ⊕ Fin k := (finSumFinEquiv.trans (finCongr hmk)).symm
  let P : X ≃ₗᵢ[ℝ] WithLp 2 (E × F) := I.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ reindex).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin k => ℝ)))
  let R : F ≃ₗ[ℝ] G := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).trans
    (WithLp.linearEquiv 1 ℝ (Fin k → ℝ)).symm
  let T : X ≃L[ℝ] ComparisonSpace n := P.toContinuousLinearEquiv.trans
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).trans
      ((LinearEquiv.prodCongr (LinearEquiv.refl ℝ E) R).toContinuousLinearEquiv))
  have hsq (x : X) : ‖x‖ ^ 2 = ‖(P x).fst‖ ^ 2 + ‖(P x).snd‖ ^ 2 := by
    rw [← P.norm_map x, WithLp.prod_norm_sq_eq_of_L2]
  have hcomp (x : X) : ‖(P x).snd‖ ≤ ‖R (P x).snd‖ ∧
      ‖R (P x).snd‖ ≤ Real.sqrt k * ‖(P x).snd‖ := by
    simpa only [Fintype.card_fin] using
      block_norms (P x).snd (R (P x).snd) (fun _ => rfl)
  have hk : 0 < k := by dsimp [k, m]; omega
  have hs : 1 ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hk
  have hT (x : X) : ‖T x‖ = max ‖(P x).fst‖ ‖R (P x).snd‖ := rfl
  have hforward (x : X) : ‖T x‖ ≤ Real.sqrt k * ‖x‖ := by
    have ha : ‖(P x).fst‖ ≤ ‖x‖ := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      nlinarith [hsq x, sq_nonneg ‖(P x).snd‖]
    have hb : ‖(P x).snd‖ ≤ ‖x‖ := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      nlinarith [hsq x, sq_nonneg ‖(P x).fst‖]
    rw [hT, max_le_iff]
    exact ⟨ha.trans (le_mul_of_one_le_left (norm_nonneg _) hs),
      (hcomp x).2.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))⟩
  have hinverse (x : X) : ‖x‖ ≤ Real.sqrt 2 * ‖T x‖ := by
    have ha : ‖(P x).fst‖ ≤ ‖T x‖ := by rw [hT]; exact le_max_left _ _
    have hb : ‖(P x).snd‖ ≤ ‖T x‖ := by
      rw [hT]; exact (hcomp x).1.trans (le_max_right _ _)
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq]
    nlinarith [mul_self_le_mul_self (norm_nonneg _) ha,
      mul_self_le_mul_self (norm_nonneg _) hb]
  have hbackward (y : ComparisonSpace n) : ‖T.symm y‖ ≤ Real.sqrt 2 * ‖y‖ := by
    simpa using hinverse (T.symm y)
  refine ⟨T, (op_product T (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hforward hbackward).trans ?_⟩
  rw [mul_comm (Real.sqrt (k : ℝ))]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n m))
    (Real.sqrt_nonneg _)

theorem hilbert_bound : H1 := by
  intro n hn X _ _ _ _ hi
  exact hilbert_bound_aux n hn X hi

/-- In particular the isometry condition holds for every finite-dimensional
real inner product space, by its standard orthonormal basis. -/
lemma hilbert_case (n : ℕ) (hn : 0 < n) (X : Type u) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X = n) :
    ∃ T : X ≃L[ℝ] ComparisonSpace n,
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
        Real.sqrt 2 * Real.sqrt n :=
  hilbert_bound_aux n hn X ⟨((stdOrthonormalBasis ℝ X).reindex (finCongr hd)).repr⟩

private theorem block_synthesis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] X) {A : ℝ}
    (h : ∀ i, ‖L (EuclideanSpace.single i 1)‖ ≤ A)
    (v : EuclideanSpace ℝ ι) : ‖L v‖ ≤ A * ∑ i, ‖v i‖ := by
  have hv : (∑ i, v i • EuclideanSpace.single i 1) = v := by
    simpa only [PiLp.basisFun_equivFun, PiLp.basisFun_apply, WithLp.coe_linearEquiv] using
      (PiLp.basisFun (𝕜 := ℝ) 2 ι).sum_equivFun v
  calc
    ‖L v‖ = ‖∑ i, v i • L (EuclideanSpace.single i 1)‖ := by
      conv_lhs => rw [← hv, map_sum]; simp only [map_smul]
    _ ≤ ∑ i, ‖v i • L (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i, A * ‖v i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm A]
      exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem from_blocks {n : ℕ} (hn : 0 < n) {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : ℝ} (hA : 0 < A)
    (S : (EuclideanSpace ℝ (Fin (n / 2)) × EuclideanSpace ℝ (Fin (n - n / 2))) ≃ₗ[ℝ] X)
    (h₀ : ∀ z, ‖z‖ ≤ A * ‖S z‖)
    (h₁ : ∀ x, ‖S (x, 0)‖ ≤ A * Real.sqrt n * ‖x‖)
    (h₂ : ∀ j, ‖S (0, EuclideanSpace.single j 1)‖ ≤ A) :
    ∃ T : X ≃L[ℝ] ComparisonSpace n,
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
        (2 * A ^ 2) * Real.sqrt n := by
  let E := EuclideanSpace ℝ (Fin (n / 2))
  let k := n - n / 2
  let F := EuclideanSpace ℝ (Fin k)
  let G := PiLp 1 (fun _ : Fin k => ℝ)
  let s := Real.sqrt (n : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn)
  let D : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E s hs.ne'
  let R : F ≃ₗ[ℝ] G := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).trans
    (WithLp.linearEquiv 1 ℝ (Fin k → ℝ)).symm
  let T : X ≃L[ℝ] ComparisonSpace n :=
    (S.symm.trans (LinearEquiv.prodCongr D R)).toContinuousLinearEquiv
  have hforward (x : X) : ‖T x‖ ≤ A * s * ‖x‖ := by
    let z := S.symm x
    have hz : ‖z‖ ≤ A * ‖x‖ := by simpa [z] using h₀ z
    have hfirst : ‖z.1‖ ≤ A * ‖x‖ := (le_max_left _ _).trans hz
    have hsecond : ‖z.2‖ ≤ A * ‖x‖ := (le_max_right _ _).trans hz
    have hr := (block_norms z.2 (R z.2) (fun _ => rfl)).2
    rw [Fintype.card_fin] at hr
    have hk : Real.sqrt (k : ℝ) ≤ s :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n (n / 2))
    change max ‖s • z.1‖ ‖R z.2‖ ≤ _
    rw [max_le_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_comm A s, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hfirst hs.le,
      hr.trans ((mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsecond hs.le))⟩
  have hbackward (y : ComparisonSpace n) : ‖T.symm y‖ ≤ (2 * A) * ‖y‖ := by
    let a : E := s⁻¹ • y.1
    let b : F := R.symm y.2
    have ha : ‖S (a, 0)‖ ≤ A * ‖y.1‖ := by
      refine (h₁ a).trans_eq ?_
      rw [show ‖a‖ = s⁻¹ * ‖y.1‖ by
        simp [a, norm_smul, Real.norm_eq_abs, abs_of_pos hs]]
      rw [mul_assoc A, ← mul_assoc s, mul_inv_cancel₀ hs.ne', one_mul]
    have hb : ‖S (0, b)‖ ≤ A * ‖y.2‖ := by
      rw [PiLp.norm_eq_of_L1]
      exact block_synthesis (S.toLinearMap.comp (LinearMap.inr ℝ E F)) h₂ b
    have hsum : (a, b) = (a, (0 : F)) + ((0 : E), b) := by simp
    change ‖S (a, b)‖ ≤ _
    rw [hsum, map_add]
    have hy₁ : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
    have hy₂ : ‖y.2‖ ≤ ‖y‖ := le_max_right _ _
    calc
      _ ≤ ‖S (a, 0)‖ + ‖S (0, b)‖ := norm_add_le _ _
      _ ≤ A * ‖y‖ + A * ‖y‖ := add_le_add
        (ha.trans (mul_le_mul_of_nonneg_left hy₁ hA.le))
        (hb.trans (mul_le_mul_of_nonneg_left hy₂ hA.le))
      _ = _ := by ring
  refine ⟨T, (op_product T (mul_nonneg hA.le hs.le) (by positivity)
    hforward hbackward).trans_eq ?_⟩
  dsimp [s]
  ring

/-- Combine the Euclidean case and the block-coordinate input. The first block
is rescaled by `√n`; Cauchy–Schwarz controls the change to ℓ¹ in the second. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_376590.main := by
  intro hHilbert hGeometry
  obtain ⟨A, hA, hGeometry⟩ := hGeometry
  refine ⟨max (Real.sqrt 2) (2 * A ^ 2),
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).trans_le (le_max_left _ _), ?_⟩
  intro n hn X _ _ _ hd
  haveI : Small.{0} X := small_map (Module.finBasisOfFinrankEq ℝ X hd).equivFun.toEquiv
  let Y := Shrink.{0} X
  let J : Y ≃ₗᵢ[ℝ] X :=
    { (equivShrink.{0} X).symm.linearEquiv ℝ with norm_map' := fun _ => rfl }
  letI : FiniteDimensional ℝ Y := FiniteDimensional.of_injective
    J.toLinearEquiv.toLinearMap J.injective
  have hy : Module.finrank ℝ Y = n := J.toLinearEquiv.finrank_eq.trans hd
  have hY : ∃ T : Y ≃L[ℝ] ComparisonSpace n,
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
        max (Real.sqrt 2) (2 * A ^ 2) * Real.sqrt n := by
    by_cases h : Nonempty (Y ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    · obtain ⟨T, hT⟩ := hHilbert n hn Y hy h
      exact ⟨T, hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
    · obtain ⟨S, h₀, h₁, h₂⟩ := hGeometry n hn Y hy h
      obtain ⟨T, hT⟩ := from_blocks hn hA S h₀ h₁ h₂
      exact ⟨T, hT.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩
  obtain ⟨T, hT⟩ := hY
  let U := J.symm.toContinuousLinearEquiv.trans T
  refine ⟨U, (op_product U (norm_nonneg _) (norm_nonneg _) ?_ ?_).trans hT⟩
  · intro x
    change ‖T.toContinuousLinearMap (J.symm x)‖ ≤ ‖T.toContinuousLinearMap‖ * ‖x‖
    simpa only [J.symm.norm_map] using T.toContinuousLinearMap.le_opNorm (J.symm x)
  · intro y
    change ‖J (T.symm.toContinuousLinearMap y)‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖y‖
    simpa only [J.norm_map] using T.symm.toContinuousLinearMap.le_opNorm y

end OMA.R_mo_376590_R1
