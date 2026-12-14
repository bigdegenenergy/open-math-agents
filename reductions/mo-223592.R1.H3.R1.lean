import OMAReductions.R_mo_223592_R1

/-!
# Reduction of `OMA.R_mo_223592_R1.H3` (Weak amenability of unital `C*`-algebras)

We decompose Haagerup's weak amenability theorem (`OMA.R_mo_223592_R1.H3`: every continuous
derivation `D : A →L[ℂ] StrongDual ℂ A` on a unital `C*`-algebra is inner) into four classical,
independent theorems in operator algebras:

* `H1` (Non-commutative Grothendieck inequality, Haagerup 1985): every bounded bilinear form
  `V : A →L[ℂ] StrongDual ℂ A` on a unital `C*`-algebra admits a positive continuous linear
  functional `φ` and `C ≥ 0` such that
  `‖V a b‖ ≤ C * √((φ (star a * a)).re + (φ (a * star a)).re) * √((φ (star b * b)).re + (φ (b * star b)).re)`.
* `H2` (Von Neumann bicommutant & Kaplansky density theorem, von Neumann 1929 / Kaplansky 1951):
  every operator in the double commutant `S''` of a unital `⋆`-subalgebra `S ⊆ B(H)` is a
  bounded strong* limit of elements of `S` with norm at most `‖x‖`.
* `H3` (Murray–von Neumann type decomposition, halving lemma, and tracial Radon–Nikodym cutdowns
  for cyclic von Neumann algebras): every concrete von Neumann algebra `M ⊆ B(H)` with a cyclic
  vector `ξ` splits via a central projection `z ∈ M` into a properly infinite summand `(1 - z) M`
  admitting an orthogonal sequence of partial isometries `vₙ` (`vₙ* vₙ = 1 - z`, `vₘ* vₙ = 0` for
  `m ≠ n`) and a finite summand `z M` admitting a positive tracial functional `τ` and an increasing
  sequence of projections `pₙ ↑ z` (strongly on `H`) on whose corners `pₙ M pₙ` the vector state
  `x ↦ ‖x ξ‖² + ‖x* ξ‖²` is bounded by `cₙ · τ(x* x)`.
* `H4` (Takesaki normal/singular bimodule decomposition, Takesaki 1958): for every concrete von
  Neumann algebra `M ⊆ B(H)`, there is a projection `N : StrongDual ℂ M → StrongDual ℂ M` onto
  the ultraweakly continuous (normal) functionals that is additive and `M`-bimodule equivariant.

Inside this reduction we prove completely from scratch:
1. GNS construction from the Grothendieck functional `φ` and extension of `D` to a continuous
   strong*-bounded derivation `D_M` on the concrete von Neumann algebra `M = (π.range)''` via `H2`.
2. Central projection splitting `D_M a b = D_M (z * a) (z * b) + D_M ((1 - z) * a) ((1 - z) * b)`.
3. Weak amenability of the properly infinite summand `(1 - z) M` via Rademacher averaging,
   Hilbert-space Pythagoras, and Banach–Alaoglu.
4. Weak amenability on each tracial corner `pₙ M pₙ` via the GNS Hilbert space `L²(τ)`, the
   unitary affine isometric action, the Hilbert-space Chebyshev center theorem, and Russo–Dye /
   `cfc Real.sqrt` unitary decomposition.
5. Passage to a weak* cluster point `Ω`, extraction of its normal part `N Ω` via `H4` (using
   real Riesz representation on `WithLp 2 (H × H)` to represent strong*-bounded functionals as
   sums of two vector functionals), and dominated convergence as `pₙ → z`.
-/

namespace OMA.R_mo_223592_R1_H3_R1

open scoped ComplexOrder InnerProductSpace ComplexStarModule BigOperators
open OMA.S_mo_223592 OMA.R_mo_223592_R1

/-- Non-commutative Grothendieck inequality for unital `C*`-algebras (Haagerup 1985):
every bounded bilinear form `V : A →L[ℂ] StrongDual ℂ A` is controlled by a positive
continuous linear functional `φ` via the symmetric `L²`-seminorm `√(φ(a*a) + φ(aa*))`. -/
def H1 : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (V : A →L[ℂ] StrongDual ℂ A),
    ∃ (φ : StrongDual ℂ A) (C : ℝ),
      0 ≤ C ∧
      (∀ x : A, 0 ≤ (φ (star x * x)).re ∧ (φ (star x * x)).im = 0) ∧
      ∀ a b : A, ‖V a b‖ ≤
        C * Real.sqrt ((φ (star a * a)).re + (φ (a * star a)).re) *
          Real.sqrt ((φ (star b * b)).re + (φ (b * star b)).re)

/-- Von Neumann bicommutant and Kaplansky density theorem: every `x` in the double commutant
`S''` of a unital `⋆`-subalgebra `S ⊆ B(H)` can be approximated in the strong* operator
topology by elements `a ∈ S` with `‖a‖ ≤ ‖x‖`. -/
def H2 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H →L[ℂ] H),
    x ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) →
    ∀ (F : Finset H) (ε : ℝ), 0 < ε →
      ∃ a ∈ S, ‖a‖ ≤ ‖x‖ ∧ ∀ v ∈ F, ‖(a - x) v‖ < ε ∧ ‖(star a - star x) v‖ < ε

/-- Murray–von Neumann type decomposition, halving lemma, and tracial Radon–Nikodym cutdowns
for a concrete von Neumann algebra `M ⊆ B(H)` with a cyclic vector `ξ : H`. -/
def H3 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (ξ : H),
    Dense (Set.range fun x : M.toStarSubalgebra => (x : H →L[ℂ] H) ξ) →
    ∃ (z : M.toStarSubalgebra) (v : ℕ → M.toStarSubalgebra)
      (τ : StrongDual ℂ M.toStarSubalgebra)
      (p : ℕ → M.toStarSubalgebra) (c : ℕ → ℝ),
      (z * z = z ∧ star z = z ∧ ∀ x : M.toStarSubalgebra, z * x = x * z) ∧
      (∀ n : ℕ, star (v n) * v n = 1 - z) ∧
      (∀ m n : ℕ, m ≠ n → star (v m) * v n = 0) ∧
      (∀ x : M.toStarSubalgebra, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0) ∧
      (∀ x y : M.toStarSubalgebra, τ (x * y) = τ (y * x)) ∧
      (∀ n : ℕ, p n * p n = p n ∧ star (p n) = p n ∧ p n * z = p n) ∧
      (∀ m n : ℕ, m ≤ n → p m * p n = p m) ∧
      (∀ w : H, Filter.Tendsto (fun n => (p n : H →L[ℂ] H) w) Filter.atTop
        (nhds ((z : H →L[ℂ] H) w))) ∧
      (∀ n : ℕ, 0 ≤ c n ∧ ∀ x : M.toStarSubalgebra, p n * x * p n = x →
        ‖(x : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star x : H →L[ℂ] H) ξ‖ ^ 2 ≤ c n * (τ (star x * x)).re)

/-- Takesaki normal/singular bimodule decomposition of the dual of a concrete von Neumann
algebra `M ⊆ B(H)`: there is an additive, `M`-bimodule equivariant projection onto the
ultraweakly continuous (normal) functionals on `M`. -/
def H4 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H),
    ∃ N : StrongDual ℂ M.toStarSubalgebra → StrongDual ℂ M.toStarSubalgebra,
      (∀ f : StrongDual ℂ M.toStarSubalgebra, ∃ u v : ℕ → H,
        Summable (fun k => ‖u k‖ * ‖v k‖) ∧
        ∀ x : M.toStarSubalgebra, N f x = ∑' k, ⟪u k, (x : H →L[ℂ] H) (v k)⟫_ℂ) ∧
      (∀ f : StrongDual ℂ M.toStarSubalgebra,
        (∃ u v : ℕ → H, Summable (fun k => ‖u k‖ * ‖v k‖) ∧
          ∀ x : M.toStarSubalgebra, f x = ∑' k, ⟪u k, (x : H →L[ℂ] H) (v k)⟫_ℂ) →
        N f = f) ∧
      (∀ f g : StrongDual ℂ M.toStarSubalgebra, N (f - g) = N f - N g) ∧
      (∀ (f g : StrongDual ℂ M.toStarSubalgebra) (a b : M.toStarSubalgebra),
        (∀ x : M.toStarSubalgebra, g x = f (a * x * b)) →
        ∀ x : M.toStarSubalgebra, N g x = N f (a * x * b))

/-! ### Part 1: Elementary helper lemmas -/

section Helpers

private lemma vonNeumann_isClosed {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  change IsClosed (M : Set (H →L[ℂ] H))
  rw [← M.centralizer_centralizer]
  have heq : Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) =
      ⋂ y ∈ Set.centralizer (M : Set (H →L[ℂ] H)), {x : H →L[ℂ] H | y * x = x * y} := by
    ext x
    simp only [Set.mem_centralizer_iff, Set.mem_iInter, Set.mem_setOf_eq]
  rw [heq]
  exact isClosed_biInter fun y _ =>
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

private lemma sqrt_sq_add_sq_triangle {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have h1 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have h2 : 0 ≤ c ^ 2 + d ^ 2 := by positivity
  have h3 : 0 ≤ (a + c) ^ 2 + (b + d) ^ 2 := by positivity
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [add_sq (Real.sqrt (a ^ 2 + b ^ 2)), Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hcs : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_mul h1]
    have hnn : 0 ≤ a * c + b * d := by positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (a * d - b * c)]
  nlinarith

private lemma strongStar_add_le {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ξ : H) (x y : H →L[ℂ] H) :
    Real.sqrt (‖(x + y) ξ‖ ^ 2 + ‖(star (x + y)) ξ‖ ^ 2) ≤
      Real.sqrt (‖x ξ‖ ^ 2 + ‖(star x) ξ‖ ^ 2) + Real.sqrt (‖y ξ‖ ^ 2 + ‖(star y) ξ‖ ^ 2) := by
  have h1 : ‖(x + y) ξ‖ ≤ ‖x ξ‖ + ‖y ξ‖ := by
    rw [ContinuousLinearMap.add_apply]
    exact norm_add_le _ _
  have h2 : ‖(star (x + y)) ξ‖ ≤ ‖(star x) ξ‖ + ‖(star y) ξ‖ := by
    rw [star_add, ContinuousLinearMap.add_apply]
    exact norm_add_le _ _
  calc Real.sqrt (‖(x + y) ξ‖ ^ 2 + ‖(star (x + y)) ξ‖ ^ 2)
      ≤ Real.sqrt ((‖x ξ‖ + ‖y ξ‖) ^ 2 + (‖(star x) ξ‖ + ‖(star y) ξ‖) ^ 2) := by
        apply Real.sqrt_le_sqrt
        gcongr
    _ ≤ Real.sqrt (‖x ξ‖ ^ 2 + ‖(star x) ξ‖ ^ 2) + Real.sqrt (‖y ξ‖ ^ 2 + ‖(star y) ξ‖ ^ 2) :=
        sqrt_sq_add_sq_triangle (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

private lemma strongStar_smul {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ξ : H) (c : ℂ) (x : H →L[ℂ] H) :
    Real.sqrt (‖(c • x) ξ‖ ^ 2 + ‖(star (c • x)) ξ‖ ^ 2) =
      ‖c‖ * Real.sqrt (‖x ξ‖ ^ 2 + ‖(star x) ξ‖ ^ 2) := by
  have h1 : ‖(c • x) ξ‖ = ‖c‖ * ‖x ξ‖ := by
    rw [ContinuousLinearMap.smul_apply, norm_smul]
  have h2 : ‖(star (c • x)) ξ‖ = ‖c‖ * ‖(star x) ξ‖ := by
    rw [star_smul, ContinuousLinearMap.smul_apply, norm_smul, norm_star]
  rw [h1, h2, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq (norm_nonneg c)]

private lemma strongStar_le_norm {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ξ : H) (x : H →L[ℂ] H) :
    Real.sqrt (‖x ξ‖ ^ 2 + ‖(star x) ξ‖ ^ 2) ≤ Real.sqrt 2 * ‖x‖ * ‖ξ‖ := by
  have h1 : ‖x ξ‖ ≤ ‖x‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm x ξ
  have h2 : ‖(star x) ξ‖ ≤ ‖x‖ * ‖ξ‖ := by
    calc ‖(star x) ξ‖ ≤ ‖star x‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm (star x) ξ
      _ = ‖x‖ * ‖ξ‖ := by rw [norm_star]
  have hsq : ‖x ξ‖ ^ 2 + ‖(star x) ξ‖ ^ 2 ≤ 2 * (‖x‖ * ‖ξ‖) ^ 2 := by
    nlinarith [norm_nonneg (x ξ), norm_nonneg ((star x) ξ), norm_nonneg x, norm_nonneg ξ]
  calc Real.sqrt (‖x ξ‖ ^ 2 + ‖(star x) ξ‖ ^ 2)
      ≤ Real.sqrt (2 * (‖x‖ * ‖ξ‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * (‖x‖ * ‖ξ‖) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg (norm_nonneg x) (norm_nonneg ξ))]
    _ = Real.sqrt 2 * ‖x‖ * ‖ξ‖ := by ring

private lemma gnsStarAlgHom_norm_le {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (p : A →ₚ[ℂ] ℂ) (a : A) :
    ‖p.gnsStarAlgHom a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x => ?_
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (continuous_norm.comp (p.gnsStarAlgHom a).continuous)
      (continuous_const.mul continuous_norm)
  | ih x =>
    change ‖p.gnsNonUnitalStarAlgHom a ↑x‖ ≤ ‖a‖ * ‖(x : p.GNS)‖
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    have hle : ‖p.leftMulMapPreGNS a‖ ≤ ‖a‖ :=
      LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _
    exact (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg x))

/-! ### Part 2: Extension of a strong*-bounded derivation via Kaplansky density (`H2`) -/

private lemma mem_doubleCommutant_of_mem_range
    {A : Type} [CStarAlgebra A]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    π a ∈ StarSubalgebra.centralizer ℂ (Set.centralizer (π.range : Set (H →L[ℂ] H))) := by
  intro y hy
  rcases hy with hy | hy
  · exact (hy (π a) ⟨a, rfl⟩).symm
  · have h := congr_arg star (hy (π (star a)) ⟨star a, rfl⟩)
    simpa only [star_mul, map_star, star_star] using h

set_option maxHeartbeats 800000 in
private lemma extend_deriv_to_vna (h2 : H2)
    {A : Type} [CStarAlgebra A]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (D : A →L[ℂ] StrongDual ℂ A)
    (hD : ∀ a b c : A, D (a * b) c = D a (b * c) + D b (c * a))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ a b : A, ‖D a b‖ ≤
      C * Real.sqrt (‖π a ξ‖ ^ 2 + ‖(star (π a)) ξ‖ ^ 2) *
        Real.sqrt (‖π b ξ‖ ^ 2 + ‖(star (π b)) ξ‖ ^ 2)) :
    let M : VonNeumannAlgebra H :=
      { toStarSubalgebra :=
          StarSubalgebra.centralizer ℂ (Set.centralizer (π.range : Set (H →L[ℂ] H)))
        centralizer_centralizer' := by
          simp [StarSubalgebra.coe_centralizer] }
    ∃ D_M : M.toStarSubalgebra →L[ℂ] StrongDual ℂ M.toStarSubalgebra,
      (∀ a b : A,
        D_M ⟨π a, mem_doubleCommutant_of_mem_range π a⟩
          ⟨π b, mem_doubleCommutant_of_mem_range π b⟩ =
          D a b) ∧
      (∀ x y z : M.toStarSubalgebra, D_M (x * y) z = D_M x (y * z) + D_M y (z * x)) ∧
      (∀ x y : M.toStarSubalgebra, ‖D_M x y‖ ≤
        C * Real.sqrt (‖(x : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star x : H →L[ℂ] H) ξ‖ ^ 2) *
          Real.sqrt (‖(y : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star y : H →L[ℂ] H) ξ‖ ^ 2)) := by
  intro M
  let q : (H →L[ℂ] H) → ℝ := fun x => Real.sqrt (‖x ξ‖ ^ 2 + ‖(star x) ξ‖ ^ 2)
  have hq_nn : ∀ x, 0 ≤ q x := fun x => Real.sqrt_nonneg _
  have hq_sub : ∀ x y, q (x - y) ≤ q x + q y := by
    intro x y
    change Real.sqrt (‖(x - y) ξ‖ ^ 2 + ‖(star (x - y)) ξ‖ ^ 2) ≤
      Real.sqrt (‖x ξ‖ ^ 2 + ‖(star x) ξ‖ ^ 2) + Real.sqrt (‖y ξ‖ ^ 2 + ‖(star y) ξ‖ ^ 2)
    rw [sub_eq_add_neg]
    have h := strongStar_add_le ξ x (-y)
    simpa [star_neg] using h
  have hq_neg : ∀ x, q (-x) = q x := by
    intro x
    simp [q, star_neg]
  have happrox : ∀ (x : M.toStarSubalgebra) (F : Finset H),
      ∃ seq : ℕ → A,
        (∀ n, ‖π (seq n)‖ ≤ ‖(x : H →L[ℂ] H)‖) ∧
        (∀ v ∈ F, Filter.Tendsto (fun n => ‖(π (seq n) - (x : H →L[ℂ] H)) v‖)
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun n => ‖(star (π (seq n)) - star (x : H →L[ℂ] H)) v‖)
            Filter.atTop (nhds 0)) := by
    intro x F
    have hxmem : (x : H →L[ℂ] H) ∈ Set.centralizer (Set.centralizer (π.range : Set (H →L[ℂ] H))) :=
      fun y hy => x.2 y (Or.inl hy)
    have hstep : ∀ n : ℕ, ∃ a : A, ‖π a‖ ≤ ‖(x : H →L[ℂ] H)‖ ∧
        ∀ v ∈ F, ‖(π a - (x : H →L[ℂ] H)) v‖ < (1 : ℝ) / ((n : ℝ) + 1) ∧
          ‖(star (π a) - star (x : H →L[ℂ] H)) v‖ < (1 : ℝ) / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨T, hTmem, hTnorm, hTclose⟩ :=
        h2 H π.range (x : H →L[ℂ] H) hxmem F ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨a, rfl⟩ := hTmem
      exact ⟨a, hTnorm, hTclose⟩
    choose seq hnorm hclose using hstep
    refine ⟨seq, hnorm, fun v hv => ⟨?_, ?_⟩⟩
    · exact squeeze_zero (fun n => norm_nonneg _) (fun n => le_of_lt (hclose n v hv).1)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · exact squeeze_zero (fun n => norm_nonneg _) (fun n => le_of_lt (hclose n v hv).2)
        tendsto_one_div_add_atTop_nhds_zero_nat
  have happrox_q : ∀ x : M.toStarSubalgebra,
      ∃ seq : ℕ → A, Filter.Tendsto (fun n => q (π (seq n) - (x : H →L[ℂ] H)))
        Filter.atTop (nhds 0) := by
    intro x
    obtain ⟨seq, _, hconv⟩ := happrox x {ξ}
    obtain ⟨h1, h2'⟩ := hconv ξ (Finset.mem_singleton_self ξ)
    refine ⟨seq, ?_⟩
    have hsq : Filter.Tendsto (fun n => ‖(π (seq n) - (x : H →L[ℂ] H)) ξ‖ ^ 2 +
        ‖(star (π (seq n)) - star (x : H →L[ℂ] H)) ξ‖ ^ 2) Filter.atTop (nhds 0) := by
      simpa using (h1.pow 2).add (h2'.pow 2)
    have hsq' : Filter.Tendsto (fun n => Real.sqrt (‖(π (seq n) - (x : H →L[ℂ] H)) ξ‖ ^ 2 +
        ‖(star (π (seq n)) - star (x : H →L[ℂ] H)) ξ‖ ^ 2)) Filter.atTop (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa [q, star_sub] using hsq'
  have hq_tendsto_norm : ∀ (x : M.toStarSubalgebra) (seq : ℕ → A),
      Filter.Tendsto (fun n => q (π (seq n) - (x : H →L[ℂ] H))) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => q (π (seq n))) Filter.atTop (nhds (q (x : H →L[ℂ] H))) := by
    intro x seq hseq
    rw [Metric.tendsto_atTop] at hseq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hseq ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hclose := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hq_nn _)] at hclose
    rw [Real.dist_eq, abs_lt]
    have hup : q (π (seq n)) ≤ q (x : H →L[ℂ] H) + q (π (seq n) - (x : H →L[ℂ] H)) := by
      have := strongStar_add_le ξ (x : H →L[ℂ] H) (π (seq n) - (x : H →L[ℂ] H))
      simpa [q] using this
    have hlo : q (x : H →L[ℂ] H) ≤ q (π (seq n)) + q (π (seq n) - (x : H →L[ℂ] H)) := by
      have := hq_sub (π (seq n)) (π (seq n) - (x : H →L[ℂ] H))
      simpa [sub_sub_cancel] using this
    constructor <;> linarith
  have hcauchy_pair : ∀ (x y : M.toStarSubalgebra) (a b : ℕ → A),
      Filter.Tendsto (fun n => q (π (a n) - (x : H →L[ℂ] H))) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => q (π (b n) - (y : H →L[ℂ] H))) Filter.atTop (nhds 0) →
      ∃ L : ℂ, Filter.Tendsto (fun n => D (a n) (b n)) Filter.atTop (nhds L) := by
    intro x y a b ha hb
    have hqa_bd : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ n, q (π (a n)) ≤ M₁ := by
      have hconv := hq_tendsto_norm x a ha
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv 1 zero_lt_one
      let S := (Finset.range (N + 1)).image (fun n => q (π (a n)))
      refine ⟨max (q (x : H →L[ℂ] H) + 1) (S.sup' (by simp [S]) id),
        le_trans (by linarith [hq_nn (x : H →L[ℂ] H)]) (le_max_left _ _), fun n => ?_⟩
      by_cases hn : n < N + 1
      · exact le_trans
          (Finset.le_sup' (f := id) (s := S) (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
          (le_max_right _ _)
      · have hge : N ≤ n := by omega
        have hlt := hN n hge
        rw [Real.dist_eq, abs_lt] at hlt
        exact le_trans (by linarith) (le_max_left _ _)
    have hqb_bd : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ n, q (π (b n)) ≤ M₂ := by
      have hconv := hq_tendsto_norm y b hb
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv 1 zero_lt_one
      let S := (Finset.range (N + 1)).image (fun n => q (π (b n)))
      refine ⟨max (q (y : H →L[ℂ] H) + 1) (S.sup' (by simp [S]) id),
        le_trans (by linarith [hq_nn (y : H →L[ℂ] H)]) (le_max_left _ _), fun n => ?_⟩
      by_cases hn : n < N + 1
      · exact le_trans
          (Finset.le_sup' (f := id) (s := S) (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
          (le_max_right _ _)
      · have hge : N ≤ n := by omega
        have hlt := hN n hge
        rw [Real.dist_eq, abs_lt] at hlt
        exact le_trans (by linarith) (le_max_left _ _)
    obtain ⟨M₁, hM₁, hqa⟩ := hqa_bd
    obtain ⟨M₂, hM₂, hqb⟩ := hqb_bd
    have hcauchy : CauchySeq (fun n => D (a n) (b n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let K : ℝ := C * (M₁ + M₂) + 1
      have hK : 0 < K := by positivity
      obtain ⟨Na, hNa⟩ := Metric.tendsto_atTop.mp ha (ε / (4 * K)) (by positivity)
      obtain ⟨Nb, hNb⟩ := Metric.tendsto_atTop.mp hb (ε / (4 * K)) (by positivity)
      refine ⟨max Na Nb, fun m hm n hn => ?_⟩
      have hdiff : D (a m) (b m) - D (a n) (b n) =
          D (a m - a n) (b m) + D (a n) (b m - b n) := by
        simp [map_sub]
      rw [dist_eq_norm, hdiff]
      have h1 : ‖D (a m - a n) (b m)‖ ≤ C * q (π (a m) - π (a n)) * M₂ := by
        calc ‖D (a m - a n) (b m)‖
            ≤ C * q (π (a m - a n)) * q (π (b m)) := hbound _ _
          _ = C * q (π (a m) - π (a n)) * q (π (b m)) := by rw [map_sub]
          _ ≤ C * q (π (a m) - π (a n)) * M₂ := by
              gcongr; exact hqb m
      have h2' : ‖D (a n) (b m - b n)‖ ≤ C * M₁ * q (π (b m) - π (b n)) := by
        calc ‖D (a n) (b m - b n)‖
            ≤ C * q (π (a n)) * q (π (b m - b n)) := hbound _ _
          _ = C * q (π (a n)) * q (π (b m) - π (b n)) := by rw [map_sub]
          _ ≤ C * M₁ * q (π (b m) - π (b n)) := by
              gcongr; exact hqa n
      have hqa_mn : q (π (a m) - π (a n)) < ε / (2 * K) := by
        have htri : q (π (a m) - π (a n)) ≤
            q (π (a m) - (x : H →L[ℂ] H)) + q (π (a n) - (x : H →L[ℂ] H)) := by
          have := hq_sub (π (a m) - (x : H →L[ℂ] H)) (π (a n) - (x : H →L[ℂ] H))
          simpa [sub_sub_sub_cancel_right] using this
        have hm' := hNa m (le_trans (le_max_left _ _) hm)
        have hn' := hNa n (le_trans (le_max_left _ _) hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hq_nn _)] at hm' hn'
        have hhalf : ε / (4 * K) + ε / (4 * K) = ε / (2 * K) := by ring
        linarith
      have hqb_mn : q (π (b m) - π (b n)) < ε / (2 * K) := by
        have htri : q (π (b m) - π (b n)) ≤
            q (π (b m) - (y : H →L[ℂ] H)) + q (π (b n) - (y : H →L[ℂ] H)) := by
          have := hq_sub (π (b m) - (y : H →L[ℂ] H)) (π (b n) - (y : H →L[ℂ] H))
          simpa [sub_sub_sub_cancel_right] using this
        have hm' := hNb m (le_trans (le_max_right _ _) hm)
        have hn' := hNb n (le_trans (le_max_right _ _) hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hq_nn _)] at hm' hn'
        have hhalf : ε / (4 * K) + ε / (4 * K) = ε / (2 * K) := by ring
        linarith
      have hsum_le : C * q (π (a m) - π (a n)) * M₂ + C * M₁ * q (π (b m) - π (b n)) ≤
          C * (M₁ + M₂) * (ε / (2 * K)) := by
        have ha1 : C * q (π (a m) - π (a n)) * M₂ ≤ C * (ε / (2 * K)) * M₂ := by gcongr
        have hb1 : C * M₁ * q (π (b m) - π (b n)) ≤ C * M₁ * (ε / (2 * K)) := by gcongr
        linarith
      have hlt_eps : C * (M₁ + M₂) * (ε / (2 * K)) < ε := by
        have h1' : C * (M₁ + M₂) < K := by dsimp [K]; linarith
        have h2'' : 0 < ε / (2 * K) := by positivity
        have h3' : C * (M₁ + M₂) * (ε / (2 * K)) < K * (ε / (2 * K)) :=
          mul_lt_mul_of_pos_right h1' h2''
        have h4' : K * (ε / (2 * K)) = ε / 2 := by field_simp
        linarith
      calc ‖D (a m - a n) (b m) + D (a n) (b m - b n)‖
          ≤ ‖D (a m - a n) (b m)‖ + ‖D (a n) (b m - b n)‖ := norm_add_le _ _
        _ ≤ C * q (π (a m) - π (a n)) * M₂ + C * M₁ * q (π (b m) - π (b n)) := add_le_add h1 h2'
        _ ≤ C * (M₁ + M₂) * (ε / (2 * K)) := hsum_le
        _ < ε := hlt_eps
    exact cauchySeq_tendsto_of_complete hcauchy
  have hlim_unique : ∀ (x y : M.toStarSubalgebra) (a₁ a₂ b₁ b₂ : ℕ → A) (L₁ L₂ : ℂ),
      Filter.Tendsto (fun n => q (π (a₁ n) - (x : H →L[ℂ] H))) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => q (π (a₂ n) - (x : H →L[ℂ] H))) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => q (π (b₁ n) - (y : H →L[ℂ] H))) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => q (π (b₂ n) - (y : H →L[ℂ] H))) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => D (a₁ n) (b₁ n)) Filter.atTop (nhds L₁) →
      Filter.Tendsto (fun n => D (a₂ n) (b₂ n)) Filter.atTop (nhds L₂) →
      L₁ = L₂ := by
    intro x y a₁ a₂ b₁ b₂ L₁ L₂ ha₁ ha₂ hb₁ hb₂ hL₁ hL₂
    have hdiff_zero : Filter.Tendsto (fun n => D (a₁ n) (b₁ n) - D (a₂ n) (b₂ n))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hqa₁ := hq_tendsto_norm x a₁ ha₁
      have hqb₂ := hq_tendsto_norm y b₂ hb₂
      have h1 : Filter.Tendsto (fun n => q (π (a₁ n) - π (a₂ n))) Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun n => hq_nn _) (fun n => ?_) (by simpa using ha₁.add ha₂)
        have := hq_sub (π (a₁ n) - (x : H →L[ℂ] H)) (π (a₂ n) - (x : H →L[ℂ] H))
        simpa [sub_sub_sub_cancel_right] using this
      have h2' : Filter.Tendsto (fun n => q (π (b₁ n) - π (b₂ n))) Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun n => hq_nn _) (fun n => ?_) (by simpa using hb₁.add hb₂)
        have := hq_sub (π (b₁ n) - (y : H →L[ℂ] H)) (π (b₂ n) - (y : H →L[ℂ] H))
        simpa [sub_sub_sub_cancel_right] using this
      have hqb₁ := hq_tendsto_norm y b₁ hb₁
      have hupper : Filter.Tendsto
          (fun n => C * q (π (a₁ n) - π (a₂ n)) * q (π (b₁ n)) +
            C * q (π (a₂ n)) * q (π (b₁ n) - π (b₂ n))) Filter.atTop (nhds 0) := by
        have hqa₂ := hq_tendsto_norm x a₂ ha₂
        have ht1 : Filter.Tendsto (fun n => C * q (π (a₁ n) - π (a₂ n)) * q (π (b₁ n)))
            Filter.atTop (nhds 0) := by
          simpa using ((tendsto_const_nhds.mul h1).mul hqb₁)
        have ht2 : Filter.Tendsto (fun n => C * q (π (a₂ n)) * q (π (b₁ n) - π (b₂ n)))
            Filter.atTop (nhds 0) := by
          simpa using ((tendsto_const_nhds.mul hqa₂).mul h2')
        simpa using ht1.add ht2
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hupper
      have heq : D (a₁ n) (b₁ n) - D (a₂ n) (b₂ n) =
          D (a₁ n - a₂ n) (b₁ n) + D (a₂ n) (b₁ n - b₂ n) := by
        simp [map_sub]
      rw [heq]
      calc ‖D (a₁ n - a₂ n) (b₁ n) + D (a₂ n) (b₁ n - b₂ n)‖
          ≤ ‖D (a₁ n - a₂ n) (b₁ n)‖ + ‖D (a₂ n) (b₁ n - b₂ n)‖ := norm_add_le _ _
        _ ≤ C * q (π (a₁ n - a₂ n)) * q (π (b₁ n)) + C * q (π (a₂ n)) * q (π (b₁ n - b₂ n)) :=
            add_le_add (hbound _ _) (hbound _ _)
        _ = C * q (π (a₁ n) - π (a₂ n)) * q (π (b₁ n)) +
            C * q (π (a₂ n)) * q (π (b₁ n) - π (b₂ n)) := by rw [map_sub, map_sub]
    have hsub := hL₁.sub hL₂
    have := tendsto_nhds_unique hsub hdiff_zero
    exact sub_eq_zero.mp this
  have hex : ∀ x y : M.toStarSubalgebra, ∃ L : ℂ, ∀ a b : ℕ → A,
      Filter.Tendsto (fun n => q (π (a n) - (x : H →L[ℂ] H))) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => q (π (b n) - (y : H →L[ℂ] H))) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => D (a n) (b n)) Filter.atTop (nhds L) := by
    intro x y
    obtain ⟨a₀, ha₀⟩ := happrox_q x
    obtain ⟨b₀, hb₀⟩ := happrox_q y
    obtain ⟨L, hL⟩ := hcauchy_pair x y a₀ b₀ ha₀ hb₀
    refine ⟨L, fun a b ha hb => ?_⟩
    obtain ⟨L', hL'⟩ := hcauchy_pair x y a b ha hb
    rwa [← hlim_unique x y a₀ a b₀ b L L' ha₀ ha hb₀ hb hL hL'] at hL'
  choose val hval using hex
  have hval_bound : ∀ x y : M.toStarSubalgebra, ‖val x y‖ ≤ C * q (x : H →L[ℂ] H) * q (y : H →L[ℂ] H) := by
    intro x y
    obtain ⟨a, ha⟩ := happrox_q x
    obtain ⟨b, hb⟩ := happrox_q y
    have hL := hval x y a b ha hb
    have hnormL : Filter.Tendsto (fun n => ‖D (a n) (b n)‖) Filter.atTop (nhds ‖val x y‖) :=
      continuous_norm.continuousAt.tendsto.comp hL
    have hrhs : Filter.Tendsto (fun n => C * q (π (a n)) * q (π (b n))) Filter.atTop
        (nhds (C * q (x : H →L[ℂ] H) * q (y : H →L[ℂ] H))) :=
      (tendsto_const_nhds.mul (hq_tendsto_norm x a ha)).mul (hq_tendsto_norm y b hb)
    exact le_of_tendsto_of_tendsto hnormL hrhs (Filter.Eventually.of_forall fun n => hbound (a n) (b n))
  have hval_add_right : ∀ x y₁ y₂ : M.toStarSubalgebra, val x (y₁ + y₂) = val x y₁ + val x y₂ := by
    intro x y₁ y₂
    obtain ⟨a, ha⟩ := happrox_q x
    obtain ⟨b₁, hb₁⟩ := happrox_q y₁
    obtain ⟨b₂, hb₂⟩ := happrox_q y₂
    have hb : Filter.Tendsto (fun n => q (π (b₁ n + b₂ n) - ((y₁ + y₂ : M.toStarSubalgebra) : H →L[ℂ] H)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun n => hq_nn _) (fun n => ?_) (by simpa using hb₁.add hb₂)
      have heq : π (b₁ n + b₂ n) - ((y₁ + y₂ : M.toStarSubalgebra) : H →L[ℂ] H) =
          (π (b₁ n) - (y₁ : H →L[ℂ] H)) + (π (b₂ n) - (y₂ : H →L[ℂ] H)) := by
        simp [map_add]; abel
      rw [heq]
      exact strongStar_add_le ξ _ _
    have h1 := hval x (y₁ + y₂) a (fun n => b₁ n + b₂ n) ha hb
    have h2' : Filter.Tendsto (fun n => D (a n) (b₁ n + b₂ n)) Filter.atTop (nhds (val x y₁ + val x y₂)) := by
      simpa [map_add] using (hval x y₁ a b₁ ha hb₁).add (hval x y₂ a b₂ ha hb₂)
    exact tendsto_nhds_unique h1 h2'
  have hval_smul_right : ∀ (c : ℂ) (x y : M.toStarSubalgebra), val x (c • y) = c * val x y := by
    intro c x y
    obtain ⟨a, ha⟩ := happrox_q x
    obtain ⟨b, hb⟩ := happrox_q y
    have hb' : Filter.Tendsto (fun n => q (π (c • b n) - ((c • y : M.toStarSubalgebra) : H →L[ℂ] H)))
        Filter.atTop (nhds 0) := by
      have heq : ∀ n, q (π (c • b n) - ((c • y : M.toStarSubalgebra) : H →L[ℂ] H)) =
          ‖c‖ * q (π (b n) - (y : H →L[ℂ] H)) := by
        intro n
        have : π (c • b n) - ((c • y : M.toStarSubalgebra) : H →L[ℂ] H) =
            c • (π (b n) - (y : H →L[ℂ] H)) := by
          simp [map_smul, smul_sub]
        rw [this]
        exact strongStar_smul ξ c _
      simp_rw [heq]
      simpa using tendsto_const_nhds.mul hb
    have h1 := hval x (c • y) a (fun n => c • b n) ha hb'
    have h2' : Filter.Tendsto (fun n => D (a n) (c • b n)) Filter.atTop (nhds (c * val x y)) := by
      simpa [map_smul, smul_eq_mul] using tendsto_const_nhds.mul (hval x y a b ha hb)
    exact tendsto_nhds_unique h1 h2'
  have hval_add_left : ∀ x₁ x₂ y : M.toStarSubalgebra, val (x₁ + x₂) y = val x₁ y + val x₂ y := by
    intro x₁ x₂ y
    obtain ⟨a₁, ha₁⟩ := happrox_q x₁
    obtain ⟨a₂, ha₂⟩ := happrox_q x₂
    obtain ⟨b, hb⟩ := happrox_q y
    have ha : Filter.Tendsto (fun n => q (π (a₁ n + a₂ n) - ((x₁ + x₂ : M.toStarSubalgebra) : H →L[ℂ] H)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun n => hq_nn _) (fun n => ?_) (by simpa using ha₁.add ha₂)
      have heq : π (a₁ n + a₂ n) - ((x₁ + x₂ : M.toStarSubalgebra) : H →L[ℂ] H) =
          (π (a₁ n) - (x₁ : H →L[ℂ] H)) + (π (a₂ n) - (x₂ : H →L[ℂ] H)) := by
        simp [map_add]; abel
      rw [heq]
      exact strongStar_add_le ξ _ _
    have h1 := hval (x₁ + x₂) y (fun n => a₁ n + a₂ n) b ha hb
    have h2' : Filter.Tendsto (fun n => D (a₁ n + a₂ n) (b n)) Filter.atTop (nhds (val x₁ y + val x₂ y)) := by
      simpa [map_add] using (hval x₁ y a₁ b ha₁ hb).add (hval x₂ y a₂ b ha₂ hb)
    exact tendsto_nhds_unique h1 h2'
  have hval_smul_left : ∀ (c : ℂ) (x y : M.toStarSubalgebra), val (c • x) y = c * val x y := by
    intro c x y
    obtain ⟨a, ha⟩ := happrox_q x
    obtain ⟨b, hb⟩ := happrox_q y
    have ha' : Filter.Tendsto (fun n => q (π (c • a n) - ((c • x : M.toStarSubalgebra) : H →L[ℂ] H)))
        Filter.atTop (nhds 0) := by
      have heq : ∀ n, q (π (c • a n) - ((c • x : M.toStarSubalgebra) : H →L[ℂ] H)) =
          ‖c‖ * q (π (a n) - (x : H →L[ℂ] H)) := by
        intro n
        have : π (c • a n) - ((c • x : M.toStarSubalgebra) : H →L[ℂ] H) =
            c • (π (a n) - (x : H →L[ℂ] H)) := by
          simp [map_smul, smul_sub]
        rw [this]
        exact strongStar_smul ξ c _
      simp_rw [heq]
      simpa using tendsto_const_nhds.mul ha
    have h1 := hval (c • x) y (fun n => c • a n) b ha' hb
    have h2' : Filter.Tendsto (fun n => D (c • a n) (b n)) Filter.atTop (nhds (c * val x y)) := by
      simpa [map_smul, smul_eq_mul] using tendsto_const_nhds.mul (hval x y a b ha hb)
    exact tendsto_nhds_unique h1 h2'
  let D_M_x : M.toStarSubalgebra → StrongDual ℂ M.toStarSubalgebra := fun x =>
    LinearMap.mkContinuous
      ({ toFun := fun y => val x y
         map_add' := fun y₁ y₂ => hval_add_right x y₁ y₂
         map_smul' := fun c y => hval_smul_right c x y } : M.toStarSubalgebra →ₗ[ℂ] ℂ)
      (C * q (x : H →L[ℂ] H) * (Real.sqrt 2 * ‖ξ‖))
      fun y => by
        calc ‖val x y‖
            ≤ C * q (x : H →L[ℂ] H) * q (y : H →L[ℂ] H) := hval_bound x y
          _ ≤ C * q (x : H →L[ℂ] H) * (Real.sqrt 2 * ‖y‖ * ‖ξ‖) := by
              gcongr; exact strongStar_le_norm ξ (y : H →L[ℂ] H)
          _ = C * q (x : H →L[ℂ] H) * (Real.sqrt 2 * ‖ξ‖) * ‖y‖ := by ring
  let D_M : M.toStarSubalgebra →L[ℂ] StrongDual ℂ M.toStarSubalgebra :=
    LinearMap.mkContinuous
      { toFun := D_M_x
        map_add' := fun x₁ x₂ => by ext y; exact hval_add_left x₁ x₂ y
        map_smul' := fun c x => by ext y; exact hval_smul_left c x y }
      (C * (Real.sqrt 2 * ‖ξ‖) * (Real.sqrt 2 * ‖ξ‖))
      fun x => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
        have hD_M_x_norm : ‖D_M_x x‖ ≤ C * q (x : H →L[ℂ] H) * (Real.sqrt 2 * ‖ξ‖) :=
          LinearMap.mkContinuous_norm_le _ (by positivity) _
        calc ‖D_M_x x y‖
            ≤ C * q (x : H →L[ℂ] H) * (Real.sqrt 2 * ‖ξ‖) * ‖y‖ :=
              (ContinuousLinearMap.le_opNorm (D_M_x x) y).trans
                (mul_le_mul_of_nonneg_right hD_M_x_norm (norm_nonneg y))
          _ ≤ C * (Real.sqrt 2 * ‖x‖ * ‖ξ‖) * (Real.sqrt 2 * ‖ξ‖) * ‖y‖ := by
              gcongr; exact strongStar_le_norm ξ (x : H →L[ℂ] H)
          _ = C * (Real.sqrt 2 * ‖ξ‖) * (Real.sqrt 2 * ‖ξ‖) * ‖x‖ * ‖y‖ := by ring
  refine ⟨D_M, ?_, ?_, hval_bound⟩
  · intro a b
    change val ⟨π a, _⟩ ⟨π b, _⟩ = D a b
    have hconst : Filter.Tendsto (fun _ : ℕ => q (π a - π a)) Filter.atTop (nhds 0) := by
      simp [q]
    have hconst' : Filter.Tendsto (fun _ : ℕ => q (π b - π b)) Filter.atTop (nhds 0) := by
      simp [q]
    exact tendsto_nhds_unique
      (hval ⟨π a, mem_doubleCommutant_of_mem_range π a⟩
        ⟨π b, mem_doubleCommutant_of_mem_range π b⟩ (fun _ => a) (fun _ => b) hconst hconst')
      tendsto_const_nhds
  · intro x y z
    classical
    change val (x * y) z = val x (y * z) + val y (z * x)
    let F : Finset H :=
      {ξ, (x : H →L[ℂ] H) ξ, (y : H →L[ℂ] H) ξ, (z : H →L[ℂ] H) ξ,
        (star (x : H →L[ℂ] H)) ξ, (star (y : H →L[ℂ] H)) ξ, (star (z : H →L[ℂ] H)) ξ}
    obtain ⟨a, ha_norm, ha_conv⟩ := happrox x F
    obtain ⟨b, hb_norm, hb_conv⟩ := happrox y F
    obtain ⟨c, hc_norm, hc_conv⟩ := happrox z F
    have hmul_q : ∀ (u w : M.toStarSubalgebra) (s t : ℕ → A),
        (∀ n, ‖π (s n)‖ ≤ ‖(u : H →L[ℂ] H)‖) →
        (∀ n, ‖π (t n)‖ ≤ ‖(w : H →L[ℂ] H)‖) →
        Filter.Tendsto (fun n => ‖(π (s n) - (u : H →L[ℂ] H)) ((w : H →L[ℂ] H) ξ)‖)
          Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => ‖(π (t n) - (w : H →L[ℂ] H)) ξ‖) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => ‖(star (π (t n)) - star (w : H →L[ℂ] H))
          ((star (u : H →L[ℂ] H)) ξ)‖) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => ‖(star (π (s n)) - star (u : H →L[ℂ] H)) ξ‖)
          Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => q (π (s n * t n) - ((u * w : M.toStarSubalgebra) : H →L[ℂ] H)))
          Filter.atTop (nhds 0) := by
      intro u w s t hs_norm ht_norm hsu htw hts hsu'
      have hpart1 : Filter.Tendsto (fun n => ‖(π (s n * t n) - (u : H →L[ℂ] H) * (w : H →L[ℂ] H)) ξ‖)
          Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
          (by simpa only [mul_zero, add_zero] using
            ((tendsto_const_nhds (x := ‖(u : H →L[ℂ] H)‖)).mul htw).add hsu)
        have hid : (π (s n * t n) - (u : H →L[ℂ] H) * (w : H →L[ℂ] H)) ξ =
            π (s n) ((π (t n) - (w : H →L[ℂ] H)) ξ) +
              (π (s n) - (u : H →L[ℂ] H)) ((w : H →L[ℂ] H) ξ) := by
          simp [map_mul, mul_apply_eq_comp]
        rw [hid]
        calc ‖π (s n) ((π (t n) - (w : H →L[ℂ] H)) ξ) +
              (π (s n) - (u : H →L[ℂ] H)) ((w : H →L[ℂ] H) ξ)‖
            ≤ ‖π (s n) ((π (t n) - (w : H →L[ℂ] H)) ξ)‖ +
              ‖(π (s n) - (u : H →L[ℂ] H)) ((w : H →L[ℂ] H) ξ)‖ := norm_add_le _ _
          _ ≤ ‖π (s n)‖ * ‖(π (t n) - (w : H →L[ℂ] H)) ξ‖ +
              ‖(π (s n) - (u : H →L[ℂ] H)) ((w : H →L[ℂ] H) ξ)‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖(u : H →L[ℂ] H)‖ * ‖(π (t n) - (w : H →L[ℂ] H)) ξ‖ +
              ‖(π (s n) - (u : H →L[ℂ] H)) ((w : H →L[ℂ] H) ξ)‖ := by
                gcongr; exact hs_norm n
      have hpart2 : Filter.Tendsto
          (fun n => ‖(star (π (s n * t n) - (u : H →L[ℂ] H) * (w : H →L[ℂ] H))) ξ‖)
          Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
          (by simpa only [mul_zero, add_zero] using
            ((tendsto_const_nhds (x := ‖(w : H →L[ℂ] H)‖)).mul hsu').add hts)
        have hid : (star (π (s n * t n) - (u : H →L[ℂ] H) * (w : H →L[ℂ] H))) ξ =
            (star (π (t n))) ((star (π (s n)) - star (u : H →L[ℂ] H)) ξ) +
              (star (π (t n)) - star (w : H →L[ℂ] H)) ((star (u : H →L[ℂ] H)) ξ) := by
          simp [map_mul, star_sub, star_mul, mul_apply_eq_comp]
        rw [hid]
        calc ‖(star (π (t n))) ((star (π (s n)) - star (u : H →L[ℂ] H)) ξ) +
              (star (π (t n)) - star (w : H →L[ℂ] H)) ((star (u : H →L[ℂ] H)) ξ)‖
            ≤ ‖(star (π (t n))) ((star (π (s n)) - star (u : H →L[ℂ] H)) ξ)‖ +
              ‖(star (π (t n)) - star (w : H →L[ℂ] H)) ((star (u : H →L[ℂ] H)) ξ)‖ := norm_add_le _ _
          _ ≤ ‖star (π (t n))‖ * ‖(star (π (s n)) - star (u : H →L[ℂ] H)) ξ‖ +
              ‖(star (π (t n)) - star (w : H →L[ℂ] H)) ((star (u : H →L[ℂ] H)) ξ)‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖(w : H →L[ℂ] H)‖ * ‖(star (π (s n)) - star (u : H →L[ℂ] H)) ξ‖ +
              ‖(star (π (t n)) - star (w : H →L[ℂ] H)) ((star (u : H →L[ℂ] H)) ξ)‖ := by
                gcongr; rw [norm_star]; exact ht_norm n
      have hsq : Filter.Tendsto
          (fun n => ‖(π (s n * t n) - (u : H →L[ℂ] H) * (w : H →L[ℂ] H)) ξ‖ ^ 2 +
            ‖(star (π (s n * t n) - (u : H →L[ℂ] H) * (w : H →L[ℂ] H))) ξ‖ ^ 2)
          Filter.atTop (nhds 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero] using (hpart1.pow 2).add (hpart2.pow 2)
      have hsq' := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
      change Filter.Tendsto
        (fun n => Real.sqrt (‖(π (s n * t n) - (u : H →L[ℂ] H) * (w : H →L[ℂ] H)) ξ‖ ^ 2 +
          ‖(star (π (s n * t n) - (u : H →L[ℂ] H) * (w : H →L[ℂ] H))) ξ‖ ^ 2))
        Filter.atTop (nhds 0)
      simpa only [Function.comp_def, Real.sqrt_zero] using hsq'
    have hsingle_q : ∀ (u : M.toStarSubalgebra) (s : ℕ → A),
        Filter.Tendsto (fun n => ‖(π (s n) - (u : H →L[ℂ] H)) ξ‖) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => ‖(star (π (s n)) - star (u : H →L[ℂ] H)) ξ‖)
          Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => q (π (s n) - (u : H →L[ℂ] H))) Filter.atTop (nhds 0) := by
      intro u s h1 h2'
      have hsq : Filter.Tendsto
          (fun n => ‖(π (s n) - (u : H →L[ℂ] H)) ξ‖ ^ 2 +
            ‖(star (π (s n) - (u : H →L[ℂ] H))) ξ‖ ^ 2) Filter.atTop (nhds 0) := by
        simpa [star_sub] using (h1.pow 2).add (h2'.pow 2)
      simpa only [q, Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have ha_q := hsingle_q x a (ha_conv ξ (by simp [F])).1 (ha_conv ξ (by simp [F])).2
    have hb_q := hsingle_q y b (hb_conv ξ (by simp [F])).1 (hb_conv ξ (by simp [F])).2
    have hc_q := hsingle_q z c (hc_conv ξ (by simp [F])).1 (hc_conv ξ (by simp [F])).2
    have hab_q := hmul_q x y a b ha_norm hb_norm
      (ha_conv _ (by simp [F])).1 (hb_conv _ (by simp [F])).1
      (hb_conv _ (by simp [F])).2 (ha_conv _ (by simp [F])).2
    have hbc_q := hmul_q y z b c hb_norm hc_norm
      (hb_conv _ (by simp [F])).1 (hc_conv _ (by simp [F])).1
      (hc_conv _ (by simp [F])).2 (hb_conv _ (by simp [F])).2
    have hca_q := hmul_q z x c a hc_norm ha_norm
      (hc_conv _ (by simp [F])).1 (ha_conv _ (by simp [F])).1
      (ha_conv _ (by simp [F])).2 (hc_conv _ (by simp [F])).2
    have hlhs := hval (x * y) z (fun n => a n * b n) c hab_q hc_q
    have hrhs1 := hval x (y * z) a (fun n => b n * c n) ha_q hbc_q
    have hrhs2 := hval y (z * x) b (fun n => c n * a n) hb_q hca_q
    have hrhs : Filter.Tendsto (fun n => D (a n * b n) (c n)) Filter.atTop
        (nhds (val x (y * z) + val y (z * x))) := by
      simpa [hD] using hrhs1.add hrhs2
    exact tendsto_nhds_unique hlhs hrhs

/-! ### Part 3: Central projection splitting -/

private lemma deriv_central_proj_zero {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    (D : B →L[ℂ] StrongDual ℂ B)
    (hD : ∀ a b c : B, D (a * b) c = D a (b * c) + D b (c * a))
    (e : B) (he_idem : e * e = e) (he_cent : ∀ x : B, e * x = x * e) :
    D e = 0 := by
  ext c
  have h1 : ∀ x : B, D e x = 2 * D e (e * x) := by
    intro x
    have h := hD e e x
    rw [he_idem, ← he_cent x] at h
    ring_nf at h ⊢
    exact h
  have h2 : D e (e * c) = 2 * D e (e * c) := by
    have h := h1 (e * c)
    rw [← mul_assoc, he_idem] at h
    exact h
  have h3 : D e (e * c) = 0 := by
    have : D e (e * c) - D e (e * c) = 2 * D e (e * c) - D e (e * c) := by rw [← h2]
    ring_nf at this
    exact this.symm
  rw [h1 c, h3, mul_zero]
  rfl

private lemma deriv_split_central_proj {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    (D : B →L[ℂ] StrongDual ℂ B)
    (hD : ∀ a b c : B, D (a * b) c = D a (b * c) + D b (c * a))
    (z : B) (hz_idem : z * z = z) (hz_cent : ∀ x : B, z * x = x * z)
    (a b : B) :
    D a b = D (z * a) (z * b) + D ((1 - z) * a) ((1 - z) * b) := by
  have hq_idem : (1 - z) * (1 - z) = 1 - z := by
    calc (1 - z) * (1 - z) = 1 - z - z + z * z := by noncomm_ring
      _ = 1 - z := by rw [hz_idem]; abel
  have hq_cent : ∀ x : B, (1 - z) * x = x * (1 - z) := by
    intro x
    calc (1 - z) * x = x - z * x := by noncomm_ring
      _ = x - x * z := by rw [hz_cent x]
      _ = x * (1 - z) := by noncomm_ring
  have hzq : z * (1 - z) = 0 := by
    calc z * (1 - z) = z - z * z := by noncomm_ring
      _ = 0 := by rw [hz_idem, sub_self]
  have hqz : (1 - z) * z = 0 := by
    rw [hq_cent z, hzq]
  have hDz : D z = 0 := deriv_central_proj_zero D hD z hz_idem hz_cent
  have hDq : D (1 - z) = 0 := deriv_central_proj_zero D hD (1 - z) hq_idem hq_cent
  have ha : a = z * a + (1 - z) * a := by noncomm_ring
  have hb : b = z * b + (1 - z) * b := by noncomm_ring
  have hcross1 : D (z * a) ((1 - z) * b) = 0 := by
    rw [hD z a ((1 - z) * b), hDz]
    have hmul : (1 - z) * b * z = 0 := by
      calc (1 - z) * b * z = (1 - z) * (b * z) := mul_assoc _ _ _
        _ = (1 - z) * (z * b) := by rw [← hz_cent b]
        _ = ((1 - z) * z) * b := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hqz, zero_mul]
    rw [hmul, map_zero]
    simp
  have hcross2 : D ((1 - z) * a) (z * b) = 0 := by
    rw [hD (1 - z) a (z * b), hDq]
    have hmul : z * b * (1 - z) = 0 := by
      calc z * b * (1 - z) = z * (b * (1 - z)) := mul_assoc _ _ _
        _ = z * ((1 - z) * b) := by rw [← hq_cent b]
        _ = (z * (1 - z)) * b := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hzq, zero_mul]
    rw [hmul, map_zero]
    simp
  conv_lhs => rw [ha, hb]
  simp only [map_add, ContinuousLinearMap.add_apply, hcross1, hcross2, add_zero, zero_add]

/-! ### Part 4: Weak amenability on the properly infinite summand -/

private lemma rademacher_orth {N : ℕ} (i j : Fin N) :
    (∑ ε : Fin N → Bool, (if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) =
      if i = j then (2 ^ N : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij
    have hterm : ∀ ε : Fin N → Bool,
        (if ε i then (1 : ℂ) else -1) * (if ε i then (1 : ℂ) else -1) = 1 := by
      intro ε; cases ε i <;> norm_num
    simp [hterm]
  · rw [if_neg hij]
    let flip : (Fin N → Bool) → (Fin N → Bool) := fun ε k => if k = i then !(ε k) else ε k
    have hinv : Function.Involutive flip := by
      intro ε; funext k; dsimp [flip]; split_ifs <;> simp
    have hneg : ∀ ε : Fin N → Bool,
        (if flip ε i then (1 : ℂ) else -1) * (if flip ε j then (1 : ℂ) else -1) =
          -((if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) := by
      intro ε
      have hfi : flip ε i = !(ε i) := by simp [flip]
      have hfj : flip ε j = ε j := by simp [flip, Ne.symm hij]
      rw [hfi, hfj]
      cases ε i <;> cases ε j <;> norm_num
    have hsum_eq :
        (∑ ε : Fin N → Bool, (if flip ε i then (1 : ℂ) else -1) * (if flip ε j then (1 : ℂ) else -1)) =
          ∑ ε : Fin N → Bool, (if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1) :=
      Fintype.sum_equiv hinv.toPerm _ _ fun _ => rfl
    have hsum_neg :
        (∑ ε : Fin N → Bool, (if flip ε i then (1 : ℂ) else -1) * (if flip ε j then (1 : ℂ) else -1)) =
          -(∑ ε : Fin N → Bool, (if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * (∑ ε : Fin N → Bool,
        (if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) = 0 := by
      linear_combination hsum_neg - hsum_eq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma orth_partial_isometry_sum_norm_le
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (q : M.toStarSubalgebra)
    (hq_idem : q * q = q) (hq_sa : star q = q)
    (v : ℕ → M.toStarSubalgebra)
    (hv_iso : ∀ n : ℕ, star (v n) * v n = q)
    (hv_orth : ∀ m n : ℕ, m ≠ n → star (v m) * v n = 0)
    (a : M.toStarSubalgebra) (N : ℕ) (ε : Fin N → Bool) :
    ‖∑ n : Fin N, (if ε n then (1 : ℂ) else -1) • (v n * a * star (v n))‖ ≤ ‖a‖ := by
  change ‖((∑ n : Fin N, (if ε n then (1 : ℂ) else -1) • (v n * a * star (v n)) :
    M.toStarSubalgebra) : H →L[ℂ] H)‖ ≤ ‖(a : H →L[ℂ] H)‖
  have hnorm_q : ‖(q : H →L[ℂ] H)‖ ≤ 1 := by
    have hsq : ‖(q : H →L[ℂ] H)‖ * ‖(q : H →L[ℂ] H)‖ = ‖(q : H →L[ℂ] H)‖ := by
      have h1 : ‖star (q : H →L[ℂ] H) * (q : H →L[ℂ] H)‖ = ‖(q : H →L[ℂ] H)‖ * ‖(q : H →L[ℂ] H)‖ :=
        CStarRing.norm_star_mul_self
      have h2 : star (q : H →L[ℂ] H) * (q : H →L[ℂ] H) = (q : H →L[ℂ] H) := by
        have := congr_arg (fun t : M.toStarSubalgebra => (t : H →L[ℂ] H))
          (by rw [hq_sa, hq_idem] : star q * q = q)
        simpa using this
      rw [h2] at h1
      exact h1.symm
    nlinarith [norm_nonneg (q : H →L[ℂ] H)]
  have hnorm_v : ∀ n : ℕ, ‖(v n : H →L[ℂ] H)‖ ≤ 1 := by
    intro n
    have h1 : ‖(v n : H →L[ℂ] H)‖ * ‖(v n : H →L[ℂ] H)‖ = ‖(q : H →L[ℂ] H)‖ := by
      rw [← CStarRing.norm_star_mul_self]
      have := congr_arg (fun t : M.toStarSubalgebra => ‖(t : H →L[ℂ] H)‖) (hv_iso n)
      simpa using this
    nlinarith [norm_nonneg (v n : H →L[ℂ] H)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  let s : Fin N → ℂ := fun n => if ε n then 1 else -1
  have hs_norm : ∀ n, ‖s n‖ = 1 := fun n => by dsimp [s]; split_ifs <;> simp
  let w : Fin N → H := fun n => s n • ((v n : H →L[ℂ] H) ((a : H →L[ℂ] H) ((star (v n) : H →L[ℂ] H) u)))
  have happ : (((∑ n : Fin N, s n • (v n * a * star (v n)) : M.toStarSubalgebra) : H →L[ℂ] H) u) =
      ∑ n : Fin N, w n := by
    simp [w, ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply]
  rw [happ]
  have horth_w : ∀ m n : Fin N, m ≠ n → ⟪w m, w n⟫_ℂ = 0 := by
    intro m n hmn
    dsimp [w]
    rw [inner_smul_left, inner_smul_right]
    have hinner : ⟪(v m : H →L[ℂ] H) ((a : H →L[ℂ] H) ((star (v m) : H →L[ℂ] H) u)),
        (v n : H →L[ℂ] H) ((a : H →L[ℂ] H) ((star (v n) : H →L[ℂ] H) u))⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have hmul : (ContinuousLinearMap.adjoint (v m : H →L[ℂ] H)) ((v n : H →L[ℂ] H)
          ((a : H →L[ℂ] H) ((star (v n) : H →L[ℂ] H) u))) = 0 := by
        have hzero : (star (v m) : H →L[ℂ] H) * (v n : H →L[ℂ] H) = 0 := by
          have := congr_arg (fun t : M.toStarSubalgebra => (t : H →L[ℂ] H))
            (hv_orth m.1 n.1 (Fin.val_ne_of_ne hmn))
          simpa using this
        change ((star (v m) : H →L[ℂ] H) * (v n : H →L[ℂ] H))
          ((a : H →L[ℂ] H) ((star (v n) : H →L[ℂ] H) u)) = 0
        rw [hzero]
        simp
      rw [hmul, inner_zero_right]
    rw [hinner, mul_zero, mul_zero]
  have hpyth_w : ‖∑ n : Fin N, w n‖ ^ 2 = ∑ n : Fin N, ‖w n‖ ^ 2 := by
    have h := congr_arg Complex.re
      (show (⟪∑ n : Fin N, w n, ∑ n : Fin N, w n⟫_ℂ) = ∑ n : Fin N, ⟪w n, w n⟫_ℂ by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [inner_sum, Finset.sum_eq_single m]
        · intro n _ hnm; exact horth_w m n (Ne.symm hnm)
        · intro hm; exact (hm (Finset.mem_univ m)).elim)
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, map_sum, Complex.ofReal_re] using h
  let p : Fin N → H := fun n => (v n : H →L[ℂ] H) ((star (v n) : H →L[ℂ] H) u)
  have horth_p : ∀ m n : Fin N, m ≠ n → ⟪p m, p n⟫_ℂ = 0 := by
    intro m n hmn
    dsimp [p]
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have hzero : (star (v m) : H →L[ℂ] H) * (v n : H →L[ℂ] H) = 0 := by
      have := congr_arg (fun t : M.toStarSubalgebra => (t : H →L[ℂ] H))
        (hv_orth m.1 n.1 (Fin.val_ne_of_ne hmn))
      simpa using this
    change ⟪(star (v m) : H →L[ℂ] H) u, ((star (v m) : H →L[ℂ] H) * (v n : H →L[ℂ] H))
      ((star (v n) : H →L[ℂ] H) u)⟫_ℂ = 0
    rw [hzero]; simp
  have hnorm_p_eq : ∀ n : Fin N, ‖(star (v n) : H →L[ℂ] H) u‖ ^ 2 = ‖p n‖ ^ 2 := by
    intro n
    have hvn_q : v n * q = v n := by
      have hsq : ‖(v n * (1 - q) : M.toStarSubalgebra)‖ * ‖(v n * (1 - q) : M.toStarSubalgebra)‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self]
        have hzero : star (v n * (1 - q)) * (v n * (1 - q)) = 0 := by
          calc star (v n * (1 - q)) * (v n * (1 - q))
              = (1 - q) * (star (v n) * v n) * (1 - q) := by
                simp only [star_mul, star_sub, star_one, hq_sa, mul_assoc]
            _ = (1 - q) * q * (1 - q) := by rw [hv_iso n]
            _ = (q - q * q) * (1 - q) := by noncomm_ring
            _ = 0 := by rw [hq_idem, sub_self, zero_mul]
        rw [hzero, norm_zero]
      have h0 : v n * (1 - q) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (v n * (1 - q))])
      have : v n - v n * q = 0 := by simpa [mul_sub] using h0
      exact (sub_eq_zero.mp this).symm
    have h1 : ⟪p n, p n⟫_ℂ = ⟪(star (v n) : H →L[ℂ] H) u, (star (v n) : H →L[ℂ] H) u⟫_ℂ := by
      dsimp [p]
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have hmul : (ContinuousLinearMap.adjoint (v n : H →L[ℂ] H))
          ((v n : H →L[ℂ] H) ((star (v n) : H →L[ℂ] H) u)) = (star (v n) : H →L[ℂ] H) u := by
        have hst : star (v n) * v n * star (v n) = star (v n) := by
          rw [hv_iso n]
          have := congr_arg star hvn_q
          simpa [star_mul, hq_sa] using this
        have := congr_arg (fun t : M.toStarSubalgebra => (t : H →L[ℂ] H) u) hst
        simpa [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint] using this
      rw [hmul]
    have hre := congr_arg Complex.re h1
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre.symm
  have hsum_p_le : ∑ n : Fin N, ‖p n‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hpyth_p : ‖∑ n : Fin N, p n‖ ^ 2 = ∑ n : Fin N, ‖p n‖ ^ 2 := by
      have h := congr_arg Complex.re
        (show (⟪∑ n : Fin N, p n, ∑ n : Fin N, p n⟫_ℂ) = ∑ n : Fin N, ⟪p n, p n⟫_ℂ by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [inner_sum, Finset.sum_eq_single m]
          · intro n _ hnm; exact horth_p m n (Ne.symm hnm)
          · intro hm; exact (hm (Finset.mem_univ m)).elim)
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, map_sum, Complex.ofReal_re] using h
    have hself : ⟪u, ∑ n : Fin N, p n⟫_ℂ = ∑ n : Fin N, (‖p n‖ ^ 2 : ℂ) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [p]
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change ⟪(star (v n) : H →L[ℂ] H) u, (star (v n) : H →L[ℂ] H) u⟫_ℂ = (‖p n‖ ^ 2 : ℂ)
      rw [inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hnorm_p_eq n]
    have hcs : ∑ n : Fin N, ‖p n‖ ^ 2 ≤ ‖u‖ * ‖∑ n : Fin N, p n‖ := by
      have hre : (⟪u, ∑ n : Fin N, p n⟫_ℂ).re = ∑ n : Fin N, ‖p n‖ ^ 2 := by
        rw [hself]
        simp [← Complex.ofReal_pow]
      calc ∑ n : Fin N, ‖p n‖ ^ 2
          = (⟪u, ∑ n : Fin N, p n⟫_ℂ).re := hre.symm
        _ ≤ ‖⟪u, ∑ n : Fin N, p n⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖∑ n : Fin N, p n‖ := norm_inner_le_norm _ _
    rw [← hpyth_p] at hcs ⊢
    nlinarith [norm_nonneg (∑ n : Fin N, p n), norm_nonneg u]
  have hsq_bound : ‖∑ n : Fin N, w n‖ ^ 2 ≤ (‖(a : H →L[ℂ] H)‖ * ‖u‖) ^ 2 := by
    rw [hpyth_w]
    calc ∑ n : Fin N, ‖w n‖ ^ 2
        ≤ ∑ n : Fin N, ‖(a : H →L[ℂ] H)‖ ^ 2 * ‖(star (v n) : H →L[ℂ] H) u‖ ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hw_le : ‖w n‖ ≤ ‖(a : H →L[ℂ] H)‖ * ‖(star (v n) : H →L[ℂ] H) u‖ := by
            dsimp [w]
            rw [norm_smul, hs_norm n, one_mul]
            calc ‖(v n : H →L[ℂ] H) ((a : H →L[ℂ] H) ((star (v n) : H →L[ℂ] H) u))‖
                ≤ ‖(v n : H →L[ℂ] H)‖ * ‖(a : H →L[ℂ] H) ((star (v n) : H →L[ℂ] H) u)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * (‖(a : H →L[ℂ] H)‖ * ‖(star (v n) : H →L[ℂ] H) u‖) := by
                  gcongr
                  · exact hnorm_v n.1
                  · exact ContinuousLinearMap.le_opNorm _ _
              _ = ‖(a : H →L[ℂ] H)‖ * ‖(star (v n) : H →L[ℂ] H) u‖ := one_mul _
          nlinarith [norm_nonneg (w n), norm_nonneg (a : H →L[ℂ] H),
            norm_nonneg ((star (v n) : H →L[ℂ] H) u)]
      _ = ‖(a : H →L[ℂ] H)‖ ^ 2 * ∑ n : Fin N, ‖p n‖ ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun n _ => hnorm_p_eq n
      _ ≤ ‖(a : H →L[ℂ] H)‖ ^ 2 * ‖u‖ ^ 2 := by gcongr
      _ = (‖(a : H →L[ℂ] H)‖ * ‖u‖) ^ 2 := by ring
  nlinarith [norm_nonneg (∑ n : Fin N, w n), mul_nonneg (norm_nonneg (a : H →L[ℂ] H)) (norm_nonneg u)]

set_option maxHeartbeats 800000 in
private lemma inner_of_properly_infinite
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (D : M.toStarSubalgebra →L[ℂ] StrongDual ℂ M.toStarSubalgebra)
    (hD : ∀ a b c : M.toStarSubalgebra, D (a * b) c = D a (b * c) + D b (c * a))
    (q : M.toStarSubalgebra)
    (hq_idem : q * q = q) (hq_sa : star q = q) (hq_cent : ∀ x : M.toStarSubalgebra, q * x = x * q)
    (v : ℕ → M.toStarSubalgebra)
    (hv_iso : ∀ n : ℕ, star (v n) * v n = q)
    (hv_orth : ∀ m n : ℕ, m ≠ n → star (v m) * v n = 0) :
    ∃ ω : StrongDual ℂ M.toStarSubalgebra,
      ∀ a b : M.toStarSubalgebra,
        D (q * a) (q * b) = ω (q * (b * a)) - ω (q * (a * b)) := by
  have hnorm_q : ‖q‖ ≤ 1 := by
    have h1 : ‖q‖ * ‖q‖ = ‖q‖ := by
      rw [← CStarRing.norm_star_mul_self, hq_sa, hq_idem]
    nlinarith [norm_nonneg q]
  have hnorm_v : ∀ n : ℕ, ‖v n‖ ≤ 1 := by
    intro n
    have h1 : ‖v n‖ * ‖v n‖ = ‖q‖ := by
      rw [← CStarRing.norm_star_mul_self, hv_iso n]
    nlinarith [norm_nonneg (v n)]
  have hv_q : ∀ n : ℕ, v n * q = v n := by
    intro n
    have hsq : ‖v n * (1 - q)‖ * ‖v n * (1 - q)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self]
      have hzero : star (v n * (1 - q)) * (v n * (1 - q)) = 0 := by
        calc star (v n * (1 - q)) * (v n * (1 - q))
            = (1 - q) * (star (v n) * v n) * (1 - q) := by
              simp only [star_mul, star_sub, star_one, hq_sa, mul_assoc]
          _ = (1 - q) * q * (1 - q) := by rw [hv_iso n]
          _ = (q - q * q) * (1 - q) := by noncomm_ring
          _ = 0 := by rw [hq_idem, sub_self, zero_mul]
      rw [hzero, norm_zero]
    have h0 : v n * (1 - q) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (v n * (1 - q))])
    have : v n - v n * q = 0 := by simpa [mul_sub] using h0
    exact (sub_eq_zero.mp this).symm
  have hq_sv : ∀ n : ℕ, q * star (v n) = star (v n) := by
    intro n
    have := congr_arg star (hv_q n)
    simpa [star_mul, hq_sa] using this
  have hDq : D q = 0 := deriv_central_proj_zero D hD q hq_idem hq_cent
  let ωₙ : ℕ → StrongDual ℂ M.toStarSubalgebra := fun n =>
    LinearMap.mkContinuous
      { toFun := fun x => D (v n) (x * star (v n))
        map_add' := fun x y => by simp [add_mul, map_add]
        map_smul' := fun c x => by simp [smul_mul_assoc, map_smul] }
      ‖D‖
      fun x => by
        calc ‖D (v n) (x * star (v n))‖
            ≤ ‖D (v n)‖ * ‖x * star (v n)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖D‖ * ‖v n‖) * (‖x‖ * ‖star (v n)‖) := by
              gcongr
              · exact ContinuousLinearMap.le_opNorm D (v n)
              · exact norm_mul_le x (star (v n))
          _ ≤ (‖D‖ * 1) * (‖x‖ * 1) := by
              gcongr
              · exact hnorm_v n
              · rw [norm_star]; exact hnorm_v n
          _ = ‖D‖ * ‖x‖ := by ring
  have hωₙ_norm : ∀ n, ‖ωₙ n‖ ≤ ‖D‖ := fun n =>
    LinearMap.mkContinuous_norm_le _ (norm_nonneg D) _
  have hstep_id : ∀ (n : ℕ) (a b : M.toStarSubalgebra),
      D (q * a) (q * b) - (ωₙ n (q * (b * a)) - ωₙ n (q * (a * b))) =
        D (v n * a * star (v n)) (v n * b * star (v n)) := by
    intro n a b
    have h1 : D (v n * a) (b * star (v n)) = ωₙ n (q * (a * b)) + D (q * a) (q * b) := by
      rw [hD (v n) a (b * star (v n))]
      have hterm1 : D (v n) (a * (b * star (v n))) = ωₙ n (q * (a * b)) := by
        change D (v n) (a * (b * star (v n))) = D (v n) (q * (a * b) * star (v n))
        congr 1
        calc a * (b * star (v n)) = (a * b) * star (v n) := (mul_assoc _ _ _).symm
          _ = (a * b) * (q * star (v n)) := by rw [hq_sv n]
          _ = (a * b * q) * star (v n) := (mul_assoc _ _ _).symm
          _ = q * (a * b) * star (v n) := by rw [← hq_cent (a * b)]
      have hterm2 : D a (b * star (v n) * v n) = D (q * a) (q * b) := by
        rw [mul_assoc b (star (v n)) (v n), hv_iso n]
        rw [hD q a (q * b), hDq]
        simp only [ContinuousLinearMap.zero_apply, zero_add]
        congr 1
        calc b * q = q * b := (hq_cent b).symm
          _ = (q * q) * b := by rw [hq_idem]
          _ = q * (q * b) := mul_assoc _ _ _
          _ = q * b * q := hq_cent (q * b)
      rw [hterm1, hterm2]
    have h2 : D (v n * a) (b * star (v n)) =
        D (v n * a * star (v n)) (v n * b * star (v n)) + ωₙ n (q * (b * a)) := by
      have heq : (v n * a * star (v n)) * v n = v n * a := by
        calc (v n * a * star (v n)) * v n = v n * a * (star (v n) * v n) := mul_assoc _ _ _
          _ = v n * a * q := by rw [hv_iso n]
          _ = v n * (q * a) := by rw [mul_assoc, ← hq_cent a]
          _ = (v n * q) * a := (mul_assoc _ _ _).symm
          _ = v n * a := by rw [hv_q n]
      conv_lhs => rw [← heq]
      rw [hD (v n * a * star (v n)) (v n) (b * star (v n))]
      have hterm1 : D (v n * a * star (v n)) (v n * (b * star (v n))) =
          D (v n * a * star (v n)) (v n * b * star (v n)) :=
        congr_arg (D (v n * a * star (v n))) (mul_assoc (v n) b (star (v n))).symm
      have hterm2 : D (v n) (b * star (v n) * (v n * a * star (v n))) =
          ωₙ n (q * (b * a)) := by
        change D (v n) (b * star (v n) * (v n * a * star (v n))) =
          D (v n) (q * (b * a) * star (v n))
        congr 1
        calc b * star (v n) * (v n * a * star (v n))
            = b * (star (v n) * v n) * a * star (v n) := by simp only [mul_assoc]
          _ = (b * q) * a * star (v n) := by rw [hv_iso n]
          _ = (q * b) * a * star (v n) := by rw [← hq_cent b]
          _ = q * (b * a) * star (v n) := by rw [mul_assoc q b a]
      rw [hterm1, hterm2]
    linear_combination h2 - h1
  let avg : ℕ → StrongDual ℂ M.toStarSubalgebra := fun N =>
    ((N + 1 : ℕ) : ℂ)⁻¹ • ∑ n : Fin (N + 1), ωₙ n.1
  have havg_norm : ∀ N, ‖avg N‖ ≤ ‖D‖ := by
    intro N
    dsimp [avg]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    calc ((N + 1 : ℕ) : ℝ)⁻¹ * ‖∑ n : Fin (N + 1), ωₙ n.1‖
        ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n : Fin (N + 1), ‖ωₙ n.1‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ _n : Fin (N + 1), ‖D‖ := by
          gcongr with n; exact hωₙ_norm n.1
      _ = ((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ) * ‖D‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ‖D‖ := by field_simp
  have havg_tendsto : ∀ a b : M.toStarSubalgebra,
      Filter.Tendsto (fun N => avg N (q * (b * a)) - avg N (q * (a * b)))
        Filter.atTop (nhds (D (q * a) (q * b))) := by
    intro a b
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
      (show Filter.Tendsto (fun N : ℕ => ‖D‖ * ‖a‖ * ‖b‖ * ((1 : ℝ) / ((N : ℝ) + 1)))
          Filter.atTop (nhds 0) by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := ‖D‖ * ‖a‖ * ‖b‖)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    have hdiff : avg N (q * (b * a)) - avg N (q * (a * b)) - D (q * a) (q * b) =
        -(((N + 1 : ℕ) : ℂ)⁻¹ *
          ∑ n : Fin (N + 1), D (v n.1 * a * star (v n.1)) (v n.1 * b * star (v n.1))) := by
      have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := by positivity
      have hsum : ∑ n : Fin (N + 1), (D (q * a) (q * b) -
          (ωₙ n.1 (q * (b * a)) - ωₙ n.1 (q * (a * b)))) =
          ∑ n : Fin (N + 1), D (v n.1 * a * star (v n.1)) (v n.1 * b * star (v n.1)) :=
        Finset.sum_congr rfl fun n _ => hstep_id n.1 a b
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      dsimp [avg]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
      field_simp [hne]
      linear_combination -hsum
    rw [hdiff, norm_neg, norm_mul, norm_inv, Complex.norm_natCast]
    have hrad_id :
        ((2 ^ (N + 1) : ℂ) *
          ∑ n : Fin (N + 1), D (v n.1 * a * star (v n.1)) (v n.1 * b * star (v n.1))) =
        ∑ ε : Fin (N + 1) → Bool,
          D (∑ i : Fin (N + 1), (if ε i then (1 : ℂ) else -1) • (v i.1 * a * star (v i.1)))
            (∑ j : Fin (N + 1), (if ε j then (1 : ℂ) else -1) • (v j.1 * b * star (v j.1))) := by
      have hexp : ∀ ε : Fin (N + 1) → Bool,
          D (∑ i : Fin (N + 1), (if ε i then (1 : ℂ) else -1) • (v i.1 * a * star (v i.1)))
            (∑ j : Fin (N + 1), (if ε j then (1 : ℂ) else -1) • (v j.1 * b * star (v j.1))) =
          ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            ((if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) *
              D (v i.1 * a * star (v i.1)) (v j.1 * b * star (v j.1)) := by
        intro ε
        rw [map_sum D, sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul D, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc (2 ^ (N + 1) : ℂ) *
              ∑ n : Fin (N + 1), D (v n.1 * a * star (v n.1)) (v n.1 * b * star (v n.1))
          = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
              (if i = j then (2 ^ (N + 1) : ℂ) else 0) *
                D (v i.1 * a * star (v i.1)) (v j.1 * b * star (v j.1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
        _ = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
              (∑ ε : Fin (N + 1) → Bool,
                (if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) *
                D (v i.1 * a * star (v i.1)) (v j.1 * b * star (v j.1)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [rademacher_orth i j]
        _ = ∑ i : Fin (N + 1), ∑ ε : Fin (N + 1) → Bool, ∑ j : Fin (N + 1),
              ((if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) *
                D (v i.1 * a * star (v i.1)) (v j.1 * b * star (v j.1)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
    have hsum_bd : ‖∑ n : Fin (N + 1), D (v n.1 * a * star (v n.1)) (v n.1 * b * star (v n.1))‖ ≤
        ‖D‖ * ‖a‖ * ‖b‖ := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
      have hmul_le : (2 : ℝ) ^ (N + 1) *
          ‖∑ n : Fin (N + 1), D (v n.1 * a * star (v n.1)) (v n.1 * b * star (v n.1))‖ ≤
          (2 : ℝ) ^ (N + 1) * (‖D‖ * ‖a‖ * ‖b‖) := by
        have hnorm_lhs : ‖(2 ^ (N + 1) : ℂ) *
            ∑ n : Fin (N + 1), D (v n.1 * a * star (v n.1)) (v n.1 * b * star (v n.1))‖ =
            (2 : ℝ) ^ (N + 1) *
            ‖∑ n : Fin (N + 1), D (v n.1 * a * star (v n.1)) (v n.1 * b * star (v n.1))‖ := by
          rw [norm_mul, norm_pow, Complex.norm_ofNat]
        rw [← hnorm_lhs, hrad_id]
        calc ‖∑ ε : Fin (N + 1) → Bool,
              D (∑ i : Fin (N + 1), (if ε i then (1 : ℂ) else -1) • (v i.1 * a * star (v i.1)))
                (∑ j : Fin (N + 1), (if ε j then (1 : ℂ) else -1) • (v j.1 * b * star (v j.1)))‖
            ≤ ∑ ε : Fin (N + 1) → Bool,
              ‖D (∑ i : Fin (N + 1), (if ε i then (1 : ℂ) else -1) • (v i.1 * a * star (v i.1)))
                (∑ j : Fin (N + 1), (if ε j then (1 : ℂ) else -1) • (v j.1 * b * star (v j.1)))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _ε : Fin (N + 1) → Bool, (‖D‖ * ‖a‖ * ‖b‖) := by
              refine Finset.sum_le_sum fun ε _ => ?_
              have hx := orth_partial_isometry_sum_norm_le M q hq_idem hq_sa v hv_iso hv_orth a (N + 1) ε
              have hy := orth_partial_isometry_sum_norm_le M q hq_idem hq_sa v hv_iso hv_orth b (N + 1) ε
              calc ‖D _ _‖ ≤ ‖D _‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ (‖D‖ * ‖_‖) * ‖_‖ := by gcongr; exact ContinuousLinearMap.le_opNorm D _
                _ ≤ (‖D‖ * ‖a‖) * ‖b‖ := by gcongr
          _ = (2 : ℝ) ^ (N + 1) * (‖D‖ * ‖a‖ * ‖b‖) := by simp
      exact le_of_mul_le_mul_left hmul_le h2pos
    calc ((N + 1 : ℕ) : ℝ)⁻¹ *
          ‖∑ n : Fin (N + 1), D (v n.1 * a * star (v n.1)) (v n.1 * b * star (v n.1))‖
        ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (‖D‖ * ‖a‖ * ‖b‖) := by gcongr
      _ = ‖D‖ * ‖a‖ * ‖b‖ * (1 / ((N : ℝ) + 1)) := by
          push_cast; ring
  -- Extract weak* cluster point via Banach-Alaoglu
  let K : Set (WeakDual ℂ M.toStarSubalgebra) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ M.toStarSubalgebra) ‖D‖
  have hK_compact : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℂ M.toStarSubalgebra) ‖D‖
  have hmem : ∀ N, WeakDual.toStrongDual.symm (avg N) ∈ K := by
    intro N
    change avg N ∈ Metric.closedBall (0 : StrongDual ℂ M.toStarSubalgebra) ‖D‖
    rw [Metric.mem_closedBall, dist_zero_right]
    exact havg_norm N
  obtain ⟨ωw, -, hcluster⟩ := hK_compact.exists_mapClusterPt
    (f := Filter.atTop) (u := fun N => WeakDual.toStrongDual.symm (avg N))
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hmem))
  refine ⟨WeakDual.toStrongDual ωw, fun a b => ?_⟩
  let eval_comm : WeakDual ℂ M.toStarSubalgebra → ℂ := fun f =>
    WeakDual.toStrongDual f (q * (b * a)) - WeakDual.toStrongDual f (q * (a * b))
  have heval_cont : Continuous eval_comm :=
    (WeakDual.eval_continuous (q * (b * a))).sub (WeakDual.eval_continuous (q * (a * b)))
  have htend : Filter.Tendsto eval_comm
      (Filter.map (fun N => WeakDual.toStrongDual.symm (avg N)) Filter.atTop)
      (nhds (D (q * a) (q * b))) := by
    rw [Filter.tendsto_map'_iff]
    simpa [Function.comp_def, eval_comm] using havg_tendsto a b
  exact (eq_of_nhds_neBot (hcluster.map heval_cont.continuousAt htend)).symm

/-! ### Part 5: Hilbert-space Chebyshev center -/

private lemma exists_unique_chebyshev_center
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Set K) (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (hS_bdd : Bornology.IsBounded S) :
    ∃! w₀ ∈ S, ∀ w ∈ S,
      sSup ((fun x => ‖w₀ - x‖) '' S) ≤ sSup ((fun x => ‖w - x‖) '' S) := by
  let r : K → ℝ := fun w => sSup ((fun x => ‖w - x‖) '' S)
  obtain ⟨R₀, hR₀⟩ := hS_bdd.subset_closedBall (0 : K)
  have hr_bdd : ∀ w : K, BddAbove ((fun x => ‖w - x‖) '' S) := by
    intro w
    refine ⟨‖w‖ + R₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    calc ‖w - x‖ ≤ ‖w‖ + ‖x‖ := norm_sub_le w x
      _ ≤ ‖w‖ + R₀ := by linarith
  have hr_nn : ∀ w : K, 0 ≤ r w := by
    intro w
    obtain ⟨x₀, hx₀⟩ := hS_ne
    exact le_trans (norm_nonneg (w - x₀)) (le_csSup (hr_bdd w) ⟨x₀, hx₀, rfl⟩)
  have hle_r : ∀ (w : K), ∀ x ∈ S, ‖w - x‖ ≤ r w := fun w x hx =>
    le_csSup (hr_bdd w) ⟨x, hx, rfl⟩
  have hr_le : ∀ (w : K) (M : ℝ), (∀ x ∈ S, ‖w - x‖ ≤ M) → r w ≤ M := by
    intro w M hM
    exact csSup_le (hS_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)
  let R : ℝ := sInf (r '' S)
  have hR_bdd : BddBelow (r '' S) := ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hr_nn w⟩
  have hR_nn : 0 ≤ R := le_csInf (hS_ne.image r) (by rintro _ ⟨w, _, rfl⟩; exact hr_nn w)
  have hR_le : ∀ w ∈ S, R ≤ r w := fun w hw => csInf_le hR_bdd ⟨w, hw, rfl⟩
  have hpara : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      ‖w₁ - w₂‖ ^ 2 ≤ 2 * (r w₁ ^ 2 + r w₂ ^ 2) - 4 * R ^ 2 := by
    intro w₁ hw₁ w₂ hw₂
    have hmid_mem : (2 : ℝ)⁻¹ • (w₁ + w₂) ∈ S := by
      have := hS_conv hw₁ hw₂ (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) (by norm_num)
      simpa [smul_add] using this
    have hmid_le : ∀ x ∈ S, ‖(2 : ℝ)⁻¹ • (w₁ + w₂) - x‖ ^ 2 ≤
        (1 / 2 : ℝ) * (r w₁ ^ 2 + r w₂ ^ 2) - (1 / 4 : ℝ) * ‖w₁ - w₂‖ ^ 2 := by
      intro x hx
      have hpl := parallelogram_law_with_norm ℂ (w₁ - x) (w₂ - x)
      have hsum : (w₁ - x) + (w₂ - x) = (2 : ℝ) • ((2 : ℝ)⁻¹ • (w₁ + w₂) - x) := by
        module
      have hdiff : (w₁ - x) - (w₂ - x) = w₁ - w₂ := by abel
      rw [hsum, hdiff, norm_smul, Real.norm_ofNat] at hpl
      have h1 : ‖w₁ - x‖ ≤ r w₁ := hle_r w₁ x hx
      have h2 : ‖w₂ - x‖ ≤ r w₂ := hle_r w₂ x hx
      nlinarith [norm_nonneg (w₁ - x), norm_nonneg (w₂ - x), hr_nn w₁, hr_nn w₂]
    have hr_mid : R ^ 2 ≤ (1 / 2 : ℝ) * (r w₁ ^ 2 + r w₂ ^ 2) - (1 / 4 : ℝ) * ‖w₁ - w₂‖ ^ 2 := by
      have hnn : 0 ≤ (1 / 2 : ℝ) * (r w₁ ^ 2 + r w₂ ^ 2) - (1 / 4 : ℝ) * ‖w₁ - w₂‖ ^ 2 := by
        obtain ⟨x₀, hx₀⟩ := hS_ne
        exact le_trans (sq_nonneg _) (hmid_le x₀ hx₀)
      have hle_sqrt : r ((2 : ℝ)⁻¹ • (w₁ + w₂)) ≤
          Real.sqrt ((1 / 2 : ℝ) * (r w₁ ^ 2 + r w₂ ^ 2) - (1 / 4 : ℝ) * ‖w₁ - w₂‖ ^ 2) := by
        refine hr_le _ _ fun x hx => ?_
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (hmid_le x hx)
      have hR_le_mid : R ≤ r ((2 : ℝ)⁻¹ • (w₁ + w₂)) := hR_le _ hmid_mem
      have hsq : R ^ 2 ≤ Real.sqrt ((1 / 2 : ℝ) * (r w₁ ^ 2 + r w₂ ^ 2) - (1 / 4 : ℝ) * ‖w₁ - w₂‖ ^ 2) ^ 2 := by
        nlinarith [hR_nn, hR_le_mid, hle_sqrt]
      rwa [Real.sq_sqrt hnn] at hsq
    linarith
  -- Construct minimizing sequence
  have hseq_ex : ∀ n : ℕ, ∃ w ∈ S, r w < R + (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hlt : R < R + (1 : ℝ) / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨w, hw, rfl⟩, hwr⟩ := exists_lt_of_csInf_lt (hS_ne.image r) hlt
    exact ⟨w, hw, hwr⟩
  choose w hw_mem hw_lt using hseq_ex
  have hcauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((8 * R + 4) / (ε ^ 2))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hpara (w m) (hw_mem m) (w n) (hw_mem n)
    have hm1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
      gcongr
    have hn1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
      gcongr
    have hδ : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hwm : r (w m) ≤ R + (1 : ℝ) / ((N : ℝ) + 1) := le_trans (le_of_lt (hw_lt m)) (by linarith)
    have hwn : r (w n) ≤ R + (1 : ℝ) / ((N : ℝ) + 1) := le_trans (le_of_lt (hw_lt n)) (by linarith)
    have hsq : ‖w m - w n‖ ^ 2 ≤ (8 * R + 4) * ((1 : ℝ) / ((N : ℝ) + 1)) := by
      have hδ2 : ((1 : ℝ) / ((N : ℝ) + 1)) ^ 2 ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
        nlinarith [show (0 : ℝ) < (1 : ℝ) / ((N : ℝ) + 1) by positivity]
      nlinarith [hr_nn (w m), hr_nn (w n), hR_nn]
    have hlt_eps2 : (8 * R + 4) * ((1 : ℝ) / ((N : ℝ) + 1)) < ε ^ 2 := by
      have hN1 : (8 * R + 4) / (ε ^ 2) < (N : ℝ) + 1 := by linarith
      have h1' : 8 * R + 4 < ((N : ℝ) + 1) * ε ^ 2 := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp hN1
        linarith
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    nlinarith [norm_nonneg (w m - w n)]
  obtain ⟨w₀, hw₀_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hw₀_mem : w₀ ∈ S := hS_closed.mem_of_tendsto hw₀_tend (Filter.Eventually.of_forall hw_mem)
  have hr_w₀ : r w₀ ≤ R := by
    refine hr_le w₀ R fun x hx => ?_
    have h1 : Filter.Tendsto (fun n => ‖w n - x‖) Filter.atTop (nhds ‖w₀ - x‖) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hw₀_tend
    have h2 : Filter.Tendsto (fun n : ℕ => R + (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds R) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := R)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n =>
      le_trans (hle_r (w n) x hx) (le_of_lt (hw_lt n)))
  refine ⟨w₀, ⟨hw₀_mem, fun w hw => le_trans hr_w₀ (hR_le w hw)⟩, fun w₁ ⟨hw₁_mem, hw₁_min⟩ => ?_⟩
  have hr_w₁ : r w₁ ≤ R := le_trans (hw₁_min w₀ hw₀_mem) hr_w₀
  have h1 := hpara w₁ hw₁_mem w₀ hw₀_mem
  have hsq0 : ‖w₁ - w₀‖ ^ 2 ≤ 0 := by nlinarith [hr_nn w₁, hr_nn w₀, hR_nn]
  have h0 : ‖w₁ - w₀‖ = 0 := by nlinarith [norm_nonneg (w₁ - w₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-! ### Part 6: Corner unitary decomposition and tracial corner fixed point -/

private lemma corner_unitary_decomp
    {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : B) (he_idem : e * e = e) (he_sa : star e = e)
    (a : B) (ha : e * a * e = a) :
    ∃ (u₁ u₂ u₃ u₄ : B) (c₁ c₂ c₃ c₄ : ℂ),
      (e * u₁ * e = u₁ ∧ star u₁ * u₁ = e ∧ u₁ * star u₁ = e) ∧
      (e * u₂ * e = u₂ ∧ star u₂ * u₂ = e ∧ u₂ * star u₂ = e) ∧
      (e * u₃ * e = u₃ ∧ star u₃ * u₃ = e ∧ u₃ * star u₃ = e) ∧
      (e * u₄ * e = u₄ ∧ star u₄ * u₄ = e ∧ u₄ * star u₄ = e) ∧
      a = c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄ := by
  have hsa_decomp : ∀ x : B, e * x * e = x → star x = x →
      ∃ (u₁ u₂ : B) (c₁ c₂ : ℂ),
        (e * u₁ * e = u₁ ∧ star u₁ * u₁ = e ∧ u₁ * star u₁ = e) ∧
        (e * u₂ * e = u₂ ∧ star u₂ * u₂ = e ∧ u₂ * star u₂ = e) ∧
        x = c₁ • u₁ + c₂ • u₂ := by
    intro x hx hx_sa
    by_cases hx0 : x = 0
    · refine ⟨e, e, 0, 0, ?_, ?_, by simp [hx0]⟩
      · exact ⟨by rw [he_idem, he_idem], by rw [he_sa, he_idem], by rw [he_sa, he_idem]⟩
      · exact ⟨by rw [he_idem, he_idem], by rw [he_sa, he_idem], by rw [he_sa, he_idem]⟩
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let y : B := (‖x‖⁻¹ : ℝ) • x
      have hy_corner : e * y * e = y := by
        dsimp [y]
        rw [mul_smul_comm, smul_mul_assoc, hx]
      have hy_sa : IsSelfAdjoint y := by
        rw [isSelfAdjoint_iff]
        dsimp [y]
        rw [star_smul, star_trivial, hx_sa]
      have hy_norm : ‖y‖ = 1 := by
        dsimp [y]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (ne_of_gt hnx)]
      have ht_nn : (0 : B) ≤ 1 - y * y := by
        have hle : y * y ≤ (‖y‖ ^ 2 : ℝ) • (1 : B) := by
          have h := CStarAlgebra.star_left_conjugate_le_norm_smul (a := (1 : B)) (b := y)
          -- wait: star_left_conjugate_le_norm_smul has star a * b * a ≤ ‖b‖ • (star a * a), check order
          have hsa : IsSelfAdjoint (y * y) := by
            rw [isSelfAdjoint_iff, star_mul, hy_sa.star_eq]
          have h1 : y * y ≤ algebraMap ℝ B ‖y * y‖ := hsa.le_algebraMap_norm_self
          have h2 : ‖y * y‖ = ‖y‖ ^ 2 := by
            have := CStarRing.norm_star_mul_self (x := y)
            rw [hy_sa.star_eq] at this
            simpa [sq] using this
          rw [h2, Algebra.algebraMap_eq_smul_one] at h1
          exact h1
        rw [hy_norm, one_pow, one_smul] at hle
        exact sub_nonneg.mpr hle
      let t : B := 1 - y * y
      let s : B := cfc Real.sqrt t
      have ht_sa : IsSelfAdjoint t := ht_nn.isSelfAdjoint
      have hs_sa : IsSelfAdjoint s := IsSelfAdjoint.cfc
      have hs_sq : s * s = t := by
        dsimp [s]
        rw [← cfc_mul Real.sqrt Real.sqrt t]
        have hnn : ∀ r ∈ spectrum ℝ t, 0 ≤ r := spectrum_nonneg_of_nonneg ht_nn
        have heq : Set.EqOn (fun r => Real.sqrt r * Real.sqrt r) id (spectrum ℝ t) :=
          fun r hr => Real.mul_self_sqrt (hnn r hr)
        rw [cfc_congr heq, cfc_id ℝ t]
      have he_comm_y : Commute e y := by
        change e * y = y * e
        calc e * y = e * (e * y * e) := by rw [hy_corner]
          _ = (e * e) * y * e := by simp only [mul_assoc]
          _ = e * y * e := by rw [he_idem]
          _ = e * y * (e * e) := by rw [he_idem]
          _ = (e * y * e) * e := by simp only [mul_assoc]
          _ = y * e := by rw [hy_corner]
      have ht_comm_e : Commute t e := by
        change (1 - y * y) * e = e * (1 - y * y)
        calc (1 - y * y) * e = e - y * (y * e) := by noncomm_ring
          _ = e - y * (e * y) := by rw [← he_comm_y.eq]
          _ = e - (y * e) * y := by rw [mul_assoc]
          _ = e - (e * y) * y := by rw [← he_comm_y.eq]
          _ = e * (1 - y * y) := by noncomm_ring
      have hs_comm_e : Commute s e :=
        Commute.cfc ht_comm_e (by rwa [ht_sa.star_eq]) Real.sqrt
      have ht_comm_y : Commute t y := by
        change (1 - y * y) * y = y * (1 - y * y)
        noncomm_ring
      have hs_comm_y : Commute s y :=
        Commute.cfc ht_comm_y (by rwa [ht_sa.star_eq]) Real.sqrt
      let s₀ : B := e * s * e
      have hs₀_corner : e * s₀ * e = s₀ := by
        dsimp [s₀]
        calc e * (e * s * e) * e = (e * e) * s * (e * e) := by simp only [mul_assoc]
          _ = e * s * e := by rw [he_idem]
      have hs₀_sa : star s₀ = s₀ := by
        dsimp [s₀]
        rw [star_mul, star_mul, he_sa, hs_sa.star_eq, mul_assoc]
      have hs₀_sq : s₀ * s₀ = e - y * y := by
        dsimp [s₀]
        calc (e * s * e) * (e * s * e)
            = e * s * (e * e) * s * e := by simp only [mul_assoc]
          _ = e * s * e * s * e := by rw [he_idem]
          _ = e * (s * e) * s * e := by simp only [mul_assoc]
          _ = e * (e * s) * s * e := by rw [hs_comm_e.eq]
          _ = (e * e) * (s * s) * e := by simp only [mul_assoc]
          _ = e * (1 - y * y) * e := by rw [he_idem, hs_sq]
          _ = e * e - (e * y) * (y * e) := by noncomm_ring
          _ = e - y * y := by
              have hey : e * y = y := by
                calc e * y = e * (e * y * e) := by rw [hy_corner]
                  _ = (e * e) * y * e := by simp only [mul_assoc]
                  _ = y := by rw [he_idem, hy_corner]
              have hye : y * e = y := by rw [← he_comm_y.eq, hey]
              rw [he_idem, hey, hye]
      have hs₀_comm_y : s₀ * y = y * s₀ := by
        dsimp [s₀]
        have hey : e * y = y := by
          calc e * y = e * (e * y * e) := by rw [hy_corner]
            _ = (e * e) * y * e := by simp only [mul_assoc]
            _ = y := by rw [he_idem, hy_corner]
        have hye : y * e = y := by rw [← he_comm_y.eq, hey]
        have hse : e * s * e = s * e := by
          calc e * s * e = (s * e) * e := by rw [hs_comm_e.eq]
            _ = s * (e * e) := mul_assoc _ _ _
            _ = s * e := by rw [he_idem]
        calc e * s * e * y = (s * e) * y := by rw [hse]
          _ = s * (e * y) := mul_assoc _ _ _
          _ = s * y := by rw [hey]
          _ = y * s := hs_comm_y.eq
          _ = y * (s * e) := by
              rw [← mul_assoc y s e, ← hs_comm_y.eq, mul_assoc s y e, hye, hs_comm_y.eq]
          _ = y * (e * s * e) := by rw [hse]
      let u₁ : B := y + Complex.I • s₀
      let u₂ : B := y - Complex.I • s₀
      have hu₁_star : star u₁ = u₂ := by
        dsimp [u₁, u₂]
        rw [star_add, hy_sa.star_eq, star_smul, Complex.star_def, Complex.conj_I, hs₀_sa,
          neg_smul, sub_eq_add_neg]
      have hu₂_star : star u₂ = u₁ := by
        rw [← hu₁_star, star_star]
      have hu₂u₁ : u₂ * u₁ = e := by
        show (y - Complex.I • s₀) * (y + Complex.I • s₀) = e
        calc (y - Complex.I • s₀) * (y + Complex.I • s₀)
            = y * y + Complex.I • (y * s₀) - Complex.I • (s₀ * y) -
                (Complex.I * Complex.I) • (s₀ * s₀) := by
              simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
                smul_smul]
              abel
          _ = y * y + s₀ * s₀ := by
              rw [hs₀_comm_y, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_sub_cancel_right]
          _ = e := by rw [hs₀_sq]; abel
      have hu₁u₂ : u₁ * u₂ = e := by
        show (y + Complex.I • s₀) * (y - Complex.I • s₀) = e
        calc (y + Complex.I • s₀) * (y - Complex.I • s₀)
            = y * y - Complex.I • (y * s₀) + Complex.I • (s₀ * y) -
                (Complex.I * Complex.I) • (s₀ * s₀) := by
              simp only [add_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
                smul_smul]
              abel
          _ = y * y + s₀ * s₀ := by
              rw [hs₀_comm_y, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, sub_add_cancel]
          _ = e := by rw [hs₀_sq]; abel
      have hu₁_corner : e * u₁ * e = u₁ := by
        show e * (y + Complex.I • s₀) * e = y + Complex.I • s₀
        rw [mul_add, add_mul, hy_corner, mul_smul_comm, smul_mul_assoc, hs₀_corner]
      have hu₂_corner : e * u₂ * e = u₂ := by
        show e * (y - Complex.I • s₀) * e = y - Complex.I • s₀
        rw [mul_sub, sub_mul, hy_corner, mul_smul_comm, smul_mul_assoc, hs₀_corner]
      refine ⟨u₁, u₂, ((‖x‖ : ℂ) * (2 : ℂ)⁻¹), ((‖x‖ : ℂ) * (2 : ℂ)⁻¹),
        ⟨hu₁_corner, by rw [hu₁_star, hu₂u₁], by rw [hu₁_star, hu₁u₂]⟩,
        ⟨hu₂_corner, by rw [hu₂_star, hu₁u₂], by rw [hu₂_star, hu₂u₁]⟩, ?_⟩
      have hsum : u₁ + u₂ = (2 : ℂ) • y := by
        show (y + Complex.I • s₀) + (y - Complex.I • s₀) = (2 : ℂ) • y
        rw [two_smul]
        abel
      calc x = (‖x‖ : ℝ) • y := by
              dsimp [y]
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnx), one_smul]
        _ = ((‖x‖ : ℝ) : ℂ) • y := (Complex.coe_smul ‖x‖ y).symm
        _ = ((‖x‖ : ℂ) * (2 : ℂ)⁻¹) • ((2 : ℂ) • y) := by
              rw [smul_smul]
              congr 1
              ring
        _ = ((‖x‖ : ℂ) * (2 : ℂ)⁻¹) • (u₁ + u₂) := by rw [hsum]
        _ = ((‖x‖ : ℂ) * (2 : ℂ)⁻¹) • u₁ + ((‖x‖ : ℂ) * (2 : ℂ)⁻¹) • u₂ := smul_add _ _ _
  let x : B := (2 : ℂ)⁻¹ • (a + star a)
  let y : B := (-(Complex.I * (2 : ℂ)⁻¹)) • (a - star a)
  have hstar_a : e * star a * e = star a := by
    have := congr_arg star ha
    simpa [star_mul, he_sa, mul_assoc] using this
  have hx_corner : e * x * e = x := by
    dsimp [x]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ha, hstar_a]
  have hx_sa : star x = x := by
    dsimp [x]
    rw [star_smul, star_add, star_star, Complex.star_def, map_inv₀, map_ofNat, add_comm]
  have hy_corner : e * y * e = y := by
    dsimp [y]
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ha, hstar_a]
  have hy_sa : star y = y := by
    dsimp [y]
    rw [star_smul, star_sub, star_star, Complex.star_def, map_neg, map_mul, Complex.conj_I,
      map_inv₀, map_ofNat]
    have hcoeff : -(-Complex.I * (2 : ℂ)⁻¹) = Complex.I * (2 : ℂ)⁻¹ := by ring
    rw [hcoeff, ← neg_sub a (star a), smul_neg, neg_smul]
  obtain ⟨u₁, u₂, c₁, c₂, hu₁, hu₂, hx_eq⟩ := hsa_decomp x hx_corner hx_sa
  obtain ⟨u₃, u₄, c₃, c₄, hu₃, hu₄, hy_eq⟩ := hsa_decomp y hy_corner hy_sa
  refine ⟨u₁, u₂, u₃, u₄, c₁, c₂, Complex.I * c₃, Complex.I * c₄, hu₁, hu₂, hu₃, hu₄, ?_⟩
  have ha_xy : a = x + Complex.I • y := by
    dsimp [x, y]
    rw [smul_smul, smul_add, smul_sub]
    have hcoeff : Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(2 : ℂ)⁻¹ * this
    rw [hcoeff]
    have htwo : (2 : ℂ)⁻¹ • a + (2 : ℂ)⁻¹ • a = a := by
      rw [← add_smul]
      norm_num
    calc a = (2 : ℂ)⁻¹ • a + (2 : ℂ)⁻¹ • a := htwo.symm
      _ = (2 : ℂ)⁻¹ • a + (2 : ℂ)⁻¹ • star a + ((2 : ℂ)⁻¹ • a - (2 : ℂ)⁻¹ • star a) := by abel
  rw [ha_xy, hx_eq, hy_eq, smul_add, smul_smul, smul_smul, ← add_assoc]

set_option maxHeartbeats 800000 in
private lemma inner_on_tracial_corner_aux
    {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (q_fn : B → ℝ)
    (D : B →L[ℂ] StrongDual ℂ B)
    (hD : ∀ a b c : B, D (a * b) c = D a (b * c) + D b (c * a))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x y : B, ‖D x y‖ ≤ C * Real.sqrt (q_fn x) * Real.sqrt (q_fn y))
    (τ : StrongDual ℂ B)
    (hτ_pos : ∀ x : B, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0)
    (hτ_tr : ∀ x y : B, τ (x * y) = τ (y * x))
    (e : B) (he_idem : e * e = e) (he_sa : star e = e)
    (c : ℝ) (hc : 0 ≤ c)
    (hdom : ∀ x : B, e * x * e = x → q_fn x ≤ c * (τ (star x * x)).re) :
    ∃ ω : StrongDual ℂ B,
      ‖ω‖ ≤ ‖D‖ ∧
      ∀ a b : B, e * a * e = a → e * b * e = b →
        D a b = ω (b * a) - ω (a * b) := by
  let pτ : B →ₚ[ℂ] ℂ :=
    { toLinearMap := τ.toLinearMap
      monotone' := fun a b hab => by
        change τ a ≤ τ b
        rw [← sub_nonneg, ← map_sub]
        obtain ⟨x, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
        rw [hx]
        exact Complex.nonneg_iff.mpr ⟨(hτ_pos x).1, (hτ_pos x).2.symm⟩ }
  let K := pτ.GNS
  let ι : B → K := fun x => (pτ.toPreGNS x : K)
  have hι_add : ∀ x y, ι (x + y) = ι x + ι y := fun x y => by
    simp [ι, UniformSpace.Completion.coe_add]
  have hι_smul : ∀ (a : ℂ) x, ι (a • x) = a • ι x := fun a x => by
    simp [ι, UniformSpace.Completion.coe_smul]
  have hι_norm : ∀ x : B, ‖ι x‖ = Real.sqrt (τ (star x * x)).re := fun x => by
    change ‖(pτ.toPreGNS x : pτ.GNS)‖ = _
    rw [UniformSpace.Completion.norm_coe]
    rfl
  have hι_inner : ∀ x y : B, ⟪ι x, ι y⟫_ℂ = τ (star x * y) := fun x y => by
    change ⟪(pτ.toPreGNS x : pτ.GNS), (pτ.toPreGNS y : pτ.GNS)⟫_ℂ = _
    rw [UniformSpace.Completion.inner_coe]
    rfl
  have hnorm_e : ‖e‖ ≤ 1 := by
    have h1 : ‖e‖ * ‖e‖ = ‖e‖ := by rw [← CStarRing.norm_star_mul_self, he_sa, he_idem]
    nlinarith [norm_nonneg e]
  -- Corner unitary set U
  let U : Set B :=
    { u | e * u * e = u ∧ star u * u = e ∧ u * star u = e }
  have he_mem_U : e ∈ U :=
    ⟨by rw [he_idem, he_idem], by rw [he_sa, he_idem], by rw [he_sa, he_idem]⟩
  have hU_mul : ∀ {u v}, u ∈ U → v ∈ U → u * v ∈ U := by
    intro u v ⟨hu_c, hu_l, hu_r⟩ ⟨hv_c, hv_l, hv_r⟩
    have hue : u * e = u := by
      calc u * e = (e * u * e) * e := by rw [hu_c]
        _ = e * u * (e * e) := mul_assoc _ _ _
        _ = u := by rw [he_idem, hu_c]
    have hev : e * v = v := by
      calc e * v = e * (e * v * e) := by rw [hv_c]
        _ = (e * e) * v * e := by simp only [mul_assoc]
        _ = v := by rw [he_idem, hv_c]
    have heu : e * u = u := by
      calc e * u = e * (e * u * e) := by rw [hu_c]
        _ = (e * e) * u * e := by simp only [mul_assoc]
        _ = u := by rw [he_idem, hu_c]
    have hve : v * e = v := by
      calc v * e = (e * v * e) * e := by rw [hv_c]
        _ = e * v * (e * e) := mul_assoc _ _ _
        _ = v := by rw [he_idem, hv_c]
    refine ⟨?_, ?_, ?_⟩
    · calc e * (u * v) * e = (e * u) * (v * e) := by simp only [mul_assoc]
        _ = u * v := by rw [heu, hve]
    · calc star (u * v) * (u * v) = star v * (star u * u) * v := by simp only [star_mul, mul_assoc]
        _ = star v * (e * v) := by rw [hu_l, mul_assoc]
        _ = e := by rw [hev, hv_l]
    · calc (u * v) * star (u * v) = u * (v * star v) * star u := by simp only [star_mul, mul_assoc]
        _ = (u * e) * star u := by rw [hv_r]
        _ = e := by rw [hue, hu_r]
  have hU_star : ∀ {u}, u ∈ U → star u ∈ U := by
    intro u ⟨hu_c, hu_l, hu_r⟩
    refine ⟨?_, by rwa [star_star], by rwa [star_star]⟩
    have := congr_arg star hu_c
    simpa [star_mul, he_sa, mul_assoc] using this
  have hU_norm : ∀ {u}, u ∈ U → ‖u‖ ≤ 1 := by
    intro u ⟨_, hu_l, _⟩
    have h1 : ‖u‖ * ‖u‖ = ‖e‖ := by rw [← CStarRing.norm_star_mul_self, hu_l]
    nlinarith [norm_nonneg u]
  have hU_mul_e : ∀ {u}, u ∈ U → u * e = u := by
    intro u ⟨hu_c, _, _⟩
    calc u * e = (e * u * e) * e := by rw [hu_c]
      _ = e * u * (e * e) := mul_assoc _ _ _
      _ = u := by rw [he_idem, hu_c]
  have hU_e_mul : ∀ {u}, u ∈ U → e * u = u := by
    intro u ⟨hu_c, _, _⟩
    calc e * u = e * (e * u * e) := by rw [hu_c]
      _ = (e * e) * u * e := by simp only [mul_assoc]
      _ = u := by rw [he_idem, hu_c]
  -- Key trace inequality: τ (e * star y * e * y * e) ≤ τ (star y * y)
  have hτ_corner_le : ∀ y : B,
      (τ (star (e * y * e) * (e * y * e))).re ≤ (τ (star y * y)).re := by
    intro y
    have hstep1 : (τ (star (e * y * e) * (e * y * e))).re ≤ (τ (star (y * e) * (y * e))).re := by
      have hdiff : star (y * e) * (y * e) - star (e * y * e) * (e * y * e) =
          star ((1 - e) * y * e) * ((1 - e) * y * e) := by
        have h1 : star (e * y * e) * (e * y * e) = e * star y * e * y * e := by
          calc star (e * y * e) * (e * y * e)
              = e * star y * (e * e) * y * e := by simp only [star_mul, he_sa, mul_assoc]
            _ = e * star y * e * y * e := by rw [he_idem]
        have h2 : star (y * e) * (y * e) = e * star y * y * e := by
          simp only [star_mul, he_sa, mul_assoc]
        have h3 : star ((1 - e) * y * e) * ((1 - e) * y * e) =
            e * star y * y * e - e * star y * e * y * e := by
          calc star ((1 - e) * y * e) * ((1 - e) * y * e)
              = e * star y * ((1 - e) * (1 - e)) * y * e := by
                simp only [star_mul, star_sub, star_one, he_sa, mul_assoc]
            _ = e * star y * (1 - e) * y * e := by
                have : (1 - e) * (1 - e) = 1 - e := by
                  calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
                    _ = 1 - e := by rw [he_idem]; abel
                rw [this]
            _ = e * star y * y * e - e * star y * e * y * e := by noncomm_ring
        rw [h1, h2, h3]
      have hnn := (hτ_pos ((1 - e) * y * e)).1
      rw [← hdiff, map_sub, Complex.sub_re] at hnn
      linarith
    have hstep2 : (τ (star (y * e) * (y * e))).re ≤ (τ (star y * y)).re := by
      have htr1 : τ (star (y * e) * (y * e)) = τ (star (e * star y) * (e * star y)) := by
        calc τ (star (y * e) * (y * e))
            = τ ((e * star y) * (y * e)) := by simp only [star_mul, he_sa, mul_assoc]
          _ = τ ((y * e) * (e * star y)) := hτ_tr _ _
          _ = τ (y * (e * e) * star y) := by simp only [mul_assoc]
          _ = τ (y * e * star y) := by rw [he_idem]
          _ = τ (y * (e * e) * star y) := by rw [he_idem]
          _ = τ (star (e * star y) * (e * star y)) := by
              simp only [star_mul, star_star, he_sa, mul_assoc]
      have hdiff : star (star y) * star y - star (e * star y) * (e * star y) =
          star ((1 - e) * star y) * ((1 - e) * star y) := by
        have h1 : star (e * star y) * (e * star y) = y * e * star y := by
          calc star (e * star y) * (e * star y)
              = y * (e * e) * star y := by simp only [star_mul, star_star, he_sa, mul_assoc]
            _ = y * e * star y := by rw [he_idem]
        have h2 : star (star y) * star y = y * star y := by rw [star_star]
        have h3 : star ((1 - e) * star y) * ((1 - e) * star y) = y * star y - y * e * star y := by
          calc star ((1 - e) * star y) * ((1 - e) * star y)
              = y * ((1 - e) * (1 - e)) * star y := by
                simp only [star_mul, star_sub, star_one, star_star, he_sa, mul_assoc]
            _ = y * (1 - e) * star y := by
                have : (1 - e) * (1 - e) = 1 - e := by
                  calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
                    _ = 1 - e := by rw [he_idem]; abel
                rw [this]
            _ = y * star y - y * e * star y := by noncomm_ring
        rw [h1, h2, h3]
      have hnn := (hτ_pos ((1 - e) * star y)).1
      rw [← hdiff, map_sub, Complex.sub_re] at hnn
      have htr2 : τ (star (star y) * star y) = τ (star y * y) := by
        rw [star_star]
        exact hτ_tr y (star y)
      rw [htr1, ← htr2]
      linarith
    exact le_trans hstep1 hstep2
  -- For each u ∈ U, construct the unitary conjugation Ad_u : K ≃ₗᵢ[ℂ] K
  have hAd_ex : ∀ u : B, u ∈ U →
      ∃ Ad : K ≃ₗᵢ[ℂ] K,
        (∀ y : B, Ad (ι y) = ι ((u + (1 - e)) * y * star (u + (1 - e)))) ∧
        (∀ y : B, Ad.symm (ι y) = ι (star (u + (1 - e)) * y * (u + (1 - e)))) := by
    intro u hu
    let uf : B := u + (1 - e)
    have huf_l : star uf * uf = 1 := by
      dsimp [uf]
      have h1 : star u * (1 - e) = 0 := by
        rw [mul_sub, mul_one, hU_mul_e (hU_star hu), sub_self]
      have h2 : (1 - e) * u = 0 := by
        rw [sub_mul, one_mul, hU_e_mul hu, sub_self]
      have h3 : (1 - e) * (1 - e) = 1 - e := by
        calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
          _ = 1 - e := by rw [he_idem]; abel
      calc star (u + (1 - e)) * (u + (1 - e))
          = star u * u + star u * (1 - e) + (1 - e) * u + (1 - e) * (1 - e) := by
            simp only [star_add, star_sub, star_one, he_sa, add_mul, mul_add]
            abel
        _ = e + 0 + 0 + (1 - e) := by rw [hu.2.1, h1, h2, h3]
        _ = 1 := by abel
    have huf_r : uf * star uf = 1 := by
      dsimp [uf]
      have h1 : u * (1 - e) = 0 := by
        rw [mul_sub, mul_one, hU_mul_e hu, sub_self]
      have h2 : (1 - e) * star u = 0 := by
        rw [sub_mul, one_mul, hU_e_mul (hU_star hu), sub_self]
      have h3 : (1 - e) * (1 - e) = 1 - e := by
        calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
          _ = 1 - e := by rw [he_idem]; abel
      calc (u + (1 - e)) * star (u + (1 - e))
          = u * star u + u * (1 - e) + (1 - e) * star u + (1 - e) * (1 - e) := by
            simp only [star_add, star_sub, star_one, he_sa, add_mul, mul_add]
            abel
        _ = e + 0 + 0 + (1 - e) := by rw [hu.2.2, h1, h2, h3]
        _ = 1 := by abel
    let fwd_pre : pτ.PreGNS →L[ℂ] pτ.PreGNS :=
      LinearMap.mkContinuous
        { toFun := fun y => pτ.toPreGNS (uf * pτ.ofPreGNS y * star uf)
          map_add' := fun x y => by simp [mul_add, add_mul]
          map_smul' := fun a x => by simp [mul_smul_comm, smul_mul_assoc] }
        1
        fun y => by
          rw [one_mul, PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.preGNS_norm_def]
          have heq : pτ (star (uf * pτ.ofPreGNS y * star uf) * (uf * pτ.ofPreGNS y * star uf)) =
              pτ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y) := by
            change τ (star (uf * pτ.ofPreGNS y * star uf) * (uf * pτ.ofPreGNS y * star uf)) =
              τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y)
            calc τ (star (uf * pτ.ofPreGNS y * star uf) * (uf * pτ.ofPreGNS y * star uf))
                = τ (uf * star (pτ.ofPreGNS y) * (star uf * uf) * pτ.ofPreGNS y * star uf) := by
                  simp only [star_mul, star_star, mul_assoc]
              _ = τ (uf * (star (pτ.ofPreGNS y) * pτ.ofPreGNS y * star uf)) := by
                  rw [huf_l]; simp only [mul_one, mul_assoc]
              _ = τ ((star (pτ.ofPreGNS y) * pτ.ofPreGNS y * star uf) * uf) := hτ_tr _ _
              _ = τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y * (star uf * uf)) := by
                  simp only [mul_assoc]
              _ = τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y) := by rw [huf_l, mul_one]
          change Real.sqrt (pτ (star (uf * pτ.ofPreGNS y * star uf) * (uf * pτ.ofPreGNS y * star uf))).re ≤
            Real.sqrt (pτ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y)).re
          rw [heq]
    let bwd_pre : pτ.PreGNS →L[ℂ] pτ.PreGNS :=
      LinearMap.mkContinuous
        { toFun := fun y => pτ.toPreGNS (star uf * pτ.ofPreGNS y * uf)
          map_add' := fun x y => by simp [mul_add, add_mul]
          map_smul' := fun a x => by simp }
        1
        fun y => by
          rw [one_mul, PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.preGNS_norm_def]
          have heq : pτ (star (star uf * pτ.ofPreGNS y * uf) * (star uf * pτ.ofPreGNS y * uf)) =
              pτ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y) := by
            change τ (star (star uf * pτ.ofPreGNS y * uf) * (star uf * pτ.ofPreGNS y * uf)) =
              τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y)
            calc τ (star (star uf * pτ.ofPreGNS y * uf) * (star uf * pτ.ofPreGNS y * uf))
                = τ (star uf * star (pτ.ofPreGNS y) * (uf * star uf) * pτ.ofPreGNS y * uf) := by
                  simp only [star_mul, star_star, mul_assoc]
              _ = τ (star uf * (star (pτ.ofPreGNS y) * pτ.ofPreGNS y * uf)) := by
                  rw [huf_r]; simp only [mul_one, mul_assoc]
              _ = τ ((star (pτ.ofPreGNS y) * pτ.ofPreGNS y * uf) * star uf) := hτ_tr _ _
              _ = τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y * (uf * star uf)) := by
                  simp only [mul_assoc]
              _ = τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y) := by rw [huf_r, mul_one]
          change Real.sqrt (pτ (star (star uf * pτ.ofPreGNS y * uf) * (star uf * pτ.ofPreGNS y * uf))).re ≤
            Real.sqrt (pτ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y)).re
          rw [heq]
    let fwd : K →L[ℂ] K := fwd_pre.completion
    let bwd : K →L[ℂ] K := bwd_pre.completion
    have hfwd_coe : ∀ y : B, fwd (ι y) = ι (uf * y * star uf) := fun y => by
      change fwd_pre.completion (pτ.toPreGNS y : K) = _
      rw [ContinuousLinearMap.completion_apply_coe]
      rfl
    have hbwd_coe : ∀ y : B, bwd (ι y) = ι (star uf * y * uf) := fun y => by
      change bwd_pre.completion (pτ.toPreGNS y : K) = _
      rw [ContinuousLinearMap.completion_apply_coe]
      rfl
    have hfb : ∀ x : K, fwd (bwd x) = x := by
      intro x
      induction x using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (fwd.continuous.comp bwd.continuous) continuous_id
      | ih y =>
        change fwd (bwd (ι (pτ.ofPreGNS y))) = ι (pτ.ofPreGNS y)
        rw [hbwd_coe, hfwd_coe]
        congr 1
        calc uf * (star uf * pτ.ofPreGNS y * uf) * star uf
            = (uf * star uf) * pτ.ofPreGNS y * (uf * star uf) := by simp only [mul_assoc]
          _ = pτ.ofPreGNS y := by rw [huf_r, one_mul, mul_one]
    have hbf : ∀ x : K, bwd (fwd x) = x := by
      intro x
      induction x using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (bwd.continuous.comp fwd.continuous) continuous_id
      | ih y =>
        change bwd (fwd (ι (pτ.ofPreGNS y))) = ι (pτ.ofPreGNS y)
        rw [hfwd_coe, hbwd_coe]
        congr 1
        calc star uf * (uf * pτ.ofPreGNS y * star uf) * uf
            = (star uf * uf) * pτ.ofPreGNS y * (star uf * uf) := by simp only [mul_assoc]
          _ = pτ.ofPreGNS y := by rw [huf_l, one_mul, mul_one]
    have hfwd_norm : ∀ x : K, ‖fwd x‖ = ‖x‖ := by
      intro x
      induction x using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (continuous_norm.comp fwd.continuous) continuous_norm
      | ih y =>
        change ‖fwd (ι (pτ.ofPreGNS y))‖ = ‖ι (pτ.ofPreGNS y)‖
        rw [hfwd_coe, hι_norm, hι_norm]
        congr 2
        calc τ (star (uf * pτ.ofPreGNS y * star uf) * (uf * pτ.ofPreGNS y * star uf))
            = τ (uf * star (pτ.ofPreGNS y) * (star uf * uf) * pτ.ofPreGNS y * star uf) := by
              simp only [star_mul, star_star, mul_assoc]
          _ = τ (uf * (star (pτ.ofPreGNS y) * pτ.ofPreGNS y * star uf)) := by
              rw [huf_l]; simp only [mul_one, mul_assoc]
          _ = τ ((star (pτ.ofPreGNS y) * pτ.ofPreGNS y * star uf) * uf) := hτ_tr _ _
          _ = τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y * (star uf * uf)) := by simp only [mul_assoc]
          _ = τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y) := by rw [huf_l, mul_one]
    let Ad : K ≃ₗᵢ[ℂ] K :=
      { toLinearEquiv :=
          { toFun := fwd
            invFun := bwd
            map_add' := map_add fwd
            map_smul' := map_smul fwd
            left_inv := hbf
            right_inv := hfb }
        norm_map' := hfwd_norm }
    exact ⟨Ad, hfwd_coe, hbwd_coe⟩
  -- For each u ∈ U, construct the Riesz vector η u ∈ K with ⟪η u, ι y⟫ = D u (star u * y * e)
  have hη_ex : ∀ u : B, u ∈ U →
      ∃ w : K,
        (∀ y : B, ⟪w, ι y⟫_ℂ = D u (star u * y * e)) ∧
        ‖w‖ ≤ C * c * Real.sqrt (τ e).re := by
    intro u hu
    have hτe_nn : 0 ≤ (τ e).re := by
      have := hτ_pos e
      rw [he_sa, he_idem] at this
      exact this.1
    let L_pre : pτ.PreGNS →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun y => D u (star u * pτ.ofPreGNS y * e)
          map_add' := fun x y => by simp [mul_add, add_mul, map_add]
          map_smul' := fun a x => by simp [mul_smul_comm, smul_mul_assoc, map_smul] }
        (C * c * Real.sqrt (τ e).re)
        fun y => by
          have hy_corner : e * (star u * pτ.ofPreGNS y * e) * e = star u * pτ.ofPreGNS y * e := by
            calc e * (star u * pτ.ofPreGNS y * e) * e
                = (e * star u) * pτ.ofPreGNS y * (e * e) := by simp only [mul_assoc]
              _ = star u * pτ.ofPreGNS y * e := by rw [hU_e_mul (hU_star hu), he_idem]
          have h1 : ‖D u (star u * pτ.ofPreGNS y * e)‖ ≤
              C * Real.sqrt (c * (τ (star u * u)).re) *
                Real.sqrt (c * (τ (star (star u * pτ.ofPreGNS y * e) *
                  (star u * pτ.ofPreGNS y * e))).re) := by
            calc ‖D u (star u * pτ.ofPreGNS y * e)‖
                ≤ C * Real.sqrt (q_fn u) *
                    Real.sqrt (q_fn (star u * pτ.ofPreGNS y * e)) := hbound _ _
              _ ≤ C * Real.sqrt (c * (τ (star u * u)).re) *
                    Real.sqrt (c * (τ (star (star u * pτ.ofPreGNS y * e) *
                      (star u * pτ.ofPreGNS y * e))).re) := by
                  gcongr
                  · exact hdom u hu.1
                  · exact hdom _ hy_corner
          have h2 : (τ (star (star u * pτ.ofPreGNS y * e) *
              (star u * pτ.ofPreGNS y * e))).re ≤ (τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y)).re := by
            have heq : star (star u * pτ.ofPreGNS y * e) * (star u * pτ.ofPreGNS y * e) =
                star (e * pτ.ofPreGNS y * e) * (e * pτ.ofPreGNS y * e) := by
              calc star (star u * pτ.ofPreGNS y * e) * (star u * pτ.ofPreGNS y * e)
                  = e * star (pτ.ofPreGNS y) * (u * star u) * pτ.ofPreGNS y * e := by
                    simp only [star_mul, star_star, he_sa, mul_assoc]
                _ = e * star (pτ.ofPreGNS y) * e * pτ.ofPreGNS y * e := by rw [hu.2.2]
                _ = e * star (pτ.ofPreGNS y) * (e * e) * pτ.ofPreGNS y * e := by rw [he_idem]
                _ = star (e * pτ.ofPreGNS y * e) * (e * pτ.ofPreGNS y * e) := by
                    simp only [star_mul, he_sa, mul_assoc]
            rw [heq]
            exact hτ_corner_le (pτ.ofPreGNS y)
          calc ‖D u (star u * pτ.ofPreGNS y * e)‖
              ≤ C * Real.sqrt (c * (τ e).re) *
                  Real.sqrt (c * (τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y)).re) := by
                rw [hu.2.1] at h1
                exact h1.trans (by gcongr)
            _ = C * (Real.sqrt c * Real.sqrt (τ e).re) *
                  (Real.sqrt c * Real.sqrt (τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y)).re) := by
                rw [Real.sqrt_mul hc, Real.sqrt_mul hc]
            _ = C * (Real.sqrt c * Real.sqrt c) * Real.sqrt (τ e).re * ‖y‖ := by
                change _ = C * (Real.sqrt c * Real.sqrt c) * Real.sqrt (τ e).re *
                  Real.sqrt (τ (star (pτ.ofPreGNS y) * pτ.ofPreGNS y)).re
                ring
            _ = C * c * Real.sqrt (τ e).re * ‖y‖ := by rw [Real.mul_self_sqrt hc]
    let L : StrongDual ℂ K :=
      L_pre.extend (UniformSpace.Completion.toComplL : pτ.PreGNS →L[ℂ] K)
    have hL_coe : ∀ y : pτ.PreGNS, L (y : K) = L_pre y := fun y =>
      ContinuousLinearMap.extend_eq L_pre UniformSpace.Completion.denseRange_coe
        (UniformSpace.Completion.isUniformInducing_coe pτ.PreGNS) y
    let w : K := (InnerProductSpace.toDual ℂ K).symm L
    refine ⟨w, fun y => ?_, ?_⟩
    · change (InnerProductSpace.toDual ℂ K w) (ι y) = D u (star u * y * e)
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hL_coe (pτ.toPreGNS y)
    · rw [show ‖w‖ = ‖L‖ from (InnerProductSpace.toDual ℂ K).symm.norm_map L]
      have hL_pre : ‖L_pre‖ ≤ C * c * Real.sqrt (τ e).re :=
        LinearMap.mkContinuous_norm_le _ (by positivity) _
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      induction x using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_le (continuous_norm.comp L.continuous)
          (continuous_const.mul continuous_norm)
      | ih y =>
        rw [hL_coe y, UniformSpace.Completion.norm_coe]
        exact (ContinuousLinearMap.le_opNorm L_pre y).trans
          (mul_le_mul_of_nonneg_right hL_pre (norm_nonneg y))
  -- Define η : U → K
  let η : ∀ u : B, u ∈ U → K := fun u hu => (hη_ex u hu).choose
  have hη_spec : ∀ (u : B) (hu : u ∈ U) (y : B),
      ⟪η u hu, ι y⟫_ℂ = D u (star u * y * e) := fun u hu => (hη_ex u hu).choose_spec.1
  have hη_norm : ∀ (u : B) (hu : u ∈ U),
      ‖η u hu‖ ≤ C * c * Real.sqrt (τ e).re := fun u hu => (hη_ex u hu).choose_spec.2
  -- Cocycle identity: Ad_u (η v) + η u = η (u * v)
  have hcocycle : ∀ (u : B) (hu : u ∈ U) (Ad : K ≃ₗᵢ[ℂ] K),
      (∀ y : B, Ad (ι y) = ι ((u + (1 - e)) * y * star (u + (1 - e)))) →
      (∀ y : B, Ad.symm (ι y) = ι (star (u + (1 - e)) * y * (u + (1 - e)))) →
      ∀ (v : B) (hv : v ∈ U),
        Ad (η v hv) + η u hu = η (u * v) (hU_mul hu hv) := by
    intro u hu Ad hAd hAd_symm v hv
    have hdense : Dense (Set.range ι) := by
      have h1 : Set.range ι = Set.range ((↑) : pτ.PreGNS → K) := by
        ext x; constructor
        · rintro ⟨a, rfl⟩; exact ⟨pτ.toPreGNS a, rfl⟩
        · rintro ⟨a, rfl⟩; exact ⟨pτ.ofPreGNS a, by simp [ι]⟩
      rw [h1]
      exact UniformSpace.Completion.denseRange_coe
    apply ext_inner_right ℂ
    intro x
    have hcl : IsClosed {x : K | ⟪Ad (η v hv) + η u hu, x⟫_ℂ = ⟪η (u * v) (hU_mul hu hv), x⟫_ℂ} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    have hsub : Set.range ι ⊆ {x : K | ⟪Ad (η v hv) + η u hu, x⟫_ℂ = ⟪η (u * v) (hU_mul hu hv), x⟫_ℂ} := by
      rintro _ ⟨y, rfl⟩
      change ⟪Ad (η v hv) + η u hu, ι y⟫_ℂ = ⟪η (u * v) (hU_mul hu hv), ι y⟫_ℂ
      rw [inner_add_left]
      have h1 : ⟪Ad (η v hv), ι y⟫_ℂ = ⟪η v hv, Ad.symm (ι y)⟫_ℂ := by
        simpa using Ad.inner_map_map (η v hv) (Ad.symm (ι y))
      rw [h1, hAd_symm y, hη_spec v hv, hη_spec u hu, hη_spec (u * v) (hU_mul hu hv)]
      have harg1 : star v * (star (u + (1 - e)) * y * (u + (1 - e))) * e = star (u * v) * y * u := by
        have hsv_u : star v * star (u + (1 - e)) = star (u * v) := by
          have hv1 : star v * (1 - e) = 0 := by
            rw [mul_sub, mul_one, hU_mul_e (hU_star hv), sub_self]
          calc star v * star (u + (1 - e))
              = star v * star u + star v * (1 - e) := by
                simp only [star_add, star_sub, star_one, he_sa, mul_add]
            _ = star (u * v) := by rw [hv1, add_zero, star_mul]
        have hu_e : (u + (1 - e)) * e = u := by
          calc (u + (1 - e)) * e = u * e + (e - e * e) := by noncomm_ring
            _ = u := by rw [hU_mul_e hu, he_idem, sub_self, add_zero]
        calc star v * (star (u + (1 - e)) * y * (u + (1 - e))) * e
            = (star v * star (u + (1 - e))) * y * ((u + (1 - e)) * e) := by simp only [mul_assoc]
          _ = star (u * v) * y * u := by rw [hsv_u, hu_e]
      rw [harg1, hD u v (star (u * v) * y * e)]
      have hterm1 : D u (v * (star (u * v) * y * e)) = D u (star u * y * e) := by
        congr 1
        calc v * (star (u * v) * y * e)
            = (v * star v) * star u * y * e := by simp only [star_mul, mul_assoc]
          _ = (e * star u) * y * e := by rw [hv.2.2]
          _ = star u * y * e := by rw [hU_e_mul (hU_star hu)]
      have hterm2 : D v (star (u * v) * y * e * u) = D v (star (u * v) * y * u) := by
        congr 1
        rw [mul_assoc (star (u * v) * y) e u, hU_e_mul hu]
      rw [hterm1, hterm2, add_comm]
    have hall := hdense.closure_eq ▸ hcl.closure_subset_iff.mpr hsub
    exact hall (Set.mem_univ x)
  -- Closed convex hull of { η u | u ∈ U }
  let Gen : Set K := { w | ∃ u : B, ∃ hu : u ∈ U, w = η u hu }
  let S : Set K := closure (convexHull ℝ Gen)
  have hS_ne : S.Nonempty := ⟨η e he_mem_U, subset_closure (subset_convexHull ℝ Gen ⟨e, he_mem_U, rfl⟩)⟩
  have hS_closed : IsClosed S := isClosed_closure
  have hS_conv : Convex ℝ S := (convex_convexHull ℝ Gen).closure
  have hS_bdd : Bornology.IsBounded S := by
    have hGen_sub : Gen ⊆ Metric.closedBall (0 : K) (C * c * Real.sqrt (τ e).re) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hη_norm u hu
    have hconv_sub : convexHull ℝ Gen ⊆ Metric.closedBall (0 : K) (C * c * Real.sqrt (τ e).re) :=
      convexHull_min hGen_sub (convex_closedBall (0 : K) _)
    have hcl_sub : S ⊆ Metric.closedBall (0 : K) (C * c * Real.sqrt (τ e).re) :=
      closure_minimal hconv_sub Metric.isClosed_closedBall
    exact Metric.isBounded_closedBall.subset hcl_sub
  obtain ⟨w₀, ⟨hw₀_mem, hw₀_min⟩, hw₀_uniq⟩ :=
    exists_unique_chebyshev_center S hS_ne hS_closed hS_conv hS_bdd
  -- Show w₀ is fixed by α_u (w) = Ad_u w + η u for all u ∈ U
  have hfixed : ∀ (u : B) (hu : u ∈ U) (Ad : K ≃ₗᵢ[ℂ] K),
      (∀ y : B, Ad (ι y) = ι ((u + (1 - e)) * y * star (u + (1 - e)))) →
      (∀ y : B, Ad.symm (ι y) = ι (star (u + (1 - e)) * y * (u + (1 - e)))) →
      Ad w₀ + η u hu = w₀ := by
    intro u hu Ad hAd hAd_symm
    let α : K → K := fun w => Ad w + η u hu
    have hα_iso : ∀ x y : K, ‖α x - α y‖ = ‖x - y‖ := by
      intro x y
      dsimp [α]
      rw [add_sub_add_right_eq_sub, ← map_sub, Ad.norm_map]
    have hα_cont : Continuous α := Ad.continuous.add continuous_const
    have hα_aff : ∀ (a b : ℝ) (x y : K), a + b = 1 → α (a • x + b • y) = a • α x + b • α y := by
      intro a b x y hab
      dsimp [α]
      rw [map_add, ← Complex.coe_smul a x, ← Complex.coe_smul b y,
        map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
      have h1 : a • η u hu + b • η u hu = η u hu := by rw [← add_smul, hab, one_smul]
      calc a • Ad x + b • Ad y + η u hu
          = a • Ad x + b • Ad y + (a • η u hu + b • η u hu) := by rw [h1]
        _ = a • (Ad x + η u hu) + b • (Ad y + η u hu) := by rw [smul_add, smul_add]; abel
    have hα_maps_S : ∀ w ∈ S, α w ∈ S := by
      -- α maps Gen into Gen, hence convexHull ℝ Gen into convexHull ℝ Gen, hence S into S
      have hGen : α '' Gen ⊆ Gen := by
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨u * v, hU_mul hu hv, hcocycle u hu Ad hAd hAd_symm v hv⟩
      have hconv : α '' convexHull ℝ Gen ⊆ convexHull ℝ Gen := by
        rintro _ ⟨x, hx, rfl⟩
        have hmem_pre : x ∈ α ⁻¹' convexHull ℝ Gen := by
          refine convexHull_min (s := Gen) (t := α ⁻¹' convexHull ℝ Gen)
            (fun g hg => subset_convexHull ℝ Gen (hGen ⟨g, hg, rfl⟩)) ?_ hx
          intro x₁ hx₁ x₂ hx₂ a b ha hb hab
          change α (a • x₁ + b • x₂) ∈ convexHull ℝ Gen
          rw [hα_aff a b x₁ x₂ hab]
          exact convex_convexHull ℝ Gen hx₁ hx₂ ha hb hab
        exact hmem_pre
      intro w hw
      exact closure_mono hconv (image_closure_subset_closure_image hα_cont ⟨w, hw, rfl⟩)
    -- Also α⁻¹ = α_{star u} maps S into S, so α '' S = S!
    obtain ⟨Ad', hAd', hAd'_symm⟩ := hAd_ex (star u) (hU_star hu)
    let β : K → K := fun w => Ad' w + η (star u) (hU_star hu)
    have hαβ : ∀ w : K, α (β w) = w := by
      have hAd_inv : ∀ w : K, Ad (Ad' w) = w := by
        intro w
        induction w using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (Ad.continuous.comp Ad'.continuous) continuous_id
        | ih y =>
          change Ad (Ad' (ι (pτ.ofPreGNS y))) = ι (pτ.ofPreGNS y)
          rw [hAd', hAd]
          have hst : star u + (1 - e) = star (u + (1 - e)) := by
            simp [star_add, star_sub, he_sa]
          rw [hst, star_star]
          have huf_r : (u + (1 - e)) * star (u + (1 - e)) = 1 := by
            have h1 : u * (1 - e) = 0 := by rw [mul_sub, mul_one, hU_mul_e hu, sub_self]
            have h2 : (1 - e) * star u = 0 := by
              rw [sub_mul, one_mul, hU_e_mul (hU_star hu), sub_self]
            have h3 : (1 - e) * (1 - e) = 1 - e := by
              calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
                _ = 1 - e := by rw [he_idem]; abel
            calc (u + (1 - e)) * star (u + (1 - e))
                = u * star u + u * (1 - e) + (1 - e) * star u + (1 - e) * (1 - e) := by
                  simp only [star_add, star_sub, star_one, he_sa, add_mul, mul_add]; abel
              _ = e + 0 + 0 + (1 - e) := by rw [hu.2.2, h1, h2, h3]
              _ = 1 := by abel
          congr 1
          calc (u + (1 - e)) * (star (u + (1 - e)) * pτ.ofPreGNS y * (u + (1 - e))) *
                star (u + (1 - e))
              = ((u + (1 - e)) * star (u + (1 - e))) * pτ.ofPreGNS y *
                  ((u + (1 - e)) * star (u + (1 - e))) := by simp only [mul_assoc]
            _ = pτ.ofPreGNS y := by rw [huf_r, one_mul, mul_one]
      intro w
      dsimp [α, β]
      rw [map_add, hAd_inv w, add_assoc]
      have hcoc := hcocycle u hu Ad hAd hAd_symm (star u) (hU_star hu)
      have hcancel : Ad (η (star u) (hU_star hu)) + η u hu = 0 := by
        rw [hcoc]
        apply ext_inner_right ℂ
        intro x
        have hdense : Dense (Set.range ι) := by
          have h1 : Set.range ι = Set.range ((↑) : pτ.PreGNS → K) := by
            ext z; constructor
            · rintro ⟨a, rfl⟩; exact ⟨pτ.toPreGNS a, rfl⟩
            · rintro ⟨a, rfl⟩; exact ⟨pτ.ofPreGNS a, by simp [ι]⟩
          rw [h1]
          exact UniformSpace.Completion.denseRange_coe
        have hcl : IsClosed {x : K | ⟪η (u * star u) (hU_mul hu (hU_star hu)), x⟫_ℂ = ⟪(0 : K), x⟫_ℂ} :=
          isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
        have hsub : Set.range ι ⊆
            {x : K | ⟪η (u * star u) (hU_mul hu (hU_star hu)), x⟫_ℂ = ⟪(0 : K), x⟫_ℂ} := by
          rintro _ ⟨y, rfl⟩
          show ⟪η (u * star u) (hU_mul hu (hU_star hu)), ι y⟫_ℂ = ⟪(0 : K), ι y⟫_ℂ
          rw [inner_zero_left, hη_spec (u * star u) (hU_mul hu (hU_star hu)) y, hu.2.2, he_sa]
          have h2 : D (e * e) (e * y * e) = D e (e * y * e) + D e (e * y * e) := by
            rw [hD e e (e * y * e)]
            have hL : e * (e * y * e) = e * y * e := by
              rw [← mul_assoc, ← mul_assoc, he_idem]
            have hR : e * y * e * e = e * y * e := by
              rw [mul_assoc, he_idem]
            rw [hL, hR]
          rw [he_idem] at h2
          linear_combination -h2
        exact (hdense.closure_eq ▸ hcl.closure_subset_iff.mpr hsub) (Set.mem_univ x)
      rw [hcancel, add_zero]
    have hβ_maps_S : ∀ w ∈ S, β w ∈ S := by
      have hβ_cont : Continuous β := Ad'.continuous.add continuous_const
      have hβ_aff : ∀ (a b : ℝ) (x y : K), a + b = 1 → β (a • x + b • y) = a • β x + b • β y := by
        intro a b x y hab
        dsimp [β]
        rw [map_add, ← Complex.coe_smul a x, ← Complex.coe_smul b y,
          map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
        have h1 : a • η (star u) (hU_star hu) + b • η (star u) (hU_star hu) = η (star u) (hU_star hu) := by
          rw [← add_smul, hab, one_smul]
        calc a • Ad' x + b • Ad' y + η (star u) (hU_star hu)
            = a • Ad' x + b • Ad' y + (a • η (star u) (hU_star hu) + b • η (star u) (hU_star hu)) := by
              rw [h1]
          _ = a • (Ad' x + η (star u) (hU_star hu)) + b • (Ad' y + η (star u) (hU_star hu)) := by
              rw [smul_add, smul_add]; abel
      have hGen : β '' Gen ⊆ Gen := by
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨star u * v, hU_mul (hU_star hu) hv, hcocycle (star u) (hU_star hu) Ad' hAd' hAd'_symm v hv⟩
      have hconv : β '' convexHull ℝ Gen ⊆ convexHull ℝ Gen := by
        rintro _ ⟨x, hx, rfl⟩
        have hmem_pre : x ∈ β ⁻¹' convexHull ℝ Gen := by
          refine convexHull_min (s := Gen) (t := β ⁻¹' convexHull ℝ Gen)
            (fun g hg => subset_convexHull ℝ Gen (hGen ⟨g, hg, rfl⟩)) ?_ hx
          intro x₁ hx₁ x₂ hx₂ a b ha hb hab
          change β (a • x₁ + b • x₂) ∈ convexHull ℝ Gen
          rw [hβ_aff a b x₁ x₂ hab]
          exact convex_convexHull ℝ Gen hx₁ hx₂ ha hb hab
        exact hmem_pre
      intro w hw
      exact closure_mono hconv (image_closure_subset_closure_image hβ_cont ⟨w, hw, rfl⟩)
    have hα_img_S : α '' S = S := by
      apply Set.Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩; exact hα_maps_S w hw
      · intro w hw; exact ⟨β w, hβ_maps_S w hw, hαβ w⟩
    have hr_eq : sSup ((fun x => ‖α w₀ - x‖) '' S) = sSup ((fun x => ‖w₀ - x‖) '' S) := by
      congr 1
      ext t
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [← hα_img_S] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, hx, (hα_iso w₀ x).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨α x, hα_maps_S x hx, hα_iso w₀ x⟩
    exact hw₀_uniq (α w₀) ⟨hα_maps_S w₀ hw₀_mem, fun w hw => by rw [hr_eq]; exact hw₀_min w hw⟩
  -- Define ω : StrongDual ℂ B by ω y = -⟪w₀, ι (e * y * e)⟫_ℂ
  have hω_bound : ∀ y : B, ‖-⟪w₀, ι (e * y * e)⟫_ℂ‖ ≤ ‖D‖ * ‖y‖ := by
    intro y
    rw [norm_neg]
    let Ball : Set K := { w | ‖⟪w, ι (e * y * e)⟫_ℂ‖ ≤ ‖D‖ * ‖y‖ }
    have hB_closed : IsClosed Ball :=
      isClosed_le (continuous_norm.comp (continuous_id.inner continuous_const)) continuous_const
    have hB_conv : Convex ℝ Ball := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change ‖⟪a • w₁ + b • w₂, ι (e * y * e)⟫_ℂ‖ ≤ ‖D‖ * ‖y‖
      rw [inner_add_left, ← Complex.coe_smul a w₁, ← Complex.coe_smul b w₂,
        inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
      calc ‖(a : ℂ) * ⟪w₁, ι (e * y * e)⟫_ℂ + (b : ℂ) * ⟪w₂, ι (e * y * e)⟫_ℂ‖
          ≤ ‖(a : ℂ) * ⟪w₁, ι (e * y * e)⟫_ℂ‖ + ‖(b : ℂ) * ⟪w₂, ι (e * y * e)⟫_ℂ‖ := norm_add_le _ _
        _ = a * ‖⟪w₁, ι (e * y * e)⟫_ℂ‖ + b * ‖⟪w₂, ι (e * y * e)⟫_ℂ‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (‖D‖ * ‖y‖) + b * (‖D‖ * ‖y‖) := add_le_add
            (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
        _ = ‖D‖ * ‖y‖ := by rw [← add_mul, hab, one_mul]
    have hGen_B : Gen ⊆ Ball := by
      rintro _ ⟨u, hu, rfl⟩
      change ‖⟪η u hu, ι (e * y * e)⟫_ℂ‖ ≤ ‖D‖ * ‖y‖
      rw [hη_spec u hu (e * y * e)]
      calc ‖D u (star u * (e * y * e) * e)‖
          ≤ ‖D u‖ * ‖star u * (e * y * e) * e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * ‖u‖) * (‖star u‖ * (‖e‖ * ‖y‖ * ‖e‖) * ‖e‖) := by
            gcongr
            · exact ContinuousLinearMap.le_opNorm D u
            · calc ‖star u * (e * y * e) * e‖
                  ≤ ‖star u * (e * y * e)‖ * ‖e‖ := norm_mul_le _ _
                _ ≤ (‖star u‖ * ‖e * y * e‖) * ‖e‖ := by gcongr; exact norm_mul_le _ _
                _ ≤ (‖star u‖ * (‖e * y‖ * ‖e‖)) * ‖e‖ := by gcongr; exact norm_mul_le _ _
                _ ≤ (‖star u‖ * (‖e‖ * ‖y‖ * ‖e‖)) * ‖e‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ (‖D‖ * 1) * (1 * (1 * ‖y‖ * 1) * 1) := by
            gcongr
            · exact hU_norm hu
            · rw [norm_star]; exact hU_norm hu
        _ = ‖D‖ * ‖y‖ := by ring
    exact closure_minimal (convexHull_min hGen_B hB_conv) hB_closed hw₀_mem
  let ω : StrongDual ℂ B :=
    LinearMap.mkContinuous
      { toFun := fun y => -⟪w₀, ι (e * y * e)⟫_ℂ
        map_add' := fun x y => by
          rw [mul_add, add_mul, hι_add, inner_add_right, neg_add]
        map_smul' := fun a x => by
          rw [mul_smul_comm, smul_mul_assoc, hι_smul, inner_smul_right, smul_eq_mul]
          simp only [RingHom.id_apply, mul_neg] }
      ‖D‖
      hω_bound
  refine ⟨ω, LinearMap.mkContinuous_norm_le _ (norm_nonneg D) _, fun a b ha hb => ?_⟩
  have hω_corner : ∀ x : B, e * x * e = x → ω x = -⟪w₀, ι x⟫_ℂ := fun x hx => by
    change -⟪w₀, ι (e * x * e)⟫_ℂ = -⟪w₀, ι x⟫_ℂ
    rw [hx]
  have hinner_u : ∀ u : B, u ∈ U → D u b = ω (b * u) - ω (u * b) := by
    intro u hu
    obtain ⟨Ad, hAd, hAd_symm⟩ := hAd_ex u hu
    have hfix := hfixed u hu Ad hAd hAd_symm
    have hpair : ⟪Ad w₀ + η u hu, ι (u * b)⟫_ℂ = ⟪w₀, ι (u * b)⟫_ℂ := by rw [hfix]
    rw [inner_add_left] at hpair
    have h1 : ⟪Ad w₀, ι (u * b)⟫_ℂ = ⟪w₀, ι (b * u)⟫_ℂ := by
      have hsymm : ⟪Ad w₀, ι (u * b)⟫_ℂ = ⟪w₀, Ad.symm (ι (u * b))⟫_ℂ := by
        simpa using Ad.inner_map_map w₀ (Ad.symm (ι (u * b)))
      rw [hsymm, hAd_symm (u * b)]
      congr 2
      have hsu_u : star (u + (1 - e)) * u = e := by
        have h1' : (1 - e) * u = 0 := by rw [sub_mul, one_mul, hU_e_mul hu, sub_self]
        calc star (u + (1 - e)) * u = star u * u + (1 - e) * u := by
              simp only [star_add, star_sub, star_one, he_sa, add_mul]
          _ = e := by rw [hu.2.1, h1', add_zero]
      have heb : e * b = b := by
        calc e * b = e * (e * b * e) := by rw [hb]
          _ = (e * e) * b * e := by simp only [mul_assoc]
          _ = b := by rw [he_idem, hb]
      have hbe : b * e = b := by
        calc b * e = (e * b * e) * e := by rw [hb]
          _ = e * b * (e * e) := mul_assoc _ _ _
          _ = b := by rw [he_idem, hb]
      have hb_uf : b * (u + (1 - e)) = b * u := by
        rw [mul_add, mul_sub, mul_one, hbe, sub_self, add_zero]
      calc star (u + (1 - e)) * (u * b) * (u + (1 - e))
          = (star (u + (1 - e)) * u) * (b * (u + (1 - e))) := by simp only [mul_assoc]
        _ = (e * b) * u := by rw [hsu_u, hb_uf, mul_assoc]
        _ = b * u := by rw [heb]
    have h2 : ⟪η u hu, ι (u * b)⟫_ℂ = D u b := by
      rw [hη_spec u hu (u * b)]
      congr 1
      calc star u * (u * b) * e = (star u * u) * b * e := by simp only [mul_assoc]
        _ = e * b * e := by rw [hu.2.1]
        _ = b := hb
    have hbu_c : e * (b * u) * e = b * u := by
      have heb : e * b = b := by
        calc e * b = e * (e * b * e) := by rw [hb]
          _ = (e * e) * b * e := by simp only [mul_assoc]
          _ = b := by rw [he_idem, hb]
      calc e * (b * u) * e = (e * b) * (u * e) := by simp only [mul_assoc]
        _ = b * u := by rw [heb, hU_mul_e hu]
    have hub_c : e * (u * b) * e = u * b := by
      have hbe : b * e = b := by
        calc b * e = (e * b * e) * e := by rw [hb]
          _ = e * b * (e * e) := mul_assoc _ _ _
          _ = b := by rw [he_idem, hb]
      calc e * (u * b) * e = (e * u) * (b * e) := by simp only [mul_assoc]
        _ = u * b := by rw [hU_e_mul hu, hbe]
    rw [h1, h2] at hpair
    rw [hω_corner (b * u) hbu_c, hω_corner (u * b) hub_c]
    linear_combination hpair
  obtain ⟨u₁, u₂, u₃, u₄, c₁, c₂, c₃, c₄, hu₁, hu₂, hu₃, hu₄, ha_eq⟩ :=
    corner_unitary_decomp e he_idem he_sa a ha
  rw [ha_eq]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_eq_mul,
    hinner_u u₁ hu₁, hinner_u u₂ hu₂, hinner_u u₃ hu₃, hinner_u u₄ hu₄]
  ring

private lemma inner_on_tracial_corner
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (ξ : H)
    (D : M.toStarSubalgebra →L[ℂ] StrongDual ℂ M.toStarSubalgebra)
    (hD : ∀ a b c : M.toStarSubalgebra, D (a * b) c = D a (b * c) + D b (c * a))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x y : M.toStarSubalgebra, ‖D x y‖ ≤
      C * Real.sqrt (‖(x : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star x : H →L[ℂ] H) ξ‖ ^ 2) *
        Real.sqrt (‖(y : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star y : H →L[ℂ] H) ξ‖ ^ 2))
    (τ : StrongDual ℂ M.toStarSubalgebra)
    (hτ_pos : ∀ x : M.toStarSubalgebra, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0)
    (hτ_tr : ∀ x y : M.toStarSubalgebra, τ (x * y) = τ (y * x))
    (e : M.toStarSubalgebra) (he_idem : e * e = e) (he_sa : star e = e)
    (c : ℝ) (hc : 0 ≤ c)
    (hdom : ∀ x : M.toStarSubalgebra, e * x * e = x →
      ‖(x : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star x : H →L[ℂ] H) ξ‖ ^ 2 ≤ c * (τ (star x * x)).re) :
    ∃ ω : StrongDual ℂ M.toStarSubalgebra,
      ‖ω‖ ≤ ‖D‖ ∧
      ∀ a b : M.toStarSubalgebra, e * a * e = a → e * b * e = b →
        D a b = ω (b * a) - ω (a * b) := by
  haveI : CompleteSpace M.toStarSubalgebra := (vonNeumann_isClosed M).completeSpace_coe
  letI : CStarAlgebra M.toStarSubalgebra := {}
  letI : PartialOrder M.toStarSubalgebra := CStarAlgebra.spectralOrder M.toStarSubalgebra
  letI : StarOrderedRing M.toStarSubalgebra := CStarAlgebra.spectralOrderedRing M.toStarSubalgebra
  exact inner_on_tracial_corner_aux
    (fun x : M.toStarSubalgebra => ‖(x : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star x : H →L[ℂ] H) ξ‖ ^ 2)
    D hD C hC hbound τ hτ_pos hτ_tr e he_idem he_sa c hc hdom

/-! ### Part 7: Normal representation of strong*-bounded functionals -/

private lemma normal_of_strongStar_bound
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (ξ : H)
    (f : StrongDual ℂ M.toStarSubalgebra) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ y : M.toStarSubalgebra,
      ‖f y‖ ≤ K * Real.sqrt (‖(y : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star y : H →L[ℂ] H) ξ‖ ^ 2)) :
    ∃ u v : ℕ → H,
      Summable (fun k => ‖u k‖ * ‖v k‖) ∧
      ∀ y : M.toStarSubalgebra, f y = ∑' k, ⟪u k, (y : H →L[ℂ] H) (v k)⟫_ℂ := by
  -- Use real Hilbert space WithLp 2 (H × H)
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let E := WithLp 2 (H × H)
  let J : M.toStarSubalgebra →ₗ[ℝ] E :=
    { toFun := fun y => WithLp.toLp 2 ((y : H →L[ℂ] H) ξ, (star y : H →L[ℂ] H) ξ)
      map_add' := fun x y => by
        show WithLp.toLp 2 (((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) ξ,
            (star ((x : H →L[ℂ] H) + (y : H →L[ℂ] H))) ξ) =
          WithLp.toLp 2 ((x : H →L[ℂ] H) ξ, (star (x : H →L[ℂ] H)) ξ) +
            WithLp.toLp 2 ((y : H →L[ℂ] H) ξ, (star (y : H →L[ℂ] H)) ξ)
        rw [star_add]
        rfl
      map_smul' := fun r x => by
        show WithLp.toLp 2 ((r • (x : H →L[ℂ] H)) ξ, (star (r • (x : H →L[ℂ] H))) ξ) =
          r • WithLp.toLp 2 ((x : H →L[ℂ] H) ξ, (star (x : H →L[ℂ] H)) ξ)
        rw [star_smul, star_trivial]
        rfl }
  have hJ_norm : ∀ y : M.toStarSubalgebra,
      ‖J y‖ = Real.sqrt (‖(y : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star y : H →L[ℂ] H) ξ‖ ^ 2) := by
    intro y
    rw [← Real.sqrt_sq (norm_nonneg (J y)), WithLp.prod_norm_sq_eq_of_L2]
    rfl
  let V : Submodule ℝ E := LinearMap.range J
  let L₀ : V →ₗ[ℝ] ℝ :=
    { toFun := fun z => (f z.2.choose).re
      map_add' := fun z₁ z₂ => by
        have h1 := z₁.2.choose_spec
        have h2 := z₂.2.choose_spec
        have h12 := (z₁ + z₂).2.choose_spec
        have hdiff : J ((z₁ + z₂).2.choose - (z₁.2.choose + z₂.2.choose)) = 0 := by
          rw [map_sub, map_add, h1, h2, h12, Submodule.coe_add, sub_self]
        have hq0 : ‖f ((z₁ + z₂).2.choose - (z₁.2.choose + z₂.2.choose))‖ = 0 := by
          have := hf ((z₁ + z₂).2.choose - (z₁.2.choose + z₂.2.choose))
          rw [← hJ_norm, hdiff, norm_zero, mul_zero] at this
          exact le_antisymm this (norm_nonneg _)
        have hfeq : f ((z₁ + z₂).2.choose) = f (z₁.2.choose) + f (z₂.2.choose) := by
          have := norm_eq_zero.mp hq0
          rw [map_sub, map_add] at this
          exact sub_eq_zero.mp this
        exact congr_arg Complex.re hfeq
      map_smul' := fun r z => by
        have h1 := z.2.choose_spec
        have h2 := (r • z).2.choose_spec
        have hdiff : J ((r • z).2.choose - r • z.2.choose) = 0 := by
          rw [map_sub, map_smul, h1, h2, Submodule.coe_smul_of_tower, sub_self]
        have hq0 : ‖f ((r • z).2.choose - r • z.2.choose)‖ = 0 := by
          have := hf ((r • z).2.choose - r • z.2.choose)
          rw [← hJ_norm, hdiff, norm_zero, mul_zero] at this
          exact le_antisymm this (norm_nonneg _)
        have hfeq : f ((r • z).2.choose) = (r : ℂ) * f (z.2.choose) := by
          have := norm_eq_zero.mp hq0
          rw [map_sub, ← Complex.coe_smul, map_smul, smul_eq_mul] at this
          exact sub_eq_zero.mp this
        simp [hfeq, Complex.mul_re] }
  have hL₀_apply : ∀ y : M.toStarSubalgebra, L₀ ⟨J y, ⟨y, rfl⟩⟩ = (f y).re := by
    intro y
    change (f (⟨y, rfl⟩ : ∃ x, J x = J y).choose).re = (f y).re
    have hdiff : J ((⟨y, rfl⟩ : ∃ x, J x = J y).choose - y) = 0 := by
      rw [map_sub, (⟨y, rfl⟩ : ∃ x, J x = J y).choose_spec, sub_self]
    have hq0 : ‖f ((⟨y, rfl⟩ : ∃ x, J x = J y).choose - y)‖ = 0 := by
      have := hf ((⟨y, rfl⟩ : ∃ x, J x = J y).choose - y)
      rw [← hJ_norm, hdiff, norm_zero, mul_zero] at this
      exact le_antisymm this (norm_nonneg _)
    have hfeq : f ((⟨y, rfl⟩ : ∃ x, J x = J y).choose) = f y := by
      have := norm_eq_zero.mp hq0
      rw [map_sub] at this
      exact sub_eq_zero.mp this
    exact congr_arg Complex.re hfeq
  have hL₀_bound : ∀ z : V, ‖L₀ z‖ ≤ K * ‖z‖ := by
    rintro ⟨_, ⟨y, rfl⟩⟩
    rw [hL₀_apply y, Real.norm_eq_abs]
    calc |(f y).re| ≤ ‖f y‖ := Complex.abs_re_le_norm _
      _ ≤ K * ‖J y‖ := by rw [hJ_norm]; exact hf y
  let L_sub : StrongDual ℝ V := LinearMap.mkContinuous L₀ K hL₀_bound
  obtain ⟨L_ext, hL_ext, -⟩ := exists_extension_norm_eq V L_sub
  let w : E := (InnerProductSpace.toDual ℝ E).symm L_ext
  let w₁ : H := (WithLp.ofLp w).1
  let w₂ : H := (WithLp.ofLp w).2
  have hre_eq : ∀ y : M.toStarSubalgebra,
      (f y).re = (⟪w₁, (y : H →L[ℂ] H) ξ⟫_ℂ + ⟪ξ, (y : H →L[ℂ] H) w₂⟫_ℂ).re := by
    intro y
    have h1 : (f y).re = L_ext (J y) := by
      rw [← hL₀_apply y]
      exact (hL_ext ⟨J y, ⟨y, rfl⟩⟩).symm
    have h2 : L_ext (J y) = @inner ℝ E _ w (J y) := by
      change L_ext (J y) = (InnerProductSpace.toDual ℝ E w) (J y)
      rw [LinearIsometryEquiv.apply_symm_apply]
    have h3 : @inner ℝ E _ w (J y) =
        (⟪w₁, (y : H →L[ℂ] H) ξ⟫_ℂ).re + (⟪w₂, (star y : H →L[ℂ] H) ξ⟫_ℂ).re := rfl
    have h4 : (⟪w₂, (star y : H →L[ℂ] H) ξ⟫_ℂ).re = (⟪ξ, (y : H →L[ℂ] H) w₂⟫_ℂ).re := by
      have hadj : ⟪w₂, (star y : H →L[ℂ] H) ξ⟫_ℂ = ⟪(y : H →L[ℂ] H) w₂, ξ⟫_ℂ := by
        rw [show (star y : H →L[ℂ] H) = ContinuousLinearMap.adjoint (y : H →L[ℂ] H) from rfl,
          ContinuousLinearMap.adjoint_inner_right]
      rw [hadj, ← inner_conj_symm ξ ((y : H →L[ℂ] H) w₂), Complex.conj_re]
    rw [h1, h2, h3, h4, Complex.add_re]
  have hf_eq : ∀ y : M.toStarSubalgebra,
      f y = ⟪w₁, (y : H →L[ℂ] H) ξ⟫_ℂ + ⟪ξ, (y : H →L[ℂ] H) w₂⟫_ℂ := by
    intro y
    apply Complex.ext
    · exact hre_eq y
    · have hlhs : (f ((-Complex.I) • y)).re = (f y).im := by
        rw [map_smul, smul_eq_mul, Complex.mul_re]
        simp
      have hrhs : (⟪w₁, (((-Complex.I) • y : M.toStarSubalgebra) : H →L[ℂ] H) ξ⟫_ℂ +
          ⟪ξ, (((-Complex.I) • y : M.toStarSubalgebra) : H →L[ℂ] H) w₂⟫_ℂ).re =
          (⟪w₁, (y : H →L[ℂ] H) ξ⟫_ℂ + ⟪ξ, (y : H →L[ℂ] H) w₂⟫_ℂ).im := by
        have hsub : ⟪w₁, (((-Complex.I) • y : M.toStarSubalgebra) : H →L[ℂ] H) ξ⟫_ℂ +
            ⟪ξ, (((-Complex.I) • y : M.toStarSubalgebra) : H →L[ℂ] H) w₂⟫_ℂ =
            (-Complex.I) * (⟪w₁, (y : H →L[ℂ] H) ξ⟫_ℂ + ⟪ξ, (y : H →L[ℂ] H) w₂⟫_ℂ) := by
          simp [inner_smul_right]; ring
        rw [hsub, Complex.mul_re]
        simp
      linarith [hre_eq ((-Complex.I) • y)]
  let u : ℕ → H := fun k => match k with | 0 => w₁ | 1 => ξ | _ => 0
  let v : ℕ → H := fun k => match k with | 0 => ξ | 1 => w₂ | _ => 0
  refine ⟨u, v, ?_, fun y => ?_⟩
  · refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk => ?_
    match k with
    | 0 => simp at hk
    | 1 => simp at hk
    | _ + 2 => simp [u, v]
  · rw [tsum_eq_sum (s := {0, 1}) fun k hk => ?_]
    · simp [u, v, hf_eq y]
    · match k with
      | 0 => simp at hk
      | 1 => simp at hk
      | _ + 2 => simp [u, v]

/-! ### Part 8: Finite summand via tracial cutdowns, Banach–Alaoglu, and Takesaki (`H4`) -/

set_option maxHeartbeats 800000 in
private lemma inner_of_tracial_cutdowns (h4 : H4)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (ξ : H)
    (D : M.toStarSubalgebra →L[ℂ] StrongDual ℂ M.toStarSubalgebra)
    (hD : ∀ a b c : M.toStarSubalgebra, D (a * b) c = D a (b * c) + D b (c * a))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x y : M.toStarSubalgebra, ‖D x y‖ ≤
      C * Real.sqrt (‖(x : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star x : H →L[ℂ] H) ξ‖ ^ 2) *
        Real.sqrt (‖(y : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star y : H →L[ℂ] H) ξ‖ ^ 2))
    (z : M.toStarSubalgebra)
    (hz_idem : z * z = z) (hz_sa : star z = z) (hz_cent : ∀ x : M.toStarSubalgebra, z * x = x * z)
    (τ : StrongDual ℂ M.toStarSubalgebra)
    (hτ_pos : ∀ x : M.toStarSubalgebra, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0)
    (hτ_tr : ∀ x y : M.toStarSubalgebra, τ (x * y) = τ (y * x))
    (p : ℕ → M.toStarSubalgebra)
    (hp : ∀ n : ℕ, p n * p n = p n ∧ star (p n) = p n ∧ p n * z = p n)
    (hp_mono : ∀ m n : ℕ, m ≤ n → p m * p n = p m)
    (hp_tend : ∀ w : H, Filter.Tendsto (fun n => (p n : H →L[ℂ] H) w) Filter.atTop
      (nhds ((z : H →L[ℂ] H) w)))
    (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, 0 ≤ c n ∧ ∀ x : M.toStarSubalgebra, p n * x * p n = x →
      ‖(x : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star x : H →L[ℂ] H) ξ‖ ^ 2 ≤ c n * (τ (star x * x)).re) :
    ∃ ω : StrongDual ℂ M.toStarSubalgebra,
      ∀ a b : M.toStarSubalgebra,
        D (z * a) (z * b) = ω (z * (b * a)) - ω (z * (a * b)) := by
  have hcorner : ∀ n : ℕ, ∃ ω : StrongDual ℂ M.toStarSubalgebra,
      ‖ω‖ ≤ ‖D‖ ∧
      ∀ a b : M.toStarSubalgebra, p n * a * p n = a → p n * b * p n = b →
        D a b = ω (b * a) - ω (a * b) := fun n =>
    inner_on_tracial_corner M ξ D hD C hC hbound τ hτ_pos hτ_tr
      (p n) (hp n).1 (hp n).2.1 (c n) (hc n).1 (hc n).2
  choose ωₙ hωₙ_norm hωₙ_eq using hcorner
  -- Weak* cluster point Ω of (ωₙ) via Banach–Alaoglu
  let K : Set (WeakDual ℂ M.toStarSubalgebra) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ M.toStarSubalgebra) ‖D‖
  have hK_compact : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℂ M.toStarSubalgebra) ‖D‖
  have hmem : ∀ n, WeakDual.toStrongDual.symm (ωₙ n) ∈ K := fun n => by
    change ωₙ n ∈ Metric.closedBall (0 : StrongDual ℂ M.toStarSubalgebra) ‖D‖
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hωₙ_norm n
  obtain ⟨Ωw, -, hcluster⟩ := hK_compact.exists_mapClusterPt
    (f := Filter.atTop) (u := fun n => WeakDual.toStrongDual.symm (ωₙ n))
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hmem))
  let Ω : StrongDual ℂ M.toStarSubalgebra := WeakDual.toStrongDual Ωw
  have hpm_left : ∀ m n : ℕ, m ≤ n → p n * p m = p m := by
    intro m n hmn
    have := congr_arg star (hp_mono m n hmn)
    simpa [star_mul, (hp m).2.1, (hp n).2.1] using this
  have hΩ_corner : ∀ (n : ℕ) (a b : M.toStarSubalgebra),
      p n * a * p n = a → p n * b * p n = b →
      D a b = Ω (b * a) - Ω (a * b) := by
    intro n a b ha hb
    let eval_ab : WeakDual ℂ M.toStarSubalgebra → ℂ := fun f =>
      WeakDual.toStrongDual f (b * a) - WeakDual.toStrongDual f (a * b)
    have hcont : Continuous eval_ab :=
      (WeakDual.eval_continuous (b * a)).sub (WeakDual.eval_continuous (a * b))
    have hev : ∀ᶠ m in Filter.atTop,
        eval_ab (WeakDual.toStrongDual.symm (ωₙ m)) = D a b := by
      refine Filter.eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
      change ωₙ m (b * a) - ωₙ m (a * b) = D a b
      have ham : p m * a * p m = a := by
        calc p m * a * p m = p m * (p n * a * p n) * p m := by rw [ha]
          _ = (p m * p n) * a * (p n * p m) := by simp only [mul_assoc]
          _ = p n * a * p n := by rw [hpm_left n m hm, hp_mono n m hm]
          _ = a := ha
      have hbm : p m * b * p m = b := by
        calc p m * b * p m = p m * (p n * b * p n) * p m := by rw [hb]
          _ = (p m * p n) * b * (p n * p m) := by simp only [mul_assoc]
          _ = p n * b * p n := by rw [hpm_left n m hm, hp_mono n m hm]
          _ = b := hb
      exact (hωₙ_eq m a b ham hbm).symm
    have htend : Filter.Tendsto eval_ab
        (Filter.map (fun m => WeakDual.toStrongDual.symm (ωₙ m)) Filter.atTop)
        (nhds (D a b)) := by
      rw [Filter.tendsto_map'_iff]
      exact tendsto_const_nhds.congr' (hev.mono fun m hm => hm.symm)
    exact (eq_of_nhds_neBot (hcluster.map hcont.continuousAt htend)).symm
  -- Apply Takesaki normal/singular projection H4
  obtain ⟨N, hN_range, hN_id, hN_sub, hN_bimod⟩ := h4 H M
  let ω_fin : StrongDual ℂ M.toStarSubalgebra := N Ω
  obtain ⟨u, v, huv_sum, hω_fin_rep⟩ := hN_range Ω
  have hω_fin_corner : ∀ (n : ℕ) (a x : M.toStarSubalgebra),
      p n * a * p n = a →
      D a (p n * x * p n) = ω_fin (p n * x * a) - ω_fin (a * x * p n) := by
    intro n a x ha
    have hpa : p n * a = a := by
      calc p n * a = p n * (p n * a * p n) := by rw [ha]
        _ = (p n * p n) * a * p n := by simp only [mul_assoc]
        _ = a := by rw [(hp n).1, ha]
    have hap : a * p n = a := by
      calc a * p n = (p n * a * p n) * p n := by rw [ha]
        _ = p n * a * (p n * p n) := mul_assoc _ _ _
        _ = a := by rw [(hp n).1, ha]
    let g1 : StrongDual ℂ M.toStarSubalgebra :=
      LinearMap.mkContinuous
        { toFun := fun y => Ω (p n * y * a)
          map_add' := fun y₁ y₂ => by simp [mul_add, add_mul, map_add]
          map_smul' := fun r y => by simp [mul_smul_comm, smul_mul_assoc, map_smul] }
        (‖Ω‖ * ‖p n‖ * ‖a‖)
        fun y => by
          calc ‖Ω (p n * y * a)‖ ≤ ‖Ω‖ * ‖p n * y * a‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖Ω‖ * (‖p n * y‖ * ‖a‖) := by gcongr; exact norm_mul_le _ _
            _ ≤ ‖Ω‖ * (‖p n‖ * ‖y‖ * ‖a‖) := by gcongr; exact norm_mul_le _ _
            _ = ‖Ω‖ * ‖p n‖ * ‖a‖ * ‖y‖ := by ring
    let g2 : StrongDual ℂ M.toStarSubalgebra :=
      LinearMap.mkContinuous
        { toFun := fun y => Ω (a * y * p n)
          map_add' := fun y₁ y₂ => by simp [mul_add, add_mul, map_add]
          map_smul' := fun r y => by simp [mul_smul_comm, smul_mul_assoc, map_smul] }
        (‖Ω‖ * ‖a‖ * ‖p n‖)
        fun y => by
          calc ‖Ω (a * y * p n)‖ ≤ ‖Ω‖ * ‖a * y * p n‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖Ω‖ * (‖a * y‖ * ‖p n‖) := by gcongr; exact norm_mul_le _ _
            _ ≤ ‖Ω‖ * (‖a‖ * ‖y‖ * ‖p n‖) := by gcongr; exact norm_mul_le _ _
            _ = ‖Ω‖ * ‖a‖ * ‖p n‖ * ‖y‖ := by ring
    let g : StrongDual ℂ M.toStarSubalgebra := g1 - g2
    have hg_eq : ∀ y : M.toStarSubalgebra, g y = D a (p n * y * p n) := by
      intro y
      have hyc : p n * (p n * y * p n) * p n = p n * y * p n := by
        calc p n * (p n * y * p n) * p n = (p n * p n) * y * (p n * p n) := by simp only [mul_assoc]
          _ = p n * y * p n := by rw [(hp n).1]
      have h1 := hΩ_corner n a (p n * y * p n) ha hyc
      have hmul1 : p n * y * p n * a = p n * y * a := by
        rw [mul_assoc (p n * y) (p n) a, hpa]
      have hmul2 : a * (p n * y * p n) = a * y * p n := by
        calc a * (p n * y * p n) = (a * p n) * y * p n := by simp only [mul_assoc]
          _ = a * y * p n := by rw [hap]
      change Ω (p n * y * a) - Ω (a * y * p n) = D a (p n * y * p n)
      rw [h1, hmul1, hmul2]
    -- Show g is normal using normal_of_strongStar_bound on D a
    have hg_normal : ∃ u' v' : ℕ → H, Summable (fun k => ‖u' k‖ * ‖v' k‖) ∧
        ∀ y : M.toStarSubalgebra, g y = ∑' k, ⟪u' k, (y : H →L[ℂ] H) (v' k)⟫_ℂ := by
      obtain ⟨u₀, v₀, hsum₀, hrep₀⟩ := normal_of_strongStar_bound M ξ (D a)
        (C * Real.sqrt (‖(a : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star a : H →L[ℂ] H) ξ‖ ^ 2))
        (by positivity) (fun y => hbound a y)
      refine ⟨fun k => (p n : H →L[ℂ] H) (u₀ k), fun k => (p n : H →L[ℂ] H) (v₀ k), ?_, fun y => ?_⟩
      · have hnorm_pn : ‖(p n : H →L[ℂ] H)‖ ≤ 1 := by
          have h1 : ‖p n‖ * ‖p n‖ = ‖p n‖ := by
            rw [← CStarRing.norm_star_mul_self, (hp n).2.1, (hp n).1]
          change ‖p n‖ ≤ 1
          nlinarith [norm_nonneg (p n)]
        refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum₀
        calc ‖(p n : H →L[ℂ] H) (u₀ k)‖ * ‖(p n : H →L[ℂ] H) (v₀ k)‖
            ≤ (‖(p n : H →L[ℂ] H)‖ * ‖u₀ k‖) * (‖(p n : H →L[ℂ] H)‖ * ‖v₀ k‖) := by
              gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 * ‖u₀ k‖) * (1 * ‖v₀ k‖) := by gcongr
          _ = ‖u₀ k‖ * ‖v₀ k‖ := by ring
      · rw [hg_eq y, hrep₀ (p n * y * p n)]
        refine tsum_congr fun k => ?_
        have hpn_sa : ContinuousLinearMap.adjoint (p n : H →L[ℂ] H) = (p n : H →L[ℂ] H) := by
          rw [← ContinuousLinearMap.star_eq_adjoint]
          have := congr_arg (fun t : M.toStarSubalgebra => (t : H →L[ℂ] H)) (hp n).2.1
          simpa using this
        calc ⟪u₀ k, ((p n * y * p n : M.toStarSubalgebra) : H →L[ℂ] H) (v₀ k)⟫_ℂ
            = ⟪u₀ k, (p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((p n : H →L[ℂ] H) (v₀ k)))⟫_ℂ := by
              rfl
          _ = ⟪ContinuousLinearMap.adjoint (p n : H →L[ℂ] H) (u₀ k),
                (y : H →L[ℂ] H) ((p n : H →L[ℂ] H) (v₀ k))⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
          _ = ⟪(p n : H →L[ℂ] H) (u₀ k), (y : H →L[ℂ] H) ((p n : H →L[ℂ] H) (v₀ k))⟫_ℂ := by
              rw [hpn_sa]
    have hNg_eq : N g = g := hN_id g hg_normal
    have hNg1 : N g1 x = ω_fin (p n * x * a) := hN_bimod Ω g1 (p n) a (fun _ => rfl) x
    have hNg2 : N g2 x = ω_fin (a * x * p n) := hN_bimod Ω g2 a (p n) (fun _ => rfl) x
    calc D a (p n * x * p n) = g x := (hg_eq x).symm
      _ = N g x := by rw [hNg_eq]
      _ = N g1 x - N g2 x := by rw [show g = g1 - g2 from rfl, hN_sub g1 g2]; rfl
      _ = ω_fin (p n * x * a) - ω_fin (a * x * p n) := by rw [hNg1, hNg2]
  -- Helper: strong convergence of p n * y * p n → z * y * z on every vector w ∈ H
  have hnorm_pn : ∀ n, ‖(p n : H →L[ℂ] H)‖ ≤ 1 := fun n => by
    have h1 : ‖p n‖ * ‖p n‖ = ‖p n‖ := by
      rw [← CStarRing.norm_star_mul_self, (hp n).2.1, (hp n).1]
    change ‖p n‖ ≤ 1
    nlinarith [norm_nonneg (p n)]
  have hstrong_corner : ∀ (y : M.toStarSubalgebra) (w : H),
      Filter.Tendsto (fun n => ((p n * y * p n : M.toStarSubalgebra) : H →L[ℂ] H) w)
        Filter.atTop (nhds (((z * y * z : M.toStarSubalgebra) : H →L[ℂ] H) w)) := by
    intro y w
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Filter.Tendsto (fun n => ‖(p n : H →L[ℂ] H) w - (z : H →L[ℂ] H) w‖)
        Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hp_tend w)
    have h2 : Filter.Tendsto
        (fun n => ‖(p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w)) -
          (z : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w))‖)
        Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hp_tend ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w)))
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds (x := ‖(y : H →L[ℂ] H)‖)).mul h1).add h2)
    have hid : ((p n * y * p n : M.toStarSubalgebra) : H →L[ℂ] H) w -
        ((z * y * z : M.toStarSubalgebra) : H →L[ℂ] H) w =
        (p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((p n : H →L[ℂ] H) w - (z : H →L[ℂ] H) w)) +
        ((p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w)) -
          (z : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w))) := by
      simp [ContinuousLinearMap.mul_apply, map_sub]
    rw [hid]
    calc ‖(p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((p n : H →L[ℂ] H) w - (z : H →L[ℂ] H) w)) +
          ((p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w)) -
            (z : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w)))‖
        ≤ ‖(p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((p n : H →L[ℂ] H) w - (z : H →L[ℂ] H) w))‖ +
          ‖(p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w)) -
            (z : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w))‖ := norm_add_le _ _
      _ ≤ ‖(p n : H →L[ℂ] H)‖ * (‖(y : H →L[ℂ] H)‖ * ‖(p n : H →L[ℂ] H) w - (z : H →L[ℂ] H) w‖) +
          ‖(p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w)) -
            (z : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w))‖ := by
          gcongr
          calc ‖(p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((p n : H →L[ℂ] H) w - (z : H →L[ℂ] H) w))‖
              ≤ ‖(p n : H →L[ℂ] H)‖ *
                  ‖(y : H →L[ℂ] H) ((p n : H →L[ℂ] H) w - (z : H →L[ℂ] H) w)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖(p n : H →L[ℂ] H)‖ *
                  (‖(y : H →L[ℂ] H)‖ * ‖(p n : H →L[ℂ] H) w - (z : H →L[ℂ] H) w‖) := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖(y : H →L[ℂ] H)‖ * ‖(p n : H →L[ℂ] H) w - (z : H →L[ℂ] H) w‖) +
          ‖(p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w)) -
            (z : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w))‖ := by
          gcongr; exact hnorm_pn n
      _ = ‖(y : H →L[ℂ] H)‖ * ‖(p n : H →L[ℂ] H) w - (z : H →L[ℂ] H) w‖ +
          ‖(p n : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w)) -
            (z : H →L[ℂ] H) ((y : H →L[ℂ] H) ((z : H →L[ℂ] H) w))‖ := by ring
  -- Dominated convergence for ω_fin on uniformly bounded strongly convergent sequences
  have hω_fin_strong : ∀ (seq : ℕ → M.toStarSubalgebra) (lim : M.toStarSubalgebra) (B : ℝ),
      (∀ n, ‖(seq n : H →L[ℂ] H)‖ ≤ B) →
      (∀ w : H, Filter.Tendsto (fun n => (seq n : H →L[ℂ] H) w) Filter.atTop
        (nhds ((lim : H →L[ℂ] H) w))) →
      Filter.Tendsto (fun n => ω_fin (seq n)) Filter.atTop (nhds (ω_fin lim)) := by
    intro seq lim B hB hstr
    change Filter.Tendsto (fun n => N Ω (seq n)) Filter.atTop (nhds (N Ω lim))
    simp_rw [hω_fin_rep]
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => B * (‖u k‖ * ‖v k‖))
      (huv_sum.mul_left B) (fun k => ?_) (Filter.Eventually.of_forall fun n k => ?_)
    · exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp (hstr (v k))
    · calc ‖⟪u k, (seq n : H →L[ℂ] H) (v k)⟫_ℂ‖
          ≤ ‖u k‖ * ‖(seq n : H →L[ℂ] H) (v k)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u k‖ * (‖(seq n : H →L[ℂ] H)‖ * ‖v k‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖u k‖ * (B * ‖v k‖) := by gcongr; exact hB n
        _ = B * (‖u k‖ * ‖v k‖) := by ring
  -- Step A: fix k and a ∈ p_k M p_k, pass b_n = p_n b p_n → z b z
  have hstepA : ∀ (k : ℕ) (a b : M.toStarSubalgebra),
      p k * a * p k = a →
      D a (z * b) = ω_fin (z * (b * a)) - ω_fin (z * (a * b)) := by
    intro k a b ha
    have hza : z * a = a := by
      have hpz : z * p k = p k := by rw [hz_cent, (hp k).2.2]
      calc z * a = z * (p k * a * p k) := by rw [ha]
        _ = (z * p k) * a * p k := by simp only [mul_assoc]
        _ = a := by rw [hpz, ha]
    have hzbz : z * b * z = z * b := by
      calc z * b * z = z * (b * z) := mul_assoc _ _ _
        _ = z * (z * b) := by rw [← hz_cent b]
        _ = (z * z) * b := (mul_assoc _ _ _).symm
        _ = z * b := by rw [hz_idem]
    have h1 : Filter.Tendsto (fun n => D a (p n * b * p n)) Filter.atTop (nhds (D a (z * b))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hstr1 := tendsto_iff_norm_sub_tendsto_zero.mp (hstrong_corner b ξ)
      have hstr2 := tendsto_iff_norm_sub_tendsto_zero.mp (hstrong_corner (star b) ξ)
      have hupper : Filter.Tendsto (fun n =>
          C * Real.sqrt (‖(a : H →L[ℂ] H) ξ‖ ^ 2 + ‖(star a : H →L[ℂ] H) ξ‖ ^ 2) *
          Real.sqrt (‖((p n * b * p n - z * b : M.toStarSubalgebra) : H →L[ℂ] H) ξ‖ ^ 2 +
            ‖(star (p n * b * p n - z * b) : H →L[ℂ] H) ξ‖ ^ 2))
          Filter.atTop (nhds 0) := by
        have hsq1 : Filter.Tendsto
            (fun n => ‖((p n * b * p n - z * b : M.toStarSubalgebra) : H →L[ℂ] H) ξ‖)
            Filter.atTop (nhds 0) := by
          have heq1 : ∀ n, ((p n * b * p n - z * b : M.toStarSubalgebra) : H →L[ℂ] H) ξ =
              ((p n * b * p n : M.toStarSubalgebra) : H →L[ℂ] H) ξ -
                ((z * b * z : M.toStarSubalgebra) : H →L[ℂ] H) ξ := fun n => by
            rw [hzbz]; rfl
          simp_rw [heq1]
          exact hstr1
        have hsq2 : Filter.Tendsto
            (fun n => ‖(star (p n * b * p n - z * b) : H →L[ℂ] H) ξ‖)
            Filter.atTop (nhds 0) := by
          have heq2 : ∀ n, (star (p n * b * p n - z * b) : H →L[ℂ] H) ξ =
              ((p n * star b * p n : M.toStarSubalgebra) : H →L[ℂ] H) ξ -
                ((z * star b * z : M.toStarSubalgebra) : H →L[ℂ] H) ξ := by
            intro n
            have hzb_st : star (z * b) = z * star b * z := by
              rw [star_mul, hz_sa, ← hz_cent (star b)]
              calc z * star b = (z * z) * star b := by rw [hz_idem]
                _ = z * (z * star b) := mul_assoc _ _ _
                _ = z * (star b * z) := by rw [hz_cent (star b)]
                _ = z * star b * z := (mul_assoc _ _ _).symm
            have hst_eq : star (p n * b * p n - z * b) =
                p n * star b * p n - z * star b * z := by
              rw [star_sub, star_mul, star_mul, (hp n).2.1, mul_assoc, hzb_st]
            exact congr_arg (fun t : M.toStarSubalgebra => (t : H →L[ℂ] H) ξ) hst_eq
          simp_rw [heq2]
          exact hstr2
        have hsum := (hsq1.pow 2).add (hsq2.pow 2)
        have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsum
        simpa only [Function.comp_def, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_zero,
          mul_zero] using
          (tendsto_const_nhds (x := C * Real.sqrt (‖(a : H →L[ℂ] H) ξ‖ ^ 2 +
            ‖(star a : H →L[ℂ] H) ξ‖ ^ 2))).mul hrt
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hupper
      rw [← map_sub]
      exact hbound a (p n * b * p n - z * b)
    have h2 : Filter.Tendsto (fun n => ω_fin (p n * b * a)) Filter.atTop (nhds (ω_fin (z * (b * a)))) := by
      refine hω_fin_strong (fun n => p n * b * a) (z * (b * a)) (‖b‖ * ‖a‖) (fun n => ?_) (fun w => ?_)
      · calc ‖((p n * b * a : M.toStarSubalgebra) : H →L[ℂ] H)‖
            ≤ ‖(p n * b : M.toStarSubalgebra)‖ * ‖a‖ := norm_mul_le _ _
          _ ≤ (‖p n‖ * ‖b‖) * ‖a‖ := by gcongr; exact norm_mul_le _ _
          _ ≤ (1 * ‖b‖) * ‖a‖ := by gcongr; exact hnorm_pn n
          _ = ‖b‖ * ‖a‖ := by ring
      · have := hp_tend ((b : H →L[ℂ] H) ((a : H →L[ℂ] H) w))
        simpa [ContinuousLinearMap.mul_apply, mul_assoc] using this
    have h3 : Filter.Tendsto (fun n => ω_fin (a * b * p n)) Filter.atTop (nhds (ω_fin (z * (a * b)))) := by
      have hlim : a * b * z = z * (a * b) := by rw [← hz_cent (a * b)]
      rw [← hlim]
      refine hω_fin_strong (fun n => a * b * p n) (a * b * z) (‖a‖ * ‖b‖) (fun n => ?_) (fun w => ?_)
      · calc ‖((a * b * p n : M.toStarSubalgebra) : H →L[ℂ] H)‖
            ≤ ‖a * b‖ * ‖p n‖ := norm_mul_le _ _
          _ ≤ (‖a‖ * ‖b‖) * 1 := by gcongr; exact norm_mul_le _ _; exact hnorm_pn n
          _ = ‖a‖ * ‖b‖ := by ring
      · have := ((a * b : M.toStarSubalgebra) : H →L[ℂ] H).continuous.continuousAt.tendsto.comp (hp_tend w)
        simpa [Function.comp_def, mul_assoc] using this
    have hev : ∀ᶠ n in Filter.atTop,
        D a (p n * b * p n) = ω_fin (p n * b * a) - ω_fin (a * b * p n) := by
      refine Filter.eventually_atTop.mpr ⟨k, fun n hn => ?_⟩
      have han : p n * a * p n = a := by
        calc p n * a * p n = p n * (p k * a * p k) * p n := by rw [ha]
          _ = (p n * p k) * a * (p k * p n) := by simp only [mul_assoc]
          _ = p k * a * p k := by rw [hpm_left k n hn, hp_mono k n hn]
          _ = a := ha
      exact hω_fin_corner n a b han
    exact tendsto_nhds_unique (h1.congr' hev) (h2.sub h3)
  -- Step B: for arbitrary a, b ∈ M, apply hstepA to p_k * a * p_k and let k → ∞
  refine ⟨ω_fin, fun a b => ?_⟩
  have h1 : Filter.Tendsto (fun k => D (p k * a * p k) (z * b)) Filter.atTop
      (nhds (D (z * a) (z * b))) := by
    have hzaz : z * a * z = z * a := by
      calc z * a * z = z * (a * z) := mul_assoc _ _ _
        _ = z * (z * a) := by rw [← hz_cent a]
        _ = z * a := by rw [← mul_assoc, hz_idem]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hstr1 := tendsto_iff_norm_sub_tendsto_zero.mp (hstrong_corner a ξ)
    have hstr2 := tendsto_iff_norm_sub_tendsto_zero.mp (hstrong_corner (star a) ξ)
    have hupper : Filter.Tendsto (fun k =>
        C * Real.sqrt (‖((p k * a * p k - z * a : M.toStarSubalgebra) : H →L[ℂ] H) ξ‖ ^ 2 +
          ‖(star (p k * a * p k - z * a) : H →L[ℂ] H) ξ‖ ^ 2) *
        Real.sqrt (‖((z * b : M.toStarSubalgebra) : H →L[ℂ] H) ξ‖ ^ 2 +
          ‖(star (z * b) : H →L[ℂ] H) ξ‖ ^ 2))
        Filter.atTop (nhds 0) := by
      have hsq1 : Filter.Tendsto
          (fun k => ‖((p k * a * p k - z * a : M.toStarSubalgebra) : H →L[ℂ] H) ξ‖)
          Filter.atTop (nhds 0) := by
        have heq1 : ∀ k, ((p k * a * p k - z * a : M.toStarSubalgebra) : H →L[ℂ] H) ξ =
            ((p k * a * p k : M.toStarSubalgebra) : H →L[ℂ] H) ξ -
              ((z * a * z : M.toStarSubalgebra) : H →L[ℂ] H) ξ := fun k => by
          rw [hzaz]; rfl
        simp_rw [heq1]
        exact hstr1
      have hsq2 : Filter.Tendsto
          (fun k => ‖(star (p k * a * p k - z * a) : H →L[ℂ] H) ξ‖)
          Filter.atTop (nhds 0) := by
        have heq2 : ∀ k, (star (p k * a * p k - z * a) : H →L[ℂ] H) ξ =
            ((p k * star a * p k : M.toStarSubalgebra) : H →L[ℂ] H) ξ -
              ((z * star a * z : M.toStarSubalgebra) : H →L[ℂ] H) ξ := by
          intro k
          have hza_st : star (z * a) = z * star a * z := by
            rw [star_mul, hz_sa, ← hz_cent (star a)]
            calc z * star a = (z * z) * star a := by rw [hz_idem]
              _ = z * (z * star a) := mul_assoc _ _ _
              _ = z * (star a * z) := by rw [hz_cent (star a)]
              _ = z * star a * z := (mul_assoc _ _ _).symm
          have hst_eq : star (p k * a * p k - z * a) =
              p k * star a * p k - z * star a * z := by
            rw [star_sub, star_mul, star_mul, (hp k).2.1, mul_assoc, hza_st]
          exact congr_arg (fun t : M.toStarSubalgebra => (t : H →L[ℂ] H) ξ) hst_eq
        simp_rw [heq2]
        exact hstr2
      have hsum := (hsq1.pow 2).add (hsq2.pow 2)
      have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsum
      simpa only [Function.comp_def, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_zero,
        mul_zero, zero_mul] using
        ((tendsto_const_nhds (x := C)).mul hrt).mul
          (tendsto_const_nhds (x := Real.sqrt (‖((z * b : M.toStarSubalgebra) : H →L[ℂ] H) ξ‖ ^ 2 +
            ‖(star (z * b) : H →L[ℂ] H) ξ‖ ^ 2)))
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hupper
    have hsub : D (p k * a * p k) (z * b) - D (z * a) (z * b) = D (p k * a * p k - z * a) (z * b) := by
      simp [map_sub]
    rw [hsub]
    exact hbound (p k * a * p k - z * a) (z * b)
  have h2 : Filter.Tendsto (fun k => ω_fin (z * (b * (p k * a * p k)))) Filter.atTop
      (nhds (ω_fin (z * (b * a)))) := by
    have hlim : z * (b * (z * a * z)) = z * (b * a) := by
      calc z * (b * (z * a * z)) = z * (b * (z * (a * z))) := by rw [mul_assoc z a z]
        _ = z * (b * (z * (z * a))) := by rw [← hz_cent a]
        _ = z * (b * ((z * z) * a)) := by rw [← mul_assoc z z a]
        _ = z * (b * (z * a)) := by rw [hz_idem]
        _ = (z * z) * (b * a) := by
            rw [← mul_assoc b z a, ← hz_cent b, mul_assoc z b a, ← mul_assoc z z (b * a)]
        _ = z * (b * a) := by rw [hz_idem]
    rw [← hlim]
    refine hω_fin_strong (fun k => z * (b * (p k * a * p k))) (z * (b * (z * a * z)))
      (‖z * b‖ * ‖a‖) (fun k => ?_) (fun w => ?_)
    · change ‖z * (b * (p k * a * p k))‖ ≤ ‖z * b‖ * ‖a‖
      calc ‖z * (b * (p k * a * p k))‖
          = ‖(z * b) * (p k * a * p k)‖ := by rw [← mul_assoc z b (p k * a * p k)]
        _ ≤ ‖z * b‖ * ‖p k * a * p k‖ := norm_mul_le _ _
        _ ≤ ‖z * b‖ * (‖p k * a‖ * ‖p k‖) := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖z * b‖ * ((‖p k‖ * ‖a‖) * ‖p k‖) := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖z * b‖ * ((1 * ‖a‖) * 1) := by gcongr <;> exact hnorm_pn k
        _ = ‖z * b‖ * ‖a‖ := by ring
    · have := ((z * b : M.toStarSubalgebra) : H →L[ℂ] H).continuous.continuousAt.tendsto.comp
        (hstrong_corner a w)
      simpa [Function.comp_def, mul_assoc] using this
  have h3 : Filter.Tendsto (fun k => ω_fin (z * ((p k * a * p k) * b))) Filter.atTop
      (nhds (ω_fin (z * (a * b)))) := by
    have hlim : z * ((z * a * z) * b) = z * (a * b) := by
      calc z * ((z * a * z) * b) = (z * z) * a * (z * b) := by simp only [mul_assoc]
        _ = z * a * (z * b) := by rw [hz_idem]
        _ = (z * z) * (a * b) := by
            rw [mul_assoc z a (z * b), ← mul_assoc a z b, ← hz_cent a, mul_assoc z a b,
              ← mul_assoc z z (a * b)]
        _ = z * (a * b) := by rw [hz_idem]
    rw [← hlim]
    refine hω_fin_strong (fun k => z * ((p k * a * p k) * b)) (z * ((z * a * z) * b))
      (‖z‖ * ‖a‖ * ‖b‖) (fun k => ?_) (fun w => ?_)
    · calc ‖((z * ((p k * a * p k) * b) : M.toStarSubalgebra) : H →L[ℂ] H)‖
          ≤ ‖z‖ * ‖(p k * a * p k) * b‖ := norm_mul_le _ _
        _ ≤ ‖z‖ * (‖p k * a * p k‖ * ‖b‖) := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖z‖ * ((‖p k * a‖ * ‖p k‖) * ‖b‖) := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖z‖ * (((‖p k‖ * ‖a‖) * ‖p k‖) * ‖b‖) := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖z‖ * (((1 * ‖a‖) * 1) * ‖b‖) := by gcongr <;> exact hnorm_pn k
        _ = ‖z‖ * ‖a‖ * ‖b‖ := by ring
    · have := ((z : H →L[ℂ] H)).continuous.continuousAt.tendsto.comp
        (hstrong_corner a ((b : H →L[ℂ] H) w))
      simpa [Function.comp_def, mul_assoc] using this
  have hpoint : ∀ k : ℕ, D (p k * a * p k) (z * b) =
      ω_fin (z * (b * (p k * a * p k))) - ω_fin (z * ((p k * a * p k) * b)) := fun k => by
    have hpkc : p k * (p k * a * p k) * p k = p k * a * p k := by
      calc p k * (p k * a * p k) * p k = (p k * p k) * a * (p k * p k) := by simp only [mul_assoc]
        _ = p k * a * p k := by rw [(hp k).1]
    exact hstepA k (p k * a * p k) b hpkc
  exact tendsto_nhds_unique (h1.congr fun k => hpoint k) (h2.sub h3)

end Helpers

/-! ### Part 9: Main reduction theorem -/

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_223592_R1.H3 := by
  intro h1 h2 h3 h4 A _ D hD
  -- Step 1: Apply H1 (non-commutative Grothendieck inequality)
  obtain ⟨φ, C, hC, hφ_pos, hbound⟩ := h1 A D
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let p : A →ₚ[ℂ] ℂ :=
    { toLinearMap := φ.toLinearMap
      monotone' := fun a b hab => by
        change φ a ≤ φ b
        rw [← sub_nonneg, ← map_sub]
        obtain ⟨x, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
        rw [hx]
        exact Complex.nonneg_iff.mpr ⟨(hφ_pos x).1, (hφ_pos x).2.symm⟩ }
  let H := p.GNS
  let π : A →⋆ₐ[ℂ] (H →L[ℂ] H) := p.gnsStarAlgHom
  let ξ : H := (p.toPreGNS 1 : H)
  have hπ_xi : ∀ a : A, π a ξ = (p.toPreGNS a : H) := by
    intro a
    change p.gnsNonUnitalStarAlgHom a (p.toPreGNS 1 : H) = (p.toPreGNS a : H)
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
    simp [PositiveLinearMap.leftMulMapPreGNS]
  have hπ_norm_sq : ∀ a : A, ‖π a ξ‖ ^ 2 = (φ (star a * a)).re := by
    intro a
    rw [hπ_xi a, UniformSpace.Completion.norm_coe]
    have hnn := (hφ_pos a).1
    change Real.sqrt (φ (star a * a)).re ^ 2 = (φ (star a * a)).re
    exact Real.sq_sqrt hnn
  have hπ_star_norm_sq : ∀ a : A, ‖(star (π a)) ξ‖ ^ 2 = (φ (a * star a)).re := by
    intro a
    rw [← map_star π, hπ_norm_sq (star a), star_star]
  have hbound_gns : ∀ a b : A, ‖D a b‖ ≤
      C * Real.sqrt (‖π a ξ‖ ^ 2 + ‖(star (π a)) ξ‖ ^ 2) *
        Real.sqrt (‖π b ξ‖ ^ 2 + ‖(star (π b)) ξ‖ ^ 2) := by
    intro a b
    rw [hπ_norm_sq a, hπ_star_norm_sq a, hπ_norm_sq b, hπ_star_norm_sq b]
    exact hbound a b
  -- Step 2: Extend D to the concrete von Neumann algebra M = (π.range)'' via H2
  let M : VonNeumannAlgebra H :=
    { toStarSubalgebra :=
        StarSubalgebra.centralizer ℂ (Set.centralizer (π.range : Set (H →L[ℂ] H)))
      centralizer_centralizer' := by
        simp [StarSubalgebra.coe_centralizer] }
  obtain ⟨D_M, hD_M_ext, hD_M_deriv, hD_M_bound⟩ :=
    extend_deriv_to_vna h2 π ξ D hD C hC hbound_gns
  -- Step 3: Show ξ is cyclic for M and apply H3
  have hcyclic : Dense (Set.range fun x : M.toStarSubalgebra => (x : H →L[ℂ] H) ξ) := by
    have hsub : Set.range ((↑) : p.PreGNS → H) ⊆
        Set.range (fun x : M.toStarSubalgebra => (x : H →L[ℂ] H) ξ) := by
      rintro _ ⟨a, rfl⟩
      refine ⟨⟨π (p.ofPreGNS a), mem_doubleCommutant_of_mem_range π (p.ofPreGNS a)⟩, ?_⟩
      change π (p.ofPreGNS a) ξ = (a : H)
      rw [hπ_xi]
      simp
    exact UniformSpace.Completion.denseRange_coe.mono hsub
  obtain ⟨z, v, τ, pn, cn, ⟨hz_idem, hz_sa, hz_cent⟩, hv_iso, hv_orth,
    hτ_pos, hτ_tr, hpn, hpn_mono, hpn_tend, hcn⟩ := h3 H M ξ hcyclic
  -- Step 4: Properly infinite summand (1 - z) M
  let q : M.toStarSubalgebra := 1 - z
  have hq_idem : q * q = q := by
    dsimp [q]
    calc (1 - z) * (1 - z) = 1 - z - z + z * z := by noncomm_ring
      _ = 1 - z := by rw [hz_idem]; abel
  have hq_sa : star q = q := by simp [q, hz_sa]
  have hq_cent : ∀ x : M.toStarSubalgebra, q * x = x * q := by
    intro x; dsimp [q]
    calc (1 - z) * x = x - z * x := by noncomm_ring
      _ = x - x * z := by rw [hz_cent x]
      _ = x * (1 - z) := by noncomm_ring
  obtain ⟨ω_inf, hω_inf⟩ :=
    inner_of_properly_infinite M D_M hD_M_deriv q hq_idem hq_sa hq_cent v hv_iso hv_orth
  -- Step 5: Finite summand z M via H4
  obtain ⟨ω_fin, hω_fin⟩ :=
    inner_of_tracial_cutdowns h4 M ξ D_M hD_M_deriv C hC hD_M_bound
      z hz_idem hz_sa hz_cent τ hτ_pos hτ_tr pn hpn hpn_mono hpn_tend cn hcn
  -- Step 6: Combine ω_fin and ω_inf on M, then pull back along π to A
  let π_clm : A →L[ℂ] M.toStarSubalgebra :=
    LinearMap.mkContinuous
      { toFun := fun a => ⟨π a, mem_doubleCommutant_of_mem_range π a⟩
        map_add' := fun a b => by ext; simp [map_add]
        map_smul' := fun c a => by ext; simp [map_smul] }
      1
      fun a => by
        rw [one_mul]
        exact gnsStarAlgHom_norm_le p a
  let ω_M : StrongDual ℂ M.toStarSubalgebra :=
    LinearMap.mkContinuous
      { toFun := fun x => ω_fin (z * x) + ω_inf (q * x)
        map_add' := fun x y => by simp [mul_add, map_add]; ring
        map_smul' := fun c x => by simp [mul_smul_comm, map_smul]; ring }
      (‖ω_fin‖ * ‖z‖ + ‖ω_inf‖ * ‖q‖)
      fun x => by
        calc ‖ω_fin (z * x) + ω_inf (q * x)‖
            ≤ ‖ω_fin (z * x)‖ + ‖ω_inf (q * x)‖ := norm_add_le _ _
          _ ≤ ‖ω_fin‖ * ‖z * x‖ + ‖ω_inf‖ * ‖q * x‖ := add_le_add
              (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ ‖ω_fin‖ * (‖z‖ * ‖x‖) + ‖ω_inf‖ * (‖q‖ * ‖x‖) := by
              gcongr <;> exact norm_mul_le _ _
          _ = (‖ω_fin‖ * ‖z‖ + ‖ω_inf‖ * ‖q‖) * ‖x‖ := by ring
  refine ⟨ω_M.comp π_clm, fun a b => ?_⟩
  let xa : M.toStarSubalgebra := ⟨π a, mem_doubleCommutant_of_mem_range π a⟩
  let xb : M.toStarSubalgebra := ⟨π b, mem_doubleCommutant_of_mem_range π b⟩
  have hmul_ab : π_clm (a * b) = xa * xb := by ext; simp [π_clm, xa, xb, map_mul]
  have hmul_ba : π_clm (b * a) = xb * xa := by ext; simp [π_clm, xa, xb, map_mul]
  calc D a b = D_M xa xb := (hD_M_ext a b).symm
    _ = D_M (z * xa) (z * xb) + D_M (q * xa) (q * xb) :=
        deriv_split_central_proj D_M hD_M_deriv z hz_idem hz_cent xa xb
    _ = (ω_fin (z * (xb * xa)) - ω_fin (z * (xa * xb))) +
          (ω_inf (q * (xb * xa)) - ω_inf (q * (xa * xb))) := by
        rw [hω_fin xa xb, hω_inf xa xb]
    _ = ω_M (xb * xa) - ω_M (xa * xb) := by
        change _ = (ω_fin (z * (xb * xa)) + ω_inf (q * (xb * xa))) -
          (ω_fin (z * (xa * xb)) + ω_inf (q * (xa * xb)))
        ring
    _ = (ω_M.comp π_clm) (b * a) - (ω_M.comp π_clm) (a * b) := by
        simp only [ContinuousLinearMap.comp_apply, hmul_ba, hmul_ab]

end OMA.R_mo_223592_R1_H3_R1
