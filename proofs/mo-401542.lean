import OMAStatements.S_mo_401542

open OMA.S_mo_401542

namespace OMA.P_mo_401542

/-! ### General algebra helpers -/

lemma mul_add_left {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (x y z : A) :
    𝒜.mul (x + y) z = 𝒜.mul x z + 𝒜.mul y z := by
  rw [map_add, LinearMap.add_apply]

lemma mul_add_right {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (x y z : A) :
    𝒜.mul x (y + z) = 𝒜.mul x y + 𝒜.mul x z :=
  map_add (𝒜.mul x) y z

lemma mul_sub_left {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (x y z : A) :
    𝒜.mul (x - y) z = 𝒜.mul x z - 𝒜.mul y z := by
  rw [map_sub, LinearMap.sub_apply]

lemma mul_sub_right {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (x y z : A) :
    𝒜.mul x (y - z) = 𝒜.mul x y - 𝒜.mul x z :=
  map_sub (𝒜.mul x) y z

lemma mul_neg_left {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (x y : A) :
    𝒜.mul (-x) y = -𝒜.mul x y := by
  rw [map_neg, LinearMap.neg_apply]

lemma mul_neg_right {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (x y : A) :
    𝒜.mul x (-y) = -𝒜.mul x y :=
  map_neg (𝒜.mul x) y

lemma mul_smul_left {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (r : ℝ) (x y : A) :
    𝒜.mul (r • x) y = r • 𝒜.mul x y := by
  rw [map_smul, LinearMap.smul_apply]

lemma mul_smul_right {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (r : ℝ) (x y : A) :
    𝒜.mul x (r • y) = r • 𝒜.mul x y :=
  map_smul (𝒜.mul x) r y

lemma mul_zero_left {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (y : A) :
    𝒜.mul 0 y = 0 := by
  rw [map_zero, LinearMap.zero_apply]

lemma mul_zero_right {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (x : A) :
    𝒜.mul x 0 = 0 :=
  map_zero (𝒜.mul x)

lemma realAlgIso_of_symm {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {𝒜 : RealAlg A} {ℬ : RealAlg B}
    (g : B ≃ₗ[ℝ] A) (hg : ∀ x y : B, g (ℬ.mul x y) = 𝒜.mul (g x) (g y)) :
    RealAlgIso 𝒜 ℬ := by
  refine ⟨g.symm, fun x y => ?_⟩
  apply g.injective
  rw [g.apply_symm_apply, hg, g.apply_symm_apply, g.apply_symm_apply]

lemma realAlgIso_symm {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {𝒜 : RealAlg A} {ℬ : RealAlg B}
    (h : RealAlgIso 𝒜 ℬ) : RealAlgIso ℬ 𝒜 := by
  rcases h with ⟨f, hf⟩
  exact realAlgIso_of_symm f hf

lemma isAlternative_of_iso {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {𝒜 : RealAlg A} {ℬ : RealAlg B}
    (h : RealAlgIso 𝒜 ℬ) (halt : IsAlternative ℬ) : IsAlternative 𝒜 := by
  rcases h with ⟨f, hf⟩
  constructor
  · intro x y
    apply f.injective
    rw [hf, hf, hf, hf]
    exact halt.1 (f x) (f y)
  · intro x y
    apply f.injective
    rw [hf, hf, hf, hf]
    exact halt.2 (f x) (f y)

lemma hasUnit_of_iso {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {𝒜 : RealAlg A} {ℬ : RealAlg B}
    (f : A ≃ₗ[ℝ] B) (hf : ∀ x y : A, f (𝒜.mul x y) = ℬ.mul (f x) (f y))
    {e : B} (he : HasUnit ℬ e) : HasUnit 𝒜 (f.symm e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply he.1
    have h1 := congrArg f h0
    rw [f.apply_symm_apply, map_zero] at h1
    exact h1
  · intro x
    apply f.injective
    rw [hf, f.apply_symm_apply]
    exact he.2.1 (f x)
  · intro x
    apply f.injective
    rw [hf, f.apply_symm_apply]
    exact he.2.2 (f x)

/-! ### Norm and division helpers for Cayley-Dickson algebras -/

lemma normSqR_nonneg (x : ℝ) : 0 ≤ normSqR x := sq_nonneg x

lemma normSqR_zero : normSqR 0 = 0 := by simp [normSqR]

lemma normSqR_eq_zero {x : ℝ} (h : normSqR x = 0) : x = 0 := sq_eq_zero_iff.mp h

lemma cdNormSq_nonneg {A : Type*} {N : A → ℝ} (hN : ∀ x, 0 ≤ N x) (p : A × A) :
    0 ≤ cdNormSq N p :=
  add_nonneg (hN p.1) (hN p.2)

lemma cdNormSq_zero {A : Type*} [Zero A] {N : A → ℝ} (h0 : N 0 = 0) :
    cdNormSq N (0 : A × A) = 0 := by
  simp [cdNormSq, h0]

lemma cdNormSq_eq_zero {A : Type*} [Zero A] {N : A → ℝ}
    (hnonneg : ∀ x, 0 ≤ N x) (heq0 : ∀ x, N x = 0 → x = 0)
    {p : A × A} (hp : cdNormSq N p = 0) : p = 0 := by
  have h1 : 0 ≤ N p.1 := hnonneg p.1
  have h2 : 0 ≤ N p.2 := hnonneg p.2
  have hsum : N p.1 + N p.2 = 0 := hp
  have hp1 : N p.1 = 0 := by linarith
  have hp2 : N p.2 = 0 := by linarith
  exact Prod.ext (heq0 p.1 hp1) (heq0 p.2 hp2)

lemma isDivision_of_normSq {A : Type*} [AddCommGroup A] [Module ℝ A]
    (𝒜 : RealAlg A) (N : A → ℝ) (h0 : N 0 = 0)
    (heq0 : ∀ x, N x = 0 → x = 0)
    (hmul : ∀ x y, N (𝒜.mul x y) = N x * N y) : IsDivision 𝒜 := by
  intro x y hxy
  have h : N x * N y = 0 := by
    rw [← hmul x y, hxy, h0]
  rcases mul_eq_zero.mp h with hx | hy
  · exact Or.inl (heq0 x hx)
  · exact Or.inr (heq0 y hy)

lemma cdDouble_hasUnit {A : Type*} [AddCommGroup A] [Module ℝ A]
    (𝒜 : RealAlg A) (conj : A →ₗ[ℝ] A) {e : A}
    (he : HasUnit 𝒜 e) (hce : conj e = e) :
    HasUnit (cdDouble 𝒜 conj) (e, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact he.1 (congrArg Prod.fst h)
  · intro ⟨a, b⟩
    apply Prod.ext
    · change 𝒜.mul e a - 𝒜.mul (conj b) 0 = a
      rw [mul_zero_right, sub_zero, he.2.1 a]
    · change 𝒜.mul b e + 𝒜.mul 0 (conj a) = b
      rw [mul_zero_left, add_zero, he.2.2 b]
  · intro ⟨a, b⟩
    apply Prod.ext
    · change 𝒜.mul a e - 𝒜.mul (conj 0) b = a
      rw [map_zero, mul_zero_left, sub_zero, he.2.2 a]
    · change 𝒜.mul 0 a + 𝒜.mul b (conj e) = b
      rw [mul_zero_left, zero_add, hce, he.2.2 b]

/-! ### Part 1: Cayley-Dickson tower and sedenion wall -/

lemma part1_R :
    HasUnit algR 1 ∧ IsDivision algR ∧ IsCommutative algR ∧ IsAssociative algR ∧
      IsAlternative algR ∧ (∀ x y, normSqR (algR.mul x y) = normSqR x * normSqR y) := by
  refine ⟨⟨one_ne_zero, fun x => ?_, fun x => ?_⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · change 1 * x = x; ring
  · change x * 1 = x; ring
  · intro x y h; exact mul_eq_zero.mp h
  · intro x y; change x * y = y * x; ring
  · intro x y z; change (x * y) * z = x * (y * z); ring
  · intro x y; change (x * x) * y = x * (x * y); ring
  · intro x y; change (x * y) * y = x * (y * y); ring
  · intro x y; simp [algR, normSqR]; ring

lemma normSqC_nonneg (x : ℝ × ℝ) : 0 ≤ normSqC x := cdNormSq_nonneg normSqR_nonneg x

lemma normSqC_zero : normSqC 0 = 0 := cdNormSq_zero normSqR_zero

lemma normSqC_eq_zero {x : ℝ × ℝ} (h : normSqC x = 0) : x = 0 :=
  cdNormSq_eq_zero normSqR_nonneg (fun _ => normSqR_eq_zero) h

lemma algC_mul_val (a1 a2 b1 b2 : ℝ) :
    algC.mul (a1, a2) (b1, b2) = (a1 * b1 - a2 * b2, a1 * b2 + a2 * b1) := by
  apply Prod.ext <;> simp [algC, cdDouble, algR, conjR] <;> ring

lemma normSqC_mul (x y : ℝ × ℝ) : normSqC (algC.mul x y) = normSqC x * normSqC y := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  rw [algC_mul_val]
  simp [normSqC, cdNormSq, normSqR]
  ring

lemma part1_C :
    HasUnit algC (1, 0) ∧ IsDivision algC ∧ IsCommutative algC ∧ IsAssociative algC ∧
      IsAlternative algC ∧ (∀ x y, normSqC (algC.mul x y) = normSqC x * normSqC y) := by
  have hu : HasUnit algC (1, 0) :=
    cdDouble_hasUnit algR conjR part1_R.1 (by simp [conjR])
  have hd : IsDivision algC :=
    isDivision_of_normSq algC normSqC normSqC_zero (fun _ => normSqC_eq_zero) normSqC_mul
  refine ⟨hu, hd, ?_, ?_, ⟨?_, ?_⟩, normSqC_mul⟩
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩
    simp only [algC_mul_val]; apply Prod.ext <;> ring
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
    simp only [algC_mul_val]; apply Prod.ext <;> ring
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩
    simp only [algC_mul_val]; apply Prod.ext <;> ring
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩
    simp only [algC_mul_val]; apply Prod.ext <;> ring

lemma normSqH_nonneg (x : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ normSqH x :=
  cdNormSq_nonneg normSqC_nonneg x

lemma normSqH_zero : normSqH 0 = 0 := cdNormSq_zero normSqC_zero

lemma normSqH_eq_zero {x : (ℝ × ℝ) × (ℝ × ℝ)} (h : normSqH x = 0) : x = 0 :=
  cdNormSq_eq_zero normSqC_nonneg (fun _ => normSqC_eq_zero) h

lemma algH_mul_val (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) :
    algH.mul ((a1, a2), (a3, a4)) ((b1, b2), (b3, b4)) =
      ((a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4,
        a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3),
       (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2,
        a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1)) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp [algH, cdDouble, conjC, cdConj, conjR, algC_mul_val] <;> ring

lemma normSqH_mul (x y : (ℝ × ℝ) × (ℝ × ℝ)) :
    normSqH (algH.mul x y) = normSqH x * normSqH y := by
  rcases x with ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
  rcases y with ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩
  rw [algH_mul_val]
  simp [normSqH, normSqC, cdNormSq, normSqR]
  ring

lemma part1_H :
    HasUnit algH ((1, 0), (0, 0)) ∧ IsDivision algH ∧ ¬ IsCommutative algH ∧
      IsAssociative algH ∧ IsAlternative algH ∧
      (∀ x y, normSqH (algH.mul x y) = normSqH x * normSqH y) := by
  have hu : HasUnit algH ((1, 0), (0, 0)) :=
    cdDouble_hasUnit algC conjC part1_C.1 (by simp [conjC, cdConj, conjR])
  have hd : IsDivision algH :=
    isDivision_of_normSq algH normSqH normSqH_zero (fun _ => normSqH_eq_zero) normSqH_mul
  have hnc : ¬ IsCommutative algH := by
    intro h
    have h1 := h ((0, 1), (0, 0)) ((0, 0), (1, 0))
    rw [algH_mul_val, algH_mul_val] at h1
    simp at h1
    norm_num at h1
  have hass : IsAssociative algH := by
    intro ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ ⟨⟨z1, z2⟩, ⟨z3, z4⟩⟩
    simp only [algH_mul_val]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ring
  have halt : IsAlternative algH := by
    constructor
    · intro x y; exact hass x x y
    · intro x y; exact hass x y y
  exact ⟨hu, hd, hnc, hass, halt, normSqH_mul⟩

lemma normSqO_nonneg (x : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) : 0 ≤ normSqO x :=
  cdNormSq_nonneg normSqH_nonneg x

lemma normSqO_zero : normSqO 0 = 0 := cdNormSq_zero normSqH_zero

lemma normSqO_eq_zero {x : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))} (h : normSqO x = 0) :
    x = 0 :=
  cdNormSq_eq_zero normSqH_nonneg (fun _ => normSqH_eq_zero) h

lemma conjH_val (a1 a2 a3 a4 : ℝ) :
    conjH ((a1, a2), (a3, a4)) = ((a1, -a2), (-a3, -a4)) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [conjH, conjC, cdConj, conjR]

lemma conjH_val' (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    conjH p = ((p.1.1, -p.1.2), (-p.2.1, -p.2.2)) := by
  rcases p with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  exact conjH_val a1 a2 a3 a4

lemma algH_mul_val' (p q : (ℝ × ℝ) × (ℝ × ℝ)) :
    algH.mul p q =
      ((p.1.1 * q.1.1 - p.1.2 * q.1.2 - p.2.1 * q.2.1 - p.2.2 * q.2.2,
        p.1.1 * q.1.2 + p.1.2 * q.1.1 + p.2.1 * q.2.2 - p.2.2 * q.2.1),
       (p.1.1 * q.2.1 - p.1.2 * q.2.2 + p.2.1 * q.1.1 + p.2.2 * q.1.2,
        p.1.1 * q.2.2 + p.1.2 * q.2.1 - p.2.1 * q.1.2 + p.2.2 * q.1.1)) := by
  rcases p with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  rcases q with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  exact algH_mul_val a1 a2 a3 a4 b1 b2 b3 b4

lemma algO_mul_cd (x1 x2 y1 y2 : (ℝ × ℝ) × (ℝ × ℝ)) :
    algO.mul (x1, x2) (y1, y2) =
      (algH.mul x1 y1 - algH.mul (conjH y2) x2, algH.mul y2 x1 + algH.mul x2 (conjH y1)) := by
  apply Prod.ext <;> simp [algO, cdDouble]

lemma algO_mul_cd' (x y : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :
    algO.mul x y =
      (algH.mul x.1 y.1 - algH.mul (conjH y.2) x.2, algH.mul y.2 x.1 + algH.mul x.2 (conjH y.1)) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  exact algO_mul_cd x1 x2 y1 y2

lemma normSqO_mul (x y : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :
    normSqO (algO.mul x y) = normSqO x * normSqO y := by
  rcases x with ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩
  rcases y with ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩
  simp [algO_mul_cd', conjH_val', algH_mul_val',
    normSqO, normSqH, normSqC, normSqR, cdNormSq]
  ring

lemma part1_O :
    HasUnit algO (((1, 0), (0, 0)), ((0, 0), (0, 0))) ∧ IsDivision algO ∧
      ¬ IsAssociative algO ∧ IsAlternative algO ∧
      (∀ x y, normSqO (algO.mul x y) = normSqO x * normSqO y) := by
  have hu : HasUnit algO (((1, 0), (0, 0)), ((0, 0), (0, 0))) :=
    cdDouble_hasUnit algH conjH part1_H.1 (by simp [conjH, conjC, cdConj, conjR])
  have hd : IsDivision algO :=
    isDivision_of_normSq algO normSqO normSqO_zero (fun _ => normSqO_eq_zero) normSqO_mul
  have hna : ¬ IsAssociative algO := by
    intro h
    have h1 := h
      (((0, 1), (0, 0)), ((0, 0), (0, 0)))
      (((0, 0), (1, 0)), ((0, 0), (0, 0)))
      (((0, 0), (0, 0)), ((1, 0), (0, 0)))
    simp [algO_mul_cd', conjH_val', algH_mul_val'] at h1
    norm_num at h1
  have halt : IsAlternative algO := by
    constructor
    · intro ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩
            ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩
      simp [algO_mul_cd', conjH_val', algH_mul_val']
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> ring
    · intro ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩
            ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩
      simp [algO_mul_cd', conjH_val', algH_mul_val']
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> ring
  exact ⟨hu, hd, hna, halt, normSqO_mul⟩

lemma conjO_val (x1 x2 : (ℝ × ℝ) × (ℝ × ℝ)) :
    conjO (x1, x2) = (conjH x1, -x2) := by
  apply Prod.ext <;> simp [conjO, cdConj]

lemma algS_mul_cd (x1 x2 y1 y2 : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :
    algS.mul (x1, x2) (y1, y2) =
      (algO.mul x1 y1 - algO.mul (conjO y2) x2, algO.mul y2 x1 + algO.mul x2 (conjO y1)) := by
  apply Prod.ext <;> simp [algS, cdDouble]

lemma part1_S : ¬ IsDivision algS := by
  intro h
  let x : (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) ×
          (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    ((((0, 1), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (1, 0)), ((0, 0), (0, 0))))
  let y : (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) ×
          (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    ((((0, 0), (0, 0)), ((1, 0), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, -1))))
  have hxy : algS.mul x y = 0 := by
    dsimp [x, y]
    simp only [algS_mul_cd, conjO_val, algO_mul_cd, conjH_val', algH_mul_val']
    refine Prod.ext
      (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
                (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)))
      (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
                (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) <;>
      simp
  rcases h x y hxy with hx0 | hy0
  · simp [x, Prod.ext_iff] at hx0
  · simp [y, Prod.ext_iff] at hy0

/-! ### Part 2: Complete classification of 2D unital real division algebras -/

lemma iso_algC_of_imag {A : Type*} [AddCommGroup A] [Module ℝ A]
    (𝒜 : RealAlg A) (e j : A) (he : HasUnit 𝒜 e) (hj : 𝒜.mul j j = -e)
    (hbasis : ∀ x : A, ∃! p : ℝ × ℝ, x = p.1 • e + p.2 • j) :
    RealAlgIso 𝒜 algC := by
  let gFun : (ℝ × ℝ) → A := fun p => p.1 • e + p.2 • j
  have hsurj : ∀ x : A, ∃ p : ℝ × ℝ, gFun p = x := by
    intro x
    rcases hbasis x with ⟨p, hp, _⟩
    exact ⟨p, hp.symm⟩
  have hinj : Function.Injective gFun := by
    intro p1 p2 hp
    have h1 := (hbasis (gFun p1)).unique rfl hp
    exact h1
  let g : (ℝ × ℝ) ≃ₗ[ℝ] A :=
    { toFun := gFun
      invFun := fun x => Classical.choose (hsurj x)
      left_inv := fun p => hinj (Classical.choose_spec (hsurj (gFun p)))
      right_inv := fun x => Classical.choose_spec (hsurj x)
      map_add' := fun p1 p2 => by
        dsimp [gFun]
        rw [add_smul, add_smul]
        abel
      map_smul' := fun r p => by
        dsimp [gFun]
        simp only [smul_add, smul_smul] }
  have halgC (p q : ℝ × ℝ) :
      algC.mul p q = (q.1 * p.1 - q.2 * p.2, q.2 * p.1 + q.1 * p.2) := by
    apply Prod.ext <;> simp [algC, cdDouble, algR, conjR] <;> ring
  refine realAlgIso_of_symm g fun p q => ?_
  dsimp [g, gFun]
  rw [halgC]
  rw [mul_add_left, mul_add_right, mul_add_right]
  simp only [mul_smul_left, mul_smul_right, he.2.1, he.2.2, hj, smul_neg, smul_smul]
  rw [sub_smul, add_smul]
  abel

lemma part2_hopf_2d :
    ∀ (A : Type) [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e v : A),
      HasUnit 𝒜 e → IsDivision 𝒜 →
      (∀ x : A, ∃! p : ℝ × ℝ, x = p.1 • e + p.2 • v) →
      RealAlgIso 𝒜 algC := by
  intro A _ _ 𝒜 e v he hdiv hbasis
  have hlind : ∀ p1 p2 : ℝ × ℝ, p1.1 • e + p1.2 • v = p2.1 • e + p2.2 • v → p1 = p2 := by
    intro p1 p2 h
    exact (hbasis (p1.1 • e + p1.2 • v)).unique rfl h
  rcases (hbasis (𝒜.mul v v)).exists with ⟨⟨a, b⟩, hv2⟩
  let w : A := v - (b / 2) • e
  have hw2 : 𝒜.mul w w = (a + b ^ 2 / 4) • e := by
    dsimp [w]
    dsimp at hv2
    rw [mul_sub_left, mul_sub_right, mul_sub_right, hv2]
    simp only [mul_smul_left, mul_smul_right, he.2.1, he.2.2, smul_smul]
    rw [add_smul]
    have hsub : (b / 2) • v + (b / 2) • v = b • v := by
      rw [← add_smul]
      congr 1
      ring
    have hcoeff : (b / 2 * (b / 2)) • e = (b ^ 2 / 4) • e := by
      congr 1
      ring
    rw [hcoeff]
    have : (a • e + b • v - (b / 2) • v) - ((b / 2) • v - (b ^ 2 / 4) • e) =
        (a + b ^ 2 / 4) • e := by
      rw [add_smul]
      calc (a • e + b • v - (b / 2) • v) - ((b / 2) • v - (b ^ 2 / 4) • e)
          = a • e + (b ^ 2 / 4) • e + (b • v - ((b / 2) • v + (b / 2) • v)) := by abel
        _ = a • e + (b ^ 2 / 4) • e + (b • v - b • v) := by rw [hsub]
        _ = a • e + (b ^ 2 / 4) • e := by rw [sub_self, add_zero]
    exact this.trans (add_smul a (b ^ 2 / 4) e)
  let d : ℝ := a + b ^ 2 / 4
  have hd : d < 0 := by
    by_contra hnot
    have hd0 : 0 ≤ d := le_of_not_gt hnot
    let c : ℝ := Real.sqrt d
    have hc2 : c ^ 2 = d := Real.sq_sqrt hd0
    have hprod : 𝒜.mul (w - c • e) (w + c • e) = 0 := by
      rw [mul_sub_left, mul_add_right, mul_add_right, hw2]
      simp only [mul_smul_left, mul_smul_right, he.2.1, he.2.2, smul_smul]
      have hcc : (c * c) • e = d • e := by
        congr 1
        linarith [sq c]
      rw [hcc]
      abel
    rcases hdiv _ _ hprod with h0 | h0
    · have hw0 : (-b / 2 - c) • e + (1 : ℝ) • v = (0 : ℝ) • e + (0 : ℝ) • v := by
        have : (-b / 2 - c) • e + (1 : ℝ) • v = w - c • e := by
          dsimp [w]
          rw [one_smul, sub_smul, neg_div, neg_smul]
          abel
        rw [this, h0, zero_smul, zero_smul, add_zero]
      have hp := hlind (-b / 2 - c, 1) (0, 0) hw0
      have h10 : (1 : ℝ) = 0 := congrArg Prod.snd hp
      norm_num at h10
    · have hw0 : (-b / 2 + c) • e + (1 : ℝ) • v = (0 : ℝ) • e + (0 : ℝ) • v := by
        have : (-b / 2 + c) • e + (1 : ℝ) • v = w + c • e := by
          dsimp [w]
          rw [one_smul, add_smul, neg_div, neg_smul]
          abel
        rw [this, h0, zero_smul, zero_smul, add_zero]
      have hp := hlind (-b / 2 + c, 1) (0, 0) hw0
      have h10 : (1 : ℝ) = 0 := congrArg Prod.snd hp
      norm_num at h10
  let k : ℝ := Real.sqrt (-d)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hd)
  have hk_ne : k ≠ 0 := ne_of_gt hk_pos
  have hk2 : k ^ 2 = -d := Real.sq_sqrt (le_of_lt (neg_pos.mpr hd))
  let j : A := k⁻¹ • w
  have hj2 : 𝒜.mul j j = -e := by
    dsimp [j]
    rw [mul_smul_left, mul_smul_right, hw2, smul_smul, smul_smul]
    have hcoeff : k⁻¹ * k⁻¹ * d = -1 := by
      have : d = -k ^ 2 := by linarith
      rw [this]
      field_simp [hk_ne]
    change (k⁻¹ * k⁻¹ * d) • e = -e
    rw [hcoeff, neg_one_smul]
  refine iso_algC_of_imag 𝒜 e j he hj2 fun x => ?_
  rcases hbasis x with ⟨⟨r, s⟩, hx, _⟩
  refine ⟨(r + s * (b / 2), s * k), ?_, ?_⟩
  · dsimp [j, w] at hx ⊢
    rw [hx]
    simp only [smul_sub, add_smul, smul_smul]
    have h1 : s * k * k⁻¹ = s := by field_simp [hk_ne]
    have h2 : s * k * (k⁻¹ * (b / 2)) = s * (b / 2) := by field_simp [hk_ne]
    rw [h1, h2]
    abel
  · rintro ⟨r', s'⟩ hx'
    dsimp at hx' ⊢
    have hx'' : r • e + s • v = (r' - s' * k⁻¹ * (b / 2)) • e + (s' * k⁻¹) • v := by
      rw [← hx, hx']
      dsimp [j, w]
      simp only [smul_sub, sub_smul, smul_smul]
      have h1 : s' * (k⁻¹ * (b / 2)) = s' * k⁻¹ * (b / 2) := by ring
      rw [h1]
      abel
    have hp := hlind (r, s) (r' - s' * k⁻¹ * (b / 2), s' * k⁻¹) hx''
    have hs : s = s' * k⁻¹ := congrArg Prod.snd hp
    have hr : r = r' - s' * k⁻¹ * (b / 2) := congrArg Prod.fst hp
    apply Prod.ext
    · rw [hr, ← hs]
      ring
    · rw [hs]
      field_simp [hk_ne]

/-! ### Part 3: Sharpness of unitality in dimension 2 -/

lemma part3_algCConj :
    IsDivision algCConj ∧ IsCommutative algCConj ∧
      (∀ x y, normSqC (algCConj.mul x y) = normSqC x * normSqC y) ∧
      (∀ e, ¬ HasUnit algCConj e) ∧ ¬ RealAlgIso algCConj algC := by
  have hnorm : ∀ x y, normSqC (algCConj.mul x y) = normSqC x * normSqC y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    simp [algCConj, normSqC, cdNormSq, normSqR]
    ring
  have hdiv : IsDivision algCConj :=
    isDivision_of_normSq algCConj normSqC normSqC_zero (fun _ => normSqC_eq_zero) hnorm
  have hcomm : IsCommutative algCConj := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    apply Prod.ext <;> simp [algCConj] <;> ring
  have hnounit : ∀ e, ¬ HasUnit algCConj e := by
    intro ⟨e1, e2⟩ ⟨_, hl, _⟩
    have h1 := hl (1, 0)
    have h2 := hl (0, 1)
    simp [algCConj, Prod.ext_iff] at h1 h2
    linarith
  have hniso : ¬ RealAlgIso algCConj algC := by
    intro ⟨f, hf⟩
    exact hnounit (f.symm (1, 0)) (hasUnit_of_iso f hf part1_C.1)
  exact ⟨hdiv, hcomm, hnorm, hnounit, hniso⟩

/-! ### Part 4: Darpo / Benkart-Osborn deformed quaternions -/

lemma algHDeform_mul_val (lam a u1 u2 u3 b v1 v2 v3 : ℝ) :
    (algHDeform lam).mul (a, u1, u2, u3) (b, v1, v2, v3) =
      (a * b - (u1 * v1 + u2 * v2 + u3 * v3),
       a * v1 + b * u1 + lam * (u2 * v3 - u3 * v2),
       a * v2 + b * u2 + lam * (u3 * v1 - u1 * v3),
       a * v3 + b * u3 + lam * (u1 * v2 - u2 * v1)) :=
  rfl

lemma part4_props :
    ∀ lam : ℝ, lam ≠ 0 →
      HasUnit (algHDeform lam) (1, 0, 0, 0) ∧
      IsDivision (algHDeform lam) ∧
      IsQuadratic (algHDeform lam) (1, 0, 0, 0) ∧
      IsFlexible (algHDeform lam) := by
  intro lam hlam
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    have h0 : (1 : ℝ) = 0 := congrArg Prod.fst h
    norm_num at h0
  · intro ⟨a, u1, u2, u3⟩
    rw [algHDeform_mul_val]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
  · intro ⟨a, u1, u2, u3⟩
    rw [algHDeform_mul_val]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
  · intro ⟨a, u1, u2, u3⟩ ⟨b, v1, v2, v3⟩ hxy
    rw [algHDeform_mul_val] at hxy
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hxy
    rcases hxy with ⟨h0, h1, h2, h3⟩
    have hsum1 : b * (a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) = 0 := by
      calc b * (a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2)
          = u1 * (a * v1 + b * u1 + lam * (u2 * v3 - u3 * v2)) +
            u2 * (a * v2 + b * u2 + lam * (u3 * v1 - u1 * v3)) +
            u3 * (a * v3 + b * u3 + lam * (u1 * v2 - u2 * v1)) +
            a * (a * b - (u1 * v1 + u2 * v2 + u3 * v3)) := by ring
        _ = 0 := by rw [h0, h1, h2, h3]; ring
    have hsum2 : a * (b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) = 0 := by
      calc a * (b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2)
          = v1 * (a * v1 + b * u1 + lam * (u2 * v3 - u3 * v2)) +
            v2 * (a * v2 + b * u2 + lam * (u3 * v1 - u1 * v3)) +
            v3 * (a * v3 + b * u3 + lam * (u1 * v2 - u2 * v1)) +
            b * (a * b - (u1 * v1 + u2 * v2 + u3 * v3)) := by ring
        _ = 0 := by rw [h0, h1, h2, h3]; ring
    by_cases hx : a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 0
    · left
      have ha : a = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2, sq_nonneg u3]
      have hu1 : u1 = 0 := by nlinarith [sq_nonneg a, sq_nonneg u2, sq_nonneg u3]
      have hu2 : u2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg u1, sq_nonneg u3]
      have hu3 : u3 = 0 := by nlinarith [sq_nonneg a, sq_nonneg u1, sq_nonneg u2]
      subst ha; subst hu1; subst hu2; subst hu3; rfl
    · by_cases hy : b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 0
      · right
        have hb : b = 0 := by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
        have hv1 : v1 = 0 := by nlinarith [sq_nonneg b, sq_nonneg v2, sq_nonneg v3]
        have hv2 : v2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg v1, sq_nonneg v3]
        have hv3 : v3 = 0 := by nlinarith [sq_nonneg b, sq_nonneg v1, sq_nonneg v2]
        subst hb; subst hv1; subst hv2; subst hv3; rfl
      · have hb : b = 0 := (mul_eq_zero.mp hsum1).resolve_right hx
        have ha : a = 0 := (mul_eq_zero.mp hsum2).resolve_right hy
        rw [ha, hb] at h0 h1 h2 h3
        have hc1 : u2 * v3 - u3 * v2 = 0 := by
          have : lam * (u2 * v3 - u3 * v2) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hlam
        have hc2 : u3 * v1 - u1 * v3 = 0 := by
          have : lam * (u3 * v1 - u1 * v3) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hlam
        have hc3 : u1 * v2 - u2 * v1 = 0 := by
          have : lam * (u1 * v2 - u2 * v1) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hlam
        have hdot : u1 * v1 + u2 * v2 + u3 * v3 = 0 := by linarith
        have hlag : (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) = 0 := by
          calc (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2)
              = (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 + (u2 * v3 - u3 * v2) ^ 2 +
                (u3 * v1 - u1 * v3) ^ 2 + (u1 * v2 - u2 * v1) ^ 2 := by ring
            _ = 0 := by rw [hdot, hc1, hc2, hc3]; ring
        exfalso
        rcases mul_eq_zero.mp hlag with hu0 | hv0
        · apply hx; rw [ha]; linarith
        · apply hy; rw [hb]; linarith
  · intro ⟨a, u1, u2, u3⟩
    refine ⟨2 * a, -(a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2), ?_⟩
    rw [algHDeform_mul_val]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · intro ⟨a, u1, u2, u3⟩ ⟨b, v1, v2, v3⟩
    simp only [algHDeform_mul_val]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

lemma part4_iso_H : RealAlgIso (algHDeform 1) algH := by
  let f : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toFun := fun p => ((p.1, p.2.1), (p.2.2.1, p.2.2.2))
      invFun := fun q => (q.1.1, q.1.2, q.2.1, q.2.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      map_add' := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => rfl
      map_smul' := fun _ ⟨_, _, _, _⟩ => rfl }
  refine ⟨f, fun ⟨a, u1, u2, u3⟩ ⟨b, v1, v2, v3⟩ => ?_⟩
  dsimp [f]
  rw [algHDeform_mul_val, algH_mul_val]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ring

lemma part4_non_alt :
    ∀ lam : ℝ, lam ≠ 1 → lam ≠ -1 →
      ¬ IsAlternative (algHDeform lam) ∧ ¬ RealAlgIso (algHDeform lam) algH := by
  intro lam h1 hm1
  have hna : ¬ IsAlternative (algHDeform lam) := by
    intro halt
    have h := halt.1 (0, 1, 0, 0) (0, 0, 1, 0)
    simp [algHDeform, Prod.ext_iff] at h
    have hsq : lam ^ 2 = 1 := by linarith
    have hfac : (lam - 1) * (lam + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hp | hm
    · exact h1 (sub_eq_zero.mp hp)
    · exact hm1 (eq_neg_of_add_eq_zero_left hm)
  refine ⟨hna, fun hiso => hna (isAlternative_of_iso hiso part1_H.2.2.2.2.1)⟩

lemma part4_non_iso :
    ∀ lam1 lam2 : ℝ, 0 < lam1 → 0 < lam2 → lam1 ≠ lam2 →
      ¬ RealAlgIso (algHDeform lam1) (algHDeform lam2) := by
  intro lam1 lam2 h1 h2 hne ⟨f, hf⟩
  have hunit1 := (part4_props lam1 (ne_of_gt h1)).1
  have hunit2 := (part4_props lam2 (ne_of_gt h2)).1
  have hfe : f (1, 0, 0, 0) = (1, 0, 0, 0) := by
    let y := f.symm (1, 0, 0, 0)
    have hfy : f y = (1, 0, 0, 0) := f.apply_symm_apply (1, 0, 0, 0)
    have hmul : f ((algHDeform lam1).mul (1, 0, 0, 0) y) = (1, 0, 0, 0) := by
      rw [hunit1.2.1 y, hfy]
    rw [hf, hfy, hunit2.2.2 (f (1, 0, 0, 0))] at hmul
    exact hmul
  have himag : ∀ u1 u2 u3 : ℝ,
      (f (0, u1, u2, u3)).1 = 0 ∧
      (f (0, u1, u2, u3)).2.1 ^ 2 + (f (0, u1, u2, u3)).2.2.1 ^ 2 +
        (f (0, u1, u2, u3)).2.2.2 ^ 2 = u1 ^ 2 + u2 ^ 2 + u3 ^ 2 := by
    intro u1 u2 u3
    by_cases hu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 0
    · have hu1 : u1 = 0 := by nlinarith [sq_nonneg u2, sq_nonneg u3]
      have hu2 : u2 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u3]
      have hu3 : u3 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
      rw [hu1, hu2, hu3]
      change (f 0).1 = 0 ∧ (f 0).2.1 ^ 2 + (f 0).2.2.1 ^ 2 + (f 0).2.2.2 ^ 2 = 0 ^ 2 + 0 ^ 2 + 0 ^ 2
      rw [map_zero]
      norm_num
    · have hsq1 : (algHDeform lam1).mul (0, u1, u2, u3) (0, u1, u2, u3) =
          (-(u1 ^ 2 + u2 ^ 2 + u3 ^ 2)) • (1, 0, 0, 0) := by
        rw [algHDeform_mul_val]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hlhs : f ((algHDeform lam1).mul (0, u1, u2, u3) (0, u1, u2, u3)) =
          (-(u1 ^ 2 + u2 ^ 2 + u3 ^ 2), 0, 0, 0) := by
        rw [hsq1, map_smul, hfe]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
      rw [hf] at hlhs
      set v := f (0, u1, u2, u3)
      have hv_eq : (v.1 ^ 2 - (v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2),
          2 * v.1 * v.2.1, 2 * v.1 * v.2.2.1, 2 * v.1 * v.2.2.2) =
          (-(u1 ^ 2 + u2 ^ 2 + u3 ^ 2), 0, 0, 0) := by
        rw [← hlhs, algHDeform_mul_val]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
      simp [Prod.ext_iff] at hv_eq
      rcases hv_eq with ⟨hv0, hv1, hv2, hv3⟩
      have hvnorm_pos : 0 < v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 := by
        have hpos : 0 < u1 ^ 2 + u2 ^ 2 + u3 ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hu)
        nlinarith [sq_nonneg v.1]
      have hv1z : v.1 = 0 := by
        by_contra hvn0
        have h01 : v.2.1 = 0 := hv1.resolve_left hvn0
        have h02 : v.2.2.1 = 0 := hv2.resolve_left hvn0
        have h03 : v.2.2.2 = 0 := hv3.resolve_left hvn0
        rw [h01, h02, h03] at hvnorm_pos
        linarith
      refine ⟨hv1z, ?_⟩
      rw [hv1z] at hv0
      linarith
  have he1 := himag 1 0 0
  have he2 := himag 0 1 0
  have he3 := himag 0 0 1
  have he12 := himag 1 1 0
  have hadd : f (0, 1, 1, 0) = f (0, 1, 0, 0) + f (0, 0, 1, 0) := by
    rw [← map_add]
    congr 1
    simp
  set v1 := f (0, 1, 0, 0)
  set v2 := f (0, 0, 1, 0)
  set v3 := f (0, 0, 0, 1)
  have hdot12 : v1.2.1 * v2.2.1 + v1.2.2.1 * v2.2.2.1 + v1.2.2.2 * v2.2.2.2 = 0 := by
    have hnorm12 := he12.2
    rw [hadd] at hnorm12
    simp only [Prod.fst_add, Prod.snd_add] at hnorm12
    nlinarith [he1.2, he2.2]
  have hprod : (algHDeform lam1).mul (0, 1, 0, 0) (0, 0, 1, 0) = lam1 • (0, 0, 0, 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp [algHDeform]
  have hfp := congrArg f hprod
  rw [hf, map_smul] at hfp
  change (algHDeform lam2).mul v1 v2 = lam1 • v3 at hfp
  have hfst : lam1 * v3.2.1 = lam2 * (v1.2.2.1 * v2.2.2.2 - v1.2.2.2 * v2.2.2.1) := by
    have h := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) hfp
    simp [algHDeform] at h
    rw [he1.1, he2.1] at h
    linarith
  have hsnd : lam1 * v3.2.2.1 = lam2 * (v1.2.2.2 * v2.2.1 - v1.2.1 * v2.2.2.2) := by
    have h := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) hfp
    simp [algHDeform] at h
    rw [he1.1, he2.1] at h
    linarith
  have hthd : lam1 * v3.2.2.2 = lam2 * (v1.2.1 * v2.2.2.1 - v1.2.2.1 * v2.2.1) := by
    have h := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) hfp
    simp [algHDeform] at h
    rw [he1.1, he2.1] at h
    linarith
  have hsq_eq : lam1 ^ 2 = lam2 ^ 2 := by
    have hLHS : (lam1 * v3.2.1) ^ 2 + (lam1 * v3.2.2.1) ^ 2 + (lam1 * v3.2.2.2) ^ 2 =
        lam1 ^ 2 * (v3.2.1 ^ 2 + v3.2.2.1 ^ 2 + v3.2.2.2 ^ 2) := by ring
    have hRHS : (lam2 * (v1.2.2.1 * v2.2.2.2 - v1.2.2.2 * v2.2.2.1)) ^ 2 +
        (lam2 * (v1.2.2.2 * v2.2.1 - v1.2.1 * v2.2.2.2)) ^ 2 +
        (lam2 * (v1.2.1 * v2.2.2.1 - v1.2.2.1 * v2.2.1)) ^ 2 =
        lam2 ^ 2 * ((v1.2.1 ^ 2 + v1.2.2.1 ^ 2 + v1.2.2.2 ^ 2) *
          (v2.2.1 ^ 2 + v2.2.2.1 ^ 2 + v2.2.2.2 ^ 2) -
          (v1.2.1 * v2.2.1 + v1.2.2.1 * v2.2.2.1 + v1.2.2.2 * v2.2.2.2) ^ 2) := by ring
    rw [hfst, hsnd, hthd] at hLHS
    have heq := hLHS.symm.trans hRHS
    rw [he3.2, he1.2, he2.2, hdot12] at heq
    linarith
  have hfac : (lam1 - lam2) * (lam1 + lam2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hm | hp
  · exact hne (sub_eq_zero.mp hm)
  · linarith

/-! ### Part 5: Frobenius classification for quadratic associative real division algebras -/

def IsPure {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e x : A) : Prop :=
  ∃ r : ℝ, r ≤ 0 ∧ 𝒜.mul x x = r • e

lemma pure_zero {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A) :
    IsPure 𝒜 e 0 :=
  ⟨0, le_rfl, by rw [mul_zero_left, zero_smul]⟩

lemma pure_smul {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    {x : A} (hx : IsPure 𝒜 e x) (c : ℝ) : IsPure 𝒜 e (c • x) := by
  rcases hx with ⟨r, hr, hxx⟩
  refine ⟨c ^ 2 * r, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hr, ?_⟩
  rw [mul_smul_left, mul_smul_right, hxx, smul_smul, smul_smul]
  congr 1
  ring

lemma smul_e_eq_zero_iff {A : Type*} [AddCommGroup A] [Module ℝ A] {e : A} (he : e ≠ 0)
    (r : ℝ) : r • e = 0 ↔ r = 0 := by
  constructor
  · intro h
    exact (smul_eq_zero.mp h).resolve_right he
  · intro h
    rw [h, zero_smul]

lemma smul_e_inj {A : Type*} [AddCommGroup A] [Module ℝ A] {e : A} (he : e ≠ 0)
    {r s : ℝ} (h : r • e = s • e) : r = s := by
  have h0 : (r - s) • e = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_e_eq_zero_iff he (r - s)).mp h0)

lemma pure_eq_smul_e_zero {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : e ≠ 0) {x : A} (hx : IsPure 𝒜 e x) {c : ℝ} (hxc : x = c • e)
    (hee : 𝒜.mul e e = e) : x = 0 := by
  rcases hx with ⟨r, hr, hxx⟩
  rw [hxc, mul_smul_left, mul_smul_right, hee, smul_smul] at hxx
  have hc2 : c * c = r := smul_e_inj he hxx
  have hc0 : c = 0 := by nlinarith [sq_nonneg c]
  rw [hxc, hc0, zero_smul]

lemma pure_add_real {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e) (x : A) :
    ∃ a : ℝ, ∃ y : A, IsPure 𝒜 e y ∧ x = a • e + y := by
  rcases hquad x with ⟨t, n, hxx⟩
  let a : ℝ := t / 2
  let y : A := x - a • e
  have hyy : 𝒜.mul y y = (n + t ^ 2 / 4) • e := by
    dsimp [y, a]
    rw [mul_sub_left, mul_sub_right, mul_sub_right, hxx]
    simp only [mul_smul_left, mul_smul_right, he.2.1, he.2.2, smul_smul]
    have h1 : (t / 2) • x + (t / 2) • x = t • x := by
      rw [← add_smul]; congr 1; ring
    have h2 : (t / 2 * (t / 2)) • e = (t ^ 2 / 4) • e := by congr 1; ring
    rw [h2, add_smul]
    calc (t • x + n • e - (t / 2) • x) - ((t / 2) • x - (t ^ 2 / 4) • e)
        = n • e + (t ^ 2 / 4) • e + (t • x - ((t / 2) • x + (t / 2) • x)) := by abel
      _ = n • e + (t ^ 2 / 4) • e := by rw [h1, sub_self, add_zero]
  by_cases hr : n + t ^ 2 / 4 ≤ 0
  · refine ⟨a, y, ⟨n + t ^ 2 / 4, hr, hyy⟩, ?_⟩
    dsimp [y]; abel
  · have hr_pos : 0 ≤ n + t ^ 2 / 4 := le_of_not_ge hr
    let c : ℝ := Real.sqrt (n + t ^ 2 / 4)
    have hc2 : c ^ 2 = n + t ^ 2 / 4 := Real.sq_sqrt hr_pos
    have hprod : 𝒜.mul (y - c • e) (y + c • e) = 0 := by
      rw [mul_sub_left, mul_add_right, mul_add_right, hyy]
      simp only [mul_smul_left, mul_smul_right, he.2.1, he.2.2, smul_smul]
      have hcc : (c * c) • e = (n + t ^ 2 / 4) • e := by
        congr 1; linarith [sq c]
      rw [hcc]; abel
    rcases hdiv _ _ hprod with hy0 | hy0
    · refine ⟨a + c, 0, pure_zero 𝒜 e, ?_⟩
      have hyc : y = c • e := sub_eq_zero.mp hy0
      calc x = a • e + y := by dsimp [y]; abel
        _ = (a + c) • e + 0 := by rw [hyc, add_smul, add_zero]
    · refine ⟨a - c, 0, pure_zero 𝒜 e, ?_⟩
      have hyc : y = -(c • e) := eq_neg_of_add_eq_zero_left hy0
      calc x = a • e + y := by dsimp [y]; abel
        _ = (a - c) • e + 0 := by rw [hyc, sub_smul, add_zero]; abel

lemma pure_add {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e)
    {u v : A} (hu : IsPure 𝒜 e u) (hv : IsPure 𝒜 e v) : IsPure 𝒜 e (u + v) := by
  by_cases hu0 : u = 0
  · rw [hu0, zero_add]; exact hv
  by_cases hv0 : v = 0
  · rw [hv0, add_zero]; exact hu
  rcases hu with ⟨ru, hru, huu⟩
  rcases hv with ⟨rv, hrv, hvv⟩
  rcases hquad (u + v) with ⟨t1, n1, hp⟩
  rcases hquad (u - v) with ⟨t2, n2, hm⟩
  have hadd_sq : 𝒜.mul (u + v) (u + v) + 𝒜.mul (u - v) (u - v) =
      (2 * ru + 2 * rv) • e := by
    rw [mul_add_left, mul_add_right, mul_add_right, mul_sub_left, mul_sub_right, mul_sub_right,
      huu, hvv]
    have h2 : (2 * ru + 2 * rv) • e = (ru • e + ru • e) + (rv • e + rv • e) := by
      simp only [← add_smul]; congr 1; ring
    rw [h2]; abel
  rw [hp, hm] at hadd_sq
  have hlin : (t1 + t2) • u + (t1 - t2) • v = (2 * ru + 2 * rv - n1 - n2) • e := by
    have hsub : (t1 + t2) • u + (t1 - t2) • v + (n1 + n2) • e = (2 * ru + 2 * rv) • e := by
      rw [← hadd_sq, smul_add, smul_sub, add_smul, sub_smul, add_smul]
      abel
    have hsub2 : (t1 + t2) • u + (t1 - t2) • v = (2 * ru + 2 * rv) • e - (n1 + n2) • e :=
      eq_sub_of_add_eq hsub
    rw [hsub2, ← sub_smul]
    congr 1; ring
  let α := t1 + t2
  let β := t1 - t2
  let γ := 2 * ru + 2 * rv - n1 - n2
  change α • u + β • v = γ • e at hlin
  by_cases hα : α = 0
  · by_cases hβ : β = 0
    · have ht1 : t1 = 0 := by
        have hα' : t1 + t2 = 0 := hα
        have hβ' : t1 - t2 = 0 := hβ
        linarith
      rw [ht1, zero_smul, zero_add] at hp
      by_cases hn1 : n1 ≤ 0
      · exact ⟨n1, hn1, hp⟩
      · exfalso
        have hn1_pos : 0 < n1 := lt_of_not_ge hn1
        let c : ℝ := Real.sqrt n1
        have hc_pos : 0 < c := Real.sqrt_pos.mpr hn1_pos
        have hc2 : c ^ 2 = n1 := Real.sq_sqrt (le_of_lt hn1_pos)
        have hprod : 𝒜.mul (u + v - c • e) (u + v + c • e) = 0 := by
          rw [mul_sub_left, mul_add_right 𝒜 (u + v) (u + v) (c • e),
            mul_add_right 𝒜 (c • e) (u + v) (c • e), hp]
          simp only [mul_smul_left, mul_smul_right, he.2.1, he.2.2, smul_smul]
          have hcc : (c * c) • e = n1 • e := by congr 1; linarith [sq c]
          rw [hcc]; abel
        have huv_not_smul : ∀ k : ℝ, k ≠ 0 → u + v ≠ k • e := by
          intro k hk heq
          have hv_eq : v = k • e - u := eq_sub_of_add_eq' heq
          have hvv' : rv • e = 𝒜.mul (k • e - u) (k • e - u) := by rw [← hv_eq, hvv]
          rw [mul_sub_left, mul_sub_right, mul_sub_right] at hvv'
          simp only [mul_smul_left, mul_smul_right, he.2.1, he.2.2, smul_smul] at hvv'
          rw [huu] at hvv'
          have hu_smul : (2 * k) • u = (k * k + ru - rv) • e := by
            have h2k : (2 * k) • u = k • u + k • u := by rw [← add_smul]; congr 1; ring
            rw [h2k]
            have h1 : (k * k) • e - k • u - (k • u - ru • e) = rv • e := hvv'.symm
            have h2 : (k * k) • e + ru • e - rv • e = k • u + k • u := by
              calc (k * k) • e + ru • e - rv • e
                  = (k * k) • e + ru • e - ((k * k) • e - k • u - (k • u - ru • e)) := by rw [h1]
                _ = k • u + k • u := by abel
            rw [← h2, sub_smul, add_smul]
          have hu_eq : u = ((k * k + ru - rv) / (2 * k)) • e := by
            have h2k_ne : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
            calc u = (2 * k)⁻¹ • ((2 * k) • u) := by rw [smul_smul, inv_mul_cancel₀ h2k_ne, one_smul]
              _ = ((k * k + ru - rv) / (2 * k)) • e := by
                rw [hu_smul, smul_smul]; congr 1; ring
          exact hu0 (pure_eq_smul_e_zero 𝒜 e he.1 ⟨ru, hru, huu⟩ hu_eq (he.2.1 e))
        rcases hdiv _ _ hprod with h0 | h0
        · exact huv_not_smul c (ne_of_gt hc_pos) (sub_eq_zero.mp h0)
        · exact huv_not_smul (-c) (neg_ne_zero.mpr (ne_of_gt hc_pos))
            (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0)
    · have hv_eq : v = (γ / β) • e + (-α / β) • u := by
        have hβv : β • v = γ • e - α • u := eq_sub_of_add_eq' hlin
        calc v = β⁻¹ • (β • v) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
          _ = β⁻¹ • (γ • e - α • u) := by rw [hβv]
          _ = (γ / β) • e + (-α / β) • u := by
            rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
            congr 2 <;> ring
      let p := γ / β
      let q := -α / β
      change v = p • e + q • u at hv_eq
      have hv2 : rv • e = 𝒜.mul (p • e + q • u) (p • e + q • u) := by rw [← hv_eq, hvv]
      rw [mul_add_left, mul_add_right, mul_add_right] at hv2
      simp only [mul_smul_left, mul_smul_right, he.2.1, he.2.2, smul_smul] at hv2
      rw [huu, smul_smul] at hv2
      have h2pq : (2 * p * q) • u = (rv - p * p - q * q * ru) • e := by
        have h1 : (2 * p * q) • u = (p * q) • u + (q * p) • u := by
          rw [← add_smul]; congr 1; ring
        rw [h1]
        have h2 : (p * p) • e + (q * p) • u + ((p * q) • u + (q * q * ru) • e) = rv • e :=
          hv2.symm
        calc (p * q) • u + (q * p) • u
            = rv • e - (p * p) • e - (q * q * ru) • e := by
              rw [← h2]; abel
          _ = (rv - p * p - q * q * ru) • e := by rw [sub_smul, sub_smul]
      by_cases hp : p = 0
      · rw [hp, zero_smul, zero_add] at hv_eq
        rw [hv_eq, ← one_smul ℝ u, smul_smul, mul_one, ← add_smul]
        exact pure_smul 𝒜 e ⟨ru, hru, huu⟩ (1 + q)
      · by_cases hq : q = 0
        · rw [hq, zero_smul, add_zero] at hv_eq
          exfalso; exact hv0 (pure_eq_smul_e_zero 𝒜 e he.1 ⟨rv, hrv, hvv⟩ hv_eq (he.2.1 e))
        · exfalso
          have h2pq_ne : 2 * p * q ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hp) hq
          have hu_eq : u = ((rv - p * p - q * q * ru) / (2 * p * q)) • e := by
            calc u = (2 * p * q)⁻¹ • ((2 * p * q) • u) := by
                  rw [smul_smul, inv_mul_cancel₀ h2pq_ne, one_smul]
              _ = ((rv - p * p - q * q * ru) / (2 * p * q)) • e := by
                  rw [h2pq, smul_smul]; congr 1; ring
          exact hu0 (pure_eq_smul_e_zero 𝒜 e he.1 ⟨ru, hru, huu⟩ hu_eq (he.2.1 e))
  · have hu_eq : u = (γ / α) • e + (-β / α) • v := by
      have hαu : α • u = γ • e - β • v := eq_sub_of_add_eq hlin
      calc u = α⁻¹ • (α • u) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
        _ = α⁻¹ • (γ • e - β • v) := by rw [hαu]
        _ = (γ / α) • e + (-β / α) • v := by
          rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
          congr 2 <;> ring
    let p := γ / α
    let q := -β / α
    change u = p • e + q • v at hu_eq
    have hu2 : ru • e = 𝒜.mul (p • e + q • v) (p • e + q • v) := by rw [← hu_eq, huu]
    rw [mul_add_left, mul_add_right, mul_add_right] at hu2
    simp only [mul_smul_left, mul_smul_right, he.2.1, he.2.2, smul_smul] at hu2
    rw [hvv, smul_smul] at hu2
    have h2pq : (2 * p * q) • v = (ru - p * p - q * q * rv) • e := by
      have h1 : (2 * p * q) • v = (p * q) • v + (q * p) • v := by
        rw [← add_smul]; congr 1; ring
      rw [h1]
      have h2 : (p * p) • e + (q * p) • v + ((p * q) • v + (q * q * rv) • e) = ru • e :=
        hu2.symm
      calc (p * q) • v + (q * p) • v
          = ru • e - (p * p) • e - (q * q * rv) • e := by rw [← h2]; abel
        _ = (ru - p * p - q * q * rv) • e := by rw [sub_smul, sub_smul]
    by_cases hp : p = 0
    · rw [hp, zero_smul, zero_add] at hu_eq
      rw [hu_eq, ← one_smul ℝ v, smul_smul, mul_one, ← add_smul]
      exact pure_smul 𝒜 e ⟨rv, hrv, hvv⟩ (q + 1)
    · by_cases hq : q = 0
      · rw [hq, zero_smul, add_zero] at hu_eq
        exfalso; exact hu0 (pure_eq_smul_e_zero 𝒜 e he.1 ⟨ru, hru, huu⟩ hu_eq (he.2.1 e))
      · exfalso
        have h2pq_ne : 2 * p * q ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hp) hq
        have hv_eq : v = ((ru - p * p - q * q * rv) / (2 * p * q)) • e := by
          calc v = (2 * p * q)⁻¹ • ((2 * p * q) • v) := by
                rw [smul_smul, inv_mul_cancel₀ h2pq_ne, one_smul]
            _ = ((ru - p * p - q * q * rv) / (2 * p * q)) • e := by
                rw [h2pq, smul_smul]; congr 1; ring
        exact hv0 (pure_eq_smul_e_zero 𝒜 e he.1 ⟨rv, hrv, hvv⟩ hv_eq (he.2.1 e))

lemma pure_sub {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e)
    {u v : A} (hu : IsPure 𝒜 e u) (hv : IsPure 𝒜 e v) : IsPure 𝒜 e (u - v) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  exact pure_add 𝒜 e he hdiv hquad hu (pure_smul 𝒜 e hv (-1))

lemma pure_anticomm_exists {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e)
    {u v : A} (hu : IsPure 𝒜 e u) (hv : IsPure 𝒜 e v) :
    ∃ c : ℝ, 𝒜.mul u v + 𝒜.mul v u = (-2 * c) • e := by
  have huv := pure_add 𝒜 e he hdiv hquad hu hv
  rcases hu with ⟨ru, _, huu⟩
  rcases hv with ⟨rv, _, hvv⟩
  rcases huv with ⟨ruv, _, huvv⟩
  refine ⟨-(ruv - ru - rv) / 2, ?_⟩
  rw [mul_add_left, mul_add_right, mul_add_right, huu, hvv] at huvv
  have h1 : 𝒜.mul u v + 𝒜.mul v u = (ruv - ru - rv) • e := by
    rw [sub_smul, sub_smul]
    calc 𝒜.mul u v + 𝒜.mul v u
        = (ru • e + 𝒜.mul u v + (𝒜.mul v u + rv • e)) - ru • e - rv • e := by abel
      _ = ruv • e - ru • e - rv • e := by rw [huvv]
  rw [h1]
  congr 1
  ring

open Classical in
noncomputable def pureIp {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (u v : A) : ℝ :=
  if h : ∃ c : ℝ, 𝒜.mul u v + 𝒜.mul v u = (-2 * c) • e then Classical.choose h else 0

open Classical in
lemma pureIp_spec {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e)
    {u v : A} (hu : IsPure 𝒜 e u) (hv : IsPure 𝒜 e v) :
    𝒜.mul u v + 𝒜.mul v u = (-2 * pureIp 𝒜 e u v) • e := by
  have hex := pure_anticomm_exists 𝒜 e he hdiv hquad hu hv
  dsimp [pureIp]
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma pureIp_eq_of {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e)
    {u v : A} (hu : IsPure 𝒜 e u) (hv : IsPure 𝒜 e v) {c : ℝ}
    (hc : 𝒜.mul u v + 𝒜.mul v u = (-2 * c) • e) : pureIp 𝒜 e u v = c := by
  have hspec := pureIp_spec 𝒜 e he hdiv hquad hu hv
  rw [hc] at hspec
  have h2 := smul_e_inj he.1 hspec
  linarith

lemma pureIp_symm {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e)
    {u v : A} (hu : IsPure 𝒜 e u) (hv : IsPure 𝒜 e v) :
    pureIp 𝒜 e u v = pureIp 𝒜 e v u := by
  apply pureIp_eq_of 𝒜 e he hdiv hquad hu hv
  rw [add_comm]
  exact pureIp_spec 𝒜 e he hdiv hquad hv hu

lemma pureIp_add_left {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e)
    {u1 u2 v : A} (hu1 : IsPure 𝒜 e u1) (hu2 : IsPure 𝒜 e u2) (hv : IsPure 𝒜 e v) :
    pureIp 𝒜 e (u1 + u2) v = pureIp 𝒜 e u1 v + pureIp 𝒜 e u2 v := by
  apply pureIp_eq_of 𝒜 e he hdiv hquad (pure_add 𝒜 e he hdiv hquad hu1 hu2) hv
  rw [mul_add_left, mul_add_right]
  have h1 := pureIp_spec 𝒜 e he hdiv hquad hu1 hv
  have h2 := pureIp_spec 𝒜 e he hdiv hquad hu2 hv
  calc (𝒜.mul u1 v + 𝒜.mul u2 v) + (𝒜.mul v u1 + 𝒜.mul v u2)
      = (𝒜.mul u1 v + 𝒜.mul v u1) + (𝒜.mul u2 v + 𝒜.mul v u2) := by abel
    _ = (-2 * pureIp 𝒜 e u1 v) • e + (-2 * pureIp 𝒜 e u2 v) • e := by rw [h1, h2]
    _ = (-2 * (pureIp 𝒜 e u1 v + pureIp 𝒜 e u2 v)) • e := by rw [← add_smul]; congr 1; ring

lemma pureIp_smul_left {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e)
    (c : ℝ) {u v : A} (hu : IsPure 𝒜 e u) (hv : IsPure 𝒜 e v) :
    pureIp 𝒜 e (c • u) v = c * pureIp 𝒜 e u v := by
  apply pureIp_eq_of 𝒜 e he hdiv hquad (pure_smul 𝒜 e hu c) hv
  rw [mul_smul_left, mul_smul_right, ← smul_add, pureIp_spec 𝒜 e he hdiv hquad hu hv, smul_smul]
  congr 1; ring

lemma pureIp_sub_left {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e)
    {u1 u2 v : A} (hu1 : IsPure 𝒜 e u1) (hu2 : IsPure 𝒜 e u2) (hv : IsPure 𝒜 e v) :
    pureIp 𝒜 e (u1 - u2) v = pureIp 𝒜 e u1 v - pureIp 𝒜 e u2 v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ u2,
    pureIp_add_left 𝒜 e he hdiv hquad hu1 (pure_smul 𝒜 e hu2 (-1)) hv,
    pureIp_smul_left 𝒜 e he hdiv hquad (-1) hu2 hv]
  ring

lemma pureIp_self_sq {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hdiv : IsDivision 𝒜) (hquad : IsQuadratic 𝒜 e)
    {u : A} (hu : IsPure 𝒜 e u) :
    𝒜.mul u u = (-pureIp 𝒜 e u u) • e ∧ 0 ≤ pureIp 𝒜 e u u ∧ (pureIp 𝒜 e u u = 0 ↔ u = 0) := by
  rcases hu with ⟨r, hr, huu⟩
  have hspec := pureIp_spec 𝒜 e he hdiv hquad ⟨r, hr, huu⟩ ⟨r, hr, huu⟩
  rw [huu, ← two_smul ℝ (r • e), smul_smul] at hspec
  have h2r : 2 * r = -2 * pureIp 𝒜 e u u := smul_e_inj he.1 hspec
  have hip : pureIp 𝒜 e u u = -r := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hip, neg_neg]; exact huu
  · rw [hip]; linarith
  · constructor
    · intro h0
      have hr0 : r = 0 := by linarith
      rw [hr0, zero_smul] at huu
      rcases hdiv u u huu with h | h <;> exact h
    · intro hu0
      rw [hu0, mul_zero_left] at huu
      have hr0 : r = 0 := (smul_e_eq_zero_iff he.1 r).mp huu.symm
      linarith

lemma part5_frobenius :
    ∀ (A : Type) [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A),
      HasUnit 𝒜 e → IsDivision 𝒜 → IsAssociative 𝒜 → IsQuadratic 𝒜 e →
      RealAlgIso 𝒜 algR ∨ RealAlgIso 𝒜 algC ∨ RealAlgIso 𝒜 algH := by
  intro A _ _ 𝒜 e he hdiv hass hquad
  by_cases h0 : ∀ u : A, IsPure 𝒜 e u → u = 0
  · left
    let gFun : ℝ → A := fun a => a • e
    have hsurj : ∀ x : A, ∃ a : ℝ, gFun a = x := by
      intro x
      rcases pure_add_real 𝒜 e he hdiv hquad x with ⟨a, y, hy, hx⟩
      rw [h0 y hy, add_zero] at hx
      exact ⟨a, hx.symm⟩
    have hinj : Function.Injective gFun := fun a1 a2 h => smul_e_inj he.1 h
    let g : ℝ ≃ₗ[ℝ] A :=
      { toFun := gFun
        invFun := fun x => Classical.choose (hsurj x)
        left_inv := fun a => hinj (Classical.choose_spec (hsurj (gFun a)))
        right_inv := fun x => Classical.choose_spec (hsurj x)
        map_add' := fun a1 a2 => add_smul a1 a2 e
        map_smul' := fun r a => (smul_smul r a e).symm }
    have halgR (a b : ℝ) : algR.mul a b = a * b := by simp [algR]
    refine realAlgIso_of_symm g fun a b => ?_
    dsimp [g, gFun]
    rw [halgR, mul_smul_left, mul_smul_right, he.2.1 e, smul_smul]
  · push Not at h0
    rcases h0 with ⟨i0, hi0_pure, hi0_ne⟩
    have hi0_ip := pureIp_self_sq 𝒜 e he hdiv hquad hi0_pure
    have hi0_pos : 0 < pureIp 𝒜 e i0 i0 :=
      lt_of_le_of_ne hi0_ip.2.1 (fun h => hi0_ne (hi0_ip.2.2.mp h.symm))
    let s1 : ℝ := Real.sqrt (pureIp 𝒜 e i0 i0)
    have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hi0_pos
    have hs1_ne : s1 ≠ 0 := ne_of_gt hs1_pos
    have hs1_sq : s1 ^ 2 = pureIp 𝒜 e i0 i0 := Real.sq_sqrt (le_of_lt hi0_pos)
    let i : A := s1⁻¹ • i0
    have hi_pure : IsPure 𝒜 e i := pure_smul 𝒜 e hi0_pure s1⁻¹
    have hi_sq : 𝒜.mul i i = -e := by
      dsimp [i]
      rw [mul_smul_left, mul_smul_right, hi0_ip.1, smul_smul, smul_smul]
      have hcoeff : s1⁻¹ * s1⁻¹ * -pureIp 𝒜 e i0 i0 = -1 := by
        rw [← hs1_sq]; field_simp [hs1_ne]
      rw [hcoeff, neg_one_smul]
    have hi_ip : pureIp 𝒜 e i i = 1 := by
      apply pureIp_eq_of 𝒜 e he hdiv hquad hi_pure hi_pure
      rw [hi_sq, ← neg_one_smul ℝ e, ← add_smul]
      congr 1; ring
    have hi_ne : i ≠ 0 := by
      intro h0'
      rw [h0', mul_zero_left] at hi_sq
      exact he.1 (neg_eq_zero.mp hi_sq.symm)
    by_cases h1 : ∀ v : A, IsPure 𝒜 e v → ∃ b : ℝ, v = b • i
    · right; left
      refine iso_algC_of_imag 𝒜 e i he hi_sq fun x => ?_
      rcases pure_add_real 𝒜 e he hdiv hquad x with ⟨a, y, hy, hx⟩
      rcases h1 y hy with ⟨b, hyb⟩
      refine ⟨(a, b), by rw [hx, hyb], ?_⟩
      rintro ⟨a', b'⟩ hx'
      dsimp at hx'
      have hsub : (b - b') • i = (a' - a) • e := by
        rw [sub_smul, sub_smul]
        calc b • i - b' • i = (a • e + b • i) - a • e - b' • i := by abel
          _ = (a' • e + b' • i) - a • e - b' • i := by rw [← hyb, ← hx, hx']
          _ = a' • e - a • e := by abel
      have hpure_lhs : IsPure 𝒜 e ((b - b') • i) := pure_smul 𝒜 e hi_pure (b - b')
      have hzero : (b - b') • i = 0 :=
        pure_eq_smul_e_zero 𝒜 e he.1 hpure_lhs hsub (he.2.1 e)
      have hb : b = b' := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hi_ne)
      rw [hb, sub_self, zero_smul] at hsub
      have ha : a = a' := (sub_eq_zero.mp ((smul_e_eq_zero_iff he.1 (a' - a)).mp hsub.symm)).symm
      exact Prod.ext ha.symm hb.symm
    · push Not at h1
      rcases h1 with ⟨v0, hv0_pure, hv0_nspan⟩
      let j0 : A := v0 - pureIp 𝒜 e v0 i • i
      have hj0_pure : IsPure 𝒜 e j0 :=
        pure_sub 𝒜 e he hdiv hquad hv0_pure (pure_smul 𝒜 e hi_pure _)
      have hj0_ne : j0 ≠ 0 := by
        intro h0'
        apply hv0_nspan (pureIp 𝒜 e v0 i)
        exact sub_eq_zero.mp h0'
      have hj0_ip_i : pureIp 𝒜 e j0 i = 0 := by
        dsimp [j0]
        rw [pureIp_sub_left 𝒜 e he hdiv hquad hv0_pure (pure_smul 𝒜 e hi_pure _) hi_pure,
          pureIp_smul_left 𝒜 e he hdiv hquad _ hi_pure hi_pure, hi_ip]
        ring
      have hj0_ip := pureIp_self_sq 𝒜 e he hdiv hquad hj0_pure
      have hj0_pos : 0 < pureIp 𝒜 e j0 j0 :=
        lt_of_le_of_ne hj0_ip.2.1 (fun h => hj0_ne (hj0_ip.2.2.mp h.symm))
      let s2 : ℝ := Real.sqrt (pureIp 𝒜 e j0 j0)
      have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hj0_pos
      have hs2_ne : s2 ≠ 0 := ne_of_gt hs2_pos
      have hs2_sq : s2 ^ 2 = pureIp 𝒜 e j0 j0 := Real.sq_sqrt (le_of_lt hj0_pos)
      let j : A := s2⁻¹ • j0
      have hj_pure : IsPure 𝒜 e j := pure_smul 𝒜 e hj0_pure s2⁻¹
      have hj_sq : 𝒜.mul j j = -e := by
        dsimp [j]
        rw [mul_smul_left, mul_smul_right, hj0_ip.1, smul_smul, smul_smul]
        have hcoeff : s2⁻¹ * s2⁻¹ * -pureIp 𝒜 e j0 j0 = -1 := by
          rw [← hs2_sq]; field_simp [hs2_ne]
        rw [hcoeff, neg_one_smul]
      have hj_ip_j : pureIp 𝒜 e j j = 1 := by
        apply pureIp_eq_of 𝒜 e he hdiv hquad hj_pure hj_pure
        rw [hj_sq, ← neg_one_smul ℝ e, ← add_smul]
        congr 1; ring
      have hj_ip_i : pureIp 𝒜 e j i = 0 := by
        dsimp [j]
        rw [pureIp_smul_left 𝒜 e he hdiv hquad s2⁻¹ hj0_pure hi_pure, hj0_ip_i, mul_zero]
      have hij_anti : 𝒜.mul j i = -𝒜.mul i j := by
        have hspec := pureIp_spec 𝒜 e he hdiv hquad hj_pure hi_pure
        rw [hj_ip_i, mul_zero, zero_smul] at hspec
        exact eq_neg_of_add_eq_zero_left hspec
      let k : A := 𝒜.mul i j
      have hk_sq : 𝒜.mul k k = -e := by
        dsimp [k]
        rw [hass i j (𝒜.mul i j), ← hass j i j, hij_anti, mul_neg_left, mul_neg_right,
          hass i j j, hj_sq, mul_neg_right, he.2.2 i, mul_neg_right, hi_sq, neg_neg]
      have hk_pure : IsPure 𝒜 e k := ⟨-1, by norm_num, by rw [hk_sq, neg_one_smul]⟩
      have hk_ip_k : pureIp 𝒜 e k k = 1 := by
        apply pureIp_eq_of 𝒜 e he hdiv hquad hk_pure hk_pure
        rw [hk_sq, ← neg_one_smul ℝ e, ← add_smul]
        congr 1; ring
      have hik : 𝒜.mul i k = -j := by
        dsimp [k]; rw [← hass i i j, hi_sq, mul_neg_left, he.2.1 j]
      have hki : 𝒜.mul k i = j := by
        dsimp [k]; rw [hass i j i, hij_anti, mul_neg_right, ← hass i i j, hi_sq,
          mul_neg_left, he.2.1 j, neg_neg]
      have hjk : 𝒜.mul j k = i := by
        dsimp [k]; rw [← hass j i j, hij_anti, mul_neg_left, hass i j j, hj_sq,
          mul_neg_right, he.2.2 i, neg_neg]
      have hkj : 𝒜.mul k j = -i := by
        dsimp [k]; rw [hass i j j, hj_sq, mul_neg_right, he.2.2 i]
      have hk_ip_i : pureIp 𝒜 e k i = 0 := by
        apply pureIp_eq_of 𝒜 e he hdiv hquad hk_pure hi_pure
        rw [hki, hik, add_neg_cancel, mul_zero, zero_smul]
      have hk_ip_j : pureIp 𝒜 e k j = 0 := by
        apply pureIp_eq_of 𝒜 e he hdiv hquad hk_pure hj_pure
        rw [hkj, hjk, neg_add_cancel, mul_zero, zero_smul]
      have hk_ne : k ≠ 0 := by
        intro h0'
        rw [h0', mul_zero_left] at hk_sq
        exact he.1 (neg_eq_zero.mp hk_sq.symm)
      have hpure_span : ∀ w : A, IsPure 𝒜 e w →
          w = pureIp 𝒜 e w i • i + pureIp 𝒜 e w j • j + pureIp 𝒜 e w k • k := by
        intro w hw
        let x : A := w - pureIp 𝒜 e w i • i - pureIp 𝒜 e w j • j - pureIp 𝒜 e w k • k
        have hx_pure : IsPure 𝒜 e x :=
          pure_sub 𝒜 e he hdiv hquad
            (pure_sub 𝒜 e he hdiv hquad
              (pure_sub 𝒜 e he hdiv hquad hw (pure_smul 𝒜 e hi_pure _))
              (pure_smul 𝒜 e hj_pure _))
            (pure_smul 𝒜 e hk_pure _)
        have hxi : pureIp 𝒜 e x i = 0 := by
          dsimp [x]
          rw [pureIp_sub_left 𝒜 e he hdiv hquad
              (pure_sub 𝒜 e he hdiv hquad
                (pure_sub 𝒜 e he hdiv hquad hw (pure_smul 𝒜 e hi_pure _))
                (pure_smul 𝒜 e hj_pure _))
              (pure_smul 𝒜 e hk_pure _) hi_pure,
            pureIp_sub_left 𝒜 e he hdiv hquad
              (pure_sub 𝒜 e he hdiv hquad hw (pure_smul 𝒜 e hi_pure _))
              (pure_smul 𝒜 e hj_pure _) hi_pure,
            pureIp_sub_left 𝒜 e he hdiv hquad hw (pure_smul 𝒜 e hi_pure _) hi_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hi_pure hi_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hj_pure hi_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hk_pure hi_pure,
            hi_ip, hj_ip_i, hk_ip_i]
          ring
        have hxj : pureIp 𝒜 e x j = 0 := by
          dsimp [x]
          rw [pureIp_sub_left 𝒜 e he hdiv hquad
              (pure_sub 𝒜 e he hdiv hquad
                (pure_sub 𝒜 e he hdiv hquad hw (pure_smul 𝒜 e hi_pure _))
                (pure_smul 𝒜 e hj_pure _))
              (pure_smul 𝒜 e hk_pure _) hj_pure,
            pureIp_sub_left 𝒜 e he hdiv hquad
              (pure_sub 𝒜 e he hdiv hquad hw (pure_smul 𝒜 e hi_pure _))
              (pure_smul 𝒜 e hj_pure _) hj_pure,
            pureIp_sub_left 𝒜 e he hdiv hquad hw (pure_smul 𝒜 e hi_pure _) hj_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hi_pure hj_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hj_pure hj_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hk_pure hj_pure,
            pureIp_symm 𝒜 e he hdiv hquad hi_pure hj_pure, hj_ip_i, hj_ip_j, hk_ip_j]
          ring
        have hxk : pureIp 𝒜 e x k = 0 := by
          dsimp [x]
          rw [pureIp_sub_left 𝒜 e he hdiv hquad
              (pure_sub 𝒜 e he hdiv hquad
                (pure_sub 𝒜 e he hdiv hquad hw (pure_smul 𝒜 e hi_pure _))
                (pure_smul 𝒜 e hj_pure _))
              (pure_smul 𝒜 e hk_pure _) hk_pure,
            pureIp_sub_left 𝒜 e he hdiv hquad
              (pure_sub 𝒜 e he hdiv hquad hw (pure_smul 𝒜 e hi_pure _))
              (pure_smul 𝒜 e hj_pure _) hk_pure,
            pureIp_sub_left 𝒜 e he hdiv hquad hw (pure_smul 𝒜 e hi_pure _) hk_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hi_pure hk_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hj_pure hk_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hk_pure hk_pure,
            pureIp_symm 𝒜 e he hdiv hquad hi_pure hk_pure,
            pureIp_symm 𝒜 e he hdiv hquad hj_pure hk_pure,
            hk_ip_i, hk_ip_j, hk_ip_k]
          ring
        have hxi_anti : 𝒜.mul x i = -𝒜.mul i x := by
          have h := pureIp_spec 𝒜 e he hdiv hquad hx_pure hi_pure
          rw [hxi, mul_zero, zero_smul] at h
          exact eq_neg_of_add_eq_zero_left h
        have hxj_anti : 𝒜.mul x j = -𝒜.mul j x := by
          have h := pureIp_spec 𝒜 e he hdiv hquad hx_pure hj_pure
          rw [hxj, mul_zero, zero_smul] at h
          exact eq_neg_of_add_eq_zero_left h
        have hxk_anti : 𝒜.mul x k = -𝒜.mul k x := by
          have h := pureIp_spec 𝒜 e he hdiv hquad hx_pure hk_pure
          rw [hxk, mul_zero, zero_smul] at h
          exact eq_neg_of_add_eq_zero_left h
        have hxk_comm : 𝒜.mul x k = 𝒜.mul k x := by
          calc 𝒜.mul x k = 𝒜.mul x (𝒜.mul i j) := rfl
            _ = 𝒜.mul (𝒜.mul x i) j := (hass x i j).symm
            _ = 𝒜.mul (-𝒜.mul i x) j := by rw [hxi_anti]
            _ = -𝒜.mul i (𝒜.mul x j) := by rw [mul_neg_left, hass i x j]
            _ = -𝒜.mul i (-𝒜.mul j x) := by rw [hxj_anti]
            _ = 𝒜.mul (𝒜.mul i j) x := by rw [mul_neg_right, neg_neg, hass i j x]
            _ = 𝒜.mul k x := rfl
        have hkx_zero : 𝒜.mul k x = 0 := by
          have h2 : (2 : ℝ) • 𝒜.mul k x = 0 := by
            rw [two_smul]
            calc 𝒜.mul k x + 𝒜.mul k x = 𝒜.mul k x + -𝒜.mul k x := by
                  congr 1; rw [← hxk_anti, hxk_comm]
              _ = 0 := add_neg_cancel _
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        have hx0 : x = 0 := (hdiv k x hkx_zero).resolve_left hk_ne
        dsimp [x] at hx0
        calc w = w - (w - pureIp 𝒜 e w i • i - pureIp 𝒜 e w j • j - pureIp 𝒜 e w k • k) := by
                rw [hx0, sub_zero]
          _ = pureIp 𝒜 e w i • i + pureIp 𝒜 e w j • j + pureIp 𝒜 e w k • k := by abel
      right; right
      let gFun : ((ℝ × ℝ) × (ℝ × ℝ)) → A :=
        fun p => p.1.1 • e + p.1.2 • i + p.2.1 • j + p.2.2 • k
      have hsurj : ∀ x : A, ∃ p : (ℝ × ℝ) × (ℝ × ℝ), gFun p = x := by
        intro x
        rcases pure_add_real 𝒜 e he hdiv hquad x with ⟨a, w, hw, hx⟩
        have hw_span := hpure_span w hw
        refine ⟨((a, pureIp 𝒜 e w i), (pureIp 𝒜 e w j, pureIp 𝒜 e w k)), ?_⟩
        calc gFun ((a, pureIp 𝒜 e w i), (pureIp 𝒜 e w j, pureIp 𝒜 e w k))
            = a • e + (pureIp 𝒜 e w i • i + pureIp 𝒜 e w j • j + pureIp 𝒜 e w k • k) := by
              dsimp [gFun]; abel
          _ = a • e + w := by rw [← hw_span]
          _ = x := hx.symm
      have hinj : Function.Injective gFun := by
        intro p1 p2 hp
        have hdiff : (p1.1.1 - p2.1.1) • e +
            ((p1.1.2 - p2.1.2) • i + (p1.2.1 - p2.2.1) • j + (p1.2.2 - p2.2.2) • k) = 0 := by
          dsimp [gFun] at hp
          simp only [sub_smul]
          calc (p1.1.1 • e - p2.1.1 • e) +
                ((p1.1.2 • i - p2.1.2 • i) + (p1.2.1 • j - p2.2.1 • j) + (p1.2.2 • k - p2.2.2 • k))
              = (p1.1.1 • e + p1.1.2 • i + p1.2.1 • j + p1.2.2 • k) -
                (p2.1.1 • e + p2.1.2 • i + p2.2.1 • j + p2.2.2 • k) := by abel
            _ = 0 := sub_eq_zero.mpr hp
        let w := (p1.1.2 - p2.1.2) • i + (p1.2.1 - p2.2.1) • j + (p1.2.2 - p2.2.2) • k
        have hw_pure : IsPure 𝒜 e w :=
          pure_add 𝒜 e he hdiv hquad
            (pure_add 𝒜 e he hdiv hquad (pure_smul 𝒜 e hi_pure _) (pure_smul 𝒜 e hj_pure _))
            (pure_smul 𝒜 e hk_pure _)
        have hw_eq : w = (p2.1.1 - p1.1.1) • e := by
          have h1 : w = -((p1.1.1 - p2.1.1) • e) := eq_neg_of_add_eq_zero_right hdiff
          rw [h1, ← neg_smul]; congr 1; ring
        have hw0 : w = 0 := pure_eq_smul_e_zero 𝒜 e he.1 hw_pure hw_eq (he.2.1 e)
        have ha : p1.1.1 = p2.1.1 := by
          rw [hw0] at hw_eq
          exact (sub_eq_zero.mp ((smul_e_eq_zero_iff he.1 _).mp hw_eq.symm)).symm
        have hb : p1.1.2 = p2.1.2 := by
          have hip := congrArg (fun z => pureIp 𝒜 e z i) hw0
          have h0i : pureIp 𝒜 e 0 i = 0 := by
            rw [← zero_smul ℝ i, pureIp_smul_left 𝒜 e he hdiv hquad 0 hi_pure hi_pure, zero_mul]
          dsimp [w] at hip
          rw [pureIp_add_left 𝒜 e he hdiv hquad
              (pure_add 𝒜 e he hdiv hquad (pure_smul 𝒜 e hi_pure _) (pure_smul 𝒜 e hj_pure _))
              (pure_smul 𝒜 e hk_pure _) hi_pure,
            pureIp_add_left 𝒜 e he hdiv hquad
              (pure_smul 𝒜 e hi_pure _) (pure_smul 𝒜 e hj_pure _) hi_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hi_pure hi_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hj_pure hi_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hk_pure hi_pure,
            hi_ip, hj_ip_i, hk_ip_i, h0i] at hip
          linarith
        have hc : p1.2.1 = p2.2.1 := by
          have hip := congrArg (fun z => pureIp 𝒜 e z j) hw0
          have h0j : pureIp 𝒜 e 0 j = 0 := by
            rw [← zero_smul ℝ j, pureIp_smul_left 𝒜 e he hdiv hquad 0 hj_pure hj_pure, zero_mul]
          dsimp [w] at hip
          rw [pureIp_add_left 𝒜 e he hdiv hquad
              (pure_add 𝒜 e he hdiv hquad (pure_smul 𝒜 e hi_pure _) (pure_smul 𝒜 e hj_pure _))
              (pure_smul 𝒜 e hk_pure _) hj_pure,
            pureIp_add_left 𝒜 e he hdiv hquad
              (pure_smul 𝒜 e hi_pure _) (pure_smul 𝒜 e hj_pure _) hj_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hi_pure hj_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hj_pure hj_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hk_pure hj_pure,
            pureIp_symm 𝒜 e he hdiv hquad hi_pure hj_pure,
            hj_ip_i, hj_ip_j, hk_ip_j, h0j] at hip
          linarith
        have hd : p1.2.2 = p2.2.2 := by
          have hip := congrArg (fun z => pureIp 𝒜 e z k) hw0
          have h0k : pureIp 𝒜 e 0 k = 0 := by
            rw [← zero_smul ℝ k, pureIp_smul_left 𝒜 e he hdiv hquad 0 hk_pure hk_pure, zero_mul]
          dsimp [w] at hip
          rw [pureIp_add_left 𝒜 e he hdiv hquad
              (pure_add 𝒜 e he hdiv hquad (pure_smul 𝒜 e hi_pure _) (pure_smul 𝒜 e hj_pure _))
              (pure_smul 𝒜 e hk_pure _) hk_pure,
            pureIp_add_left 𝒜 e he hdiv hquad
              (pure_smul 𝒜 e hi_pure _) (pure_smul 𝒜 e hj_pure _) hk_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hi_pure hk_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hj_pure hk_pure,
            pureIp_smul_left 𝒜 e he hdiv hquad _ hk_pure hk_pure,
            pureIp_symm 𝒜 e he hdiv hquad hi_pure hk_pure,
            pureIp_symm 𝒜 e he hdiv hquad hj_pure hk_pure,
            hk_ip_i, hk_ip_j, hk_ip_k, h0k] at hip
          linarith
        exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)
      let g : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₗ[ℝ] A :=
        { toFun := gFun
          invFun := fun x => Classical.choose (hsurj x)
          left_inv := fun p => hinj (Classical.choose_spec (hsurj (gFun p)))
          right_inv := fun x => Classical.choose_spec (hsurj x)
          map_add' := fun p1 p2 => by
            dsimp [gFun]
            simp only [add_smul]
            abel
          map_smul' := fun r p => by
            dsimp [gFun]
            simp only [smul_add, smul_smul] }
      have halgH (a1 b1 c1 d1 a2 b2 c2 d2 : ℝ) :
          algH.mul ((a1, b1), (c1, d1)) ((a2, b2), (c2, d2)) =
            ((a2 * a1 - b2 * b1 - c2 * c1 - d2 * d1,
              a2 * b1 + b2 * a1 + d2 * c1 - c2 * d1),
             (a2 * c1 - d2 * b1 + c2 * a1 + b2 * d1,
              a2 * d1 + c2 * b1 - b2 * c1 + d2 * a1)) := by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          simp [algH, algC, cdDouble, algR, conjC, cdConj, conjR] <;> ring
      refine realAlgIso_of_symm g fun ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ => ?_
      dsimp [g, gFun]
      rw [halgH]
      simp only [mul_add_left, mul_add_right, mul_smul_left, mul_smul_right,
        he.2.1, he.2.2, hi_sq, hj_sq, hk_sq, hij_anti, hik, hki, hjk, hkj]
      have hij : 𝒜.mul i j = k := rfl
      rw [hij]
      simp only [smul_add, smul_neg, sub_smul, add_smul, ← smul_smul]
      abel

end OMA.P_mo_401542

theorem OMA.solution : type_of% @OMA.S_mo_401542.main := by
  refine ⟨OMA.P_mo_401542.part1_R, OMA.P_mo_401542.part1_C, OMA.P_mo_401542.part1_H,
    OMA.P_mo_401542.part1_O, OMA.P_mo_401542.part1_S, OMA.P_mo_401542.part2_hopf_2d,
    OMA.P_mo_401542.part3_algCConj,
    ⟨OMA.P_mo_401542.part4_props, OMA.P_mo_401542.part4_iso_H,
     OMA.P_mo_401542.part4_non_alt, OMA.P_mo_401542.part4_non_iso⟩,
    OMA.P_mo_401542.part5_frobenius⟩
