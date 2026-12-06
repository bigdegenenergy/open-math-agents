import OMAStatements.S_mo_462489

open scoped unitInterval Polynomial
open OMA.S_mo_462489

namespace OMA.P_mo_462489

noncomputable section

-- Part 1: Abstract relative homotopy

lemma part1 {G H P : Type} [Group G] [Group H] [Group P]
    (act : G →* H) (start finish : P →* H)
    (hconst : ∀ h : H, ∃ p, start p = h ∧ finish p = h) :
    Equivalence (RelativeHomotopic act start finish) ∧
    (∀ a b c d, RelativeHomotopic act start finish a b →
      RelativeHomotopic act start finish c d → RelativeHomotopic act start finish (a * c) (b * d)) ∧
    (∀ g, g ∈ identityClass act start finish ↔ RelativeHomotopic act start finish 1 g) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a
    exact hconst (act a)
  · rintro a b ⟨p, hp0, hp1⟩
    obtain ⟨ca, hca0, hca1⟩ := hconst (act a)
    obtain ⟨cb, hcb0, hcb1⟩ := hconst (act b)
    refine ⟨cb * p⁻¹ * ca, ?_, ?_⟩
    · simp [hcb0, hp0, hca0]
    · simp [hcb1, hp1, hca1]
  · rintro a b c ⟨p, hp0, hp1⟩ ⟨q, hq0, hq1⟩
    obtain ⟨cb, hcb0, hcb1⟩ := hconst (act b)
    refine ⟨p * cb⁻¹ * q, ?_, ?_⟩
    · simp [hp0, hcb0, hq0]
    · simp [hp1, hcb1, hq1]
  · rintro a b c d ⟨p, hp0, hp1⟩ ⟨q, hq0, hq1⟩
    refine ⟨p * q, ?_, ?_⟩
    · simp [hp0, hq0]
    · simp [hp1, hq1]
  · intro g
    simp [identityClass, RelativeHomotopic, Subgroup.mem_comap, Subgroup.mem_map, MonoidHom.mem_ker]

-- Part 2: Continuity via evaluation on vectors

lemma part2 (n : ℕ) (a b : Orthogonal n) :
    RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) a b ↔
      ∃ f : I → Orthogonal n, f 0 = a ∧ f 1 = b ∧
        ∀ x : Fin n → ℝ, Continuous (fun t => (f t).val.mulVec x) := by
  constructor
  · rintro ⟨f, hf0, hf1⟩
    refine ⟨f, hf0, hf1, fun x => ?_⟩
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum _ fun j _ => ?_
    have hcont : Continuous (fun t : I => (f t).val) :=
      continuous_subtype_val.comp f.continuous
    exact (((continuous_apply j).comp ((continuous_apply i).comp hcont)).mul continuous_const)
  · rintro ⟨f, hf0, hf1, hcont⟩
    have hfcont : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i => continuous_pi fun j => ?_
      have hj := (continuous_apply i).comp (hcont (Pi.single j 1))
      have heq : (fun t : I => (f t).val i j) = (fun t : I => ((f t).val.mulVec (Pi.single j 1)) i) := by
        funext t
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [heq]
      exact hj
    exact ⟨⟨f, hfcont⟩, hf0, hf1⟩

-- Part 3: Path-connectedness of SO(n) inside O(n)

def givensMatrix (n : ℕ) (i j : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c =>
    if r = i ∧ c = i then Real.cos θ
    else if r = i ∧ c = j then -Real.sin θ
    else if r = j ∧ c = i then Real.sin θ
    else if r = j ∧ c = j then Real.cos θ
    else if r = c then 1
    else 0

lemma givensMatrix_zero (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    givensMatrix n i j 0 = 1 := by
  ext r c
  simp only [givensMatrix, Matrix.of_apply, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.one_apply]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hci : c = i <;> by_cases hcj : c = j <;>
    by_cases hrc : r = c <;>
    simp_all

lemma givensMatrix_transpose (n : ℕ) (i j : Fin n) (hij : i ≠ j) (θ : ℝ) :
    (givensMatrix n i j θ).transpose = givensMatrix n i j (-θ) := by
  ext r c
  simp only [Matrix.transpose_apply, givensMatrix, Matrix.of_apply, Real.cos_neg, Real.sin_neg, neg_neg]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hci : c = i <;> by_cases hcj : c = j <;>
    by_cases hrc : r = c <;>
    simp_all [Ne.symm]

lemma givensMatrix_mul (n : ℕ) (i j : Fin n) (hij : i ≠ j) (θ₁ θ₂ : ℝ) :
    givensMatrix n i j θ₁ * givensMatrix n i j θ₂ = givensMatrix n i j (θ₁ + θ₂) := by
  ext r c
  simp only [Matrix.mul_apply, givensMatrix, Matrix.of_apply]
  by_cases hri : r = i
  · subst hri
    have hsum : ∀ k : Fin n, k ≠ r → k ≠ j →
        (if r = r ∧ k = r then Real.cos θ₁
          else if r = r ∧ k = j then -Real.sin θ₁
          else if r = j ∧ k = r then Real.sin θ₁
          else if r = j ∧ k = j then Real.cos θ₁
          else if r = k then 1 else 0) *
        (if k = r ∧ c = r then Real.cos θ₂
          else if k = r ∧ c = j then -Real.sin θ₂
          else if k = j ∧ c = r then Real.sin θ₂
          else if k = j ∧ c = j then Real.cos θ₂
          else if k = c then 1 else 0) = 0 := by
      intro k hkr hkj
      simp [hkr, hkj, hij, hkr.symm]
    rw [Finset.sum_eq_add r j hij (by
      intro k _ ⟨hkr, hkj⟩
      exact hsum k hkr hkj) (fun h => absurd (Finset.mem_univ r) h) (fun h => absurd (Finset.mem_univ j) h)]
    by_cases hcr : c = r
    · subst hcr
      simp [hij, hij.symm, Real.cos_add, sub_eq_add_neg]
    · by_cases hcj : c = j
      · subst hcj
        simp [hij, hij.symm, Real.sin_add]
      · simp [hij, hij.symm, hcr, hcj, Ne.symm hcr, Ne.symm hcj]
  · by_cases hrj : r = j
    · subst hrj
      have hsum : ∀ k : Fin n, k ≠ i → k ≠ r →
          (if r = i ∧ k = i then Real.cos θ₁
            else if r = i ∧ k = r then -Real.sin θ₁
            else if r = r ∧ k = i then Real.sin θ₁
            else if r = r ∧ k = r then Real.cos θ₁
            else if r = k then 1 else 0) *
          (if k = i ∧ c = i then Real.cos θ₂
            else if k = i ∧ c = r then -Real.sin θ₂
            else if k = r ∧ c = i then Real.sin θ₂
            else if k = r ∧ c = r then Real.cos θ₂
            else if k = c then 1 else 0) = 0 := by
        intro k hki hkr
        simp [hki, hkr, hij, hij.symm, hkr.symm]
      rw [Finset.sum_eq_add i r hij (by
        intro k _ ⟨hki, hkr⟩
        exact hsum k hki hkr) (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ r) h)]
      by_cases hci : c = i
      · subst hci
        simp [hij, hij.symm, Real.sin_add]
      · by_cases hcr : c = r
        · subst hcr
          simp [hij, hij.symm, Real.cos_add]
          ring
        · simp [hij, hij.symm, hci, hcr, Ne.symm hci, Ne.symm hcr]
    · rw [Finset.sum_eq_single r]
      · simp [hri, hrj]
      · intro k _ hkr
        simp [hri, hrj, hkr.symm]
      · intro hr
        exact absurd (Finset.mem_univ r) hr

lemma givensMatrix_mem_orthogonal (n : ℕ) (i j : Fin n) (hij : i ≠ j) (θ : ℝ) :
    givensMatrix n i j θ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  rw [givensMatrix_transpose n i j hij θ, givensMatrix_mul n i j hij (-θ) θ, neg_add_cancel,
    givensMatrix_zero n i j hij]

def givensOrthogonal (n : ℕ) (i j : Fin n) (hij : i ≠ j) (θ : ℝ) : Orthogonal n :=
  ⟨givensMatrix n i j θ, givensMatrix_mem_orthogonal n i j hij θ⟩

lemma givensOrthogonal_homotopic (n : ℕ) (i j : Fin n) (hij : i ≠ j) (θ : ℝ) :
    RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1
      (givensOrthogonal n i j hij θ) := by
  let f : C(I, Orthogonal n) :=
    ⟨fun t => givensOrthogonal n i j hij ((t : ℝ) * θ), by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun r => continuous_pi fun c => ?_
      simp only [givensOrthogonal, givensMatrix, Matrix.of_apply]
      have harg : Continuous (fun t : I => (t : ℝ) * θ) :=
        continuous_subtype_val.mul continuous_const
      split_ifs
      · exact Real.continuous_cos.comp harg
      · exact (Real.continuous_sin.comp harg).neg
      · exact Real.continuous_sin.comp harg
      · exact Real.continuous_cos.comp harg
      · exact continuous_const
      · exact continuous_const⟩
  refine ⟨f, ?_, ?_⟩
  · ext r c
    change givensMatrix n i j ((0 : ℝ) * θ) r c = (1 : Matrix (Fin n) (Fin n) ℝ) r c
    rw [zero_mul, givensMatrix_zero n i j hij]
  · ext r c
    change givensMatrix n i j ((1 : ℝ) * θ) r c = givensMatrix n i j θ r c
    rw [one_mul]

lemma givensMatrix_mul_apply_left (n : ℕ) (i j : Fin n) (hij : i ≠ j) (θ : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n) :
    (givensMatrix n i j θ * M) i c = Real.cos θ * M i c - Real.sin θ * M j c ∧
    (givensMatrix n i j θ * M) j c = Real.sin θ * M i c + Real.cos θ * M j c ∧
    ∀ r, r ≠ i → r ≠ j → (givensMatrix n i j θ * M) r c = M r c := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply, givensMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_add i j hij (by
      intro k _ ⟨hki, hkj⟩
      simp [hki, hkj, hij, hki.symm]) (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)]
    simp [hij, hij.symm, sub_eq_add_neg]
  · simp only [Matrix.mul_apply, givensMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_add i j hij (by
      intro k _ ⟨hki, hkj⟩
      simp [hki, hkj, hij, hij.symm, hkj.symm]) (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)]
    simp [hij, hij.symm]
  · intro r hri hrj
    simp only [Matrix.mul_apply, givensMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · simp [hri, hrj]
    · intro k _ hkr
      simp [hri, hrj, hkr.symm]
    · intro hr
      exact absurd (Finset.mem_univ r) hr

lemma exists_rotation_angle (x y : ℝ) :
    ∃ θ : ℝ, Real.sin θ * x + Real.cos θ * y = 0 ∧ 0 ≤ Real.cos θ * x - Real.sin θ * y := by
  by_cases hxy : x = 0 ∧ y = 0
  · refine ⟨0, ?_, ?_⟩ <;> simp [hxy.1, hxy.2]
  · let z : ℂ := ⟨x, -y⟩
    have hz : z ≠ 0 := by
      intro h0
      apply hxy
      have hre : z.re = 0 := by rw [h0]; rfl
      have him : z.im = 0 := by rw [h0]; rfl
      exact ⟨hre, neg_eq_zero.mp him⟩
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_ne : ‖z‖ ≠ 0 := hnorm_pos.ne'
    refine ⟨z.arg, ?_, ?_⟩
    · rw [Complex.sin_arg, Complex.cos_arg hz]
      change (-y / ‖z‖) * x + (x / ‖z‖) * y = 0
      ring
    · rw [Complex.cos_arg hz, Complex.sin_arg]
      change 0 ≤ (x / ‖z‖) * x - (-y / ‖z‖) * y
      have hsq : (x / ‖z‖) * x - (-y / ‖z‖) * y = (x ^ 2 + y ^ 2) / ‖z‖ := by ring
      rw [hsq]
      exact div_nonneg (by positivity) hnorm_pos.le

lemma part3_forward (n : ℕ) (a : Orthogonal n)
    (h : RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1 a) :
    a.val ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨a.2, ?_⟩
  rcases h with ⟨f, hf0, hf1⟩
  change f 0 = 1 at hf0
  change f 1 = a at hf1
  let g : I → ℝ := fun t => (f t).val.det
  have hg_cont : Continuous g :=
    (continuous_id.matrix_det).comp (continuous_subtype_val.comp f.continuous)
  have hg_pm : ∀ t : I, g t = 1 ∨ g t = -1 := by
    intro t
    have hmul : g t * g t = 1 := by
      have horth := (f t).2
      rw [Matrix.mem_orthogonalGroup_iff] at horth
      have hdet := congrArg Matrix.det horth
      simpa [g, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using hdet
    exact mul_self_eq_one_iff.mp hmul
  have hg0 : g 0 = 1 := by
    change (f 0).val.det = 1
    rw [hf0]
    exact Matrix.det_one
  have hpre : IsClopen (g ⁻¹' {1}) := by
    constructor
    · exact isClosed_singleton.preimage hg_cont
    · have heq : g ⁻¹' {1} = g ⁻¹' Set.Ioi (0 : ℝ) := by
        ext t
        rcases hg_pm t with ht | ht
        · simp [ht]
        · simp [ht]
          norm_num
      rw [heq]
      exact isOpen_Ioi.preimage hg_cont
  have huniv : g ⁻¹' {1} = Set.univ :=
    isClopen_iff.mp hpre |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, hg0⟩)
  have h1 : (1 : I) ∈ g ⁻¹' {1} := by rw [huniv]; trivial
  change (f 1).val.det = 1 at h1
  rwa [hf1] at h1

lemma orthogonal_const (n : ℕ) (h : Orthogonal n) :
    ∃ p : C(I, Orthogonal n), orthogonalEval n 0 p = h ∧ orthogonalEval n 1 p = h :=
  ⟨ContinuousMap.const I h, rfl, rfl⟩

lemma orthogonal_homotopic_mul (n : ℕ) {a b : Orthogonal n}
    (ha : RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1 a)
    (hb : RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1 b) :
    RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1 (a * b) := by
  have h1 := (part1 (MonoidHom.id (Orthogonal n)) (orthogonalEval n 0) (orthogonalEval n 1)
    (orthogonal_const n)).2.1 1 a 1 b ha hb
  simpa using h1

lemma orthogonal_homotopic_inv (n : ℕ) {a : Orthogonal n}
    (ha : RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1 a) :
    RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1 a⁻¹ := by
  have hmem := (part1 (MonoidHom.id (Orthogonal n)) (orthogonalEval n 0) (orthogonalEval n 1)
    (orthogonal_const n)).2.2
  exact (hmem a⁻¹).mp ((identityClass (MonoidHom.id (Orthogonal n))
    (orthogonalEval n 0) (orthogonalEval n 1)).inv_mem ((hmem a).mpr ha))

lemma exists_givens_clear_col0 (k : ℕ) (a : Orthogonal (k + 1)) :
    ∀ m : ℕ, m ≤ k →
      ∃ g : Orthogonal (k + 1),
        RelativeHomotopic (MonoidHom.id _) (orthogonalEval (k + 1) 0) (orthogonalEval (k + 1) 1) 1 g ∧
        (∀ j : Fin k, j.val < m → (g * a).val j.succ 0 = 0) ∧
        (0 < m → 0 ≤ (g * a).val 0 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨1, (part1 (MonoidHom.id _) (orthogonalEval (k + 1) 0) (orthogonalEval (k + 1) 1)
      (orthogonal_const (k + 1))).1.refl 1, ?_, ?_⟩
    · intro j hj
      exact absurd hj (Nat.not_lt_zero _)
    · intro h0
      exact absurd h0 (lt_irrefl 0)
  | succ m ih =>
    intro hm
    obtain ⟨g, hg_hom, hg_zero, _⟩ := ih (Nat.le_of_succ_le hm)
    let jm : Fin k := ⟨m, hm⟩
    let i0 : Fin (k + 1) := 0
    let j0 : Fin (k + 1) := jm.succ
    have hij : i0 ≠ j0 := (Fin.succ_ne_zero jm).symm
    obtain ⟨θ, hθ_zero, hθ_nonneg⟩ := exists_rotation_angle ((g * a).val i0 0) ((g * a).val j0 0)
    let r : Orthogonal (k + 1) := givensOrthogonal (k + 1) i0 j0 hij θ
    have hr_hom := givensOrthogonal_homotopic (k + 1) i0 j0 hij θ
    refine ⟨r * g, orthogonal_homotopic_mul (k + 1) hr_hom hg_hom, ?_, ?_⟩
    · intro j hj
      have hmul : (r * g * a).val = givensMatrix (k + 1) i0 j0 θ * (g * a).val := by
        simp [mul_assoc, r, givensOrthogonal]
      rw [hmul]
      have happ := givensMatrix_mul_apply_left (k + 1) i0 j0 hij θ (g * a).val 0
      by_cases hjm : j = jm
      · subst hjm
        rw [happ.2.1]
        exact hθ_zero
      · have hjlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h => hjm (Fin.ext h))
        have hne1 : j.succ ≠ i0 := Fin.succ_ne_zero j
        have hne2 : j.succ ≠ j0 := fun h => hjm (Fin.succ_injective _ h)
        rw [happ.2.2 j.succ hne1 hne2]
        exact hg_zero j hjlt
    · intro _
      have hmul : (r * g * a).val = givensMatrix (k + 1) i0 j0 θ * (g * a).val := by
        simp [mul_assoc, r, givensOrthogonal]
      rw [hmul]
      have happ := givensMatrix_mul_apply_left (k + 1) i0 j0 hij θ (g * a).val 0
      rw [happ.1]
      exact hθ_nonneg

def blockLiftMatrix (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r c =>
    Fin.cases
      (Fin.cases 1 (fun _ => 0) c)
      (fun r' => Fin.cases 0 (fun c' => B r' c') c)
      r

lemma blockLiftMatrix_mem_orthogonal (k : ℕ) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : B ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    blockLiftMatrix k B ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hB ⊢
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockLiftMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun c' => ?_) c
  · simp
  · simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  · simp [Fin.succ_ne_zero]
  · simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, Fin.succ_inj]
    have hrc := congrFun (congrFun hB r') c'
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hrc

lemma blockLiftMatrix_one (k : ℕ) :
    blockLiftMatrix k (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  ext r c
  simp only [blockLiftMatrix, Matrix.of_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun c' => ?_) c <;>
    simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj]

lemma part3_backward : ∀ (n : ℕ) (a : Orthogonal n),
    a.val ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ →
    RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1 a := by
  intro n
  induction n with
  | zero =>
    intro a _
    have ha : a = 1 := Subtype.ext (Matrix.ext fun i => i.elim0)
    rw [ha]
    exact (part1 (MonoidHom.id _) (orthogonalEval 0 0) (orthogonalEval 0 1)
      (orthogonal_const 0)).1.refl 1
  | succ k ih =>
    intro a ha
    have hadet : a.val.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp ha).2
    obtain ⟨g, hg_hom, hg_zero, hg_nonneg⟩ := exists_givens_clear_col0 k a k le_rfl
    let b : Orthogonal (k + 1) := g * a
    have hgdet : g.val.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp (part3_forward (k + 1) g hg_hom)).2
    have hbdet : b.val.det = 1 := by
      change (g.val * a.val).det = 1
      rw [Matrix.det_mul, hgdet, hadet, one_mul]
    have hb_col : ∀ j : Fin k, b.val j.succ 0 = 0 := fun j => hg_zero j j.isLt
    have hb00 : b.val 0 0 = 1 := by
      cases k with
      | zero =>
        have hdet1 : b.val.det = b.val 0 0 := by
          rw [Matrix.det_fin_one]
        linarith
      | succ k' =>
        have hnonneg : 0 ≤ b.val 0 0 := hg_nonneg (Nat.succ_pos k')
        have hcol_norm : ∑ i : Fin (k' + 2), b.val i 0 * b.val i 0 = 1 := by
          have hb_orth' := b.2
          rw [Matrix.mem_orthogonalGroup_iff'] at hb_orth'
          have h := congrFun (congrFun hb_orth' 0) 0
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
        rw [Fin.sum_univ_succ] at hcol_norm
        have hrest : ∑ j : Fin (k' + 1), b.val j.succ 0 * b.val j.succ 0 = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hb_col j, mul_zero]
        rw [hrest, add_zero] at hcol_norm
        rcases mul_self_eq_one_iff.mp hcol_norm with h1 | hm1
        · exact h1
        · linarith
    have hb_row : ∀ j : Fin k, b.val 0 j.succ = 0 := by
      have hrow_norm : ∑ c : Fin (k + 1), b.val 0 c * b.val 0 c = 1 := by
        have hb_orth := b.2
        rw [Matrix.mem_orthogonalGroup_iff] at hb_orth
        have h := congrFun (congrFun hb_orth 0) 0
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
      rw [Fin.sum_univ_succ, hb00, one_mul] at hrow_norm
      have hrest : ∑ j : Fin k, b.val 0 j.succ * b.val 0 j.succ = 0 := by linarith
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (b.val 0 i.succ))).mp
        hrest j (Finset.mem_univ j)
      exact mul_self_eq_zero.mp hj
    let b' : Matrix (Fin k) (Fin k) ℝ := b.val.submatrix Fin.succ Fin.succ
    have hb_eq_lift : b.val = blockLiftMatrix k b' := by
      ext r c
      simp only [blockLiftMatrix, Matrix.of_apply, b', Matrix.submatrix_apply]
      refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun c' => ?_) c
      · exact hb00
      · exact hb_row c'
      · exact hb_col r'
      · rfl
    have hb'_orth : b' ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext r c
      have hb_orth := b.2
      rw [Matrix.mem_orthogonalGroup_iff] at hb_orth
      have h := congrFun (congrFun hb_orth r.succ) c.succ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj] at h ⊢
      rw [Fin.sum_univ_succ] at h
      rw [hb_col r, hb_col c, mul_zero, zero_add] at h
      exact h
    have hb'_det : b'.det = 1 := by
      have hexp := Matrix.det_succ_column_zero b.val
      rw [Fin.sum_univ_succ] at hexp
      have hrest : ∑ i : Fin k, (-1 : ℝ) ^ (i.succ : ℕ) * b.val i.succ 0 *
          (b.val.submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hb_col i, mul_zero, zero_mul]
      rw [hrest, add_zero] at hexp
      simp only [Fin.val_zero, pow_zero, one_mul, hb00, Fin.succAbove_zero] at hexp
      linarith
    obtain ⟨f', hf'0, hf'1⟩ := ih ⟨b', hb'_orth⟩ (Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hb'_orth, hb'_det⟩)
    let f : C(I, Orthogonal (k + 1)) :=
      ⟨fun t => ⟨blockLiftMatrix k (f' t).val, blockLiftMatrix_mem_orthogonal k (f' t).2⟩, by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun r => continuous_pi fun c => ?_
        simp only [blockLiftMatrix, Matrix.of_apply]
        refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun c' => ?_) c
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · have hcont : Continuous (fun t : I => (f' t).val) :=
            continuous_subtype_val.comp f'.continuous
          exact (continuous_apply c').comp ((continuous_apply r').comp hcont)⟩
    have hb_hom : RelativeHomotopic (MonoidHom.id _) (orthogonalEval (k + 1) 0) (orthogonalEval (k + 1) 1) 1 b := by
      change f' 0 = 1 at hf'0
      change f' 1 = ⟨b', hb'_orth⟩ at hf'1
      refine ⟨f, ?_, ?_⟩
      · apply Subtype.ext
        change blockLiftMatrix k (f' 0).val = 1
        rw [hf'0]
        exact blockLiftMatrix_one k
      · apply Subtype.ext
        change blockLiftMatrix k (f' 1).val = b.val
        rw [hf'1, ← hb_eq_lift]
    have ha_eq : a = g⁻¹ * b := by
      simp [b]
    rw [ha_eq]
    exact orthogonal_homotopic_mul (k + 1) (orthogonal_homotopic_inv (k + 1) hg_hom) hb_hom

lemma part3 (n : ℕ) (a : Orthogonal n) :
    RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1 a ↔
      a.val ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  ⟨part3_forward n a, part3_backward n a⟩

-- Part 4: Polynomial homotopy in GL(n, F)

lemma poly_const (F : Type) [Field F] (n : ℕ) (h : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ p : Matrix.GeneralLinearGroup (Fin n) F[X],
      polynomialEval n (0 : F) p = h ∧ polynomialEval n (1 : F) p = h := by
  let p := Matrix.GeneralLinearGroup.map (Polynomial.C : F →+* F[X]) h
  refine ⟨p, ?_, ?_⟩
  · apply Units.ext
    ext i j
    simp [p, polynomialEval, Matrix.GeneralLinearGroup.map]
  · apply Units.ext
    ext i j
    simp [p, polynomialEval, Matrix.GeneralLinearGroup.map]

lemma part4_forward (F : Type) [Field F] (n : ℕ) (a : Matrix.GeneralLinearGroup (Fin n) F)
    (h : RelativeHomotopic (MonoidHom.id _) (polynomialEval n (0 : F)) (polynomialEval n (1 : F)) 1 a) :
    Matrix.GeneralLinearGroup.det a = 1 := by
  rcases h with ⟨p, hp0, hp1⟩
  simp only [MonoidHom.id_apply] at hp0 hp1
  have hunit : IsUnit (p.val.det) := by
    exact ⟨Matrix.GeneralLinearGroup.det p, rfl⟩
  have hdeg : p.val.det.degree = 0 := Polynomial.isUnit_iff_degree_eq_zero.mp hunit
  have hC : p.val.det = Polynomial.C (p.val.det.coeff 0) :=
    Polynomial.eq_C_of_degree_eq_zero hdeg
  have heval : ∀ t : F, (polynomialEval n t p).val.det = p.val.det.eval t := by
    intro t
    change ((Polynomial.evalRingHom t).mapMatrix p.val).det = p.val.det.eval t
    rw [← RingHom.map_det]
    rfl
  have h0 : p.val.det.coeff 0 = 1 := by
    have h1 := heval 0
    rw [hp0, Units.val_one, Matrix.det_one] at h1
    rw [hC, Polynomial.eval_C] at h1
    exact h1.symm
  have h1 : a.val.det = 1 := by
    have h2 := heval 1
    rw [hp1] at h2
    rw [hC, h0, Polynomial.eval_C] at h2
    exact h2
  exact Units.ext h1

def polyTransvection (F : Type) [Field F] (n : ℕ) (i j : Fin n) (hij : i ≠ j) (c : F) :
    Matrix.GeneralLinearGroup (Fin n) F[X] where
  val := Matrix.transvection i j (Polynomial.C c * Polynomial.X)
  inv := Matrix.transvection i j (-(Polynomial.C c * Polynomial.X))
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel, Matrix.transvection_zero]

lemma polyTransvection_eval_zero (F : Type) [Field F] (n : ℕ) (i j : Fin n) (hij : i ≠ j) (c : F) :
    polynomialEval n (0 : F) (polyTransvection F n i j hij c) = 1 := by
  apply Units.ext
  ext r s
  change Polynomial.eval 0 ((Matrix.transvection i j (Polynomial.C c * Polynomial.X)) r s) =
    (1 : Matrix (Fin n) (Fin n) F) r s
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply,
    Polynomial.eval_add]
  split_ifs <;> simp

lemma polyTransvection_eval_one (F : Type) [Field F] (n : ℕ) (i j : Fin n) (hij : i ≠ j) (c : F) :
    (polynomialEval n (1 : F) (polyTransvection F n i j hij c)).val = Matrix.transvection i j c := by
  ext r s
  change Polynomial.eval 1 ((Matrix.transvection i j (Polynomial.C c * Polynomial.X)) r s) =
    Matrix.transvection i j c r s
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply,
    Polynomial.eval_add]
  split_ifs <;> simp

def PolyHomotopicMatrix (F : Type) [Field F] (n : ℕ) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ p : Matrix.GeneralLinearGroup (Fin n) F[X],
    polynomialEval n (0 : F) p = 1 ∧ (polynomialEval n (1 : F) p).val = M

lemma polyHomotopicMatrix_one (F : Type) [Field F] (n : ℕ) :
    PolyHomotopicMatrix F n 1 :=
  ⟨1, map_one _, by simp⟩

lemma polyHomotopicMatrix_mul (F : Type) [Field F] (n : ℕ) {A B : Matrix (Fin n) (Fin n) F}
    (hA : PolyHomotopicMatrix F n A) (hB : PolyHomotopicMatrix F n B) :
    PolyHomotopicMatrix F n (A * B) := by
  rcases hA with ⟨p, hp0, hp1⟩
  rcases hB with ⟨q, hq0, hq1⟩
  refine ⟨p * q, ?_, ?_⟩
  · simp [hp0, hq0]
  · simp [hp1, hq1]

lemma polyHomotopicMatrix_transvection (F : Type) [Field F] (n : ℕ)
    (i j : Fin n) (hij : i ≠ j) (c : F) :
    PolyHomotopicMatrix F n (Matrix.transvection i j c) :=
  ⟨polyTransvection F n i j hij c,
    polyTransvection_eval_zero F n i j hij c,
    polyTransvection_eval_one F n i j hij c⟩

def diagPair (F : Type) [Field F] (n : ℕ) (i j : Fin n) (u : F) : Fin n → F :=
  fun k => if k = i then u else if k = j then u⁻¹ else 1

lemma transvection_whitehead (F : Type) [Field F] (n : ℕ) (i j : Fin n) (hij : i ≠ j)
    {u : F} (hu : u ≠ 0) :
    Matrix.transvection i j u * Matrix.transvection j i (-u⁻¹) * Matrix.transvection i j u *
      (Matrix.transvection i j (-1) * Matrix.transvection j i 1 * Matrix.transvection i j (-1)) =
      Matrix.diagonal (diagPair F n i j u) := by
  have hW : ∀ v : F, v ≠ 0 →
      Matrix.transvection i j v * (Matrix.transvection j i (-v⁻¹) * Matrix.transvection i j v) =
      Matrix.of (fun r c =>
        if r = i ∧ c = j then v
        else if r = j ∧ c = i then -v⁻¹
        else if r = c ∧ r ≠ i ∧ r ≠ j then 1
        else 0) := by
    intro v hv
    ext r c
    by_cases hri : r = i
    · subst hri
      rw [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne j r r c hij,
        Matrix.transvection_mul_apply_same]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single,
        Matrix.of_apply, hij, hij.symm, and_true, true_and, false_and, ↓reduceIte]
      by_cases hcr : r = c
      · subst hcr
        simp only [↓reduceIte, hij, hij.symm, add_zero, zero_add, mul_add, ne_eq, not_true_eq_false,
          true_and, false_and]
        field_simp [hv]
        ring
      · by_cases hcj : j = c
        · subst hcj
          simp only [↓reduceIte, hij, hij.symm, zero_add]
          field_simp [hv]
          ring
        · simp [hcr, hcj, Ne.symm hcj]
    · by_cases hrj : r = j
      · subst hrj
        rw [Matrix.transvection_mul_apply_of_ne i r r c hij.symm, Matrix.transvection_mul_apply_same]
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single,
          Matrix.of_apply, hij, hij.symm, and_true, true_and, false_and, ↓reduceIte]
        by_cases hci : i = c
        · subst hci
          simp [hij, hij.symm]
        · by_cases hcr : r = c
          · subst hcr
            simp only [↓reduceIte, hij, hij.symm, zero_add, ne_eq, not_true_eq_false, and_false]
            field_simp [hv]
            ring
          · simp [hci, hcr, Ne.symm hci, Ne.symm hcr]
      · rw [Matrix.transvection_mul_apply_of_ne i j r c hri,
          Matrix.transvection_mul_apply_of_ne j i r c hrj]
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single,
          Matrix.of_apply, hri, hrj, Ne.symm hri, false_and, ↓reduceIte, add_zero, ne_eq,
          not_false_eq_true, and_true]
  have h1 : (-(-1 : F)⁻¹) = 1 := by simp
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hWu := hW u hu
  have hW1 := hW (-1) hm1
  rw [h1] at hW1
  rw [Matrix.mul_assoc (Matrix.transvection i j u), hWu,
    Matrix.mul_assoc (Matrix.transvection i j (-1)), hW1]
  ext r c
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, diagPair]
  by_cases hri : r = i
  · subst hri
    rw [Finset.sum_eq_single j]
    · by_cases hcr : c = r
      · subst hcr; simp [hij]
      · simp [hcr, hij.symm, Ne.symm hcr]
    · intro k _ hkj; simp [hkj, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · by_cases hrj : r = j
    · subst hrj
      rw [Finset.sum_eq_single i]
      · by_cases hcr : c = r
        · subst hcr; simp [hij, hri]
        · simp [hcr, hij, Ne.symm hcr]
      · intro k _ hki; simp [hki, hij.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_single r]
      · by_cases hrc : r = c
        · subst hrc; simp [hri, hrj]
        · simp [hrc, hri, hrj]
      · intro k _ hkr; simp [hri, hrj, hkr.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr

lemma polyHomotopicMatrix_diagPair (F : Type) [Field F] (n : ℕ) (i j : Fin n) (hij : i ≠ j)
    {u : F} (hu : u ≠ 0) :
    PolyHomotopicMatrix F n (Matrix.diagonal (diagPair F n i j u)) := by
  rw [← transvection_whitehead F n i j hij hu]
  refine polyHomotopicMatrix_mul F n
    (polyHomotopicMatrix_mul F n
      (polyHomotopicMatrix_mul F n
        (polyHomotopicMatrix_transvection F n i j hij u)
        (polyHomotopicMatrix_transvection F n j i hij.symm (-u⁻¹)))
      (polyHomotopicMatrix_transvection F n i j hij u))
    (polyHomotopicMatrix_mul F n
      (polyHomotopicMatrix_mul F n
        (polyHomotopicMatrix_transvection F n i j hij (-1))
        (polyHomotopicMatrix_transvection F n j i hij.symm 1))
      (polyHomotopicMatrix_transvection F n i j hij (-1)))

lemma polyHomotopicMatrix_diagonal (F : Type) [Field F] (n : ℕ) (D : Fin n → F)
    (hD : (Matrix.diagonal D).det = 1) :
    PolyHomotopicMatrix F n (Matrix.diagonal D) := by
  cases n with
  | zero =>
    have h1 : Matrix.diagonal D = 1 := Matrix.ext fun i => i.elim0
    rw [h1]
    exact polyHomotopicMatrix_one F 0
  | succ k =>
    rw [Matrix.det_diagonal] at hD
    have hD_ne : ∀ j : Fin (k + 1), D j ≠ 0 := by
      intro j hj
      have hprod0 : ∏ i : Fin (k + 1), D i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hj
      rw [hprod0] at hD
      exact zero_ne_one hD
    let f : Fin k → Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
      fun i => Matrix.diagonal (diagPair F (k + 1) i.castSucc (Fin.last k) (D i.castSucc))
    have hdiag_list : ∀ l : List (Fin k),
        (l.map f).prod =
        Matrix.diagonal (fun r => (l.map fun i => diagPair F (k + 1) i.castSucc (Fin.last k) (D i.castSucc) r).prod) := by
      intro l
      induction l with
      | nil =>
        simp
      | cons a l ih =>
        rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
        congr 1
    have hprod_eq : ((List.finRange k).map f).prod = Matrix.diagonal D := by
      rw [hdiag_list (List.finRange k)]
      congr 1
      ext r
      have hlist_eq : ((List.finRange k).map fun i => diagPair F (k + 1) i.castSucc (Fin.last k) (D i.castSucc) r).prod =
          ∏ i : Fin k, diagPair F (k + 1) i.castSucc (Fin.last k) (D i.castSucc) r := by
        rw [← Fin.prod_univ_def]
      rw [hlist_eq]
      refine Fin.lastCases ?_ (fun i₀ => ?_) r
      · have hlast : ∀ i : Fin k,
            diagPair F (k + 1) i.castSucc (Fin.last k) (D i.castSucc) (Fin.last k) = (D i.castSucc)⁻¹ := by
          intro i
          simp [diagPair, (Fin.castSucc_lt_last i).ne']
        simp_rw [hlast, Finset.prod_inv_distrib]
        rw [Fin.prod_univ_castSucc] at hD
        exact inv_eq_of_mul_eq_one_right hD
      · rw [Finset.prod_eq_single i₀]
        · simp [diagPair]
        · intro i _ hi
          have h1 : i₀.castSucc ≠ i.castSucc := fun h => hi (Fin.castSucc_injective k h).symm
          have h2 : i₀.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i₀).ne
          simp [diagPair, h1, h2]
        · intro hi
          exact absurd (Finset.mem_univ i₀) hi
    rw [← hprod_eq]
    have hsub : ∀ l : List (Fin k), PolyHomotopicMatrix F (k + 1) (l.map f).prod := by
      intro l
      induction l with
      | nil =>
        simpa using polyHomotopicMatrix_one F (k + 1)
      | cons a l ih =>
        rw [List.map_cons, List.prod_cons]
        exact polyHomotopicMatrix_mul F (k + 1)
          (polyHomotopicMatrix_diagPair F (k + 1) a.castSucc (Fin.last k)
            (Fin.castSucc_lt_last a).ne (hD_ne a.castSucc))
          ih
    exact hsub (List.finRange k)

lemma part4_backward (F : Type) [Field F] (n : ℕ) (a : Matrix.GeneralLinearGroup (Fin n) F)
    (h : Matrix.GeneralLinearGroup.det a = 1) :
    RelativeHomotopic (MonoidHom.id _) (polynomialEval n (0 : F)) (polynomialEval n (1 : F)) 1 a := by
  have hdet : a.val.det = 1 := congrArg Units.val h
  have hM : PolyHomotopicMatrix F n a.val := by
    refine Matrix.diagonal_transvection_induction (PolyHomotopicMatrix F n) a.val ?_ ?_ ?_
    · intro D hD
      rw [hdet] at hD
      exact polyHomotopicMatrix_diagonal F n D hD
    · intro t
      exact polyHomotopicMatrix_transvection F n t.i t.j t.hij t.c
    · intro A B hA hB
      exact polyHomotopicMatrix_mul F n hA hB
  rcases hM with ⟨p, hp0, hp1⟩
  exact ⟨p, hp0, Units.ext hp1⟩

lemma part4 (F : Type) [Field F] (n : ℕ) (a : Matrix.GeneralLinearGroup (Fin n) F) :
    RelativeHomotopic (MonoidHom.id _) (polynomialEval n (0 : F)) (polynomialEval n (1 : F)) 1 a ↔
      Matrix.GeneralLinearGroup.det a = 1 :=
  ⟨part4_forward F n a, part4_backward F n a⟩

-- Part 5: Permutation action homotopy

lemma part5 (n : ℕ) (p : Equiv.Perm (Fin n)) :
    RelativeHomotopic (permutationAction n) (orthogonalEval n 0) (orthogonalEval n 1) 1 p ↔
      p ∈ alternatingGroup (Fin n) := by
  have hrel : RelativeHomotopic (permutationAction n) (orthogonalEval n 0) (orthogonalEval n 1) 1 p ↔
      RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1 (permutationAction n p) := by
    simp [RelativeHomotopic]
  rw [hrel, part3 n (permutationAction n p), Matrix.mem_specialOrthogonalGroup_iff]
  have horth : (permutationAction n p).val ∈ Matrix.orthogonalGroup (Fin n) ℝ := (permutationAction n p).2
  rw [and_iff_right horth, Equiv.Perm.mem_alternatingGroup]
  change (p⁻¹.permMatrix ℝ).det = 1 ↔ Equiv.Perm.sign p = 1
  rw [Matrix.det_permutation, map_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
  · simp [h]
  · simp [h]
    norm_num

end

end OMA.P_mo_462489

theorem OMA.solution : type_of% @OMA.S_mo_462489.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G H P _ _ _ act start finish hconst
    exact OMA.P_mo_462489.part1 act start finish hconst
  · exact OMA.P_mo_462489.part2
  · exact OMA.P_mo_462489.part3
  · exact OMA.P_mo_462489.part4
  · exact OMA.P_mo_462489.part5
