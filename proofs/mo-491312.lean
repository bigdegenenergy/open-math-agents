import OMAStatements.S_mo_491312

namespace OMA.P_mo_491312

open S_mo_491312
open scoped ContDiff

noncomputable section

lemma pairing_snoc {n : ℕ} (p v : Vec n) (a b : ℝ) :
    pairing (Fin.snoc p a) (Fin.snoc v b) = pairing p v + a * b := by
  simp [pairing, Fin.sum_univ_castSucc]

lemma equator_vec {n : ℕ} (v : Vec n) :
    embedVec equatorCoeffs v = Fin.snoc v 0 := by
  simp [embedVec, equatorCoeffs]

def assemble {n : ℕ} (p : Sphere n) : (tangent p × ℝ) ≃ₗ[ℝ] tangent (equator p) where
  toFun x := equatorTangent p x.1 x.2
  invFun w := (⟨Fin.init w.val, by
    have h : pairing (embedVec equatorCoeffs p.val) w.val = 0 := w.property
    rw [equator_vec, ← Fin.snoc_init_self w.val, pairing_snoc, zero_mul, add_zero] at h
    exact h⟩, w.val (Fin.last n))
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      change Fin.init (Fin.snoc x.1.val x.2 : Vec (n + 1)) = x.1.val
      simp only [Fin.init_snoc]
    · change (Fin.snoc x.1.val x.2 : Vec (n + 1)) (Fin.last n) = x.2
      simp only [Fin.snoc_last]
  right_inv w := by
    apply Subtype.ext
    exact Fin.snoc_init_self _
  map_add' x y := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [equatorTangent]
  map_smul' a x := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [equatorTangent]

def block {n : ℕ} (p : Sphere n) : Aut p →* Aut (equator p) where
  toFun A := ((assemble p).symm.trans (A.prodCongr (LinearEquiv.refl ℝ ℝ))).trans (assemble p)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change assemble p ((assemble p).symm x) = x
    exact (assemble p).apply_symm_apply x
  map_mul' A B := by
    apply LinearEquiv.ext
    intro x
    change assemble p ((A * B).prodCongr (LinearEquiv.refl ℝ ℝ) ((assemble p).symm x)) =
      assemble p (A.prodCongr (LinearEquiv.refl ℝ ℝ)
        ((assemble p).symm
          (assemble p (B.prodCongr (LinearEquiv.refl ℝ ℝ) ((assemble p).symm x)))))
    simp [LinearEquiv.prodCongr_apply]

lemma block_apply {n : ℕ} (p : Sphere n) (A : Aut p) (v : tangent p) (z : ℝ) :
    block p A (equatorTangent p v z) = equatorTangent p (A v) z := by
  change assemble p (A.prodCongr (LinearEquiv.refl ℝ ℝ)
    ((assemble p).symm (assemble p (v, z)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma map_segment_parallel {n : ℕ} {p q : Sphere n} {s : Segment p q}
    {v w : Vec n} (h : SegmentParallel s v w) (z : ℝ) :
    SegmentParallel (mapSegment equatorCoeffs s) (Fin.snoc v z) (Fin.snoc w z) := by
  obtain ⟨V, hstart, hend, htan, hcont, hderiv⟩ := h
  refine ⟨fun t ↦ Fin.snoc (V t) z, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun x : Vec n ↦ (Fin.snoc x z : Vec (n + 1))) hstart
  · exact congrArg (fun x : Vec n ↦ (Fin.snoc x z : Vec (n + 1))) hend
  · intro t ht
    change pairing (embedVec equatorCoeffs (s.val t)) (Fin.snoc (V t) z) = 0
    rw [equator_vec, pairing_snoc, zero_mul, add_zero]
    exact htan t ht
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using (continuousOn_const (c := z))
    · simpa only [Fin.snoc_castSucc] using hcont j
  · intro t ht
    obtain ⟨a, ha⟩ := hderiv t ht
    refine ⟨a, fun i ↦ ?_⟩
    change HasDerivAt (fun u ↦ (Fin.snoc (V u) z : Vec (n + 1)) i)
      (a * embedVec equatorCoeffs (s.val t) i) t
    rw [equator_vec]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last, mul_zero] using hasDerivAt_const t z
    · simpa only [Fin.snoc_castSucc] using ha j

lemma map_parallel {n : ℕ} {p q : Sphere n} (γ : Path n p q)
    {v w : Vec n} (h : Parallel γ v w) (z : ℝ) :
    Parallel (mapPath equatorCoeffs γ) (Fin.snoc v z) (Fin.snoc w z) := by
  induction γ generalizing v w with
  | nil p =>
    change v = w at h
    subst w
    rfl
  | cons s tail ih =>
    obtain ⟨u, hu, htt⟩ := h
    exact ⟨Fin.snoc u z, map_segment_parallel hu z, ih htt⟩

lemma block_transport {n : ℕ} {p : Sphere n} {γ : Path n p p} {A : Aut p}
    (h : IsTransport γ A) : IsTransport (mapPath equatorCoeffs γ) (block p A) := by
  intro x
  obtain ⟨⟨v, z⟩, rfl⟩ := (assemble p).surjective x
  change Parallel (mapPath equatorCoeffs γ) (Fin.snoc v.val z)
    (block p A (equatorTangent p v z)).val
  rw [block_apply]
  exact map_parallel γ (h v) z

lemma block_mem {n : ℕ} {p : Sphere n} {A : Aut p} (hA : A ∈ Holonomy p) :
    block p A ∈ Holonomy (equator p) := by
  have h : Holonomy p ≤ (Holonomy (equator p)).comap (block p) := by
    apply (Subgroup.closure_le _).mpr
    rintro B ⟨γ, hγ⟩
    exact Subgroup.subset_closure ⟨mapPath equatorCoeffs γ, block_transport hγ⟩
  exact h hA

def equatorHom {n : ℕ} (p : Sphere n) : Holonomy p →* Holonomy (equator p) where
  toFun A := ⟨block p A.val, block_mem A.property⟩
  map_one' := Subtype.ext (map_one (block p))
  map_mul' A B := Subtype.ext (map_mul (block p) A.val B.val)

def circle (t : ℝ) : Vec 2 := ![Real.cos t, Real.sin t]

def circleTangent (t : ℝ) : Vec 2 := ![-Real.sin t, Real.cos t]

lemma circle_zero : circle 0 = base.val := by
  ext i
  fin_cases i <;> simp [circle, base]

lemma circle_finish : circle finish = base.val := by
  ext i
  fin_cases i <;> simp [circle, base, finish, Real.cos_two_pi, Real.sin_two_pi]

def circleSegment : Segment base base :=
  ⟨circle, circle_zero, circle_finish, by
    intro t _
    simpa [circle, pairing, Fin.sum_univ_two, pow_two] using Real.cos_sq_add_sin_sq t,
    by
      intro i
      fin_cases i
      · exact Real.contDiff_cos.contDiffOn
      · exact Real.contDiff_sin.contDiffOn⟩

def circleLoop : Path 2 base base := .cons circleSegment (.nil base)

lemma circle_identity : IsTransport circleLoop 1 := by
  intro v
  refine ⟨v.val, ?_, rfl⟩
  have hv : v.val 0 = 0 := by
    have h : pairing base.val v.val = 0 := v.property
    simpa [pairing, base, Fin.sum_univ_two] using h
  let c := v.val 1
  have hv' : c • circleTangent 0 = v.val := by
    ext i
    fin_cases i <;> simp [circleTangent, c, hv]
  refine ⟨fun t ↦ c • circleTangent t, hv', ?_, ?_, ?_, ?_⟩
  · simpa [circleTangent, finish, Real.sin_two_pi, Real.cos_two_pi] using hv'
  · intro t _
    change pairing (circle t) (c • circleTangent t) = 0
    simp [pairing, Fin.sum_univ_two, circle, circleTangent]
    ring
  · intro i
    fin_cases i
    · exact (continuous_const.mul Real.continuous_sin.neg).continuousOn
    · exact (continuous_const.mul Real.continuous_cos).continuousOn
  · intro t _
    refine ⟨-c, fun i ↦ ?_⟩
    change HasDerivAt (fun u ↦ c * circleTangent u i) (-c * circle t i) t
    fin_cases i
    · simpa [circle, circleTangent] using (Real.hasDerivAt_sin t).neg.const_mul c
    · simpa [circle, circleTangent] using (Real.hasDerivAt_cos t).const_mul c

lemma radius_sq : radius ^ 2 = 3 / 4 := by
  have h := latitudeCoeffs.unit
  change radius ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 at h
  linarith

def latitudePoint (t : ℝ) : Vec 3 :=
  ![radius * Real.cos t, radius * Real.sin t, 1 / 2]

lemma latitude_circle (t : ℝ) : embedVec latitudeCoeffs (circle t) = latitudePoint t := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [embedVec, Fin.snoc_last]
    rfl
  · fin_cases j <;> simp [embedVec, latitudeCoeffs, circle, latitudePoint]

def coefA (a b t : ℝ) : ℝ := a * Real.cos (t / 2) + b * Real.sin (t / 2)

def coefB (a b t : ℝ) : ℝ := b * Real.cos (t / 2) - a * Real.sin (t / 2)

lemma hasDerivAt_half (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := by
  simpa using (hasDerivAt_id t).div_const 2

lemma coefA_deriv (a b t : ℝ) : HasDerivAt (coefA a b) (coefB a b t / 2) t := by
  have hc := (Real.hasDerivAt_cos (t / 2)).comp t (hasDerivAt_half t)
  have hs := (Real.hasDerivAt_sin (t / 2)).comp t (hasDerivAt_half t)
  convert! (hc.const_mul a).add (hs.const_mul b) using 1 <;> dsimp [coefB] <;> ring

lemma coefB_deriv (a b t : ℝ) : HasDerivAt (coefB a b) (-coefA a b t / 2) t := by
  have hc := (Real.hasDerivAt_cos (t / 2)).comp t (hasDerivAt_half t)
  have hs := (Real.hasDerivAt_sin (t / 2)).comp t (hasDerivAt_half t)
  convert! (hc.const_mul b).sub (hs.const_mul a) using 1 <;> dsimp [coefA] <;> ring

/-- A parallel field in the tangent frame of the latitude circle. The coefficients
rotate through half the angle of the base loop. -/
def latitudeField (a b t : ℝ) : Vec 3 :=
  ![-coefA a b t * Real.sin t - coefB a b t * Real.cos t / 2,
    coefA a b t * Real.cos t - coefB a b t * Real.sin t / 2,
    coefB a b t * radius]

lemma latitudeField_zero (a b : ℝ) :
    latitudeField a b 0 = ![-b / 2, a, b * radius] := by
  funext i
  fin_cases i <;> simp [latitudeField, coefA, coefB] <;> ring

lemma latitudeField_finish (a b : ℝ) :
    latitudeField a b finish = -latitudeField a b 0 := by
  rw [latitudeField_zero]
  funext i
  fin_cases i <;>
    simp [latitudeField, coefA, coefB, finish, Real.sin_two_pi, Real.cos_two_pi]

lemma latitudeField_tangent (a b t : ℝ) :
    pairing (latitudePoint t) (latitudeField a b t) = 0 := by
  rw [pairing, Fin.sum_univ_three]
  dsimp [latitudePoint, latitudeField, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  calc
    _ = (radius * coefB a b t / 2) * (1 - (Real.cos t ^ 2 + Real.sin t ^ 2)) := by ring
    _ = 0 := by rw [Real.cos_sq_add_sin_sq, sub_self, mul_zero]

lemma latitudeField_deriv (a b t : ℝ) (i : Fin 3) :
    HasDerivAt (fun u ↦ latitudeField a b u i)
      ((-radius * coefA a b t) * latitudePoint t i) t := by
  have hA := coefA_deriv a b t
  have hB := coefB_deriv a b t
  have hs := Real.hasDerivAt_sin t
  have hc := Real.hasDerivAt_cos t
  fin_cases i
  · change HasDerivAt
      (fun u ↦ -(coefA a b u) * Real.sin u - coefB a b u * Real.cos u / 2)
      ((-radius * coefA a b t) * (radius * Real.cos t)) t
    rw [show (-radius * coefA a b t) * (radius * Real.cos t) =
        -(3 / 4) * coefA a b t * Real.cos t by
      calc
        _ = -(radius ^ 2) * coefA a b t * Real.cos t := by ring
        _ = _ := by rw [radius_sq]]
    convert! (hA.neg.mul hs).sub ((hB.mul hc).div_const 2) using 1
    simp only [Pi.neg_apply]
    ring
  · change HasDerivAt
      (fun u ↦ coefA a b u * Real.cos u - coefB a b u * Real.sin u / 2)
      ((-radius * coefA a b t) * (radius * Real.sin t)) t
    rw [show (-radius * coefA a b t) * (radius * Real.sin t) =
        -(3 / 4) * coefA a b t * Real.sin t by
      calc
        _ = -(radius ^ 2) * coefA a b t * Real.sin t := by ring
        _ = _ := by rw [radius_sq]]
    convert! (hA.mul hc).sub ((hB.mul hs).div_const 2) using 1 <;> ring
  · change HasDerivAt (fun u ↦ coefB a b u * radius)
      ((-radius * coefA a b t) * (1 / 2)) t
    convert! hB.mul_const radius using 1 <;> ring

lemma latitude_neg :
    IsTransport (mapPath latitudeCoeffs circleLoop) (LinearEquiv.neg ℝ) := by
  intro v
  refine ⟨-v.val, ?_, rfl⟩
  have hv : radius * v.val 0 + (1 / 2 : ℝ) * v.val 2 = 0 := by
    have h : pairing (embedVec latitudeCoeffs (circle 0)) v.val = 0 := by
      rw [circle_zero]
      exact v.property
    rw [latitude_circle] at h
    simpa [pairing, latitudePoint, Fin.sum_univ_three] using h
  let a := v.val 1
  let b := -2 * v.val 0
  have hstart : latitudeField a b 0 = v.val := by
    rw [latitudeField_zero]
    funext i
    fin_cases i <;> simp [a, b] <;> linarith
  refine ⟨latitudeField a b, hstart, ?_, ?_, ?_, ?_⟩
  · rw [latitudeField_finish, hstart]
  · intro t _
    change pairing (embedVec latitudeCoeffs (circle t)) (latitudeField a b t) = 0
    rw [latitude_circle]
    exact latitudeField_tangent a b t
  · intro i
    exact (fun t _ ↦ (latitudeField_deriv a b t i).continuousAt.continuousWithinAt)
  · intro t _
    refine ⟨-radius * coefA a b t, fun i ↦ ?_⟩
    change HasDerivAt (fun u ↦ latitudeField a b u i)
      ((-radius * coefA a b t) * embedVec latitudeCoeffs (circle t) i) t
    rw [latitude_circle]
    exact latitudeField_deriv a b t i

lemma segment_parallel_unique {n : ℕ} {p q : Sphere n} {s : Segment p q}
    {v w₁ w₂ : Vec n} (h₁ : SegmentParallel s v w₁) (h₂ : SegmentParallel s v w₂) :
    w₁ = w₂ := by
  obtain ⟨V, hV₀, hV₁, hVt, hVc, hVd⟩ := h₁
  obtain ⟨W, hW₀, hW₁, hWt, hWc, hWd⟩ := h₂
  -- The squared distance between two parallel fields is constant.
  let F (t : ℝ) : ℝ := ∑ i, (V t i - W t i) ^ 2
  have hfc : ContinuousOn F (Set.Icc 0 finish) := by
    exact continuousOn_finsetSum _ fun i _ ↦ ((hVc i).sub (hWc i)).pow 2
  have hfd (t : ℝ) (ht : t ∈ Set.Ioo 0 finish) : HasDerivAt F 0 t := by
    obtain ⟨a, ha⟩ := hVd t ht
    obtain ⟨b, hb⟩ := hWd t ht
    have ht' := Set.Ioo_subset_Icc_self ht
    have hV := hVt t ht'
    have hW := hWt t ht'
    have hsum : ∑ i, 2 * (V t i - W t i) * (a * s.val t i - b * s.val t i) = 0 := by
      calc
        _ = ∑ i, (2 * (a - b)) * (s.val t i * V t i - s.val t i * W t i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          change (2 * (a - b)) * (pairing (s.val t) (V t) - pairing (s.val t) (W t)) = 0
          rw [hV, hW, sub_self, mul_zero]
    rw [← hsum]
    exact HasDerivAt.fun_sum fun i _ ↦ by
      convert! ((ha i).sub (hb i)).pow 2 using 1
      simp only [Pi.sub_apply]
      ring
  have hf : 0 < finish := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hf hfc hfd
  have hdiff : F finish - F 0 = 0 := by
    exact (div_eq_zero_iff.mp he.symm).resolve_right (by simpa using hf.ne')
  have hzero : F 0 = 0 := by simp [F, hV₀, hW₀]
  have hlast : ∑ i, (w₁ i - w₂ i) ^ 2 = 0 := by
    simpa [F, hV₁, hW₁, hzero] using hdiff
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (w₁ i - w₂ i))).mp hlast
  funext i
  have hi := hz i (Finset.mem_univ i)
  nlinarith

lemma parallel_unique {n : ℕ} {p q : Sphere n} (γ : Path n p q)
    {v w₁ w₂ : Vec n} (h₁ : Parallel γ v w₁) (h₂ : Parallel γ v w₂) : w₁ = w₂ := by
  induction γ generalizing v w₁ w₂ with
  | nil p =>
    change v = w₁ at h₁
    change v = w₂ at h₂
    exact h₁.symm.trans h₂
  | cons s tail ih =>
    obtain ⟨u₁, hs₁, ht₁⟩ := h₁
    obtain ⟨u₂, hs₂, ht₂⟩ := h₂
    have he := segment_parallel_unique hs₁ hs₂
    subst u₂
    exact ih ht₁ ht₂

lemma no_latitude_map :
    ¬ ∃ f : Holonomy base → Holonomy (latitude base),
      ∀ (γ : Path 2 base base) (A : Holonomy base), IsTransport γ A.val →
        IsTransport (mapPath latitudeCoeffs γ) (f A).val := by
  rintro ⟨f, hf⟩
  have hid : IsTransport (.nil base) (1 : Holonomy base).val := fun _ ↦ rfl
  have he := hf (.nil base) 1 hid
  have hl := hf circleLoop 1 circle_identity
  let v : tangent (latitude base) := ⟨![0, 1, 0], by
    change pairing (embedVec latitudeCoeffs base.val) ![0, 1, 0] = 0
    rw [← circle_zero, latitude_circle]
    rw [pairing, Fin.sum_univ_three]
    change (radius * Real.cos 0) * 0 + (radius * Real.sin 0) * 1 + (1 / 2 : ℝ) * 0 = 0
    simp⟩
  have hfix : v.val = ((f 1).val v).val := he v
  have hflip : ((f 1).val v).val = -v.val :=
    parallel_unique (mapPath latitudeCoeffs circleLoop) (hl v) (latitude_neg v)
  have h := congrFun (hfix.trans hflip) (1 : Fin 3)
  norm_num [v] at h

end

end OMA.P_mo_491312

theorem OMA.solution : type_of% @OMA.S_mo_491312.main := by
  refine ⟨OMA.P_mo_491312.no_latitude_map, ?_⟩
  intro p
  refine ⟨OMA.P_mo_491312.equatorHom p, ?_, ?_⟩
  · intro A v z
    exact OMA.P_mo_491312.block_apply p A.val v z
  · intro γ A h
    exact OMA.P_mo_491312.block_transport h
