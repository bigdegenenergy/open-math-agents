import OMAStatements.S_mo_352243

namespace OMA.P_mo_352243

open Set
open OMA.S_mo_352243

private noncomputable def vertex {m : ℕ} (i : Fin m) : Fin m → ℝ :=
  Pi.single i 1

private lemma vertex_mem_face {m : ℕ} {s : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ s) : vertex i ∈ simplexOn s := by
  refine ⟨single_mem_stdSimplex ℝ i, fun j hj => ?_⟩
  have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
  simp [vertex, Pi.single, hji]

private lemma interpolate_vertex {m : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (v : Fin m → E) (i : Fin m) : interpolate v (vertex i) = v i := by
  classical
  simp [interpolate, vertex, Pi.single_apply, ite_smul]

private lemma continuous_interpolate {m : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : Fin m → E) : Continuous (interpolate v) := by
  unfold interpolate
  fun_prop

private lemma sum_weights {m : ℕ} {s : Finset (Fin m)} {x : Fin m → ℝ}
    (hx : x ∈ simplexOn s) : ∑ i ∈ s, x i = 1 := by
  rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hx.2 i hi)]
  exact hx.1.2

private lemma interpolation_image {m : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : Fin m → E) (s : Finset (Fin m)) :
    interpolate v '' simplexOn s = convexHull ℝ (v '' (s : Set (Fin m))) := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hsum : (∑ i ∈ s, x i • v i) = interpolate v x :=
      Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hx.2 i hi, zero_smul]
    rw [← hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1.1 i) (sum_weights hx)
      (fun i hi => subset_convexHull ℝ _ (mem_image_of_mem v hi))
  · apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨vertex i, vertex_mem_face hi, interpolate_vertex v i⟩
    · have hconv : Convex ℝ (simplexOn s) := by
        intro x hx y hy a b ha hb hab
        refine ⟨(convex_stdSimplex ℝ _) hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
        change a * x i + b * y i = 0
        simp [hx.2 i hi, hy.2 i hi]
      apply hconv.is_linear_image
      constructor
      · intro x y
        simp [interpolate, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      · intro a x
        simp [interpolate, Pi.smul_apply, smul_smul, Finset.smul_sum]

private lemma interpolation_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (v : Fin m → E) {s : Finset (Fin m)} {x : Fin m → ℝ}
    (hx : x ∈ simplexOn s) (y : E) {r : ℝ} (hr : ∀ i ∈ s, dist (v i) y ≤ r) :
    dist (interpolate v x) y ≤ r := by
  classical
  have hn : ∀ i, 0 ≤ x i := hx.1.1
  have hsum : ∑ i, x i = 1 := hx.1.2
  have heq : interpolate v x - y = ∑ i, x i • (v i - y) := by
    simp only [interpolate, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum,
      one_smul]
  rw [dist_eq_norm, heq]
  calc
    ‖∑ i, x i • (v i - y)‖
      ≤ ∑ i, ‖x i • (v i - y)‖ := norm_sum_le _ _
    _ ≤ ∑ i, x i * r := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · have hb := hr i hi
        rw [dist_eq_norm] at hb
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn i)]
        exact mul_le_mul_of_nonneg_left hb (hn i)
      · rw [hx.2 i hi, zero_smul, norm_zero, zero_mul]
    _ = r := by rw [← Finset.sum_mul, hsum, one_mul]

private noncomputable def amplitude (t : ℝ) : ℝ := t * |Real.cos (Real.pi / t)|

private lemma abs_amplitude_le (t : ℝ) : |amplitude t| ≤ |t| := by
  rw [amplitude, abs_mul, abs_abs]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (x := Real.pi / t)) (abs_nonneg t)

private lemma continuous_amplitude : Continuous amplitude := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    have hz : amplitude 0 = 0 := by simp [amplitude]
    rw [hz, Real.dist_eq, sub_zero]
    exact (abs_amplitude_le y).trans_lt (by simpa [Real.dist_eq] using hy)
  · have hd : ContinuousAt (fun x : ℝ => Real.pi / x) t :=
      continuousAt_const.div continuousAt_id ht
    exact continuousAt_id.mul ((Real.continuous_cos.continuousAt.comp hd).abs)

private noncomputable def filling : C(unitInterval, ℝ × ℝ) :=
  ⟨fun t => (amplitude t.val, t.val * amplitude t.val),
    (continuous_amplitude.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.mul (continuous_amplitude.comp continuous_subtype_val))⟩

private lemma filling_zero : filling 0 = 0 := by
  change (amplitude 0, 0 * amplitude 0) = (0, 0)
  simp [amplitude]

private lemma filling_one : filling 1 = (1, 1) := by
  change (amplitude 1, 1 * amplitude 1) = (1, 1)
  simp [amplitude, Real.cos_pi]

private lemma filling_small (t : unitInterval) : filling t ∈ Metric.ball (filling 0) 2 := by
  rw [filling_zero, Metric.mem_ball, dist_zero_right, Prod.norm_def]
  change max |amplitude t.val| |t.val * amplitude t.val| < 2
  have h₀ := t.property.1
  have h₁ := t.property.2
  have ha : |amplitude t.val| ≤ 1 := (abs_amplitude_le _).trans (by rwa [abs_of_nonneg h₀])
  refine max_lt (ha.trans_lt (by norm_num)) ?_
  rw [abs_mul, abs_of_nonneg h₀]
  exact (mul_le_one₀ h₁ (abs_nonneg _) ha).trans_lt (by norm_num)

private noncomputable def ratio (p : ℝ × ℝ) : ℝ := p.1 / p.2

private lemma amplitude_ne_zero {t : unitInterval} (h : filling t ≠ 0) :
    amplitude t.val ≠ 0 := by
  intro ha
  apply h
  change (amplitude t.val, t.val * amplitude t.val) = (0, 0)
  simp [ha]

private lemma filling_snd_ne_zero {t : unitInterval} (h : filling t ≠ 0) :
    (filling t).2 ≠ 0 := by
  have ha := amplitude_ne_zero h
  have ht : t.val ≠ 0 := by
    intro ht
    apply ha
    simp [amplitude, ht]
  exact mul_ne_zero ht ha

private lemma ratio_filling {t : unitInterval} (h : filling t ≠ 0) :
    ratio (filling t) = t.val⁻¹ := by
  change amplitude t.val / (t.val * amplitude t.val) = t.val⁻¹
  rw [mul_comm t.val (amplitude t.val), div_mul_eq_div_div,
    div_self (amplitude_ne_zero h), one_div]

private lemma ratio_gap (t : unitInterval) (h : filling t ≠ 0) (n : ℕ) :
    ratio (filling t) ≠ (n : ℝ) + 3 / 2 := by
  intro heq
  rw [ratio_filling h] at heq
  apply amplitude_ne_zero h
  have harg : Real.pi / t.val = Real.pi / 2 + (↑(n + 1) : ℝ) * Real.pi := by
    rw [div_eq_mul_inv, heq, Nat.cast_add, Nat.cast_one]
    ring
  rw [amplitude, harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, abs_zero,
    mul_zero]

private noncomputable def sampleTime (n : ℕ) : unitInterval :=
  ⟨((n : ℝ) + 1)⁻¹, by
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

private lemma amplitude_sample (n : ℕ) :
    amplitude (sampleTime n).val = (sampleTime n).val := by
  have harg : Real.pi / (sampleTime n).val = (↑(n + 1) : ℝ) * Real.pi := by
    change Real.pi / ((n : ℝ) + 1)⁻¹ = (↑(n + 1) : ℝ) * Real.pi
    rw [div_inv_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  rw [amplitude, harg, Real.cos_nat_mul_pi, abs_pow]
  simp

private lemma filling_sample_ne_zero (n : ℕ) : filling (sampleTime n) ≠ 0 := by
  intro h
  have hfirst := congrArg Prod.fst h
  change amplitude (sampleTime n).val = 0 at hfirst
  rw [amplitude_sample] at hfirst
  change ((n : ℝ) + 1)⁻¹ = 0 at hfirst
  exact (by positivity : 0 < ((n : ℝ) + 1)⁻¹).ne' hfirst

private lemma sample_ratio (n : ℕ) : ratio (filling (sampleTime n)) = (n : ℝ) + 1 := by
  rw [ratio_filling (filling_sample_ne_zero n)]
  exact inv_inv _

private lemma filling_not_polyhedral : ¬ IsFinitePolyhedron (range filling) := by
  classical
  rintro ⟨m, K, hK, ⟨e⟩⟩
  let zeroPoint : range filling := ⟨0, ⟨0, filling_zero⟩⟩
  let p := e zeroPoint
  let w (n : ℕ) : range filling := ⟨filling (sampleTime n), mem_range_self _⟩
  let z (n : ℕ) : K.space := e (w n)
  have hzp (n : ℕ) : z n ≠ p :=
    fun h => filling_sample_ne_zero n (congrArg Subtype.val (e.injective h))
  let I := {s // s ∈ K.faces} × (Fin m × Bool)
  let : Finite {s // s ∈ K.faces} := hK.to_subtype
  let part (j : I) : Set (Fin m → ℝ) :=
    convexHull ℝ (j.1.val : Set (Fin m → ℝ)) ∩
      if j.2.2 then {x | x j.2.1 < p.val j.2.1} else {x | p.val j.2.1 < x j.2.1}
  have hpart_space (j : I) (x : part j) : x.val ∈ K.space :=
    K.convexHull_subset_space j.1.property x.property.1
  have hpart_p (j : I) (x : part j) : x.val ≠ p.val := by
    intro hx
    have hb := x.property.2
    cases h : j.2.2 <;> simp [h, hx] at hb
  have hconvex (j : I) : Convex ℝ (part j) := by
    have hl : IsLinearMap ℝ (fun x : Fin m → ℝ => x j.2.1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    apply (convex_convexHull ℝ _).inter
    cases h : j.2.2
    · simpa [h] using convex_halfSpace_gt hl (p.val j.2.1)
    · simpa [h] using convex_halfSpace_lt hl (p.val j.2.1)
  have hcover (n : ℕ) : ∃ j : I, (z n).val ∈ part j := by
    obtain ⟨s, hs, hzs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (z n).property
    have hne : (z n).val ≠ p.val := fun h => hzp n (Subtype.ext h)
    obtain ⟨i, hi⟩ : ∃ i, (z n).val i ≠ p.val i := by
      by_contra! h
      exact hne (funext h)
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨⟨⟨s, hs⟩, i, true⟩, hzs, h⟩
    · exact ⟨⟨⟨s, hs⟩, i, false⟩, hzs, h⟩
  choose which hwhich using hcover
  have hseparates (a b : ℕ) (hab : a < b) : which a ≠ which b := by
    intro heq
    let j := which a
    let lift (x : part j) : K.space := ⟨x.val, hpart_space j x⟩
    let g (x : part j) : ℝ × ℝ := (e.symm (lift x)).val
    have hg : Continuous g :=
      continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    have hgne (x : part j) : g x ≠ 0 := by
      intro hx
      have he : e.symm (lift x) = zeroPoint := Subtype.ext hx
      have hz : lift x = p := by
        simpa [p] using congrArg e he
      exact hpart_p j x (congrArg Subtype.val hz)
    have hgs (x : part j) : (g x).2 ≠ 0 := by
      obtain ⟨t, ht⟩ := (e.symm (lift x)).property
      rw [show g x = filling t from ht.symm]
      exact filling_snd_ne_zero (by simpa only [ht] using hgne x)
    have hggap (x : part j) : ratio (g x) ≠ (a : ℝ) + 3 / 2 := by
      obtain ⟨t, ht⟩ := (e.symm (lift x)).property
      rw [show g x = filling t from ht.symm]
      exact ratio_gap t (by simpa only [ht] using hgne x) a
    let : PreconnectedSpace (part j) :=
      isPreconnected_iff_preconnectedSpace.mp (hconvex j).isPreconnected
    have hpre : IsPreconnected (range (fun x : part j => ratio (g x))) :=
      isPreconnected_range ((continuous_fst.comp hg).div (continuous_snd.comp hg) hgs)
    have hmem (n : ℕ) (hn : (z n).val ∈ part j) :
        (n : ℝ) + 1 ∈ range (fun x : part j => ratio (g x)) := by
      refine ⟨⟨(z n).val, hn⟩, ?_⟩
      change ratio ((e.symm (z n)).val) = _
      simpa [z, w] using sample_ratio n
    have ha := hmem a (hwhich a)
    have hbpart := hwhich b
    rw [← heq] at hbpart
    have hb := hmem b hbpart
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hbetween : (a : ℝ) + 3 / 2 ∈ Icc ((a : ℝ) + 1) ((b : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨x, hx⟩ := hpre.ordConnected.out ha hb hbetween
    exact hggap x hx
  apply not_injective_infinite_finite which
  intro a b h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (hseparates a b hab h).elim
  · exact hab
  · exact (hseparates b a hab h.symm).elim

end OMA.P_mo_352243

open Set OMA.S_mo_352243 OMA.P_mo_352243 in
theorem OMA.solution : type_of% @OMA.S_mo_352243.main := by
  constructor
  · intro E _ _ d D f U ε hD hU hε hf hfU
    have hfD : IsCompact (f '' D) := hD.image_of_continuousOn hf
    obtain ⟨η, hη, hηU⟩ := hfD.exists_thickening_subset_open hU
      (mapsTo_iff_image_subset.mp hfU)
    let r := min ε η / 2
    have hr : 0 < r := half_pos (lt_min hε hη)
    have hrε : r < ε := by dsimp [r]; linarith [min_le_left ε η]
    have hrη : r < η := by dsimp [r]; linarith [min_le_right ε η]
    obtain ⟨δ, hδ, hdist⟩ :=
      Metric.uniformContinuousOn_iff.mp (hD.uniformContinuousOn_of_continuous hf) r hr
    refine ⟨δ, hδ, ?_⟩
    intro m v F
    let S := ⋃ s ∈ F, simplexOn s
    change MapsTo (interpolate v) S D → _
    intro hv hmesh
    have hg := continuous_interpolate (f ∘ v)
    refine ⟨hg, ?_, ?_, ?_, ?_⟩
    · change interpolate (f ∘ v) '' (⋃ s ∈ F, simplexOn s) = _
      simp only [image_iUnion, interpolation_image]
    · have hfv : ContinuousOn (fun x => f (interpolate v x)) S :=
        hf.comp (continuous_interpolate v).continuousOn hv
      have hfv' : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => f (interpolate v p.2))
          (Icc (0 : ℝ) 1 ×ˢ S) :=
        hfv.comp continuous_snd.continuousOn fun _ hp => hp.2
      unfold deform
      exact (((continuous_const.sub continuous_fst).continuousOn).smul hfv').add
        (continuous_fst.continuousOn.smul (hg.comp continuous_snd).continuousOn)
    · rintro ⟨t, x⟩ ⟨ht, hxS⟩
      obtain ⟨s, hs, hx⟩ : ∃ s ∈ F, x ∈ simplexOn s := by simpa [S] using hxS
      have hsub : simplexOn s ⊆ S := subset_biUnion_of_mem hs
      have hvi (i : Fin m) (hi : i ∈ s) : v i ∈ D := by
        rw [← interpolate_vertex v i]
        exact hv (hsub (vertex_mem_face hi))
      let y := f (interpolate v x)
      have hfx : dist (interpolate (f ∘ v) x) y ≤ r :=
        interpolation_bound (f ∘ v) hx y fun i hi =>
          (hdist _ (hvi i hi) _ (hv hxS) (hmesh s hs x hx i hi)).le
      have hseg : dist (deform f v (t, x)) y ≤ r := by
        change dist ((1 - t) • y + t • interpolate (f ∘ v) x) y ≤ r
        have heq : (1 - t) • y + t • interpolate (f ∘ v) x - y =
            t • (interpolate (f ∘ v) x - y) := by
          rw [sub_smul, smul_sub, one_smul]
          abel
        rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        rw [dist_eq_norm] at hfx
        calc
          t * ‖interpolate (f ∘ v) x - y‖ ≤ 1 * ‖interpolate (f ∘ v) x - y‖ :=
            mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ ≤ r := by simpa using hfx
      refine ⟨hseg.trans_lt hrε, hηU (Metric.mem_thickening_iff.mpr ?_)⟩
      exact ⟨y, mem_image_of_mem f (hv hxS), hseg.trans_lt hrη⟩
    · intro x hx t
      change (1 - t) • f (interpolate v x) + t • interpolate (f ∘ v) x =
        f (interpolate v x)
      rw [← hx, ← add_smul, sub_add_cancel, one_smul]
  · refine ⟨filling, ?_, ?_, filling_not_polyhedral⟩
    · rw [filling_zero, filling_one]
      intro h
      have hfirst := congrArg Prod.fst h
      change (0 : ℝ) = 1 at hfirst
      norm_num at hfirst
    · rintro _ ⟨t, rfl⟩
      exact Or.inl (filling_small t)
