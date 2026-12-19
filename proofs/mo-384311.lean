import OMAStatements.S_mo_384311

open OMA.S_mo_384311

namespace OMA.P_mo_384311

open CliffordAlgebra

lemma form_single {d : ℕ} (i : Fin d) :
    euclideanForm d (Pi.single i 1) = -1 := by
  simp [euclideanForm, Pi.single_apply]

lemma form_pair {d : ℕ} {i j : Fin d} (hij : i ≠ j) (a b : ℝ) :
    euclideanForm d (a • Pi.single i 1 + b • Pi.single j 1) = -(a * a + b * b) := by
  simp only [euclideanForm, neg_apply, sum_apply, QuadraticMap.proj_apply]
  congr 1
  calc
    _ = ∑ k : Fin d, ((if k = i then a * a else 0) + (if k = j then b * b else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hki : k = i
      · subst k
        simp [hij]
      · by_cases hkj : k = j
        · subst k
          simp [Ne.symm hij]
        · simp [hki, hkj]
    _ = _ := by simp [Finset.sum_add_distrib]

lemma axis_sq {d : ℕ} (i : Fin d) : axis i * axis i = (-1 : Cl d) := by
  rw [axis, ι_sq_scalar, form_single, map_neg, map_one]

lemma axis_anticomm {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    axis i * axis j = -(axis j * axis i) := by
  apply ι_mul_ι_comm_of_isOrtho
  rw [QuadraticMap.isOrtho_def, form_single, form_single]
  simpa using form_pair h 1 1

lemma vector_mem_pin {d : ℕ} {v : Fin d → ℝ} (hv : euclideanForm d v = -1) :
    ι (euclideanForm d) v ∈ pinGroup (euclideanForm d) := by
  have hs : ι (euclideanForm d) v * ι (euclideanForm d) v = (-1 : Cl d) := by
    rw [ι_sq_scalar, hv, map_neg, map_one]
  have hu : IsUnit (ι (euclideanForm d) v) := by
    apply isUnit_ι_of_isUnit
    rw [hv]
    exact isUnit_one.neg
  obtain ⟨u, hu⟩ := hu
  refine pinGroup.mem_iff.mpr ⟨⟨u, ?_, hu⟩, Unitary.mem_iff.mpr ?_⟩
  · exact Subgroup.subset_closure ⟨v, hu.symm⟩
  · simp [star_ι, neg_mul, mul_neg, hs]

lemma pair_mem_spin {d : ℕ} {v w : Fin d → ℝ} (hv : euclideanForm d v = -1)
    (hw : euclideanForm d w = -1) :
    ι (euclideanForm d) v * ι (euclideanForm d) w ∈ spinGroup (euclideanForm d) :=
  spinGroup.mem_iff.mpr ⟨mul_mem (vector_mem_pin hv) (vector_mem_pin hw),
    ι_mul_ι_mem_evenOdd_zero _ _ _⟩

lemma spin_ne_zero {d : ℕ} {a : Cl d} (ha : a ∈ spinGroup (euclideanForm d)) : a ≠ 0 := by
  have h := spinGroup.mul_star_self_of_mem ha
  intro hz
  rw [hz, zero_mul] at h
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  exact zero_ne_one h

lemma spin_ne_neg {d : ℕ} {a : Cl d} (ha : a ∈ spinGroup (euclideanForm d)) :
    a ≠ -a := by
  intro he
  have h : (2 : ℝ) • a = 0 := by
    calc
      (2 : ℝ) • a = a + a := two_smul ℝ a
      _ = a + -a := congrArg (a + ·) he
      _ = 0 := add_neg_cancel a
  exact spin_ne_zero ha ((smul_eq_zero.mp h).resolve_left (by norm_num))

lemma closed_eq_locus {d : ℕ} {f g : unitInterval → Cl d}
    (hf : ∀ L : Cl d →ₗ[ℝ] ℝ, Continuous (fun t => L (f t)))
    (hg : ∀ L : Cl d →ₗ[ℝ] ℝ, Continuous (fun t => L (g t))) :
    IsClosed {t | f t = g t} := by
  let b := Module.Basis.ofVectorSpace ℝ (Cl d)
  have h : {t | f t = g t} = ⋂ i, {t | b.coord i (f t) = b.coord i (g t)} := by
    ext t
    simp [b.ext_elem_iff, Module.Basis.coord_apply]
  rw [h]
  exact isClosed_iInter fun i => isClosed_eq (hf (b.coord i)) (hg (b.coord i))

lemma sameFrames_globalSign {d : ℕ} {f g : FrameLoop d} (h : SameFrames f g) :
    (∀ t, g.lift t = f.lift t) ∨ (∀ t, g.lift t = -f.lift t) := by
  let s : Set unitInterval := {t | g.lift t = f.lift t}
  have hs : IsClosed s := closed_eq_locus g.continuous f.continuous
  have hc : sᶜ = {t | g.lift t = -f.lift t} := by
    ext t
    change (g.lift t ≠ f.lift t) ↔ (g.lift t = -f.lift t)
    refine ⟨fun hn => (h t).resolve_left hn, fun hn hp => spin_ne_neg (f.spin t) ?_⟩
    exact hp.symm.trans hn
  have hu : IsClopen s := by
    refine ⟨hs, isClosed_compl_iff.mp ?_⟩
    rw [hc]
    apply closed_eq_locus g.continuous
    intro L
    simpa only [map_neg, Pi.neg_def] using (f.continuous L).neg
  by_cases hne : s.Nonempty
  · left
    intro t
    change t ∈ s
    rw [hu.eq_univ hne]
    exact Set.mem_univ t
  · right
    intro t
    exact (h t).resolve_left (fun he => hne ⟨t, he⟩)

lemma sameFrames_class {d : ℕ} (ambientNegative : Bool) {f g : FrameLoop d}
    (h : SameFrames f g) : inducedClass ambientNegative f = inducedClass ambientNegative g := by
  classical
  rcases sameFrames_globalSign h with hpos | hneg
  · unfold inducedClass
    rw [hpos 0, hpos 1]
  · unfold inducedClass
    rw [hneg 0, hneg 1]
    cases ambientNegative
    · exact if_congr neg_inj.symm rfl rfl
    · apply if_congr _ rfl rfl
      change f.lift 1 = -f.lift 0 ↔ -f.lift 1 = - -f.lift 0
      rw [neg_neg, neg_eq_iff_eq_neg]

noncomputable def mulConstant {d : ℕ} (f : FrameLoop d) (r : Cl d)
    (hr : r ∈ spinGroup (euclideanForm d)) : FrameLoop d where
  lift t := f.lift t * r
  spin t := mul_mem (f.spin t) hr
  continuous L := f.continuous (L.comp (LinearMap.mulRight ℝ r))
  closes := by
    rcases f.closes with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, neg_mul])

lemma mulConstant_class {d : ℕ} (ambientNegative : Bool) (f : FrameLoop d) (r : Cl d)
    (hr : r ∈ spinGroup (euclideanForm d)) :
    inducedClass ambientNegative (mulConstant f r hr) = inducedClass ambientNegative f := by
  classical
  have hu : IsUnit r :=
    ⟨spinGroup.toUnits ⟨r, hr⟩, rfl⟩
  obtain ⟨u, rfl⟩ := hu
  unfold inducedClass
  apply if_congr _ rfl rfl
  cases ambientNegative
  · exact u.mul_left_inj
  · change f.lift 1 * (u : Cl d) = -(f.lift 0 * (u : Cl d)) ↔ f.lift 1 = -f.lift 0
    rw [← neg_mul]
    exact u.mul_left_inj

lemma reflection_spin (n : ℕ) :
    tangentReflection n ∈ spinGroup (euclideanForm (n + 2)) :=
  pair_mem_spin (form_single 0) (form_single 1)

lemma reflection_anticomm (n : ℕ) :
    tangentReflection n * axis 0 = -(axis 0 * tangentReflection n) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  change (axis 0 * axis 1 : Cl (n + 2)) * axis 0 = -(axis 0 * (axis 0 * axis 1))
  rw [mul_assoc, axis_anticomm (Ne.symm h01), mul_neg]

lemma mulReflection_adapted {n : ℕ} (reverse : Bool) (f : FrameLoop (n + 2))
    (hf : Adapted reverse f) :
    Adapted (!reverse) (mulConstant f _ (reflection_spin n)) := by
  intro t
  change (f.lift t * tangentReflection n) * axis 0 =
    (if !reverse then -axis 0 else axis 0) * (f.lift t * tangentReflection n)
  rw [mul_assoc, reflection_anticomm, mul_neg, ← mul_assoc, hf t]
  cases reverse <;> simp [neg_mul, mul_assoc]

noncomputable def turn {d : ℕ} (i j : Fin d) (t : unitInterval) : Cl d :=
  Real.cos (Real.pi * (t : ℝ)) • (1 : Cl d) +
    Real.sin (Real.pi * (t : ℝ)) • (axis i * axis j)

lemma turn_zero {d : ℕ} (i j : Fin d) : turn i j 0 = 1 := by
  simp [turn]

lemma turn_one {d : ℕ} (i j : Fin d) : turn i j 1 = -1 := by
  simp [turn]

lemma turn_spin {d : ℕ} {i j : Fin d} (hij : i ≠ j) (t : unitInterval) :
    turn i j t ∈ spinGroup (euclideanForm d) := by
  let c := Real.cos (Real.pi * (t : ℝ))
  let s := Real.sin (Real.pi * (t : ℝ))
  let v : Fin d → ℝ := (-c) • Pi.single i 1 + s • Pi.single j 1
  have hv : euclideanForm d v = -1 := by
    dsimp only [v]
    rw [form_pair hij]
    have h := Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ))
    change s ^ 2 + c ^ 2 = 1 at h
    nlinarith
  have hr : axis i * ι (euclideanForm d) v = turn i j t := by
    simp only [v, map_add, map_smul, mul_add, mul_smul_comm]
    change (-c) • (axis i * axis i) + s • (axis i * axis j) = _
    rw [axis_sq]
    simp [turn, c, s]
  rw [← hr]
  exact pair_mem_spin (form_single i) hv

lemma turn_comm {d : ℕ} {i j k : Fin d} (hik : i ≠ k) (hjk : j ≠ k)
    (t : unitInterval) : turn i j t * axis k = axis k * turn i j t := by
  have h : (axis i * axis j) * axis k = axis k * (axis i * axis j) := by
    rw [mul_assoc, axis_anticomm hjk, mul_neg, ← mul_assoc, axis_anticomm hik,
      neg_mul, neg_neg, mul_assoc]
  simp only [turn, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]

noncomputable def mulTurn {d : ℕ} (f : FrameLoop d) {i j : Fin d} (hij : i ≠ j) :
    FrameLoop d where
  lift t := f.lift t * turn i j t
  spin t := mul_mem (f.spin t) (turn_spin hij t)
  continuous L := by
    have hc : Continuous (fun t : unitInterval => Real.cos (Real.pi * (t : ℝ))) := by
      fun_prop
    have hs : Continuous (fun t : unitInterval => Real.sin (Real.pi * (t : ℝ))) := by
      fun_prop
    simpa only [turn, mul_add, mul_smul_comm, mul_one, map_add, map_smul, smul_eq_mul,
      LinearMap.comp_apply, LinearMap.mulRight_apply, Pi.mul_def, Pi.add_def] using
      (hc.mul (f.continuous L)).add
        (hs.mul (f.continuous (L.comp (LinearMap.mulRight ℝ (axis i * axis j)))))
  closes := by
    simp only [turn_zero, turn_one, mul_one, mul_neg]
    rcases f.closes with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, neg_neg])

lemma mulTurn_class {d : ℕ} (ambientNegative : Bool) (f : FrameLoop d) {i j : Fin d}
    (hij : i ≠ j) : inducedClass ambientNegative (mulTurn f hij) ≠ inducedClass ambientNegative f := by
  have hn := spin_ne_neg (f.spin 0)
  cases ambientNegative <;> rcases f.closes with h | h <;>
    simp [inducedClass, mulTurn, turn_zero, turn_one, h, hn, Ne.symm hn]

lemma plane_reflection_sq : tangentReflection 0 * tangentReflection 0 = (-1 : Cl 2) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold tangentReflection
  let a : Cl 2 := axis 0
  let b : Cl 2 := axis 1
  change (a * b) * (a * b) = -1
  calc
    (a * b) * (a * b) = a * ((b * a) * b) := by simp only [mul_assoc]
    _ = -((a * a) * (b * b)) := by
      rw [show b * a = -(a * b) from axis_anticomm h10, neg_mul, mul_neg]
      simp only [mul_assoc]
    _ = -1 := by
      rw [show a * a = -1 from axis_sq 0, show b * b = -1 from axis_sq 1]
      simp

lemma plane_vector (v : Fin 2 → ℝ) :
    ι (euclideanForm 2) v = v 0 • axis 0 + v 1 • axis 1 := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

lemma plane_pair (v w : Fin 2 → ℝ) :
    ∃ a b : ℝ, ι (euclideanForm 2) v * ι (euclideanForm 2) w =
      a • (1 : Cl 2) + b • tangentReflection 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨-(v 0 * w 0) - v 1 * w 1, v 0 * w 1 - v 1 * w 0, ?_⟩
  rw [plane_vector v, plane_vector w]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, axis_sq, axis_anticomm h10,
    tangentReflection, smul_neg, smul_add, smul_smul, sub_smul, neg_smul]
  rw [mul_comm (w 0) (v 0), mul_comm (w 0) (v 1), mul_comm (w 1) (v 0), mul_comm (w 1) (v 1)]
  abel

lemma plane_mul (a b c d : ℝ) :
    (a • (1 : Cl 2) + b • tangentReflection 0) * (c • 1 + d • tangentReflection 0) =
      (a * c - b * d) • 1 + (a * d + b * c) • tangentReflection 0 := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    plane_reflection_sq, smul_neg, smul_add, smul_smul, sub_smul, add_smul]
  rw [mul_comm c a, mul_comm c b, mul_comm d a, mul_comm d b]
  abel

lemma plane_even {x : Cl 2} (hx : x ∈ evenOdd (euclideanForm 2) 0) :
    ∃ a b : ℝ, x = a • (1 : Cl 2) + b • tangentReflection 0 := by
  refine even_induction (euclideanForm 2) (motive := fun y _ => ∃ a b : ℝ,
    y = a • (1 : Cl 2) + b • tangentReflection 0) ?_ ?_ ?_ x hx
  · intro r
    exact ⟨r, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
  · rintro y z _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    simp only [add_smul]
    abel
  · rintro v w y _ ⟨c, d, rfl⟩
    obtain ⟨a, b, hab⟩ := plane_pair v w
    rw [hab]
    exact ⟨a * c - b * d, a * d + b * c, plane_mul a b c d⟩

lemma plane_positive {x : Cl 2} (hx : x ∈ spinGroup (euclideanForm 2))
    (hc : x * axis 0 = axis 0 * x) : x = 1 ∨ x = -1 := by
  obtain ⟨a, b, rfl⟩ := plane_even (spinGroup.mem_even hx)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    reflection_anticomm, smul_neg, add_right_inj] at hc
  have hz : b • (axis 0 * tangentReflection 0) = (0 : Cl 2) := by
    have ht : (2 : ℝ) • (b • (axis 0 * tangentReflection 0)) = (0 : Cl 2) := by
      rw [two_smul]
      exact (congrArg (· + b • (axis 0 * tangentReflection 0)) hc.symm).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  have hu : IsUnit (axis (0 : Fin 2)) := by
    apply isUnit_ι_of_isUnit
    rw [form_single]
    exact isUnit_one.neg
  have hb : b = 0 := (smul_eq_zero.mp hz).resolve_right (fun h =>
    spin_ne_zero (reflection_spin 0) (hu.mul_right_inj.mp (h.trans (mul_zero _).symm)))
  have hunit := spinGroup.mul_star_self_of_mem hx
  simp only [hb, zero_smul, add_zero, CliffordAlgebra.star_smul, star_one, smul_mul_assoc,
    one_mul, smul_smul] at hunit
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have ha : a * a = 1 := smul_left_injective ℝ (one_ne_zero : (1 : Cl 2) ≠ 0)
    (by simpa only [one_smul] using hunit)
  rcases mul_self_eq_one_iff.mp ha with h | h <;> simp [h, hb]

noncomputable def planeReference : FrameLoop 2 where
  lift _ := 1
  spin _ := one_mem _
  continuous _ := continuous_const
  closes := Or.inl rfl

lemma plane_positive_class (ambientNegative : Bool) (f : FrameLoop 2)
    (hf : Adapted false f) : inducedClass ambientNegative f = inducedClass ambientNegative planeReference := by
  symm
  exact sameFrames_class ambientNegative (f := planeReference)
    (fun t => plane_positive (f.spin t) (hf t))

end OMA.P_mo_384311

open OMA.P_mo_384311 in
theorem OMA.solution : type_of% @OMA.S_mo_384311.main := by
  intro n ambientNegative
  refine ⟨fun f g h => sameFrames_class ambientNegative h, ?_, ?_, ?_⟩
  · intro reverse f hf
    exact ⟨mulConstant f _ (reflection_spin n), fun _ => rfl, mulReflection_adapted reverse f hf,
      mulConstant_class ambientNegative f _ (reflection_spin n)⟩
  · intro hn reverse f hf
    let i : Fin (n + 2) := 1
    let j : Fin (n + 2) := ⟨2, by omega⟩
    have hij : i ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      simp [i, j] at hv
    have hi : i ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp [i] at hv
    have hj : j ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp [j] at hv
    refine ⟨mulTurn f hij, ?_, mulTurn_class ambientNegative f hij⟩
    intro t
    change (f.lift t * turn i j t) * axis 0 =
      (if reverse then -axis 0 else axis 0) * (f.lift t * turn i j t)
    rw [mul_assoc, turn_comm hi hj, ← mul_assoc, hf t, mul_assoc]
  · intro hn reverse f g hf hg
    subst n
    cases reverse
    · exact (plane_positive_class ambientNegative f hf).trans
        (plane_positive_class ambientNegative g hg).symm
    · rw [← mulConstant_class ambientNegative f _ (reflection_spin 0),
        ← mulConstant_class ambientNegative g _ (reflection_spin 0)]
      exact (plane_positive_class ambientNegative _ (mulReflection_adapted true f hf)).trans
        (plane_positive_class ambientNegative _ (mulReflection_adapted true g hg)).symm
