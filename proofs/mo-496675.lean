import OMAStatements.S_mo_496675

open Metric VectorField
open scoped ContDiff Manifold RealInnerProductSpace
open OMA.S_mo_496675

namespace OMA.P_mo_496675

noncomputable section

private lemma inner_eq (a b : Q) :
    ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]
  simp

private lemma norm_sq_eq (c : Q) :
    ‖c‖ ^ 2 = c.re * c.re + c.imI * c.imI + c.imJ * c.imJ + c.imK * c.imK := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.inner_self, inner_eq]

private lemma inner_mul_right (a b c : Q) : ⟪a * c, b * c⟫ = ‖c‖ ^ 2 * ⟪a, b⟫ := by
  rw [inner_eq, inner_eq, norm_sq_eq]
  simp
  ring

private lemma inner_mul_left (a b c : Q) : ⟪c * a, c * b⟫ = ‖c‖ ^ 2 * ⟪a, b⟫ := by
  rw [inner_eq, inner_eq, norm_sq_eq]
  simp
  ring

private lemma inner_self_mul_of_re_zero (a u : Q) (hu : u.re = 0) : ⟪a, a * u⟫ = 0 := by
  rw [inner_eq]
  simp [hu]
  ring

private lemma inner_self_mul_left_of_re_zero (a u : Q) (hu : u.re = 0) : ⟪a, u * a⟫ = 0 := by
  rw [inner_eq]
  simp [hu]
  ring

private lemma group_norm (q : Group) : ‖(q : Q)‖ = 1 := by
  simpa using q.2

private lemma group_mul_star (q : Group) : (q : Q) * star (q : Q) = 1 := by
  have h1 : ‖(q : Q)‖ ^ 2 = 1 := by rw [group_norm]; norm_num
  rw [norm_sq_eq] at h1
  ext
  · change ((q : Q) * star (q : Q)).re = 1
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    linarith
  · change ((q : Q) * star (q : Q)).imI = 0
    simp only [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  · change ((q : Q) * star (q : Q)).imJ = 0
    simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  · change ((q : Q) * star (q : Q)).imK = 0
    simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring

private lemma group_inv_eq_star (q : Group) : ((q⁻¹ : Group) : Q) = star (q : Q) := by
  rw [Metric.unitSphere.coe_inv]
  exact inv_eq_of_mul_eq_one_right (group_mul_star q)

private def starLM : Q →ₗ[ℝ] Q where
  toFun := star
  map_add' x y := star_add x y
  map_smul' c x := by
    ext <;> simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, RingHom.id_apply, smul_eq_mul] <;> ring

private lemma group_smooth : LieGroup (𝓡 3) ∞ Group where
  contMDiff_mul := by
    apply ContMDiff.codRestrict_sphere
    have h₂ : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, Q)) 𝓘(ℝ, Q) ∞ fun z : Q × Q => z.1 * z.2 := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
    have h₁ : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓘(ℝ, Q).prod 𝓘(ℝ, Q)) ∞
        (Prod.map ((↑) : Group → Q) ((↑) : Group → Q)) :=
      contMDiff_coe_sphere.prodMap contMDiff_coe_sphere
    exact h₂.comp h₁
  contMDiff_inv := by
    apply ContMDiff.codRestrict_sphere
    have hinv : (fun q : Group => ((q : Q))⁻¹) =
        (fun x : Q => star x) ∘ ((↑) : Group → Q) := by
      funext q
      rw [← Metric.unitSphere.coe_inv, group_inv_eq_star]
      rfl
    rw [hinv]
    have hstar : ContDiff ℝ ∞ (fun x : Q => star x) :=
      starLM.toContinuousLinearMap.contDiff
    exact hstar.contMDiff.comp contMDiff_coe_sphere

private lemma group_connected : IsConnected (sphere (0 : Q) 1) := by
  apply isConnected_sphere _ (0 : Q) zero_le_one
  rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]
  norm_num

private def fundLM (u : Q) : Ambient →ₗ[ℝ] Ambient where
  toFun p := (0, 0, p.2.2 * u)
  map_add' p q := by ext <;> simp [add_mul]
  map_smul' c p := by ext <;> simp

private lemma fderiv_fund (u : Q) (p V : Ambient) :
    fderiv ℝ (fund u) p V = (0, 0, V.2.2 * u) := by
  have h : fund u = (fundLM u).toContinuousLinearMap := rfl
  rw [h, ContinuousLinearMap.fderiv]
  rfl

private lemma bracket_restriction (p : Ambient) (u v : Q) :
    lieBracket ℝ (fund u) (fund v) p = fund (quatBracket u v) p := by
  rw [lieBracket, fderiv_fund, fderiv_fund]
  ext <;> simp [fund, quatBracket, mul_sub, mul_assoc]

private lemma bracket_closed (u v : Q) (hu : u ∈ imaginary) (hv : v ∈ imaginary) :
    quatBracket u v ∈ imaginary := by
  change (u * v - v * u).re = 0
  change u.re = 0 at hu
  change v.re = 0 at hv
  simp [hu, hv]
  ring

private lemma bracket_nonabelian : quatBracket axis transverse ≠ 0 := by
  intro h
  have hk : (quatBracket axis transverse).imK = 0 := by rw [h]; rfl
  simp only [quatBracket, Quaternion.imK_sub, Quaternion.imK_mul] at hk
  norm_num [axis, transverse] at hk

private def eI : Q := ⟨0, 1, 0, 0⟩
private def eJ : Q := ⟨0, 0, 1, 0⟩
private def eK : Q := ⟨0, 0, 0, 1⟩

private lemma eI_mem : eI ∈ imaginary := rfl
private lemma eJ_mem : eJ ∈ imaginary := rfl
private lemma eK_mem : eK ∈ imaginary := rfl

private lemma eq_basis_imag (x : Q) (hx : x.re = 0) :
    x = x.imI • eI + x.imJ • eJ + x.imK • eK := by
  ext
  · simp only [Quaternion.re_add, Quaternion.re_smul, smul_eq_mul, hx]
    norm_num [eI, eJ, eK]
  · simp only [Quaternion.imI_add, Quaternion.imI_smul, smul_eq_mul]
    simp only [eI, eJ, eK]; ring
  · simp only [Quaternion.imJ_add, Quaternion.imJ_smul, smul_eq_mul]
    simp only [eI, eJ, eK]; ring
  · simp only [Quaternion.imK_add, Quaternion.imK_smul, smul_eq_mul]
    simp only [eI, eJ, eK]; ring

private lemma no_proper_nonzero_lie_ideals (W : Submodule ℝ Q) (hW : W ≤ imaginary)
    (hideal : ∀ u v : Q, u ∈ W → v ∈ imaginary → quatBracket u v ∈ W) :
    W = ⊥ ∨ W = imaginary := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ u ∈ W, u ≠ 0 := by
      by_contra h
      push_neg at h
      apply hbot
      ext u
      simp only [Submodule.mem_bot]
      exact ⟨fun hu => h u hu, fun hu => hu ▸ W.zero_mem⟩
    rcases hne with ⟨u, huW, hu0⟩
    have hure : u.re = 0 := hW huW
    have hijk : eI ∈ W ∧ eJ ∈ W ∧ eK ∈ W := by
      have from_eI (hI : eI ∈ W) : eI ∈ W ∧ eJ ∈ W ∧ eK ∈ W := by
        have hK2 : quatBracket eI eJ ∈ W := hideal eI eJ hI eJ_mem
        have hKeq : quatBracket eI eJ = (2 : ℝ) • eK := by
          ext <;> simp only [quatBracket, Quaternion.re_sub, Quaternion.imI_sub,
            Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
            Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
            Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
            norm_num [eI, eJ, eK]
        have hK : eK ∈ W := by
          have := W.smul_mem (1 / 2 : ℝ) (hKeq ▸ hK2)
          simpa [smul_smul] using this
        have hJ2 : quatBracket eK eI ∈ W := hideal eK eI hK eI_mem
        have hJeq : quatBracket eK eI = (2 : ℝ) • eJ := by
          ext <;> simp only [quatBracket, Quaternion.re_sub, Quaternion.imI_sub,
            Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
            Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
            Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
            norm_num [eI, eJ, eK]
        have hJ : eJ ∈ W := by
          have := W.smul_mem (1 / 2 : ℝ) (hJeq ▸ hJ2)
          simpa [smul_smul] using this
        exact ⟨hI, hJ, hK⟩
      have from_eJ (hJ : eJ ∈ W) : eI ∈ W ∧ eJ ∈ W ∧ eK ∈ W := by
        have hI2 : quatBracket eJ eK ∈ W := hideal eJ eK hJ eK_mem
        have hIeq : quatBracket eJ eK = (2 : ℝ) • eI := by
          ext <;> simp only [quatBracket, Quaternion.re_sub, Quaternion.imI_sub,
            Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
            Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
            Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
            norm_num [eI, eJ, eK]
        have hI : eI ∈ W := by
          have := W.smul_mem (1 / 2 : ℝ) (hIeq ▸ hI2)
          simpa [smul_smul] using this
        exact from_eI hI
      have from_eK (hK : eK ∈ W) : eI ∈ W ∧ eJ ∈ W ∧ eK ∈ W := by
        have hJ2 : quatBracket eK eI ∈ W := hideal eK eI hK eI_mem
        have hJeq : quatBracket eK eI = (2 : ℝ) • eJ := by
          ext <;> simp only [quatBracket, Quaternion.re_sub, Quaternion.imI_sub,
            Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
            Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
            Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
            norm_num [eI, eJ, eK]
        have hJ : eJ ∈ W := by
          have := W.smul_mem (1 / 2 : ℝ) (hJeq ▸ hJ2)
          simpa [smul_smul] using this
        exact from_eJ hJ
      by_cases hi : u.imI ≠ 0
      · have h1 : quatBracket (quatBracket u eJ) eI ∈ W :=
          hideal _ eI (hideal u eJ huW eJ_mem) eI_mem
        have heq : quatBracket (quatBracket u eJ) eI = (4 * u.imI) • eJ := by
          ext <;> simp only [quatBracket, Quaternion.re_sub, Quaternion.imI_sub,
            Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
            Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
            Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
            simp only [eI, eJ] <;> ring
        have hJ : eJ ∈ W := by
          have h4 : (4 * u.imI) ≠ 0 := mul_ne_zero (by norm_num) hi
          have hmem := W.smul_mem (4 * u.imI)⁻¹ (heq ▸ h1)
          rw [smul_smul, inv_mul_cancel₀ h4, one_smul] at hmem
          exact hmem
        exact from_eJ hJ
      · push_neg at hi
        by_cases hj : u.imJ ≠ 0
        · have h1 : quatBracket (quatBracket u eK) eJ ∈ W :=
            hideal _ eJ (hideal u eK huW eK_mem) eJ_mem
          have heq : quatBracket (quatBracket u eK) eJ = (4 * u.imJ) • eK := by
            ext <;> simp only [quatBracket, Quaternion.re_sub, Quaternion.imI_sub,
              Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
              Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
              Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
              simp only [eJ, eK] <;> ring
          have hK : eK ∈ W := by
            have h4 : (4 * u.imJ) ≠ 0 := mul_ne_zero (by norm_num) hj
            have hmem := W.smul_mem (4 * u.imJ)⁻¹ (heq ▸ h1)
            rw [smul_smul, inv_mul_cancel₀ h4, one_smul] at hmem
            exact hmem
          exact from_eK hK
        · push_neg at hj
          have hk : u.imK ≠ 0 := by
            intro hk
            apply hu0
            rw [eq_basis_imag u hure, hi, hj, hk]
            simp
          have h1 : quatBracket (quatBracket u eI) eK ∈ W :=
            hideal _ eK (hideal u eI huW eI_mem) eK_mem
          have heq : quatBracket (quatBracket u eI) eK = (4 * u.imK) • eI := by
            ext <;> simp only [quatBracket, Quaternion.re_sub, Quaternion.imI_sub,
              Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
              Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
              Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
              simp only [eI, eK] <;> ring
          have hI : eI ∈ W := by
            have h4 : (4 * u.imK) ≠ 0 := mul_ne_zero (by norm_num) hk
            have hmem := W.smul_mem (4 * u.imK)⁻¹ (heq ▸ h1)
            rw [smul_smul, inv_mul_cancel₀ h4, one_smul] at hmem
            exact hmem
          exact from_eI hI
    apply le_antisymm hW
    intro x hx
    rw [eq_basis_imag x hx]
    exact W.add_mem (W.add_mem (W.smul_mem _ hijk.1) (W.smul_mem _ hijk.2.1))
      (W.smul_mem _ hijk.2.2)

private lemma metric_smooth (s : ℝ) :
    ContDiff ℝ ∞ (fun z : Ambient × Ambient × Ambient => metric s z.1 z.2.1 z.2.2) := by
  unfold metric verticalPart
  have hV : ContDiff ℝ ∞ (fun z : Ambient × Ambient × Ambient =>
      z.2.1.2.2 + (z.1.1 * z.2.1.2.1) • (axis * z.1.2.2)) := by fun_prop
  have hW : ContDiff ℝ ∞ (fun z : Ambient × Ambient × Ambient =>
      z.2.2.2.2 + (z.1.1 * z.2.2.2.1) • (axis * z.1.2.2)) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun z : Ambient × Ambient × Ambient =>
      z.2.1.1 * z.2.2.1 + z.2.1.2.1 * z.2.2.2.1) := by fun_prop
  exact h1.add (contDiff_const.mul (hV.inner ℝ hW))

private lemma metric_symmetric (s : ℝ) (p V W : Ambient) :
    metric s p V W = metric s p W V := by
  simp only [metric, mul_comm, real_inner_comm]

private lemma verticalPart_add (p V V' : Ambient) :
    (verticalPart p (V + V')).2.2 = (verticalPart p V).2.2 + (verticalPart p V').2.2 := by
  simp only [verticalPart, Prod.fst_add, Prod.snd_add, mul_add, add_smul]
  abel

private lemma verticalPart_smul (p : Ambient) (c : ℝ) (V : Ambient) :
    (verticalPart p (c • V)).2.2 = c • (verticalPart p V).2.2 := by
  simp only [verticalPart, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]
  ring_nf

private lemma metric_additive (s : ℝ) (p V V' W : Ambient) :
    metric s p (V + V') W = metric s p V W + metric s p V' W := by
  simp only [metric, Prod.fst_add, Prod.snd_add, verticalPart_add, inner_add_left]
  ring

private lemma metric_homogeneous (s : ℝ) (p : Ambient) (c : ℝ) (V W : Ambient) :
    metric s p (c • V) W = c * metric s p V W := by
  simp only [metric, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, verticalPart_smul,
    real_inner_smul_left]
  ring

private lemma metric_positive (s : ℝ) (hs : 0 < s) (p V : Ambient) (hV : V ≠ 0) :
    0 < metric s p V V := by
  unfold metric
  have h1 : 0 ≤ V.1 * V.1 := mul_self_nonneg V.1
  have h2 : 0 ≤ V.2.1 * V.2.1 := mul_self_nonneg V.2.1
  have h3 : 0 ≤ s * ⟪(verticalPart p V).2.2, (verticalPart p V).2.2⟫ :=
    mul_nonneg hs.le (real_inner_self_nonneg)
  have hge : 0 ≤ V.1 * V.1 + V.2.1 * V.2.1 +
      s * ⟪(verticalPart p V).2.2, (verticalPart p V).2.2⟫ := by linarith
  refine lt_of_le_of_ne hge (Ne.symm ?_)
  intro hzero
  have hV1 : V.1 = 0 := by nlinarith
  have hV2 : V.2.1 = 0 := by nlinarith
  have hV3 : ⟪(verticalPart p V).2.2, (verticalPart p V).2.2⟫ = 0 := by nlinarith
  have hV3' : (verticalPart p V).2.2 = 0 := inner_self_eq_zero.mp hV3
  simp only [verticalPart, hV2, mul_zero, zero_smul, add_zero] at hV3'
  exact hV (Prod.ext hV1 (Prod.ext hV2 hV3'))

private lemma metric_right_invariant (s : ℝ) (p : Total) (q : Group) (V W : Ambient) :
    metric s (embedding (action q p)) (rightMul q V) (rightMul q W) =
      metric s (embedding p) V W := by
  unfold metric verticalPart embedding action rightMul
  have hmul : ((p.2.2 * q : Group) : Q) = (p.2.2 : Q) * (q : Q) := rfl
  rw [hmul]
  have hL : V.2.2 * (q : Q) + (p.1 * V.2.1) • (axis * ((p.2.2 : Q) * (q : Q))) =
      (V.2.2 + (p.1 * V.2.1) • (axis * (p.2.2 : Q))) * (q : Q) := by
    rw [add_mul, smul_mul_assoc, mul_assoc]
  have hR : W.2.2 * (q : Q) + (p.1 * W.2.1) • (axis * ((p.2.2 : Q) * (q : Q))) =
      (W.2.2 + (p.1 * W.2.1) • (axis * (p.2.2 : Q))) * (q : Q) := by
    rw [add_mul, smul_mul_assoc, mul_assoc]
  rw [hL, hR, inner_mul_right, group_norm]
  ring

private lemma metric_vertical_round (s : ℝ) (p : Ambient) (V W : Q) :
    metric s p (0, 0, V) (0, 0, W) = s * ⟪V, W⟫ := by
  simp [metric, verticalPart]

private lemma metric_vertical_left_invariant (s : ℝ) (q : Group) (p : Ambient) (V W : Q) :
    metric s p (0, 0, (q : Q) * V) (0, 0, (q : Q) * W) = metric s p (0, 0, V) (0, 0, W) := by
  rw [metric_vertical_round, metric_vertical_round, inner_mul_left, group_norm]
  ring

private lemma tangent_split (p V : Ambient) :
    V = V.1 • hX p + V.2.1 • hY p + verticalPart p V := by
  ext <;> simp [hX, hY, verticalPart, smul_smul, mul_comm]

private lemma horizontal_tangent (p : Ambient) (i : Fin 2) :
    tangent p (horizontal i p) := by
  fin_cases i
  · simp [tangent, horizontal, hX]
  · change tangent p (hY p)
    simp only [tangent, hY, inner_neg_right, real_inner_smul_right]
    have hax : axis.re = 0 := rfl
    rw [inner_self_mul_left_of_re_zero p.2.2 axis hax]
    ring

private lemma vertical_projection_tangent (p V : Ambient) (hV : tangent p V) :
    tangent p (verticalPart p V) := by
  simp only [tangent, verticalPart, inner_add_right, real_inner_smul_right]
  have hax : axis.re = 0 := rfl
  rw [hV, inner_self_mul_left_of_re_zero p.2.2 axis hax]
  ring

private lemma horizontal_projects (p : Ambient) (i : Fin 2) :
    ((horizontal i p).1, (horizontal i p).2.1) = if i = 0 then (1, 0) else (0, 1) := by
  fin_cases i <;> simp [horizontal, hX, hY]

private lemma verticalPart_horizontal (p : Ambient) (i : Fin 2) :
    (verticalPart p (horizontal i p)).2.2 = 0 := by
  fin_cases i
  · simp [verticalPart, horizontal, hX]
  · simp [verticalPart, horizontal, hY]

private lemma horizontal_ortho (s : ℝ) (p : Ambient) (i : Fin 2) (V : Q) :
    metric s p (horizontal i p) (0, 0, V) = 0 := by
  unfold metric
  rw [verticalPart_horizontal]
  simp

private lemma horizontal_orthonormal (s : ℝ) (p : Ambient) (i j : Fin 2) :
    metric s p (horizontal i p) (horizontal j p) = if i = j then 1 else 0 := by
  unfold metric
  rw [verticalPart_horizontal, verticalPart_horizontal]
  fin_cases i <;> fin_cases j <;> simp [horizontal, hX, hY]

private lemma fundamental_tangent (p : Ambient) (u : Q) (hu : u.re = 0) :
    tangent p (fund u p) := by
  exact inner_self_mul_of_re_zero p.2.2 u hu

private lemma fundamental_spans (p : Total) (v : Q) (hv : tangent (embedding p) (0, 0, v)) :
    ∃ u : Q, u.re = 0 ∧ fund u (embedding p) = (0, 0, v) := by
  refine ⟨star (p.2.2 : Q) * v, ?_, ?_⟩
  · have h1 : ⟪(p.2.2 : Q), v⟫ = 0 := hv
    rw [inner_eq] at h1
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    linarith
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [fund, embedding, ← mul_assoc, group_mul_star, one_mul]

private lemma fundamental_exponential (u : Q) (hu : u.re = 0) (t : ℝ) :
    NormedSpace.exp (t • u) ∈ sphere (0 : Q) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hstar_tu : star (t • u) = -(t • u) := by
    ext <;> simp [hu]
  have hmul : NormedSpace.exp (t • u) * star (NormedSpace.exp (t • u)) = 1 := by
    have hrad : (NormedSpace.expSeries ℝ Q).radius = ⊤ := NormedSpace.expSeries_radius_eq_top ℝ Q
    rw [NormedSpace.star_exp, hstar_tu,
      ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.neg_right rfl)
        (hrad.symm ▸ edist_lt_top _ _) (hrad.symm ▸ edist_lt_top _ _),
      add_neg_cancel, NormedSpace.exp_zero]
  have hnorm_sq : ‖NormedSpace.exp (t • u)‖ ^ 2 = 1 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.inner_self,
      Quaternion.inner_def, hmul]
    rfl
  nlinarith [norm_nonneg (NormedSpace.exp (t • u))]

private lemma fundamental_derivative (p : Ambient) (u : Q) :
    HasDerivAt (fun t : ℝ => p.2.2 * NormedSpace.exp (t • u)) (fund u p).2.2 0 := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) u 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
  exact h1.const_mul p.2.2

private lemma fderiv_hX (p V : Ambient) : fderiv ℝ hX p V = 0 := by
  have : fderiv ℝ hX p = 0 := (hasFDerivAt_const ((1 : ℝ), (0 : ℝ), (0 : Q)) p).fderiv
  rw [this]
  rfl

private def axisLM : Ambient →ₗ[ℝ] Q where
  toFun p := axis * p.2.2
  map_add' p q := by simp [mul_add]
  map_smul' c p := by simp

private lemma hasFDerivAt_hY_snd (p : Ambient) :
    HasFDerivAt (fun x : Ambient => -(x.1 • (axis * x.2.2)))
      (-(p.1 • (axisLM.toContinuousLinearMap) +
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × Q)).smulRight (axis * p.2.2))) p := by
  have h1 : HasFDerivAt (fun x : Ambient => x.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × Q)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : Ambient => axis * x.2.2) axisLM.toContinuousLinearMap p :=
    axisLM.toContinuousLinearMap.hasFDerivAt
  exact (h1.smul h2).neg

private lemma fderiv_hY (p V : Ambient) :
    fderiv ℝ hY p V = (0, 0, -(p.1 • (axis * V.2.2) + V.1 • (axis * p.2.2))) := by
  have h0 : HasFDerivAt (fun _ : Ambient => (0 : ℝ)) (0 : Ambient →L[ℝ] ℝ) p :=
    hasFDerivAt_const (0 : ℝ) p
  have h1 : HasFDerivAt (fun _ : Ambient => (1 : ℝ)) (0 : Ambient →L[ℝ] ℝ) p :=
    hasFDerivAt_const (1 : ℝ) p
  have h2 := hasFDerivAt_hY_snd p
  have hf : fderiv ℝ hY p =
      (0 : Ambient →L[ℝ] ℝ).prod
        ((0 : Ambient →L[ℝ] ℝ).prod
          (-(p.1 • axisLM.toContinuousLinearMap +
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × Q)).smulRight (axis * p.2.2)))) :=
    (h0.prodMk (h1.prodMk h2)).fderiv
  rw [hf]
  rfl

private lemma lieBracket_fund_hX (u : Q) (p : Ambient) :
    lieBracket ℝ (fund u) hX p = 0 := by
  rw [lieBracket, fderiv_hX, fderiv_fund]
  ext <;> simp [hX]

private lemma lieBracket_hX_fund (u : Q) (p : Ambient) :
    lieBracket ℝ hX (fund u) p = 0 := by
  rw [lieBracket, fderiv_fund, fderiv_hX]
  ext <;> simp [hX]

private lemma lieBracket_fund_hY (u : Q) (p : Ambient) :
    lieBracket ℝ (fund u) hY p = 0 := by
  rw [lieBracket, fderiv_hY, fderiv_fund]
  ext <;> simp [fund, hY, mul_assoc]

private lemma lieBracket_hY_fund (u : Q) (p : Ambient) :
    lieBracket ℝ hY (fund u) p = 0 := by
  rw [lieBracket, fderiv_fund, fderiv_hY]
  ext <;> simp [fund, hY, mul_assoc]

private lemma lieBracket_hX_hY (p : Ambient) :
    lieBracket ℝ hX hY p = (0, 0, -(axis * p.2.2)) := by
  rw [lieBracket, fderiv_hY, fderiv_hX]
  ext <;> simp [hX]

private lemma lieBracket_hY_hX (p : Ambient) :
    lieBracket ℝ hY hX p = (0, 0, axis * p.2.2) := by
  rw [lieBracket, fderiv_hX, fderiv_hY]
  ext <;> simp [hX]

private lemma lieBracket_self (F : Ambient → Ambient) (p : Ambient) :
    lieBracket ℝ F F p = 0 := by
  simp [lieBracket]

private def projQLM : Ambient →ₗ[ℝ] Q where
  toFun p := p.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma fderiv_metric_fund (s : ℝ) (p V : Ambient) (u v : Q) :
    fderiv ℝ (fun x => metric s x (fund u x) (fund v x)) p V =
      (s * ⟪u, v⟫) * (⟪V.2.2, p.2.2⟫ + ⟪p.2.2, V.2.2⟫) := by
  have heq : (fun x : Ambient => metric s x (fund u x) (fund v x)) =
      fun x : Ambient => (s * ⟪u, v⟫) * ⟪x.2.2, x.2.2⟫ := by
    funext x
    rw [fund, fund, metric_vertical_round, inner_mul_left, real_inner_self_eq_norm_sq]
    ring
  rw [heq]
  have hq : HasFDerivAt (fun x : Ambient => x.2.2) projQLM.toContinuousLinearMap p :=
    projQLM.toContinuousLinearMap.hasFDerivAt
  have hinner := hq.inner ℝ hq
  have hall := hinner.const_mul (s * ⟪u, v⟫)
  rw [hall.fderiv]
  simp [projQLM, real_inner_comm]

private lemma totally_geodesic (s : ℝ) (p : Total) (i : Fin 2) (u v : Q)
    (_ : u.re = 0) (_ : v.re = 0) :
    koszul s i (embedding p) u v = 0 := by
  unfold koszul
  dsimp only
  have hVH : (fun x => metric s x (fund v x) (horizontal i x)) = fun _ => 0 := by
    funext x
    rw [metric_symmetric, fund, horizontal_ortho]
  have hHU : (fun x => metric s x (horizontal i x) (fund u x)) = fun _ => 0 := by
    funext x
    rw [fund, horizontal_ortho]
  have hzero : fderiv ℝ (fun _ : Ambient => (0 : ℝ)) (embedding p) = 0 :=
    (hasFDerivAt_const (0 : ℝ) (embedding p)).fderiv
  rw [hVH, hHU, hzero, fderiv_metric_fund]
  have htan : ⟪(embedding p).2.2, (horizontal i (embedding p)).2.2⟫ = 0 :=
    horizontal_tangent (embedding p) i
  have htan' : ⟪(horizontal i (embedding p)).2.2, (embedding p).2.2⟫ = 0 := by
    rw [real_inner_comm]; exact htan
  have hbrUV : metric s (embedding p) (horizontal i (embedding p))
      (lieBracket ℝ (fund u) (fund v) (embedding p)) = 0 := by
    rw [bracket_restriction, fund, horizontal_ortho]
  have hbrVH : lieBracket ℝ (fund v) (horizontal i) (embedding p) = 0 := by
    fin_cases i
    · exact lieBracket_fund_hX v (embedding p)
    · exact lieBracket_fund_hY v (embedding p)
  have hbrHU : lieBracket ℝ (horizontal i) (fund u) (embedding p) = 0 := by
    fin_cases i
    · exact lieBracket_hX_fund u (embedding p)
    · exact lieBracket_hY_fund u (embedding p)
  rw [htan, htan', hbrUV, hbrVH, hbrHU]
  simp [metric, verticalPart]

private lemma mixed_adjoint (s : ℝ) (p : Ambient) (i j : Fin 2) (u : Q) :
    metric s p (oneillHV s p i u) (horizontal j p) = -metric s p (fund u p) (oneillHH p i j) := by
  unfold oneillHV
  rw [Fin.sum_univ_two, metric_additive, metric_homogeneous, metric_homogeneous,
    horizontal_orthonormal, horizontal_orthonormal]
  fin_cases j <;> simp

private lemma geometry_holds (s : ℝ) (hs : 0 < s) : Geometry s where
  groupSmooth := group_smooth
  groupCompact := isCompact_sphere (0 : Q) 1
  groupConnected := group_connected
  bracketRestriction := bracket_restriction
  bracketClosed := bracket_closed
  bracketNonabelian := bracket_nonabelian
  noProperNonzeroLieIdeals := no_proper_nonzero_lie_ideals
  smooth := metric_smooth s
  symmetric := metric_symmetric s
  additive := metric_additive s
  homogeneous := metric_homogeneous s
  positive := metric_positive s hs
  rightInvariant := metric_right_invariant s
  verticalRound := metric_vertical_round s
  verticalLeftInvariant := metric_vertical_left_invariant s
  split := tangent_split
  horizontalTangent := horizontal_tangent
  verticalProjectionTangent := vertical_projection_tangent
  horizontalProjects := horizontal_projects
  horizontalOrtho := horizontal_ortho s
  horizontalOrthonormal := horizontal_orthonormal s
  fundamentalTangent := fundamental_tangent
  fundamentalSpans := fundamental_spans
  fundamentalExponential := fundamental_exponential
  fundamentalDerivative := fundamental_derivative
  totallyGeodesic := totally_geodesic s
  mixedAdjoint := mixed_adjoint s

private lemma oneillHH_00 (p : Ambient) : oneillHH p 0 0 = 0 := by
  simp [oneillHH, lieBracket_self, verticalPart]

private lemma oneillHH_11 (p : Ambient) : oneillHH p 1 1 = 0 := by
  simp [oneillHH, lieBracket_self, verticalPart]

private lemma oneillHH_01 (p : Ambient) :
    oneillHH p 0 1 = (0, 0, -(1 / 2 : ℝ) • (axis * p.2.2)) := by
  unfold oneillHH
  have h0 : horizontal 0 = hX := rfl
  have h1 : horizontal 1 = hY := rfl
  rw [h0, h1, lieBracket_hX_hY]
  ext <;> simp [verticalPart]

private lemma oneillHH_10 (p : Ambient) :
    oneillHH p 1 0 = (0, 0, (1 / 2 : ℝ) • (axis * p.2.2)) := by
  unfold oneillHH
  have h0 : horizontal 0 = hX := rfl
  have h1 : horizontal 1 = hY := rfl
  rw [h0, h1, lieBracket_hY_hX]
  ext <;> simp [verticalPart]

private lemma oneillHV_0 (s : ℝ) (p : Ambient) (u : Q) :
    oneillHV s p 0 u = ((s / 2) * ⟪p.2.2 * u, axis * p.2.2⟫) • hY p := by
  unfold oneillHV
  rw [Fin.sum_univ_two, oneillHH_00, oneillHH_01]
  have h0 : metric s p (fund u p) 0 = 0 := by simp [metric, verticalPart]
  have h1 : metric s p (fund u p) (0, 0, -(1 / 2 : ℝ) • (axis * p.2.2)) =
      -((s / 2) * ⟪p.2.2 * u, axis * p.2.2⟫) := by
    rw [fund, metric_vertical_round, real_inner_smul_right]
    ring
  rw [h0, h1]
  simp [horizontal]

private lemma oneillHV_1 (s : ℝ) (p : Ambient) (u : Q) :
    oneillHV s p 1 u = (-((s / 2) * ⟪p.2.2 * u, axis * p.2.2⟫)) • hX p := by
  unfold oneillHV
  rw [Fin.sum_univ_two, oneillHH_10, oneillHH_11]
  have h0 : metric s p (fund u p) 0 = 0 := by simp [metric, verticalPart]
  have h1 : metric s p (fund u p) (0, 0, (1 / 2 : ℝ) • (axis * p.2.2)) =
      (s / 2) * ⟪p.2.2 * u, axis * p.2.2⟫ := by
    rw [fund, metric_vertical_round, real_inner_smul_right]
    ring
  rw [h0, h1]
  simp [horizontal]

private lemma metric_homogeneous_right (s : ℝ) (p : Ambient) (c : ℝ) (V W : Ambient) :
    metric s p V (c • W) = c * metric s p V W := by
  rw [metric_symmetric, metric_homogeneous, metric_symmetric]

private lemma contraction_eq (s : ℝ) (p : Ambient) (u v : Q) :
    contraction s p u v =
      (s ^ 2 / 2) * ⟪p.2.2 * u, axis * p.2.2⟫ * ⟪p.2.2 * v, axis * p.2.2⟫ := by
  unfold contraction
  rw [Fin.sum_univ_two, oneillHV_0, oneillHV_0, oneillHV_1, oneillHV_1]
  rw [metric_homogeneous, metric_homogeneous_right, metric_homogeneous, metric_homogeneous_right]
  have hhY : metric s p (hY p) (hY p) = 1 := by
    simpa [horizontal] using horizontal_orthonormal s p 1 1
  have hhX : metric s p (hX p) (hX p) = 1 := by
    simpa [horizontal] using horizontal_orthonormal s p 0 0
  rw [hhY, hhX]
  ring

private def qWitnessVal : Q := ⟨3 / 5, 0, 4 / 5, 0⟩

private def qWitness : Group :=
  ⟨qWitnessVal, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖qWitnessVal‖ ^ 2 = 1 := by
      rw [norm_sq_eq]
      norm_num [qWitnessVal]
    nlinarith [norm_nonneg qWitnessVal]⟩

private def pWitness : Total := (0, 0, 1)

private def qA : Q := ⟨0, 3 / 5, 0, -(4 / 5)⟩
private def qB : Q := ⟨0, 3 / 5, 0, 4 / 5⟩
private def qStar : Q := ⟨3 / 5, 0, -(4 / 5), 0⟩
private def qConj : Q := ⟨0, -(7 / 25), 0, -(24 / 25)⟩

private lemma qWitnessVal_mul_axis : qWitnessVal * axis = qA := by
  ext
  · rw [Quaternion.re_mul]; norm_num [qWitnessVal, axis, qA]
  · rw [Quaternion.imI_mul]; norm_num [qWitnessVal, axis, qA]
  · rw [Quaternion.imJ_mul]; norm_num [qWitnessVal, axis, qA]
  · rw [Quaternion.imK_mul]; norm_num [qWitnessVal, axis, qA]

private lemma axis_mul_qWitnessVal : axis * qWitnessVal = qB := by
  ext
  · rw [Quaternion.re_mul]; norm_num [qWitnessVal, axis, qB]
  · rw [Quaternion.imI_mul]; norm_num [qWitnessVal, axis, qB]
  · rw [Quaternion.imJ_mul]; norm_num [qWitnessVal, axis, qB]
  · rw [Quaternion.imK_mul]; norm_num [qWitnessVal, axis, qB]

private lemma star_qWitnessVal : star qWitnessVal = qStar := by
  ext
  · rw [Quaternion.re_star]; norm_num [qWitnessVal, qStar]
  · rw [Quaternion.imI_star]; norm_num [qWitnessVal, qStar]
  · rw [Quaternion.imJ_star]; norm_num [qWitnessVal, qStar]
  · rw [Quaternion.imK_star]; norm_num [qWitnessVal, qStar]

private lemma conj_axis : qWitnessVal * axis * star qWitnessVal = qConj := by
  rw [qWitnessVal_mul_axis, star_qWitnessVal]
  ext
  · rw [Quaternion.re_mul]; norm_num [qA, qStar, qConj]
  · rw [Quaternion.imI_mul]; norm_num [qA, qStar, qConj]
  · rw [Quaternion.imJ_mul]; norm_num [qA, qStar, qConj]
  · rw [Quaternion.imK_mul]; norm_num [qA, qStar, qConj]

end

end OMA.P_mo_496675

theorem OMA.solution : type_of% @OMA.S_mo_496675.main := by
  intro s hs
  refine ⟨OMA.P_mo_496675.geometry_holds s hs,
    OMA.P_mo_496675.pWitness, OMA.P_mo_496675.qWitness, axis, rfl, ?_, ?_, ?_⟩
  · rw [OMA.P_mo_496675.contraction_eq, OMA.P_mo_496675.contraction_eq]
    have hax : ⟪(embedding OMA.P_mo_496675.pWitness).2.2 * axis,
        axis * (embedding OMA.P_mo_496675.pWitness).2.2⟫ = 1 := by
      change ⟪(1 : Q) * axis, axis * (1 : Q)⟫ = 1
      rw [one_mul, mul_one, OMA.P_mo_496675.inner_eq]
      norm_num [axis]
    have hq : ⟪(embedding (action OMA.P_mo_496675.qWitness OMA.P_mo_496675.pWitness)).2.2 * axis,
        axis * (embedding (action OMA.P_mo_496675.qWitness OMA.P_mo_496675.pWitness)).2.2⟫ =
        -7 / 25 := by
      change ⟪((1 : Q) * OMA.P_mo_496675.qWitnessVal) * axis,
        axis * ((1 : Q) * OMA.P_mo_496675.qWitnessVal)⟫ = -7 / 25
      rw [one_mul, OMA.P_mo_496675.qWitnessVal_mul_axis, OMA.P_mo_496675.axis_mul_qWitnessVal,
        OMA.P_mo_496675.inner_eq]
      norm_num [OMA.P_mo_496675.qA, OMA.P_mo_496675.qB]
    rw [hax, hq]
    intro heq
    nlinarith
  · dsimp only
    rw [OMA.P_mo_496675.group_inv_eq_star]
    refine ⟨?_, ?_⟩
    · change (OMA.P_mo_496675.qWitnessVal * axis * star OMA.P_mo_496675.qWitnessVal).re = 0
      rw [OMA.P_mo_496675.conj_axis]
      rfl
    · rw [OMA.P_mo_496675.contraction_eq, OMA.P_mo_496675.contraction_eq]
      have hax : ⟪(embedding OMA.P_mo_496675.pWitness).2.2 * axis,
          axis * (embedding OMA.P_mo_496675.pWitness).2.2⟫ = 1 := by
        change ⟪(1 : Q) * axis, axis * (1 : Q)⟫ = 1
        rw [one_mul, mul_one, OMA.P_mo_496675.inner_eq]
        norm_num [axis]
      have hv : ⟪(embedding OMA.P_mo_496675.pWitness).2.2 *
            ((OMA.P_mo_496675.qWitness : Q) * axis * star (OMA.P_mo_496675.qWitness : Q)),
          axis * (embedding OMA.P_mo_496675.pWitness).2.2⟫ = -7 / 25 := by
        change ⟪(1 : Q) * (OMA.P_mo_496675.qWitnessVal * axis * star OMA.P_mo_496675.qWitnessVal),
          axis * (1 : Q)⟫ = -7 / 25
        rw [one_mul, mul_one, OMA.P_mo_496675.conj_axis, OMA.P_mo_496675.inner_eq]
        norm_num [OMA.P_mo_496675.qConj, axis]
      rw [hax, hv]
      intro heq
      nlinarith
  · rintro ⟨c, hc⟩
    have h1 := hc axis axis rfl rfl
    have h2 := hc transverse transverse rfl rfl
    rw [OMA.P_mo_496675.contraction_eq, fund, OMA.P_mo_496675.metric_vertical_round] at h1 h2
    have hax : ⟪(embedding OMA.P_mo_496675.pWitness).2.2 * axis,
        axis * (embedding OMA.P_mo_496675.pWitness).2.2⟫ = 1 := by
      change ⟪(1 : Q) * axis, axis * (1 : Q)⟫ = 1
      rw [one_mul, mul_one, OMA.P_mo_496675.inner_eq]
      norm_num [axis]
    have hax2 : ⟪(embedding OMA.P_mo_496675.pWitness).2.2 * axis,
        (embedding OMA.P_mo_496675.pWitness).2.2 * axis⟫ = 1 := by
      change ⟪(1 : Q) * axis, (1 : Q) * axis⟫ = 1
      rw [one_mul, OMA.P_mo_496675.inner_eq]
      norm_num [axis]
    have htr : ⟪(embedding OMA.P_mo_496675.pWitness).2.2 * transverse,
        axis * (embedding OMA.P_mo_496675.pWitness).2.2⟫ = 0 := by
      change ⟪(1 : Q) * transverse, axis * (1 : Q)⟫ = 0
      rw [one_mul, mul_one, OMA.P_mo_496675.inner_eq]
      norm_num [axis, transverse]
    have htr2 : ⟪(embedding OMA.P_mo_496675.pWitness).2.2 * transverse,
        (embedding OMA.P_mo_496675.pWitness).2.2 * transverse⟫ = 1 := by
      change ⟪(1 : Q) * transverse, (1 : Q) * transverse⟫ = 1
      rw [one_mul, OMA.P_mo_496675.inner_eq]
      norm_num [transverse]
    rw [hax, hax2] at h1
    rw [htr, htr2] at h2
    nlinarith
