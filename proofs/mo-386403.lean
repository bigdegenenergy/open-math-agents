import OMAStatements.S_mo_386403

namespace OMA.P_mo_386403

open OMA.S_mo_386403

private def vertices : Set Plane :=
  {(2, 1), (2, -1), (-2, 1), (-2, -1), (1, 2), (1, -2), (-1, 2), (-1, -2)}

private def coordForm (a b : ℝ) : Plane →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

private theorem coordForm_apply (a b : ℝ) (z : Plane) :
    coordForm a b z = a * z.1 + b * z.2 := rfl

private theorem radius_sq {z : Plane} (hz : z ∈ vertices) :
    z.1 ^ 2 + z.2 ^ 2 = 5 := by
  simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- A strictly positive weight at a point below the upper bound forces the average below it. -/
private theorem eq_of_weighted_eq {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ≤ 5) (hy : y ≤ 5) (he : a * x + b * y = 5) : x = 5 := by
  apply le_antisymm hx
  by_contra! h
  have h₁ := mul_pos ha (sub_pos.mpr h)
  have h₂ := mul_nonneg hb (sub_nonneg.mpr hy)
  nlinarith only [h₁, h₂, hab, he]

private theorem vertices_extreme :
    (convexHull ℝ vertices).extremePoints ℝ = vertices := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro p hp
  let f := coordForm p.1 p.2
  have hfp : f p = 5 := by
    change coordForm p.1 p.2 p = 5
    rw [coordForm_apply]
    nlinarith only [radius_sq hp]
  have hs : vertices ⊆ {z | f z ≤ 5 ∧ (f z = 5 → z = p)} := by
    intro z hz
    by_cases h : z = p
    · subst z
      exact ⟨hfp.le, fun _ => rfl⟩
    have hd : 0 < (z.1 - p.1)^2 + (z.2 - p.2)^2 := by
      by_cases h₁ : z.1 = p.1
      · have h₂ : z.2 ≠ p.2 := fun h₂ => h (Prod.ext h₁ h₂)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h₂))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)) (sq_nonneg _)
    have hfz : f z < 5 := by
      change coordForm p.1 p.2 z < 5
      rw [coordForm_apply]
      nlinarith only [hd, radius_sq hp, radius_sq hz]
    exact ⟨hfz.le, fun he => (hfz.ne he).elim⟩
  have hc : Convex ℝ {z | f z ≤ 5 ∧ (f z = 5 → z = p)} := by
    intro x hx y hy a b ha hb hab
    change f x ≤ 5 ∧ (f x = 5 → x = p) at hx
    change f y ≤ 5 ∧ (f y = 5 → y = p) at hy
    change f (a • x + b • y) ≤ 5 ∧ (f (a • x + b • y) = 5 → a • x + b • y = p)
    simp only [map_add, map_smul, smul_eq_mul]
    constructor
    · have h₁ := mul_le_mul_of_nonneg_left hx.1 ha
      have h₂ := mul_le_mul_of_nonneg_left hy.1 hb
      nlinarith only [h₁, h₂, hab]
    · intro he
      rcases ha.eq_or_lt with rfl | ha
      · have hb' : b = 1 := by simpa using hab
        subst b
        simp only [zero_mul, one_mul, zero_add] at he
        simpa using hy.2 he
      rcases hb.eq_or_lt with rfl | hb
      · have ha' : a = 1 := by simpa using hab
        subst a
        simp only [zero_mul, one_mul, add_zero] at he
        simpa using hx.2 he
      have hxp := hx.2 (eq_of_weighted_eq ha hb.le hab hx.1 hy.1 he)
      have hyp := hy.2 (eq_of_weighted_eq hb ha.le (by linarith) hy.1 hx.1 (by linarith))
      rw [hxp, hyp, ← add_smul, hab, one_smul]
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ _ hp, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, he⟩
  obtain ⟨hxb, hxe⟩ := convexHull_min hs hc hx
  obtain ⟨hyb, _⟩ := convexHull_min hs hc hy
  have he' : a * f x + b * f y = 5 := by
    simpa using (congrArg f he).trans hfp
  exact hxe (eq_of_weighted_eq ha hb.le hab hxb hyb he')

private theorem no_collinear_triple (p : Plane) (hp : p ∈ vertices)
    (q : Plane) (hq : q ∈ vertices) (r : Plane) (hr : r ∈ vertices)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    ¬ Collinear ℝ ({p, q, r} : Set Plane) := by
  have excludes_middle {x y z : Plane} (hx : x ∈ vertices) (hy : y ∈ vertices)
      (hz : z ∈ vertices) (hyx : y ≠ x) (hyz : y ≠ z) (h : Wbtw ℝ x y z) : False := by
    have he : y ∈ (convexHull ℝ vertices).extremePoints ℝ := vertices_extreme.symm ▸ hy
    have ho : y ∈ openSegment ℝ x z := by
      rw [openSegment_eq_image_lineMap]
      exact (show Sbtw ℝ x y z from ⟨h, hyx, hyz⟩).mem_image_Ioo
    exact hyx ((mem_extremePoints_iff_left.mp he).2 x (subset_convexHull ℝ _ hx)
      z (subset_convexHull ℝ _ hz) ho).symm
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact excludes_middle hp hq hr hpq.symm hqr h
  · exact excludes_middle hq hr hp hqr.symm hpr.symm h
  · exact excludes_middle hr hp hq hpr hpq h

private def flipX : Plane ≃ₗ[ℝ] Plane :=
  (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)

private def flipY : Plane ≃ₗ[ℝ] Plane :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ)

private def swapXY : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.prodComm ℝ ℝ ℝ

private theorem flipX_apply (z : Plane) : flipX z = (-z.1, z.2) := rfl
private theorem flipY_apply (z : Plane) : flipY z = (z.1, -z.2) := rfl
private theorem swapXY_apply (z : Plane) : swapXY z = (z.2, z.1) := rfl

private theorem symmetry_of_involution (g : Plane ≃ₗ[ℝ] Plane)
    (hi : Function.Involutive g) (hd : ∀ p q, sqDist (g p) (g q) = sqDist p q)
    (hm : Set.MapsTo g vertices vertices) : Symmetry vertices g := by
  refine ⟨hd, ?_⟩
  apply Set.Subset.antisymm (Set.image_subset_iff.mpr hm)
  intro z hz
  exact ⟨g z, hm hz, hi z⟩

private theorem flipX_symmetry : Symmetry vertices flipX := by
  apply symmetry_of_involution
  · intro z
    simp [flipX_apply]
  · intro p q
    simp only [flipX_apply, sqDist]
    ring
  · intro z hz
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [flipX_apply, vertices]

private theorem flipY_symmetry : Symmetry vertices flipY := by
  apply symmetry_of_involution
  · intro z
    simp [flipY_apply]
  · intro p q
    simp only [flipY_apply, sqDist]
    ring
  · intro z hz
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [flipY_apply, vertices]

private theorem swapXY_symmetry : Symmetry vertices swapXY := by
  apply symmetry_of_involution
  · intro z
    simp [swapXY_apply]
  · intro p q
    simp only [swapXY_apply, sqDist]
    ring
  · intro z hz
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [swapXY_apply, vertices]

private theorem symmetry_refl : Symmetry vertices (LinearEquiv.refl ℝ Plane) := by
  exact ⟨fun _ _ => rfl, Set.image_id' _⟩

private theorem symmetry_trans {g h : Plane ≃ₗ[ℝ] Plane}
    (hg : Symmetry vertices g) (hh : Symmetry vertices h) :
    Symmetry vertices (g.trans h) := by
  refine ⟨fun p q => (hh.1 (g p) (g q)).trans (hg.1 p q), ?_⟩
  change (fun z => h (g z)) '' vertices = vertices
  rw [← Set.image_image (⇑h) (⇑g) vertices, hg.2, hh.2]

private theorem symmetry_symm {g : Plane ≃ₗ[ℝ] Plane} (hg : Symmetry vertices g) :
    Symmetry vertices g.symm := by
  refine ⟨?_, ?_⟩
  · intro p q
    simpa using (hg.1 (g.symm p) (g.symm q)).symm
  · calc
      g.symm '' vertices = g.symm '' (g '' vertices) := by rw [hg.2]
      _ = vertices := by rw [Set.image_image]; simp

private theorem symmetry_from_base {z : Plane} (hz : z ∈ vertices) :
    ∃ g : Plane ≃ₗ[ℝ] Plane, Symmetry vertices g ∧ g (2, 1) = z := by
  simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, symmetry_refl, rfl⟩
  · exact ⟨_, flipY_symmetry, rfl⟩
  · exact ⟨_, flipX_symmetry, rfl⟩
  · exact ⟨_, symmetry_trans flipX_symmetry flipY_symmetry, rfl⟩
  · exact ⟨_, swapXY_symmetry, rfl⟩
  · exact ⟨_, symmetry_trans swapXY_symmetry flipY_symmetry, rfl⟩
  · exact ⟨_, symmetry_trans swapXY_symmetry flipX_symmetry, rfl⟩
  · exact ⟨_, symmetry_trans (symmetry_trans swapXY_symmetry flipX_symmetry) flipY_symmetry, rfl⟩

private theorem vertex_transitive (p : Plane) (hp : p ∈ vertices)
    (q : Plane) (hq : q ∈ vertices) :
    ∃ g : Plane ≃ₗ[ℝ] Plane, Symmetry vertices g ∧ g p = q := by
  obtain ⟨g, hg, rfl⟩ := symmetry_from_base hp
  obtain ⟨h, hh, rfl⟩ := symmetry_from_base hq
  exact ⟨_, symmetry_trans (symmetry_symm hg) hh, by simp⟩

private theorem top_of_basis (W : Submodule ℝ Plane)
    (hx : (1, 0) ∈ W) (hy : (0, 1) ∈ W) : W = ⊤ := by
  apply top_unique
  intro p _
  have h := W.add_mem (W.smul_mem p.1 hx) (W.smul_mem p.2 hy)
  convert h using 1
  ext <;> simp

private theorem vertices_full_dimensional : affineSpan ℝ vertices = ⊤ := by
  have hp : (2, 1) ∈ vertices := by simp [vertices]
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ Plane Plane ⟨_, hp⟩]
  have hx : (4, 0) ∈ vectorSpan ℝ vertices := by
    have h := vsub_mem_vectorSpan ℝ hp (show (-2, 1) ∈ vertices by simp [vertices])
    convert h using 1
    ext <;> norm_num [vsub_eq_sub]
  have hy : (0, 4) ∈ vectorSpan ℝ vertices := by
    have h := vsub_mem_vectorSpan ℝ (show (1, 2) ∈ vertices by simp [vertices])
      (show (1, -2) ∈ vertices by simp [vertices])
    convert h using 1
    ext <;> norm_num [vsub_eq_sub]
  apply top_of_basis
  · have h := (vectorSpan ℝ vertices).smul_mem (1 / 4 : ℝ) hx
    convert h using 1
    ext <;> norm_num [smul_eq_mul]
  · have h := (vectorSpan ℝ vertices).smul_mem (1 / 4 : ℝ) hy
    convert h using 1
    ext <;> norm_num [smul_eq_mul]

private theorem irreducible (W : Submodule ℝ Plane)
    (hW : ∀ g : Plane ≃ₗ[ℝ] Plane, Symmetry vertices g → ∀ x ∈ W, g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  have hswap : ∀ x ∈ W, swapXY x ∈ W := hW _ swapXY_symmetry
  have hflip : ∀ x ∈ W, flipX x ∈ W := hW _ flipX_symmetry
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.mp hb
  have hfirst : ∃ x ∈ W, x.1 ≠ 0 := by
    by_cases hp : v.1 = 0
    · refine ⟨swapXY v, hswap v hv, ?_⟩
      rw [swapXY_apply]
      intro hq
      exact hv0 (Prod.ext hp hq)
    · exact ⟨v, hv, hp⟩
  obtain ⟨x, hx, hx0⟩ := hfirst
  have hdiff : (2 * x.1, 0) ∈ W := by
    have h := W.sub_mem hx (hflip x hx)
    convert h using 1
    ext <;> simp [flipX_apply] <;> ring
  have hone : (1, 0) ∈ W := by
    have h := W.smul_mem ((2 * x.1)⁻¹) hdiff
    convert h using 1
    apply Prod.ext
    · change (1 : ℝ) = (2 * x.1)⁻¹ * (2 * x.1)
      exact (inv_mul_cancel₀ (mul_ne_zero (by norm_num) hx0)).symm
    · change (0 : ℝ) = (2 * x.1)⁻¹ * 0
      rw [mul_zero]
  exact top_of_basis W hone (hswap (1, 0) hone)

private theorem edge_of_form (p q : Plane) (hp : p ∈ vertices) (hq : q ∈ vertices)
    (hpq : p ≠ q) (a b c : ℝ) (hn : coordForm a b ≠ 0)
    (hbound : ∀ z ∈ vertices, coordForm a b z ≤ c)
    (heq : ∀ z ∈ vertices, coordForm a b z = c ↔ z = p ∨ z = q) :
    Edge vertices p q := by
  refine ⟨hp, hq, hpq, coordForm a b, c, hn, hbound, ?_⟩
  ext z
  change (z ∈ vertices ∧ coordForm a b z = c) ↔ z = p ∨ z = q
  exact ⟨fun h => (heq z h.1).mp h.2,
    fun h => have hz : z ∈ vertices := h.elim (· ▸ hp) (· ▸ hq)
             ⟨hz, (heq z hz).mpr h⟩⟩

private theorem vertical_edge : Edge vertices (2, 1) (2, -1) := by
  apply edge_of_form _ _ (by simp [vertices]) (by simp [vertices]) (by norm_num) 1 0 2
  · intro h
    have he := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (1, 0)) h
    norm_num [coordForm_apply] at he
  · intro z hz
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [coordForm_apply]
  · intro z hz
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [coordForm_apply, Prod.mk.injEq]

private theorem diagonal_edge : Edge vertices (2, 1) (1, 2) := by
  apply edge_of_form _ _ (by simp [vertices]) (by simp [vertices]) (by norm_num) 1 1 3
  · intro h
    have he := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (1, 0)) h
    norm_num [coordForm_apply] at he
  · intro z hz
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [coordForm_apply]
  · intro z hz
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [coordForm_apply, Prod.mk.injEq]

theorem existence :
    ∃ V : Set Plane, V.Finite ∧
      (convexHull ℝ V).extremePoints ℝ = V ∧
      affineSpan ℝ V = ⊤ ∧
      (∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V,
        p ≠ q → q ≠ r → p ≠ r → ¬ Collinear ℝ ({p, q, r} : Set Plane)) ∧
      (∀ p ∈ V, ∀ q ∈ V, ∃ g : Plane ≃ₗ[ℝ] Plane, Symmetry V g ∧ g p = q) ∧
      (∀ W : Submodule ℝ Plane,
        (∀ g : Plane ≃ₗ[ℝ] Plane, Symmetry V g → ∀ x ∈ W, g x ∈ W) →
          W = ⊥ ∨ W = ⊤) ∧
      (∃ p q r s, Edge V p q ∧ Edge V r s ∧ sqDist p q ≠ sqDist r s) := by
  exact ⟨vertices, by simp [vertices], vertices_extreme, vertices_full_dimensional,
    no_collinear_triple, vertex_transitive, irreducible,
    _, _, _, _, vertical_edge, diagonal_edge, by norm_num [sqDist]⟩

end OMA.P_mo_386403

theorem OMA.solution : type_of% @OMA.S_mo_386403.main :=
  OMA.P_mo_386403.existence
