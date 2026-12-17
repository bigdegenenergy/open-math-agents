import OMAStatements.S_mo_443396

namespace OMA.P_mo_443396

open AlgebraicGeometry CategoryTheory Opposite Limits
open Matrix.SpecialLinearGroup
open OMA.S_mo_443396

noncomputable section

private theorem representable_diagonal {C : Type 1} [Category.{0} C] [HasPullbacks C]
    (F : Cᵒᵖ ⥤ Type 1) [F.IsRepresentable] : HasRepresentableDiagonal F := by
  intro X Y x y
  let e := F.representableBy
  let f : X ⟶ F.reprX := e.homEquiv.symm x
  let g : Y ⟶ F.reprX := e.homEquiv.symm y
  have test {T : C} (a : T ⟶ X) (b : T ⟶ Y) :
      F.map a.op x = F.map b.op y ↔ a ≫ f = b ≫ g := by
    constructor
    · intro h
      simpa only [f, g, e.comp_homEquiv_symm] using congrArg e.homEquiv.symm h
    · intro h
      apply e.homEquiv.symm.injective
      simpa only [f, g, e.comp_homEquiv_symm] using h
  refine ⟨pullback f g, pullback.fst f g, pullback.snd f g,
    (test _ _).2 pullback.condition, ?_⟩
  intro T a b h
  let c := pullback.lift a b ((test _ _).1 h)
  exact ⟨c, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩,
    fun q hq => pullback.hom_ext (hq.1.trans (pullback.lift_fst _ _ _).symm)
      (hq.2.trans (pullback.lift_snd _ _ _).symm)⟩

variable {K : Type} [Field K]

private abbrev overSpec {A : Type} [CommRing A] (i : K →+* A) : Site K :=
  Over.mk (AlgebraicGeometry.Spec.map (CommRingCat.ofHom i))

private def overSpecMap {A B : Type} [CommRing A] [CommRing B] {i : K →+* A}
    {j : K →+* B} (f : A →+* B) (hf : f.comp i = j) : overSpec j ⟶ overSpec i :=
  Over.homMk (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)) (by
    change AlgebraicGeometry.Spec.map (CommRingCat.ofHom f) ≫
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom i) =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom j)
    rw [← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp, hf])

private abbrev embedSpec {A : Type} [CommRing A] (i : K →+* A) :
    SL A →* SL (sections (overSpec i)) :=
  map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

private abbrev pullSL {X Y : Site K} (f : X ⟶ Y) : SL (sections Y) →* SL (sections X) :=
  map (restriction f)

private theorem pullSL_comp {X Y Z : Site K} (f : X ⟶ Y) (g : Y ⟶ Z)
    (m : SL (sections Z)) : pullSL (f ≫ g) m = pullSL f (pullSL g m) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change (f.left ≫ g.left).appTop.hom (m.val i j) =
    f.left.appTop.hom (g.left.appTop.hom (m.val i j))
  rw [Scheme.Hom.comp_appTop]
  rfl

private theorem map_mem_borel {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) {m : SL A} (hm : m ∈ OMA.S_mo_443396.borel A) : map f m ∈ OMA.S_mo_443396.borel B := by
  change m.val 1 0 = 0 at hm
  change f (m.val 1 0) = 0
  simp [hm]

private theorem pullSL_overSpecMap {A B : Type} [CommRing A] [CommRing B] {i : K →+* A}
    {j : K →+* B} (f : A →+* B) (hf : f.comp i = j) (m : SL A) :
    pullSL (overSpecMap f hf) (embedSpec i m) = embedSpec j (map f m) := by
  apply Subtype.ext
  apply Matrix.ext
  intro u v
  exact DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))).symm
    (m.val u v)

private theorem constants_overSpec {A : Type} [CommRing A] (i : K →+* A) (s : SL K) :
    map (constants (overSpec i)) s = embedSpec i (map i s) := by
  apply Subtype.ext
  apply Matrix.ext
  intro u v
  exact DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom i))).symm
    (s.val u v)

private abbrev quotientPoint (s : SL K) (X : Site K) (m : SL (sections X)) :
    (liftedPresheaf s).obj (op X) := ULift.up (Quotient.mk _ m)

private abbrev toQuotientSheaf (s : SL K) :
    liftedPresheaf s ⟶ quotientSheaf s :=
  toSheafify (zariski K) (liftedPresheaf s)

private abbrev sectionOf (s : SL K) (X : Site K) (m : SL (sections X)) :
    (quotientSheaf s).obj (op X) := (toQuotientSheaf s).app _ (quotientPoint s X m)

private theorem sectionOf_pull (s : SL K) {X Y : Site K}
    (f : X ⟶ Y) (m : SL (sections Y)) :
    (quotientSheaf s).map f.op (sectionOf s Y m) = sectionOf s X (pullSL f m) :=
  (NatTrans.naturality_apply (toQuotientSheaf s) f.op (quotientPoint s Y m)).symm

private theorem sectionOf_eq (s : SL K) (X : Site K) {m n : SL (sections X)}
    (h : (doubleCosets (map (constants X) s)).r m n) :
    sectionOf s X m = sectionOf s X n :=
  congrArg ((toQuotientSheaf s).app (op X))
    (congrArg ULift.up (Quotient.sound h))

set_option maxHeartbeats 500000 in
private theorem obstruction (s : SL K) {X Z : Site K} (j : Z ⟶ X) (d : X ⟶ X)
    (z : Z.left) (hx : ∀ x : X.left, x = j.left z)
    (hj : j ≫ d = j) (m : SL (sections X))
    (hd : sectionOf s X m = sectionOf s X (pullSL d m))
    (hne : ¬ ∃ u : OMA.S_mo_443396.borel (sections X), pullSL d m = m * u.val) :
    ¬ HasRepresentableDiagonal (quotientSheaf s) := by
  intro diag
  let x := sectionOf s X m
  obtain ⟨R, l, r, hlr, universal⟩ := diag x x
  obtain ⟨c₀, ⟨hc₀l, hc₀r⟩, _⟩ := universal (𝟙 X) (𝟙 X) rfl
  have heq : (quotientSheaf s).map (𝟙 X : X ⟶ X).op x =
      (quotientSheaf s).map d.op x := by
    simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply]
    exact hd.trans (sectionOf_pull s d m).symm
  obtain ⟨c₁, ⟨hc₁l, hc₁r⟩, _⟩ := universal (𝟙 X) d heq
  obtain ⟨cz, _, hcz⟩ := universal j j rfl
  have hcj : j ≫ c₀ = j ≫ c₁ := by
    calc
      j ≫ c₀ = cz := hcz _ (by simp [hc₀l, hc₀r])
      _ = j ≫ c₁ := (hcz _ (by simp [hc₁l, hc₁r, hj])).symm
  have hpoint : c₀.left (j.left z) = c₁.left (j.left z) := by
    exact congrArg (fun f : Z ⟶ R => f.left z) hcj
  let a := quotientPoint s R (pullSL l m)
  let b := quotientPoint s R (pullSL r m)
  have hab : (toQuotientSheaf s).app (op R) a = (toQuotientSheaf s).app (op R) b := by
    change sectionOf s R (pullSL l m) = sectionOf s R (pullSL r m)
    rw [← sectionOf_pull, ← sectionOf_pull]
    exact hlr
  let S : Sieve R := Presheaf.equalizerSieve (F := liftedPresheaf s) (X := op R) a b
  have : Presheaf.IsLocallyInjective (zariski K) (toQuotientSheaf s) :=
    ((zariski K).W_toSheafify (liftedPresheaf s)).isLocallyInjective
  have hS : S ∈ zariski K R :=
    Presheaf.equalizerSieve_mem (zariski K) (toQuotientSheaf s) a b hab
  obtain ⟨U, hU⟩ := Scheme.exists_cover_of_mem_grothendieckTopology
    (((Scheme.zariskiTopology).mem_over_iff S).1 hS)
  obtain ⟨i, y, hy⟩ := U.exists_eq (c₀.left (j.left z))
  let V : Site K := Over.mk (U.f i ≫ R.hom)
  let v : V ⟶ R := Over.homMk (U.f i)
  have hmem : Presieve.ofArrows U.X U.f (U.f i) := Presieve.ofArrows.mk i
  have hv : S v := (Sieve.overEquiv_iff S (U.f i)).1 (hU (U.X i) (U.f i) hmem)
  have : IsOpenImmersion (U.f i) := U.map_prop i
  -- Both maps from the one-point scheme factor through the same cover member.
  have factors (c : X ⟶ R) (hc : c.left (j.left z) = c₀.left (j.left z)) :
      ∃ w : X ⟶ V, w ≫ v = c := by
    have hrange : Set.range c.left ⊆ Set.range (U.f i) := by
      rintro _ ⟨t, rfl⟩
      exact ⟨y, hy.trans ((congrArg c.left (hx t)).trans hc).symm⟩
    let f := IsOpenImmersion.lift (U.f i) c.left hrange
    have hf : f ≫ U.f i = c.left := IsOpenImmersion.lift_fac _ _ _
    let w : X ⟶ V := Over.homMk f (by
      change f ≫ (U.f i ≫ R.hom) = X.hom
      rw [← Category.assoc, hf, Over.w])
    exact ⟨w, Over.OverMorphism.ext hf⟩
  obtain ⟨w₀, hw₀⟩ := factors c₀ rfl
  obtain ⟨w₁, hw₁⟩ := factors c₁ hpoint.symm
  have hquot : Quotient.mk (doubleCosets (map (constants V) s)) (pullSL v (pullSL l m)) =
      Quotient.mk _ (pullSL v (pullSL r m)) :=
    congrArg ULift.down (show (liftedPresheaf s).map v.op a =
      (liftedPresheaf s).map v.op b from hv)
  -- Restrict this single integer power along both factorizations.
  obtain ⟨n, u, hu⟩ := Quotient.exact hquot
  have restrict_relation (w : X ⟶ V) :
      pullSL ((w ≫ v) ≫ r) m =
        map (constants X) s ^ n * pullSL ((w ≫ v) ≫ l) m * pullSL w u.val := by
    have hconstant : pullSL w (map (constants V) s) = map (constants X) s := by
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      exact DFunLike.congr_fun (constants_naturality w) (s.val i j)
    simpa only [pullSL_comp, map_mul, map_zpow, hconstant] using congrArg (pullSL w) hu
  have hId : pullSL (𝟙 X) m = m := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (Scheme.Hom.appTop (𝟙 X.left)).hom (m.val i j) = _
    rw [Scheme.Hom.id_appTop]
    rfl
  have hz₀ : m = map (constants X) s ^ n * m * pullSL w₀ u.val := by
    simpa only [hw₀, hc₀l, hc₀r, hId] using restrict_relation w₀
  have hz₁ : pullSL d m = map (constants X) s ^ n * m * pullSL w₁ u.val := by
    simpa only [hw₁, hc₁l, hc₁r, hId] using restrict_relation w₁
  let u₀ : OMA.S_mo_443396.borel (sections X) := ⟨pullSL w₀ u.val, map_mem_borel _ u.property⟩
  let u₁ : OMA.S_mo_443396.borel (sections X) := ⟨pullSL w₁ u.val, map_mem_borel _ u.property⟩
  refine hne ⟨u₀⁻¹ * u₁, ?_⟩
  change pullSL d m = m * (u₀.val⁻¹ * u₁.val)
  calc
    pullSL d m = map (constants X) s ^ n * m * u₁.val := hz₁
    _ = (map (constants X) s ^ n * m * u₀.val) * (u₀.val⁻¹ * u₁.val) := by group
    _ = _ := congrArg (· * (u₀.val⁻¹ * u₁.val)) hz₀.symm

private abbrev Dual (K : Type) [Field K] := TrivSqZeroExt K K

private abbrev inclusion (K : Type) [Field K] : K →+* Dual K := algebraMap K (Dual K)

private abbrev residue (K : Type) [Field K] : Dual K →+* K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom

private abbrev scaling (c : K) : Dual K →+* Dual K :=
  (TrivSqZeroExt.map (LinearMap.mulLeft K c)).toRingHom

private def closedPoint (K : Type) [Field K] :
    overSpec (RingHom.id K) ⟶ overSpec (inclusion K) :=
  overSpecMap (residue K) rfl

private def scaleMap (c : K) : overSpec (inclusion K) ⟶ overSpec (inclusion K) :=
  overSpecMap (scaling c) (RingHom.ext fun x =>
    (TrivSqZeroExt.map (LinearMap.mulLeft K c)).commutes x)

private theorem closedPoint_scale (c : K) : closedPoint K ≫ scaleMap c = closedPoint K := by
  apply Over.OverMorphism.ext
  change AlgebraicGeometry.Spec.map (CommRingCat.ofHom (residue K)) ≫
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (scaling c)) =
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (residue K))
  have hc : (residue K).comp (scaling c) = residue K :=
    RingHom.ext fun x => TrivSqZeroExt.fst_map _ x
  rw [← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp, hc]

private theorem closedPoint_surjective :
    Function.Surjective (closedPoint K).left := by
  change Function.Surjective (PrimeSpectrum.comap (residue K))
  have hsurj : Function.Surjective (residue K) := fun t => ⟨TrivSqZeroExt.inl t, rfl⟩
  rw [← Set.range_eq_univ, range_comap_of_surjective _ (residue K) hsurj,
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro x hx
  change x.fst = 0 at hx
  change IsNilpotent x
  refine ⟨2, ?_⟩
  have hx' : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext hx rfl
  rw [pow_two, hx', TrivSqZeroExt.inr_mul_inr]

private def lower {A : Type} [CommRing A] (t : A) : SL A :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

private theorem map_lower {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (t : A) : map f (lower t) = lower (f t) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change f ((lower t).val i j) = (lower (f t)).val i j
  fin_cases i <;> fin_cases j <;> simp [lower]

private theorem lower_right_borel {A : Type} [CommRing A]
    {t t' : A} {u : SL A} (hu : u ∈ OMA.S_mo_443396.borel A) (h : lower t' = lower t * u) : t' = t := by
  change u.val 1 0 = 0 at hu
  have h₀ := congrArg (fun q : SL A => q.val 0 0) h
  have h₁ := congrArg (fun q : SL A => q.val 1 0) h
  change (lower t').val 0 0 = ((lower t).val * u.val) 0 0 at h₀
  change (lower t').val 1 0 = ((lower t).val * u.val) 1 0 at h₁
  simp [lower, Matrix.mul_apply, Fin.sum_univ_two] at h₀
  simpa [lower, Matrix.mul_apply, Fin.sum_univ_two, hu, ← h₀] using h₁

private theorem diagonal_lower (a : K) (ha : a ≠ 0) :
    let D := map (inclusion K) (diag2 a ha)
    D * lower (TrivSqZeroExt.inr (1 : K)) =
      lower (TrivSqZeroExt.inr (a⁻¹ * a⁻¹)) * D := by
  have hh : a * (a⁻¹ * a⁻¹) = a⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hmat : (map (inclusion K) (diag2 a ha)).val =
      !![TrivSqZeroExt.inl a, 0; 0, TrivSqZeroExt.inl a⁻¹] := by
    change (inclusion K).mapMatrix (diag2 a ha).val = _
    rw [diag2_coe']
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply, TrivSqZeroExt.algebraMap_eq_inl]
  dsimp
  apply Subtype.ext
  change (map (inclusion K) (diag2 a ha)).val * !![1, 0; TrivSqZeroExt.inr (1 : K), 1] =
    !![1, 0; TrivSqZeroExt.inr (a⁻¹ * a⁻¹), 1] * (map (inclusion K) (diag2 a ha)).val
  rw [hmat, Matrix.mul_fin_two, Matrix.mul_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp
  rw [← smul_mul_assoc, ← DualNumber.inr_eq_smul_eps]
  change (TrivSqZeroExt.inl a⁻¹ : Dual K) * TrivSqZeroExt.inr 1 =
    TrivSqZeroExt.inr (a⁻¹ * a⁻¹) * TrivSqZeroExt.inl a
  rw [mul_comm (TrivSqZeroExt.inr (a⁻¹ * a⁻¹) : Dual K)]
  simp only [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one, hh]

private theorem diagonal_in_borel (a : K) (ha : a ≠ 0) : diag2 a ha ∈ OMA.S_mo_443396.borel K := by
  change (diag2 a ha).val 1 0 = 0
  simp [diag2_coe']

set_option maxHeartbeats 500000 in
private theorem not_diagonal (s g : SL K) (a : K) (ha : a ≠ 0)
    (hscale : a⁻¹ * a⁻¹ ≠ 1) (hs : s = g * diag2 a ha * g⁻¹) :
    ¬ HasRepresentableDiagonal (quotientSheaf s) := by
  let c := a⁻¹ * a⁻¹
  let X := overSpec (inclusion K)
  let Z := overSpec (RingHom.id K)
  let j : Z ⟶ X := closedPoint K
  let d : X ⟶ X := scaleMap c
  -- The two lower triangular sections agree at the closed point.
  let t : Dual K := TrivSqZeroExt.inr 1
  let t' : Dual K := TrivSqZeroExt.inr c
  let G := map (inclusion K) g
  let D := map (inclusion K) (diag2 a ha)
  let m : SL (sections X) := embedSpec (inclusion K) (G * lower t)
  have hscale_t : scaling c t = t' := by
    change TrivSqZeroExt.map (LinearMap.mulLeft K c) (TrivSqZeroExt.inr 1) = _
    rw [TrivSqZeroExt.map_inr, LinearMap.mulLeft_apply, mul_one]
  have hscale_G : map (scaling c) G = G := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact (TrivSqZeroExt.map (LinearMap.mulLeft K c)).commutes _
  have hpull : pullSL d m = embedSpec (inclusion K) (G * lower t') := by
    change pullSL (scaleMap c) (embedSpec (inclusion K) (G * lower t)) = _
    unfold scaleMap
    rw [pullSL_overSpecMap, map_mul, hscale_G, map_lower, hscale_t]
  have hG : map (inclusion K) s = G * D * G⁻¹ := by
    rw [hs, map_mul, map_mul, map_inv]
  have hdiag : D * lower t = lower t' * D := diagonal_lower a ha
  let b : OMA.S_mo_443396.borel (sections X) := ⟨embedSpec (inclusion K) D⁻¹,
    map_mem_borel _ ((OMA.S_mo_443396.borel _).inv_mem (map_mem_borel _ (diagonal_in_borel a ha)))⟩
  have horbit : (doubleCosets (map (constants X) s)).r m (pullSL d m) := by
    refine ⟨1, b, ?_⟩
    change pullSL d m = map (constants X) s ^ (1 : ℤ) * m * b.val
    rw [zpow_one, hpull, show map (constants X) s = embedSpec (inclusion K) (map (inclusion K) s)
      from constants_overSpec _ _, hG]
    change embedSpec (inclusion K) (G * lower t') =
      embedSpec (inclusion K) (G * D * G⁻¹) * embedSpec (inclusion K) (G * lower t) * embedSpec (inclusion K) D⁻¹
    simp only [← map_mul]
    congr 1
    calc
      G * lower t' = G * (lower t' * D) * D⁻¹ := by group
      _ = G * (D * lower t) * D⁻¹ := by rw [hdiag]
      _ = _ := by group
  have hn : ¬ ∃ u : OMA.S_mo_443396.borel (sections X), pullSL d m = m * u.val := by
    rintro ⟨u, hu⟩
    let f := (Scheme.ΓSpecIso (CommRingCat.of (Dual K))).hom.hom
    have hcancel (q : SL (Dual K)) : map f (embedSpec (inclusion K) q) = q := by
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      exact DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of (Dual K))).inv_hom_id)
          (q.val i j)
    rw [hpull] at hu
    have hv : G * lower t' = (G * lower t) * map f u.val := by
      calc
        _ = map f (embedSpec (inclusion K) (G * lower t')) := (hcancel _).symm
        _ = map f (embedSpec (inclusion K) (G * lower t) * u.val) :=
          congrArg (map f) hu
        _ = _ := ((map f).map_mul _ _).trans (congrArg (· * map f u.val) (hcancel _))
    have ht : t' = t :=
      lower_right_borel (map_mem_borel f u.property)
        (mul_left_cancel (by simpa only [mul_assoc] using hv))
    exact hscale (congrArg TrivSqZeroExt.snd ht)
  let z : Z.left := (default : PrimeSpectrum K)
  apply obstruction s j d z _ (closedPoint_scale c) m (sectionOf_eq s X horbit) hn
  intro x
  obtain ⟨y, hy⟩ := closedPoint_surjective x
  have hyz : y = z := @Subsingleton.elim (PrimeSpectrum K) inferInstance y z
  exact hyz ▸ hy.symm

end
end OMA.P_mo_443396

theorem OMA.solution : type_of% @OMA.S_mo_443396.main := by
  intro p hp s hs _
  obtain ⟨a, ha, g, hn, hs⟩ := hs
  have hscale : a⁻¹ * a⁻¹ ≠ 1 := by
    intro h
    have h' : a * a = 1 := by
      calc
        a * a = (a * a) * (a⁻¹ * a⁻¹) := by rw [h, mul_one]
        _ = 1 := by field_simp
    have hnorm : ‖a‖ * ‖a‖ = 1 := by simpa only [norm_mul, norm_one] using congrArg (‖·‖) h'
    exact hn ((mul_self_inj (norm_nonneg a) zero_le_one).1 (by simpa using hnorm))
  have h := OMA.P_mo_443396.not_diagonal s g a ha hscale hs
  exact ⟨fun hrep => h (OMA.P_mo_443396.representable_diagonal _), fun hspace => h hspace.2.1⟩
