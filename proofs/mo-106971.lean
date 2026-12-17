import OMAStatements.S_mo_106971

open OMA.S_mo_106971
open CategoryTheory Simplicial

namespace OMA.P_mo_106971

/-- Fixed nonzero direction in Euclidean 4-space. -/
noncomputable def u₀ : Euclidean 4 := EuclideanSpace.single 0 (1 : ℝ)

lemma u₀_ne_zero : u₀ ≠ 0 := by
  simp [u₀]

/-- `w` is the asymptotic ray slope of `σ` in direction `u₀`. -/
def HasSlope {k : ℕ} (σ : PLSimplex 4 k) (w : Euclidean 4) : Prop :=
  ∀ t : Simplex k, ∃ S₀ : ℝ, ∀ s : ℝ, S₀ ≤ s →
    σ.1 t ((s + 1) • u₀) - σ.1 t (s • u₀) = w

lemma hasSlope_unique {k : ℕ} {σ : PLSimplex 4 k} {w₁ w₂ : Euclidean 4}
    (h₁ : HasSlope σ w₁) (h₂ : HasSlope σ w₂) : w₁ = w₂ := by
  let t₀ : Simplex k := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  obtain ⟨S₁, hS₁⟩ := h₁ t₀
  obtain ⟨S₂, hS₂⟩ := h₂ t₀
  let s := max S₁ S₂
  have e₁ := hS₁ s (le_max_left S₁ S₂)
  have e₂ := hS₂ s (le_max_right S₁ S₂)
  exact e₁.symm.trans e₂

lemma hasSlope_pull {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    {σ : PLSimplex 4 k} {w : Euclidean 4} (h : HasSlope σ w) :
    HasSlope (PLSimplex.pull (n := 4) φ σ) w :=
  fun t => h (stdSimplex.map φ t)

/-- Bound an affine functional on `Simplex k × {0}`. -/
lemma simplex_affine_bound {k : ℕ} (φ : Ambient 4 k →ᵃ[ℝ] ℝ) :
    ∃ B : ℝ, ∀ t : Simplex k, |φ (t.1, 0)| ≤ B := by
  refine ⟨|φ (0, 0)| + ∑ j : Fin (k + 1), |φ.linear (Pi.single j 1, 0)|, fun t => ?_⟩
  have ht_decomp : (t.1, (0 : Euclidean 4)) =
      ∑ j : Fin (k + 1), t.1 j • (Pi.single j (1 : ℝ), (0 : Euclidean 4)) := by
    refine Prod.ext (funext fun j => ?_) (by simp [Prod.snd_sum])
    simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  have hval : φ (t.1, 0) = φ (0, 0) + ∑ j : Fin (k + 1), t.1 j * φ.linear (Pi.single j 1, 0) := by
    have h0 : (t.1, (0 : Euclidean 4)) = (t.1, (0 : Euclidean 4)) +ᵥ (0 : Ambient 4 k) := by
      simp
    rw [h0, φ.map_vadd, vadd_eq_add, add_comm, ht_decomp, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hval]
  refine (abs_add_le _ _).trans ?_
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have htIcc := mem_Icc_of_mem_stdSimplex t.2 j
  have htab : |t.1 j| ≤ 1 := abs_le.mpr ⟨by linarith [htIcc.1], htIcc.2⟩
  calc |t.1 j| * |φ.linear (Pi.single j 1, 0)|
      ≤ 1 * |φ.linear (Pi.single j 1, 0)| :=
        mul_le_mul_of_nonneg_right htab (abs_nonneg _)
    _ = |φ.linear (Pi.single j 1, 0)| := one_mul _

lemma polyhedron_ray {k : ℕ} {P : Set (Ambient 4 k)} (hP : IsPolyhedron P) :
    ∃ (K : Set (Simplex k)) (S₀ : ℝ), IsClosed K ∧
      ∀ (t : Simplex k) (s : ℝ), S₀ ≤ s → ((t.1, s • u₀) ∈ P ↔ t ∈ K) := by
  classical
  obtain ⟨ι, hι, φ, c, rfl⟩ := hP
  have hbound : ∀ i : ι, ∃ B : ℝ, ∀ t : Simplex k, |φ i (t.1, 0)| ≤ B :=
    fun i => simplex_affine_bound (φ i)
  choose B hB using hbound
  have heval : ∀ (i : ι) (t : Simplex k) (s : ℝ),
      φ i (t.1, s • u₀) = s * (φ i).linear (0, u₀) + φ i (t.1, 0) := by
    intro i t s
    have hsum : (t.1, s • u₀) = (s • ((0 : Fin (k + 1) → ℝ), u₀)) +ᵥ (t.1, (0 : Euclidean 4)) := by
      exact Prod.ext (by simp) (by simp)
    rw [hsum, (φ i).map_vadd, map_smul, smul_eq_mul, vadd_eq_add]
  by_cases hpos : ∃ i : ι, 0 < (φ i).linear (0, u₀)
  · obtain ⟨i, hi⟩ := hpos
    refine ⟨∅, (c i + B i + 1) / (φ i).linear (0, u₀), isClosed_empty, fun t s hs => ?_⟩
    constructor
    · intro hmem
      have hmemi := hmem i
      rw [heval] at hmemi
      have h1 : c i + B i + 1 ≤ s * (φ i).linear (0, u₀) := by
        calc c i + B i + 1 = ((c i + B i + 1) / (φ i).linear (0, u₀)) * (φ i).linear (0, u₀) := by
              field_simp [hi.ne']
          _ ≤ s * (φ i).linear (0, u₀) := mul_le_mul_of_nonneg_right hs hi.le
      have h2 : -B i ≤ φ i (t.1, 0) := (abs_le.mp (hB i t)).1
      linarith
    · exact False.elim
  · push_neg at hpos
    let K : Set (Simplex k) := { t | ∀ i : ι, (φ i).linear (0, u₀) = 0 → φ i (t.1, (0 : Euclidean 4)) ≤ c i }
    let Si : ι → ℝ := fun i =>
      if (φ i).linear (0, u₀) < 0 then (B i - c i) / (-(φ i).linear (0, u₀)) else 0
    let S₀ : ℝ := ∑ i : ι, max (Si i) 0
    refine ⟨K, S₀, ?_, ?_⟩
    · have hKeq : K = ⋂ i : { i : ι // (φ i).linear (0, u₀) = 0 },
          ({ t | φ i.1 (t.1, (0 : Euclidean 4)) ≤ c i.1 } : Set (Simplex k)) := by
        ext t
        rw [Set.mem_iInter]
        simp only [K, Set.mem_setOf_eq, Subtype.forall]
      rw [hKeq]
      refine isClosed_iInter fun i => ?_
      have hcont : Continuous (fun t : Simplex k => φ i.1 (t.1, 0)) :=
        (φ i.1).continuous_of_finiteDimensional.comp
          (continuous_subtype_val.prodMk continuous_const)
      exact isClosed_le hcont continuous_const
    · intro t s hs
      constructor
      · intro hmem i hi0
        have hmemi := hmem i
        rw [heval, hi0, mul_zero, zero_add] at hmemi
        exact hmemi
      · intro htK i
        rw [heval]
        rcases lt_or_eq_of_le (hpos i) with hlt | heq
        · have hSi : Si i ≤ s := by
            calc Si i ≤ max (Si i) 0 := le_max_left _ _
              _ ≤ S₀ := Finset.single_le_sum (fun j _ => le_max_right (Si j) 0) (Finset.mem_univ i)
              _ ≤ s := hs
          have hneg : 0 < -(φ i).linear (0, u₀) := neg_pos.mpr hlt
          have hSi_eq : Si i = (B i - c i) / (-(φ i).linear (0, u₀)) := if_pos hlt
          have hmul : B i - c i ≤ s * (-(φ i).linear (0, u₀)) := by
            calc B i - c i = Si i * (-(φ i).linear (0, u₀)) := by
                  rw [hSi_eq, div_mul_cancel₀ _ hneg.ne']
              _ ≤ s * (-(φ i).linear (0, u₀)) := mul_le_mul_of_nonneg_right hSi hneg.le
          have h2 : φ i (t.1, 0) ≤ B i := (abs_le.mp (hB i t)).2
          linarith
        · rw [heq, mul_zero, zero_add]
          exact htK i heq

lemma exists_hasSlope {k : ℕ} (σ : PLSimplex 4 k) : ∃ w : Euclidean 4, HasSlope σ w := by
  classical
  obtain ⟨pieces, hcover, hpoly, haff⟩ := σ.2
  have hray : ∀ P : pieces, ∃ (K : Set (Simplex k)) (S₀ : ℝ), IsClosed K ∧
      ∀ (t : Simplex k) (s : ℝ), S₀ ≤ s → ((t.1, s • u₀) ∈ P.1 ↔ t ∈ K) :=
    fun P => polyhedron_ray (hpoly P.1 P.2)
  choose K S_of hK_closed hK_mem using hray
  have haff' : ∀ P : pieces, ∃ A : Ambient 4 k →ᵃ[ℝ] Euclidean 4,
      ∀ x (hx : x ∈ P.1) (hxs : x ∈ simplexProd 4 k), σ.1 ⟨x.1, hxs⟩ x.2 = A x :=
    fun P => haff P.1 P.2
  choose A hA using haff'
  let w_of : pieces → Euclidean 4 := fun P => (A P).linear (0, u₀)
  let S_all : ℝ := ∑ P : pieces, max (S_of P) 0
  have hS_le : ∀ P : pieces, S_of P ≤ S_all := fun P =>
    (le_max_left (S_of P) 0).trans
      (Finset.single_le_sum (fun Q _ => le_max_right (S_of Q) 0) (Finset.mem_univ P))
  have hdiff : ∀ (P : pieces) (t : Simplex k), t ∈ K P → ∀ s : ℝ, S_all ≤ s →
      σ.1 t ((s + 1) • u₀) - σ.1 t (s • u₀) = w_of P := by
    intro P t ht s hs
    have hs0 : S_of P ≤ s := (hS_le P).trans hs
    have hs1 : S_of P ≤ s + 1 := (hS_le P).trans (by linarith)
    have hmem0 : (t.1, s • u₀) ∈ P.1 := (hK_mem P t s hs0).mpr ht
    have hmem1 : (t.1, (s + 1) • u₀) ∈ P.1 := (hK_mem P t (s + 1) hs1).mpr ht
    have hsp0 : (t.1, s • u₀) ∈ simplexProd 4 k := t.2
    have hsp1 : (t.1, (s + 1) • u₀) ∈ simplexProd 4 k := t.2
    have heq0 : σ.1 t (s • u₀) = A P (t.1, s • u₀) := hA P (t.1, s • u₀) hmem0 hsp0
    have heq1 : σ.1 t ((s + 1) • u₀) = A P (t.1, (s + 1) • u₀) := hA P (t.1, (s + 1) • u₀) hmem1 hsp1
    have hp : (t.1, (s + 1) • u₀) = ((0 : Fin (k + 1) → ℝ), u₀) +ᵥ (t.1, s • u₀) := by
      ext j
      · simp
      · simp [add_smul, add_comm]
    rw [heq1, heq0, hp, (A P).map_vadd, vadd_eq_add, add_sub_cancel_right]
  have hK_cover : ∀ t : Simplex k, ∃ P : pieces, t ∈ K P := by
    intro t
    obtain ⟨P, hP, hxP⟩ := hcover (t.1, S_all • u₀) t.2
    exact ⟨⟨P, hP⟩, (hK_mem ⟨P, hP⟩ t S_all (hS_le ⟨P, hP⟩)).mp hxP⟩
  have hw_agree : ∀ (P Q : pieces) (t : Simplex k), t ∈ K P → t ∈ K Q → w_of P = w_of Q := by
    intro P Q t htP htQ
    exact (hdiff P t htP S_all le_rfl).symm.trans (hdiff Q t htQ S_all le_rfl)
  let t₀ : Simplex k := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  obtain ⟨P₀, ht₀⟩ := hK_cover t₀
  let w₀ : Euclidean 4 := w_of P₀
  let U : Set (Simplex k) := ⋃ P : { P : pieces // w_of P = w₀ }, K P.1
  let V : Set (Simplex k) := ⋃ P : { P : pieces // w_of P ≠ w₀ }, K P.1
  have hU_closed : IsClosed U := isClosed_iUnion_of_finite fun P => hK_closed P.1
  have hV_closed : IsClosed V := isClosed_iUnion_of_finite fun P => hK_closed P.1
  have hUV_univ : U ∪ V = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_univ, iff_true, Set.mem_iUnion, U, V]
    obtain ⟨P, htP⟩ := hK_cover t
    by_cases hw : w_of P = w₀
    · exact Or.inl ⟨⟨P, hw⟩, htP⟩
    · exact Or.inr ⟨⟨P, hw⟩, htP⟩
  have hUV_disj : U ∩ V = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, Set.mem_iUnion, U, V]
    rintro ⟨⟨⟨P, hPw⟩, htP⟩, ⟨⟨Q, hQw⟩, htQ⟩⟩
    exact hQw ((hw_agree P Q t htP htQ).symm.trans hPw)
  have hU_compl : U = Vᶜ := by
    ext t
    have huniv : t ∈ U ∪ V := hUV_univ ▸ Set.mem_univ t
    change t ∈ U ∨ t ∈ V at huniv
    have hdisj : ¬ (t ∈ U ∧ t ∈ V) := fun h => by
      have : t ∈ (∅ : Set (Simplex k)) := hUV_disj ▸ h
      exact this
    simp only [Set.mem_compl_iff]
    tauto
  have hU_clopen : IsClopen U := ⟨hU_closed, hU_compl ▸ hV_closed.isOpen_compl⟩
  have hU_ne : U.Nonempty := by
    refine ⟨t₀, Set.mem_iUnion.mpr ⟨⟨P₀, rfl⟩, ht₀⟩⟩
  have hU_univ : U = Set.univ := hU_clopen.eq_univ hU_ne
  refine ⟨w₀, fun t => ⟨S_all, fun s hs => ?_⟩⟩
  have htU : t ∈ U := hU_univ ▸ Set.mem_univ t
  rw [Set.mem_iUnion] at htU
  obtain ⟨⟨P, hPw⟩, htP⟩ := htU
  exact (hdiff P t htP s hs).trans hPw

noncomputable def slope {k : ℕ} (σ : PLSimplex 4 k) : Euclidean 4 :=
  Classical.choose (exists_hasSlope σ)

lemma slope_spec {k : ℕ} (σ : PLSimplex 4 k) : HasSlope σ (slope σ) :=
  Classical.choose_spec (exists_hasSlope σ)

lemma slope_eq_of_hasSlope {k : ℕ} {σ : PLSimplex 4 k} {w : Euclidean 4} (h : HasSlope σ w) :
    slope σ = w :=
  hasSlope_unique (slope_spec σ) h

lemma slope_pull {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (σ : PLSimplex 4 k) :
    slope (PLSimplex.pull (n := 4) φ σ) = slope σ :=
  slope_eq_of_hasSlope (hasSlope_pull φ (slope_spec σ))

noncomputable def slopeBool {k : ℕ} (σ : PLSimplex 4 k) : Bool :=
  @ite Bool (slope σ = u₀) (Classical.propDecidable _) true false

lemma slopeBool_pull {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (σ : PLSimplex 4 k) :
    slopeBool (PLSimplex.pull (n := 4) φ σ) = slopeBool σ := by
  simp [slopeBool, slope_pull]

noncomputable def slopeMorph :
    PLSSet 4 ⟶ TopCat.toSSet.obj (TopCat.of Bool) where
  app a := TypeCat.ofHom (fun σ =>
    (TopCat.toSSetObjEquiv (TopCat.of Bool) a).symm (ContinuousMap.const _ (slopeBool σ)))
  naturality {a b} f := by
    ext : 2
    funext σ
    have hpull : slopeBool (PLSimplex.pull (n := 4) f.unop.toOrderHom σ) = slopeBool σ :=
      slopeBool_pull _ _
    change (TopCat.toSSetObjEquiv (TopCat.of Bool) b).symm
        (ContinuousMap.const _ (slopeBool (PLSimplex.pull (n := 4) f.unop.toOrderHom σ))) =
      (TopCat.toSSet.obj (TopCat.of Bool)).map f.unop.op
        ((TopCat.toSSetObjEquiv (TopCat.of Bool) a).symm (ContinuousMap.const _ (slopeBool σ)))
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1
    ext t
    exact hpull

noncomputable def slopeMap : C(PL 4, Bool) :=
  ((sSetTopAdj.homEquiv (PLSSet 4) (TopCat.of Bool)).symm slopeMorph).hom

noncomputable def pt (σ₀ : PLSimplex 4 0) : PL 4 :=
  SSet.toTop.map (SSet.const σ₀ : Δ[0] ⟶ PLSSet 4) default

lemma sSetTopAdj_eval_pt {Y : TopCat.{0}} (F_s : PLSSet 4 ⟶ TopCat.toSSet.obj Y)
    (σ₀ : PLSimplex 4 0) :
    ((sSetTopAdj.homEquiv (PLSSet 4) Y).symm F_s) (pt σ₀) =
      TopCat.toSSetObj₀Equiv (F_s.app (Opposite.op ⦋0⦌) σ₀) := by
  let F : |PLSSet 4| ⟶ Y := (sSetTopAdj.homEquiv (PLSSet 4) Y).symm F_s
  have hF : sSetTopAdj.homEquiv (PLSSet 4) Y F = F_s :=
    (sSetTopAdj.homEquiv (PLSSet 4) Y).apply_symm_apply F_s
  have h1 : (SSet.const σ₀ : Δ[0] ⟶ PLSSet 4) ≫ F_s =
      (SSet.const (TopCat.toSSetObj₀Equiv.symm ((SSet.toTop.map (SSet.const σ₀ : Δ[0] ⟶ PLSSet 4) ≫ F) default)) :
        Δ[0] ⟶ TopCat.toSSet.obj Y) := by
    rw [← hF, ← Adjunction.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero]
  have h2 : (SSet.const σ₀ : Δ[0] ⟶ PLSSet 4) ≫ F_s =
      (SSet.const (F_s.app (Opposite.op ⦋0⦌) σ₀) : Δ[0] ⟶ TopCat.toSSet.obj Y) := by
    let σ₀' : (PLSSet 4) _⦋0⦌ := σ₀
    calc (SSet.const σ₀' : Δ[0] ⟶ PLSSet 4) ≫ F_s
        = SSet.yonedaEquiv.symm σ₀' ≫ F_s := by rw [SSet.yonedaEquiv_symm_zero]
      _ = SSet.yonedaEquiv.symm (F_s.app (Opposite.op ⦋0⦌) σ₀') :=
          SSet.yonedaEquiv_symm_comp σ₀' F_s
      _ = SSet.const (F_s.app (Opposite.op ⦋0⦌) σ₀') :=
          SSet.yonedaEquiv_symm_zero _
  have hconst : (SSet.const (TopCat.toSSetObj₀Equiv.symm (F (pt σ₀))) : Δ[0] ⟶ TopCat.toSSet.obj Y) =
      SSet.const (F_s.app (Opposite.op ⦋0⦌) σ₀) :=
    h1.symm.trans h2
  have h4 : TopCat.toSSetObj₀Equiv.symm (F (pt σ₀)) = F_s.app (Opposite.op ⦋0⦌) σ₀ := by
    simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hconst
  exact ((TopCat.toSSetObj₀Equiv.eq_symm_apply).mp h4.symm).symm

lemma slopeMap_pt (σ₀ : PLSimplex 4 0) : slopeMap (pt σ₀) = slopeBool σ₀ := by
  change ((sSetTopAdj.homEquiv (PLSSet 4) (TopCat.of Bool)).symm slopeMorph) (pt σ₀) = _
  rw [sSetTopAdj_eval_pt]
  rfl

lemma canonicalMap_pt (σ₀ : PLSimplex 4 0) : canonicalMap 4 (pt σ₀) = σ₀.1 default := by
  change ((sSetTopAdj.homEquiv (PLSSet 4) (TopCat.of (TOP 4))).symm (PLtoSingular 4)) (pt σ₀) = _
  rw [sSetTopAdj_eval_pt]
  rfl

noncomputable def σ_id : PLSimplex 4 0 :=
  ⟨ContinuousMap.const _ (Homeomorph.refl (Euclidean 4)), by
    refine ⟨{Set.univ}, ?_, ?_, ?_⟩
    · intro x _
      exact ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ x⟩
    · intro P hP
      rw [Finset.mem_singleton.mp hP]
      exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, by ext x; simp⟩
    · intro P hP
      rw [Finset.mem_singleton.mp hP]
      exact ⟨⟨Prod.snd, LinearMap.snd ℝ _ _, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩⟩

noncomputable def scale2 : TOP 4 where
  toFun v := (2 : ℝ) • v
  invFun v := (2⁻¹ : ℝ) • v
  left_inv v := by simp [smul_smul]
  right_inv v := by simp [smul_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def σ_scale : PLSimplex 4 0 :=
  ⟨ContinuousMap.const _ scale2, by
    refine ⟨{Set.univ}, ?_, ?_, ?_⟩
    · intro x _
      exact ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ x⟩
    · intro P hP
      rw [Finset.mem_singleton.mp hP]
      exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, by ext x; simp⟩
    · intro P hP
      rw [Finset.mem_singleton.mp hP]
      refine ⟨⟨fun p => (2 : ℝ) • p.2, (2 : ℝ) • LinearMap.snd ℝ _ _,
        fun q p => by simp [smul_add]⟩, fun _ _ _ => rfl⟩⟩

noncomputable def scaleAt (t : unitInterval) : TOP 4 where
  toFun v := (2 - (t : ℝ)) • v
  invFun v := (2 - (t : ℝ))⁻¹ • v
  left_inv v := by
    have ht : (2 : ℝ) - t ≠ 0 := by linarith [t.2.1, t.2.2]
    simp [smul_smul, ht]
  right_inv v := by
    have ht : (2 : ℝ) - t ≠ 0 := by linarith [t.2.1, t.2.2]
    simp [smul_smul, ht]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma continuous_scaleAt : Continuous scaleAt := by
  rw [continuous_induced_rng]
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : unitInterval × Euclidean 4 => (2 - (p.1 : ℝ)) • p.2)
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd

noncomputable def scalePath : C(unitInterval, TOP 4) :=
  ⟨scaleAt, continuous_scaleAt⟩

lemma scalePath_zero : scalePath 0 = scale2 := by
  apply Homeomorph.ext
  intro v
  simp [scalePath, scaleAt, scale2]

lemma scalePath_one : scalePath 1 = Homeomorph.refl (Euclidean 4) := by
  apply Homeomorph.ext
  intro v
  simp [scalePath, scaleAt]
  norm_num

lemma slopeBool_id : slopeBool σ_id = true := by
  have hs : HasSlope σ_id u₀ := fun t => ⟨0, fun s _ => by
    dsimp [σ_id]
    simp [add_smul]⟩
  have hsp : slope σ_id = u₀ := slope_eq_of_hasSlope hs
  simp [slopeBool, hsp]

lemma slopeBool_scale : slopeBool σ_scale = false := by
  have hs : HasSlope σ_scale ((2 : ℝ) • u₀) := fun t => ⟨0, fun s _ => by
    dsimp [σ_scale, scale2]
    rw [← smul_sub, add_smul, one_smul, add_sub_cancel_left]⟩
  have hsp : slope σ_scale = (2 : ℝ) • u₀ := slope_eq_of_hasSlope hs
  have hne : (2 : ℝ) • u₀ ≠ u₀ := by
    intro h
    have h0 : ((2 : ℝ) - 1) • u₀ = 0 := by
      rw [sub_smul, one_smul, h, sub_self]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at h0
    exact u₀_ne_zero h0
  simp [slopeBool, hsp, hne]

end OMA.P_mo_106971

theorem OMA.solution : type_of% @OMA.S_mo_106971.main := by
  intro hKZ
  let x₀ : TOPoverPL 4 :=
    ⟨(OMA.P_mo_106971.pt OMA.P_mo_106971.σ_id,
      ContinuousMap.const unitInterval (Homeomorph.refl (Euclidean 4))),
      by rw [OMA.P_mo_106971.canonicalMap_pt]; rfl, rfl⟩
  let x₁ : TOPoverPL 4 :=
    ⟨(OMA.P_mo_106971.pt OMA.P_mo_106971.σ_scale, OMA.P_mo_106971.scalePath),
      by rw [OMA.P_mo_106971.canonicalMap_pt, OMA.P_mo_106971.scalePath_zero]; rfl,
      OMA.P_mo_106971.scalePath_one⟩
  haveI : PathConnectedSpace (TOPoverPL 4) := hKZ.1
  obtain ⟨p⟩ := PathConnectedSpace.joined x₀ x₁
  let g : unitInterval → Bool := fun t => OMA.P_mo_106971.slopeMap (p t).1.1
  have hg : Continuous g :=
    OMA.P_mo_106971.slopeMap.continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp p.continuous))
  have heq : g 0 = g 1 := TotallyDisconnectedSpace.eq_of_continuous g hg 0 1
  have h0 : g 0 = true := by
    change OMA.P_mo_106971.slopeMap (p 0).1.1 = true
    rw [p.source]
    exact (OMA.P_mo_106971.slopeMap_pt _).trans OMA.P_mo_106971.slopeBool_id
  have h1 : g 1 = false := by
    change OMA.P_mo_106971.slopeMap (p 1).1.1 = false
    rw [p.target]
    exact (OMA.P_mo_106971.slopeMap_pt _).trans OMA.P_mo_106971.slopeBool_scale
  rw [h0, h1] at heq
  exact Bool.noConfusion heq
