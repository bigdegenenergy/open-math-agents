import OMAStatements.S_mo_435410

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_435410

noncomputable section

/- The cover is the product of the nonzero complex numbers and the real multiplicative monoid. -/

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev I := 𝓡 3

def base (x : E) : ℂ := ⟨x 0, x 1⟩

def pack (z : ℂ) (t : ℝ) : E := WithLp.toLp 2 ![z.re, z.im, t]

theorem base_pack (z : ℂ) (t : ℝ) : base (pack z t) = z := by
  cases z
  rfl

theorem last_pack (z : ℂ) (t : ℝ) : pack z t 2 = t := rfl

theorem pack_base (x : E) : pack (base x) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

theorem base_neg (x : E) : base (-x) = -base x := rfl

theorem contDiff_base : ContDiff ℝ ∞ base := by
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)

def U : Set E := {x | base x ≠ 0}

theorem open_U : IsOpen U :=
  isClosed_singleton.isOpen_compl.preimage contDiff_base.continuous

abbrev C := ↥U

def cp (z : ℂ) (hz : z ≠ 0) (t : ℝ) : C :=
  ⟨pack z t, by simp [U, base_pack, hz]⟩

def coverEquiv : C ≃ ℂˣ × ℝ where
  toFun x := (Units.mk0 (base x) x.property, x.val 2)
  invFun x := cp x.1 (Units.ne_zero _) x.2
  left_inv x := Subtype.ext (pack_base x)
  right_inv x := Prod.ext (Units.ext (base_pack (x.1 : ℂ) x.2)) (last_pack (x.1 : ℂ) x.2)

local instance coverMonoid : Monoid C := coverEquiv.monoid

def prodE (p : E × E) : E :=
  pack (base p.1 * base p.2) (p.1 2 * p.2 2)

theorem val_mul (x y : C) : (x * y : C).val = prodE (x.val, y.val) := by
  change pack (↑((coverEquiv x * coverEquiv y).1) : ℂ) _ = _
  rfl

def flip (x : C) : C :=
  ⟨-x.val, by simpa [U, base_neg] using x.property⟩

theorem flip_flip (x : C) : flip (flip x) = x := Subtype.ext (neg_neg _)

theorem flip_mul_left (x y : C) : flip (x * y) = flip x * y := by
  apply Subtype.ext
  simp only [show ∀ z : C, (flip z).val = -z.val from fun _ => rfl, val_mul]
  simp only [prodE, base_neg, PiLp.neg_apply, neg_mul]
  ext i
  fin_cases i <;> rfl

theorem flip_mul_right (x y : C) : flip (x * y) = x * flip y := by
  apply Subtype.ext
  simp only [show ∀ z : C, (flip z).val = -z.val from fun _ => rfl, val_mul]
  simp only [prodE, base_neg, PiLp.neg_apply, mul_neg]
  ext i
  fin_cases i <;> rfl

abbrev G := Multiplicative (ZMod 2)

theorem group_cases (g : G) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  change Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1
  have h := (Multiplicative.toAdd g).val_lt
  rcases (show (Multiplicative.toAdd g).val = 0 ∨ (Multiplicative.toAdd g).val = 1 by omega)
    with h | h
  · exact Or.inl ((ZMod.val_eq_zero _).mp h)
  · exact Or.inr ((ZMod.val_eq_one (by omega) _).mp h)

def act (g : G) (x : C) : C := if g = 1 then x else flip x

local instance deckAction : MulAction G C where
  smul := act
  one_smul x := by
    change act 1 x = x
    simp [act]
  mul_smul g h x := by
    change act (g * h) x = act g (act h x)
    have hn : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have hs : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases group_cases g with rfl | rfl <;>
      rcases group_cases h with rfl | rfl <;> simp [act, hn, hs, flip_flip]

theorem deck_apply (g : G) (x : C) : g • x = x ∨ g • x = flip x := by
  change (if g = 1 then x else flip x) = x ∨ (if g = 1 then x else flip x) = flip x
  split <;> simp

theorem deck_flip (x : C) : Multiplicative.ofAdd (1 : ZMod 2) • x = flip x :=
  by
    change act (Multiplicative.ofAdd 1) x = flip x
    exact if_neg (by decide)

local instance deckContinuous : ContinuousConstSMul G C where
  continuous_const_smul g := by
    change Continuous (fun x : C => if g = 1 then x else flip x)
    split
    · exact continuous_id
    · exact continuous_subtype_val.neg.subtype_mk _

theorem orbit_iff (x y : C) : MulAction.orbitRel G C x y ↔ x = y ∨ x = flip y := by
  constructor
  · rintro ⟨g, hg⟩
    rcases deck_apply g y with h | h
    · exact Or.inl (hg.symm.trans h)
    · exact Or.inr (hg.symm.trans h)
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨_, deck_flip y⟩

def con : Con C where
  toSetoid := MulAction.orbitRel G C
  mul' := by
    intro x y z w hxy hzw
    change MulAction.orbitRel G C x y at hxy
    change MulAction.orbitRel G C z w at hzw
    rcases (orbit_iff _ _).mp hxy with rfl | rfl <;>
      rcases (orbit_iff _ _).mp hzw with rfl | rfl
    · exact (orbit_iff _ _).mpr (Or.inl rfl)
    · exact (orbit_iff _ _).mpr (Or.inr (flip_mul_right _ _).symm)
    · exact (orbit_iff _ _).mpr (Or.inr (flip_mul_left _ _).symm)
    · apply (orbit_iff _ _).mpr
      left
      rw [← flip_mul_right, ← flip_mul_left, flip_flip]

abbrev M := con.Quotient

local instance quotientTop : TopologicalSpace M :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel G C)))

def q : C → M := Quotient.mk con.toSetoid

theorem q_eq_iff (x y : C) : q x = q y ↔ x = y ∨ x = flip y :=
  ⟨fun h => (orbit_iff x y).mp (Quotient.exact h),
    fun h => Quotient.sound ((orbit_iff x y).mpr h)⟩

theorem q_mul (x y : C) : q (x * y) = q x * q y := rfl

theorem q_open : IsOpenMap q := isOpenMap_quotient_mk'_mul

theorem q_cont : Continuous q := continuous_quot_mk

theorem q_surj : Surjective q := Quotient.mk_surjective

local instance finiteG : Finite G := inferInstanceAs (Finite (ZMod 2))

local instance coverLC : LocallyCompactSpace C := open_U.locallyCompactSpace

local instance quotientT2 : T2Space M :=
  inferInstanceAs (T2Space (Quotient (MulAction.orbitRel G C)))

local instance quotientSecond : SecondCountableTopology M :=
  ContinuousConstSMul.secondCountableTopology (Γ := G) (T := C)

def qE (x : E) : M := by
  classical
  exact if hx : x ∈ U then q ⟨x, hx⟩ else q (cp 1 one_ne_zero 0)

theorem qE_eq (x : C) : qE x.val = q x := dif_pos x.property

theorem qE_iff {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    qE x = qE y ↔ x = y ∨ x = -y := by
  rw [qE, qE, dif_pos hx, dif_pos hy, q_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/- A patch is an open subset of the cover disjoint from its antipodal image. -/

structure Patch where
  carrier : Set E
  isOpen_carrier : IsOpen carrier
  sub_U : carrier ⊆ U
  sep : ∀ x ∈ carrier, -x ∉ carrier

def patchAt (x : C) : Patch where
  carrier := U ∩ Metric.ball x.val ‖x.val‖
  isOpen_carrier := open_U.inter Metric.isOpen_ball
  sub_U := inter_subset_left
  sep := by
    intro y hy hny
    have h₁ := Metric.mem_ball.mp hy.2
    have h₂ := Metric.mem_ball.mp hny.2
    rw [dist_eq_norm] at h₁ h₂
    have he : (2 : ℝ) • x.val = -((y - x.val) + (-y - x.val)) := by module
    have hb := norm_add_le (y - x.val) (-y - x.val)
    have he' : (2 : ℝ) * ‖x.val‖ = ‖(y - x.val) + (-y - x.val)‖ := by
      rw [← norm_neg ((y - x.val) + (-y - x.val)), ← he, norm_smul]
      norm_num
    linarith

theorem mem_patchAt (x : C) : x.val ∈ (patchAt x).carrier := by
  refine ⟨x.property, Metric.mem_ball_self (norm_pos_iff.mpr ?_)⟩
  intro h
  apply x.property
  rw [h]
  rfl

theorem patch_inj (p : Patch) : InjOn qE p.carrier := by
  intro x hx y hy h
  rcases (qE_iff (p.sub_U hx) (p.sub_U hy)).mp h with he | he
  · exact he
  · exact (p.sep y hy (he ▸ hx)).elim

def patchInv (p : Patch) (m : M) : E := by
  classical
  exact if h : ∃ z, z ∈ p.carrier ∧ qE z = m then h.choose else 0

theorem patchInv_spec (p : Patch) {m : M} (hm : m ∈ qE '' p.carrier) :
    patchInv p m ∈ p.carrier ∧ qE (patchInv p m) = m := by
  have h : ∃ z, z ∈ p.carrier ∧ qE z = m := hm
  rw [patchInv, dif_pos h]
  exact h.choose_spec

def patchEquiv (p : Patch) : PartialEquiv E M where
  toFun := qE
  invFun := patchInv p
  source := p.carrier
  target := qE '' p.carrier
  map_source' _ hx := mem_image_of_mem qE hx
  map_target' _ hm := (patchInv_spec p hm).1
  left_inv' x hx := by
    have h := patchInv_spec p (mem_image_of_mem qE hx)
    exact patch_inj p h.1 hx h.2
  right_inv' _ hm := (patchInv_spec p hm).2

def chart (p : Patch) : OpenPartialHomeomorph M E :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict (patchEquiv p)
    (continuousOn_iff_continuous_domRestrict.mpr (by
      change Continuous (p.carrier.domRestrict qE)
      have he : p.carrier.domRestrict qE = q ∘ Set.inclusion p.sub_U :=
        funext fun x => qE_eq (Set.inclusion p.sub_U x)
      rw [he]
      exact q_cont.comp (continuous_inclusion p.sub_U)))
    (by
      change IsOpenMap (p.carrier.domRestrict qE)
      have he : p.carrier.domRestrict qE = q ∘ Set.inclusion p.sub_U :=
        funext fun x => qE_eq (Set.inclusion p.sub_U x)
      rw [he]
      exact q_open.comp
        (Topology.IsOpenEmbedding.inclusion p.sub_U
          (p.isOpen_carrier.preimage continuous_subtype_val)).isOpenMap)
    p.isOpen_carrier).symm

theorem chart_source (p : Patch) : (chart p).source = qE '' p.carrier := rfl

theorem at_source (x : C) : q x ∈ (chart (patchAt x)).source := by
  rw [chart_source, ← qE_eq x]
  exact mem_image_of_mem qE (mem_patchAt x)

local instance quotientCharted : ChartedSpace E M where
  atlas := range chart
  chartAt m := chart (patchAt ((q_surj m).choose))
  mem_chart_source m := by
    simpa only [(q_surj m).choose_spec] using at_source (q_surj m).choose
  chart_mem_atlas _ := mem_range_self _

theorem local_sign {f : E → E} {x : E} (hx : x ≠ 0) (hf : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝 x, f y = y ∨ f y = -y) :
    (f =ᶠ[𝓝 x] id) ∨ (f =ᶠ[𝓝 x] fun y => -y) := by
  have hnn : -x ≠ x := by
    intro he
    have hh : x + x = 0 := by rw [← neg_add_cancel x, he]
    rw [← two_smul ℝ x, smul_eq_zero] at hh
    exact hh.elim (by norm_num) hx
  rcases h.self_of_nhds with hpos | hneg
  · left
    have hn : f x ≠ -x := by
      rw [hpos]
      exact Ne.symm hnn
    filter_upwards [h, (hf.ne_iff_eventually_ne continuousAt_id.neg).mp hn] with y hy hn'
    exact hy.resolve_right hn'
  · right
    have hn : f x ≠ x := by
      rw [hneg]
      exact hnn
    filter_upwards [h, (hf.ne_iff_eventually_ne continuousAt_id).mp hn] with y hy hn'
    exact hy.resolve_left hn'

theorem nonzero_of_mem_U {x : E} (hx : x ∈ U) : x ≠ 0 := by
  rintro rfl
  exact hx rfl

theorem transition_smooth (p r : Patch) :
    ContDiffOn ℝ ∞ ((chart p).symm ≫ₕ chart r)
      ((chart p).symm ≫ₕ chart r).source := by
  let e := (chart p).symm ≫ₕ chart r
  intro x hx
  have hc : ContinuousAt e x := e.continuousOn.continuousAt (e.open_source.mem_nhds hx)
  have hxp : x ∈ p.carrier := hx.1
  have hs : ∀ᶠ y in 𝓝 x, e y = y ∨ e y = -y := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    have hyc : y ∈ p.carrier := hy.1
    have hyr : qE y ∈ (chart r).source := hy.2
    have hyer : e y ∈ r.carrier := (chart r).map_source hyr
    exact (qE_iff (r.sub_U hyer) (p.sub_U hyc)).mp ((chart r).left_inv hyr)
  rcases local_sign (nonzero_of_mem_U (p.sub_U hxp)) hc hs with h | h
  · exact (contDiff_id.contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt
  · exact (contDiff_id.neg.contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt

local instance quotientManifold : IsManifold I ∞ M := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨p, rfl⟩ ⟨r, rfl⟩
  simpa [I] using transition_smooth p r

theorem chart_max (p : Patch) : chart p ∈ IsManifold.maximalAtlas I ∞ M :=
  IsManifold.subset_maximalAtlas (mem_range_self p)

theorem chart_smooth (p : Patch) {m : M} (hm : m ∈ (chart p).source) :
    ContMDiffAt I I ∞ (chart p) m :=
  contMDiffAt_of_mem_maximalAtlas (chart_max p) hm

theorem qE_smooth {x : E} (hx : x ∈ U) : ContMDiffAt I I ∞ qE x :=
  contMDiffAt_symm_of_mem_maximalAtlas (chart_max (patchAt ⟨x, hx⟩))
    (mem_patchAt ⟨x, hx⟩)


theorem contDiff_pack : ContDiff ℝ ∞ (fun p : ℂ × ℝ => pack p.1 p.2) := by
  apply contDiff_piLp'
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact contDiff_snd

theorem contDiff_prodE : ContDiff ℝ ∞ prodE := by
  exact contDiff_pack.comp
    (((contDiff_base.comp contDiff_fst).mul (contDiff_base.comp contDiff_snd)).prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd)))

theorem contMDiff_prodE : ContMDiff (I.prod I) I ∞ prodE := by
  rw [show I.prod I = 𝓘(ℝ, E × E) from modelWithCornersSelf_prod.symm]
  rw [chartedSpaceSelf_prod]
  exact contDiff_prodE.contMDiff

theorem chart_qE (p : Patch) {x : E} (hx : x ∈ p.carrier) : chart p (qE x) = x :=
  (chart p).right_inv hx

theorem qE_chart (p : Patch) {m : M} (hm : m ∈ (chart p).source) :
    qE (chart p m) = m :=
  (chart p).left_inv hm

theorem chart_val_mem (p : Patch) {m : M} (hm : m ∈ (chart p).source) :
    chart p m ∈ U := p.sub_U ((chart p).map_source hm)

theorem prodE_memU {x y : E} (hx : x ∈ U) (hy : y ∈ U) : prodE (x, y) ∈ U :=
  (⟨x, hx⟩ * ⟨y, hy⟩ : C).property |> fun h => by
    rwa [val_mul] at h

theorem qE_prodE {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    qE (prodE (x, y)) = qE x * qE y := by
  let a : C := ⟨x, hx⟩
  let b : C := ⟨y, hy⟩
  change qE (prodE (a.val, b.val)) = qE a.val * qE b.val
  rw [← val_mul, qE_eq, qE_eq, qE_eq, q_mul]

theorem smooth_mul : ContMDiff (I.prod I) I ∞ (fun z : M × M => z.1 * z.2) := by
  intro z
  let a := patchAt (q_surj z.1).choose
  let b := patchAt (q_surj z.2).choose
  have ha : z.1 ∈ (chart a).source := by
    simpa only [(q_surj z.1).choose_spec] using at_source (q_surj z.1).choose
  have hb : z.2 ∈ (chart b).source := by
    simpa only [(q_surj z.2).choose_spec] using at_source (q_surj z.2).choose
  have hp := ((chart_smooth a ha).comp z contMDiffAt_fst).prodMk
    ((chart_smooth b hb).comp z contMDiffAt_snd)
  have hq := qE_smooth (prodE_memU (chart_val_mem a ha) (chart_val_mem b hb))
  apply (hq.comp z (contMDiff_prodE.contMDiffAt.comp z hp)).congr_of_eventuallyEq
  have hn := ((chart a).open_source.prod (chart b).open_source).mem_nhds ⟨ha, hb⟩
  filter_upwards [hn] with w hw
  exact (qE_prodE (chart_val_mem a hw.1) (chart_val_mem b hw.2)).trans
    (congrArg₂ (· * ·) (qE_chart a hw.1) (qE_chart b hw.2)) |>.symm

def Dq (x : E) : E →L[ℝ] E := mfderiv I I qE x

def Dc (p : Patch) (m : M) : E →L[ℝ] E := mfderiv I I (chart p) m

theorem smooth_order_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by norm_num

theorem Dc_Dq (p : Patch) {x : E} (hx : x ∈ p.carrier) :
    (Dc p (qE x)).comp (Dq x) = ContinuousLinearMap.id ℝ E := by
  have hm : qE x ∈ (chart p).source := mem_image_of_mem qE hx
  have he : (chart p ∘ qE) =ᶠ[𝓝 x] id := by
    filter_upwards [p.isOpen_carrier.mem_nhds hx] with y hy
    exact chart_qE p hy
  have hc := mfderiv_comp x ((chart_smooth p hm).mdifferentiableAt smooth_order_ne_zero)
    ((qE_smooth (p.sub_U hx)).mdifferentiableAt smooth_order_ne_zero)
  have he' := he.mfderiv_eq (I := I) (I' := I)
  exact hc.symm.trans (he'.trans (mfderiv_id (I := I) (x := x)))

theorem Dq_Dc (p : Patch) {m : M} (hm : m ∈ (chart p).source) :
    (Dq (chart p m)).comp (Dc p m) = ContinuousLinearMap.id ℝ E := by
  have he : (qE ∘ chart p) =ᶠ[𝓝 m] id := by
    filter_upwards [(chart p).open_source.mem_nhds hm] with y hy
    exact qE_chart p hy
  have hc := mfderiv_comp m
    ((qE_smooth (chart_val_mem p hm)).mdifferentiableAt smooth_order_ne_zero)
    ((chart_smooth p hm).mdifferentiableAt smooth_order_ne_zero)
  have he' := he.mfderiv_eq (I := I) (I' := I)
  exact hc.symm.trans (he'.trans (mfderiv_id (I := I) (x := m)))

theorem Dq_injective {x : E} (hx : x ∈ U) : Injective (Dq x) := by
  let c : C := ⟨x, hx⟩
  have h := Dc_Dq (patchAt c) (mem_patchAt c)
  intro v w hv
  have h' := congrArg (fun z : E →L[ℝ] E => z v) h
  have h'' := congrArg (fun z : E →L[ℝ] E => z w) h
  exact h'.symm.trans ((congrArg (Dc (patchAt c) (qE x)) hv).trans h'')

theorem Dq_neg {x : E} (hx : x ∈ U) (v : E) : Dq (-x) (-v) = Dq x v := by
  have hn : -x ∈ U := by simpa [U, base_neg] using hx
  have he : (qE ∘ fun y : E => -y) =ᶠ[𝓝 x] qE := by
    filter_upwards [open_U.mem_nhds hx] with y hy
    have hy' : -y ∈ U := by simpa [U, base_neg] using hy
    exact (qE_iff hy' hy).mpr (Or.inr rfl)
  have hs : ContDiff ℝ ∞ (fun y : E => -y) := contDiff_id.neg
  have hd : MDifferentiableAt I I (fun y : E => -y) x :=
    hs.contDiffAt.contMDiffAt.mdifferentiableAt smooth_order_ne_zero
  have h := mfderiv_comp (I := I) (I' := I) (I'' := I) x
    ((qE_smooth hn).mdifferentiableAt smooth_order_ne_zero) hd
  rw [he.mfderiv_eq] at h
  have hneg : mfderiv I I (fun y : E => -y) x = -ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv, show (fun y : E => -y) = -(@id E) from rfl, fderiv_neg, fderiv_id]
  have hv := congrArg (fun f : E →L[ℝ] E => Dq (-x) (f v)) hneg
  exact hv.symm.trans (congrArg (fun f : E →L[ℝ] E => f v) h).symm

abbrev Section := ContMDiffSection I E ∞ (TangentSpace I : M → Type)

/- Lift a tangent section by the differential of a local inverse of the quotient map. -/

def lift (s : Section) (x : C) : E :=
  Dc (patchAt x) (q x) (s (q x))

theorem Dq_lift (s : Section) (x : C) : Dq x.val (lift s x) = s (q x) := by
  have hr := Dq_Dc (patchAt x) (at_source x)
  have he : chart (patchAt x) (q x) = x.val :=
    qE_eq x ▸ chart_qE (patchAt x) (mem_patchAt x)
  rw [he] at hr
  exact congrArg (fun f : E →L[ℝ] E => f (s (q x))) hr

theorem lift_eq (s : Section) (p : Patch) (x : C) (hx : x.val ∈ p.carrier) :
    lift s x = Dc p (q x) (s (q x)) := by
  apply Dq_injective x.property
  rw [Dq_lift s x]
  have hm : q x ∈ (chart p).source := qE_eq x ▸ mem_image_of_mem qE hx
  have hr := Dq_Dc p hm
  have he : chart p (q x) = x.val := qE_eq x ▸ chart_qE p hx
  rw [he] at hr
  exact (congrArg (fun f : E →L[ℝ] E => f (s (q x))) hr).symm

theorem lift_neg (s : Section) (x : C) : lift s (flip x) = -lift s x := by
  have hq : q (flip x) = q x := (q_eq_iff _ _).mpr (Or.inr rfl)
  apply Dq_injective (flip x).property
  rw [Dq_lift, hq]
  change s (q x) = Dq (-x.val) (-lift s x)
  rw [Dq_neg x.property, Dq_lift]

theorem chart_section_continuous (s : Section) (p : Patch) :
    ContinuousOn (fun m => Dc p m (s m)) (chart p).source := by
  let e := chart p
  let B := TangentBundle I M
  let σ : M → B := fun m => ⟨m, s m⟩
  have hσ : Continuous σ := s.contMDiff.continuous
  have hu : UniqueMDiffOn I e.source := e.open_source.uniqueMDiffOn
  have hc := (contMDiffOn_of_mem_maximalAtlas (chart_max p)).continuousOn_tangentMapWithin
    (by norm_num) hu
  have hp : Continuous (fun v : TangentBundle I E => (v.2 : E)) :=
    (contMDiff_snd_tangentBundle_modelSpace E I (n := 0)).continuous
  have hh := hp.comp_continuousOn (hc.comp hσ.continuousOn (fun m hm => hm))
  apply hh.congr
  intro m hm
  change mfderiv I I e m (s m) = mfderivWithin I I e e.source m (s m)
  rw [mfderivWithin_eq_mfderiv (hu m hm) ((chart_smooth p hm).mdifferentiableAt smooth_order_ne_zero)]

theorem continuous_lift (s : Section) : Continuous (lift s) := by
  rw [continuous_iff_continuousAt]
  intro x
  let p := patchAt x
  have hloc : lift s =ᶠ[𝓝 x] fun y => Dc p (q y) (s (q y)) := by
    filter_upwards [(p.isOpen_carrier.preimage continuous_subtype_val).mem_nhds
      (mem_patchAt x)] with y hy
    exact lift_eq s p y hy
  exact (((chart_section_continuous s p).continuousAt
    ((chart p).open_source.mem_nhds (at_source x))).comp q_cont.continuousAt).congr_of_eventuallyEq hloc

def pathCover (t : ℝ) : C :=
  cp (Complex.exp ((t : ℂ) * (Real.pi : ℂ) * Complex.I)) (Complex.exp_ne_zero _) 0

theorem continuous_pathCover : Continuous pathCover := by
  have he : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * (Real.pi : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).mul
      continuous_const)
  exact (contDiff_pack.continuous.comp (he.prodMk continuous_const)).subtype_mk _

theorem pathCover_ends : pathCover 1 = flip (pathCover 0) := by
  apply Subtype.ext
  change pack (Complex.exp (((1 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I)) 0 =
    -pack (Complex.exp (((0 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I)) 0
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, Complex.exp_zero,
    Complex.exp_pi_mul_I]
  ext i
  fin_cases i <;> norm_num [pack, PiLp.neg_apply]

/- Along the path between paired points the determinant has opposite signs at its endpoints. -/

theorem not_parallelizable : ¬ OMA.S_mo_435410.Parallelizable 3 I (M := M) := by
  rintro ⟨frame, hframe⟩
  let A (x : C) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => lift (frame j) x i
  let d (x : C) := (A x).det
  have ha : Continuous A := continuous_pi fun i => continuous_pi fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_lift (frame j))
  have hd : Continuous d := ha.matrix_det
  have hn (x : C) : d x ≠ 0 := by
    obtain ⟨b, hb⟩ := hframe (q x)
    let p := patchAt x
    let L : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap (Dc p (q x)).toLinearMap
      (Dq x.val).toLinearMap
      (by
        have h := Dc_Dq p (mem_patchAt x)
        rw [qE_eq] at h
        exact congrArg ContinuousLinearMap.toLinearMap h)
      (by
        have h := Dq_Dc p (at_source x)
        have he : chart p (q x) = x.val := qE_eq x ▸ chart_qE p (mem_patchAt x)
        rw [he] at h
        exact congrArg ContinuousLinearMap.toLinearMap h)
    let c := b.map L
    have hc : A x = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix c := by
      ext i j
      change lift (frame j) x i = c j i
      change (Dc p (q x) (frame j (q x))) i = (Dc p (q x) (b j)) i
      rw [hb j]
    rw [show d x = (A x).det from rfl, hc, ← Module.Basis.det_apply]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det c).ne_zero
  have hflip (x : C) : d (flip x) = -d x := by
    have ha : A (flip x) = -A x := by
      ext i j
      change lift (frame j) (flip x) i = (-lift (frame j) x) i
      rw [lift_neg]
    change (A (flip x)).det = -(A x).det
    rw [ha, Matrix.det_neg]
    norm_num
  let f := d ∘ pathCover
  have hf : Continuous f := hd.comp continuous_pathCover
  have h01 : f 1 = -f 0 := by
    change d (pathCover 1) = -d (pathCover 0)
    rw [pathCover_ends, hflip]
  have hzer : 0 ∈ range f := by
    by_cases h : f 0 ≤ 0
    · exact intermediate_value_univ 0 1 hf ⟨h, by linarith⟩
    · exact intermediate_value_univ 1 0 hf ⟨by linarith, le_of_lt (lt_of_not_ge h)⟩
  obtain ⟨t, ht⟩ := hzer
  exact hn (pathCover t) ht

theorem example_exists : OMA.S_mo_435410.HasExample 3 I :=
  ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, smooth_mul, not_parallelizable⟩


end

end OMA.P_mo_435410

theorem OMA.solution : type_of% @OMA.S_mo_435410.main := by
  apply Or.inl
  exact ⟨3, OMA.P_mo_435410.example_exists⟩
