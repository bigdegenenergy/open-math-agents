import OMAStatements.S_mo_432424

open OMA.S_mo_432424

namespace OMA.P_mo_432424

open scoped Pointwise commutatorElement

section LinearAlgebraHelpers

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

lemma exists_notMem_span_finset (s : Finset V) (hs : (s.card : Cardinal) < Module.rank D V) :
    ∃ u : V, u ∉ Submodule.span D (s : Set V) := by
  by_contra h
  push_neg at h
  have htop : Submodule.span D (s : Set V) = ⊤ := by
    ext x
    simp [h x]
  have hr : Module.rank D V ≤ (s.card : Cardinal) := by
    calc Module.rank D V
        = Module.rank D (⊤ : Submodule D V) := (rank_top D V).symm
      _ = Module.rank D (Submodule.span D (s : Set V)) := by rw [htop]
      _ ≤ (s.card : Cardinal) := rank_span_finset_le s
  exact not_le_of_gt hs hr

lemma exists_ne_zero_of_rank (hr : 3 ≤ Module.rank D V) : ∃ v : V, v ≠ 0 := by
  classical
  have h0 : ((∅ : Finset V).card : Cardinal) < Module.rank D V := by
    calc ((∅ : Finset V).card : Cardinal) = 0 := by simp
      _ < 3 := by norm_num
      _ ≤ Module.rank D V := hr
  obtain ⟨v, hv⟩ := exists_notMem_span_finset (D := D) ∅ h0
  exact ⟨v, fun h0 => hv (by simp [h0])⟩

lemma exists_notMem_span_singleton (hr : 3 ≤ Module.rank D V) (v : V) :
    ∃ w : V, w ∉ Submodule.span D ({v} : Set V) := by
  classical
  have h1 : (({v} : Finset V).card : Cardinal) < Module.rank D V := by
    calc (({v} : Finset V).card : Cardinal) = 1 := by simp
      _ < 3 := by norm_num
      _ ≤ Module.rank D V := hr
  obtain ⟨w, hw⟩ := exists_notMem_span_finset (D := D) {v} h1
  exact ⟨w, by simpa using hw⟩

lemma exists_notMem_span_pair (hr : 3 ≤ Module.rank D V) (v w : V) :
    ∃ u : V, u ∉ Submodule.span D ({v, w} : Set V) := by
  classical
  have hcard : (({v, w} : Finset V).card : Cardinal) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  have h2 : (({v, w} : Finset V).card : Cardinal) < Module.rank D V := by
    calc (({v, w} : Finset V).card : Cardinal) ≤ 2 := hcard
      _ < 3 := by norm_num
      _ ≤ Module.rank D V := hr
  obtain ⟨u, hu⟩ := exists_notMem_span_finset (D := D) {v, w} h2
  exact ⟨u, by simpa using hu⟩

lemma linearIndependent_fin2 {v₁ v₂ : V} (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ∉ Submodule.span D ({v₁} : Set V)) :
    LinearIndependent D ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • v₁ + g 1 • v₂ = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    have hv2_eq : v₂ = (-(g 1)⁻¹ * g 0) • v₁ := by
      have h' : g 1 • v₂ = -(g 0 • v₁) := eq_neg_of_add_eq_zero_right hsum
      calc v₂ = (g 1)⁻¹ • (g 1 • v₂) := by rw [inv_smul_smul₀ h1]
        _ = (g 1)⁻¹ • (-(g 0 • v₁)) := by rw [h']
        _ = (-(g 1)⁻¹ * g 0) • v₁ := by rw [smul_neg, ← neg_smul, ← mul_smul]
    apply hv₂
    rw [hv2_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₁))
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hv₁
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

lemma linearIndependent_fin3 {v₁ v₂ v₃ : V} (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ∉ Submodule.span D ({v₁} : Set V))
    (hv₃ : v₃ ∉ Submodule.span D ({v₁, v₂} : Set V)) :
    LinearIndependent D ![v₁, v₂, v₃] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • v₁ + g 1 • v₂ + g 2 • v₃ = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have hg2 : g 2 = 0 := by
    by_contra h2
    have hv3_eq : v₃ = (-(g 2)⁻¹ * g 0) • v₁ + (-(g 2)⁻¹ * g 1) • v₂ := by
      have h' : g 2 • v₃ = -(g 0 • v₁ + g 1 • v₂) := eq_neg_of_add_eq_zero_right hsum
      calc v₃ = (g 2)⁻¹ • (g 2 • v₃) := by rw [inv_smul_smul₀ h2]
        _ = (g 2)⁻¹ • (-(g 0 • v₁ + g 1 • v₂)) := by rw [h']
        _ = (-(g 2)⁻¹) • (g 0 • v₁ + g 1 • v₂) := by rw [smul_neg, neg_smul]
        _ = (-(g 2)⁻¹ * g 0) • v₁ + (-(g 2)⁻¹ * g 1) • v₂ := by
            rw [smul_add, smul_smul, smul_smul]
    apply hv₃
    rw [hv3_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have h12 : g 0 • v₁ + g 1 • v₂ = 0 := by
    simpa [hg2] using hsum
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_fin2 hv₁ hv₂) ![g 0, g 1]
    (by simpa [Fin.sum_univ_two] using h12)
  intro i
  fin_cases i
  · exact hli 0
  · exact hli 1
  · exact hg2

lemma exists_linearForm_of_linearIndependent {n : ℕ} {u : Fin n → V}
    (hu : LinearIndependent D u) (c : Fin n → D) :
    ∃ f : V →ₗ[D] D, ∀ i : Fin n, f (u i) = c i := by
  let p : Submodule D V := Submodule.span D (Set.range u)
  obtain ⟨q, hpq⟩ := Submodule.exists_isCompl p
  let b : Module.Basis (Fin n) D p := Module.Basis.span hu
  refine ⟨(b.constr ℕ c).comp (Submodule.linearProjOfIsCompl p q hpq), fun i => ?_⟩
  simp only [LinearMap.comp_apply]
  have hui : u i ∈ p := Submodule.subset_span ⟨i, rfl⟩
  have hproj : Submodule.linearProjOfIsCompl p q hpq (u i) = ⟨u i, hui⟩ :=
    Submodule.linearProjOfIsCompl_apply_left hpq ⟨u i, hui⟩
  rw [hproj]
  have hbi : (⟨u i, hui⟩ : p) = b i := by
    ext
    exact (Module.Basis.coe_span_apply hu i).symm
  rw [hbi, Module.Basis.constr_basis]

lemma exists_linearForm_two {v₁ v₂ : V} (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ∉ Submodule.span D ({v₁} : Set V)) (c₁ c₂ : D) :
    ∃ f : V →ₗ[D] D, f v₁ = c₁ ∧ f v₂ = c₂ := by
  obtain ⟨f, hf⟩ := exists_linearForm_of_linearIndependent (linearIndependent_fin2 hv₁ hv₂) ![c₁, c₂]
  exact ⟨f, hf 0, hf 1⟩

lemma exists_linearForm_three {v₁ v₂ v₃ : V} (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ∉ Submodule.span D ({v₁} : Set V))
    (hv₃ : v₃ ∉ Submodule.span D ({v₁, v₂} : Set V)) (c₁ c₂ c₃ : D) :
    ∃ f : V →ₗ[D] D, f v₁ = c₁ ∧ f v₂ = c₂ ∧ f v₃ = c₃ := by
  obtain ⟨f, hf⟩ :=
    exists_linearForm_of_linearIndependent (linearIndependent_fin3 hv₁ hv₂ hv₃) ![c₁, c₂, c₃]
  exact ⟨f, hf 0, hf 1, hf 2⟩

end LinearAlgebraHelpers

section Transvections

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

def transvectionLinear (f : V →ₗ[D] D) (v : V) : V →ₗ[D] V where
  toFun x := x + f x • v
  map_add' x y := by
    simp only [map_add, add_smul]
    abel
  map_smul' a x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

@[simp] lemma transvectionLinear_apply (f : V →ₗ[D] D) (v x : V) :
    transvectionLinear f v x = x + f x • v := rfl

lemma transvectionLinear_comp (f g : V →ₗ[D] D) (v : V) (hfv : f v = 0) :
    (transvectionLinear f v).comp (transvectionLinear g v) = transvectionLinear (f + g) v := by
  ext x
  simp only [LinearMap.comp_apply, transvectionLinear_apply, map_add, map_smul, hfv,
    smul_zero, zero_smul, add_zero, LinearMap.add_apply, add_smul]
  abel

def transvectionEquiv (f : V →ₗ[D] D) (v : V) (hfv : f v = 0) : V ≃ₗ[D] V :=
  LinearEquiv.ofLinear (transvectionLinear f v) (transvectionLinear (-f) v)
    (by
      rw [transvectionLinear_comp f (-f) v hfv, add_neg_cancel]
      ext x
      simp)
    (by
      rw [transvectionLinear_comp (-f) f v (by simp [hfv]), neg_add_cancel]
      ext x
      simp)

def transvectionGL (f : V →ₗ[D] D) (v : V) (hfv : f v = 0) : LinearMap.GeneralLinearGroup D V :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv (transvectionEquiv f v hfv)

@[simp] lemma transvectionGL_apply (f : V →ₗ[D] D) (v : V) (hfv : f v = 0) (x : V) :
    ((transvectionGL f v hfv : LinearMap.GeneralLinearGroup D V) : V →ₗ[D] V) x = x + f x • v :=
  rfl

lemma transvectionGL_inv_apply (f : V →ₗ[D] D) (v : V) (hfv : f v = 0) (x : V) :
    (((transvectionGL f v hfv)⁻¹ : LinearMap.GeneralLinearGroup D V) : V →ₗ[D] V) x =
      x - f x • v := by
  change (transvectionEquiv f v hfv).symm x = x - f x • v
  change x + (-f x) • v = x - f x • v
  rw [neg_smul, sub_eq_add_neg]

lemma transvectionGL_mem_SL (f : V →ₗ[D] D) (v : V) (hv : v ≠ 0) (hfv : f v = 0) :
    transvectionGL f v hfv ∈ SL D V :=
  Subgroup.subset_closure ⟨f, v, hv, hfv, fun _ => rfl⟩

def transvectionSL (f : V →ₗ[D] D) (v : V) (hv : v ≠ 0) (hfv : f v = 0) : SL D V :=
  ⟨transvectionGL f v hfv, transvectionGL_mem_SL f v hv hfv⟩

@[simp] lemma transvectionSL_apply (f : V →ₗ[D] D) (v : V) (hv : v ≠ 0) (hfv : f v = 0) (x : V) :
    ((transvectionSL f v hv hfv : LinearMap.GeneralLinearGroup D V) : V →ₗ[D] V) x = x + f x • v :=
  rfl

lemma transvectionSL_inv_apply (f : V →ₗ[D] D) (v : V) (hv : v ≠ 0) (hfv : f v = 0) (x : V) :
    (((transvectionSL f v hv hfv)⁻¹ : SL D V) : LinearMap.GeneralLinearGroup D V).toLinearEquiv x =
      x - f x • v :=
  transvectionGL_inv_apply f v hfv x

end Transvections

section LinesAndAction

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

def Line (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module D V] :=
  { L : Submodule D V // ∃ v : V, v ≠ 0 ∧ L = Submodule.span D ({v} : Set V) }

def mkLine (v : V) (hv : v ≠ 0) : Line D V :=
  ⟨Submodule.span D ({v} : Set V), v, hv, rfl⟩

lemma mkLine_eq_iff {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    mkLine (D := D) v hv = mkLine (D := D) w hw ↔ w ∈ Submodule.span D ({v} : Set V) := by
  constructor
  · intro h
    have h1 : Submodule.span D ({v} : Set V) = Submodule.span D ({w} : Set V) :=
      congrArg Subtype.val h
    rw [h1]
    exact Submodule.subset_span (Set.mem_singleton w)
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hw (by simpa using hc.symm)
    apply Subtype.ext
    ext x
    simp only [mkLine, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a * c⁻¹, ?_⟩
      rw [← hc, mul_smul, inv_smul_smul₀ hc0]
    · rintro ⟨a, rfl⟩
      refine ⟨a * c, ?_⟩
      rw [← hc, mul_smul]

def glMapLine (g : LinearMap.GeneralLinearGroup D V) (L : Line D V) : Line D V :=
  ⟨Submodule.map (g : V →ₗ[D] V) L.1, by
    obtain ⟨v, hv, hL⟩ := L.2
    refine ⟨(g : V →ₗ[D] V) v, ?_, ?_⟩
    · intro h0
      exact hv (g.toLinearEquiv.injective (by simpa using h0))
    · rw [hL, Submodule.map_span, Set.image_singleton]⟩

instance : MulAction (SL D V) (Line D V) where
  smul g L := glMapLine g.1 L
  one_smul L := by
    apply Subtype.ext
    change Submodule.map ((1 : LinearMap.GeneralLinearGroup D V) : V →ₗ[D] V) L.1 = L.1
    exact Submodule.map_id L.1
  mul_smul g h L := by
    apply Subtype.ext
    change Submodule.map ((g.1 * h.1 : LinearMap.GeneralLinearGroup D V) : V →ₗ[D] V) L.1 =
      Submodule.map (g.1 : V →ₗ[D] V) (Submodule.map (h.1 : V →ₗ[D] V) L.1)
    rw [← Submodule.map_comp]
    rfl

lemma smul_mkLine (g : SL D V) {v : V} (hv : v ≠ 0) :
    g • mkLine (D := D) v hv =
      mkLine (D := D) ((g.1 : V →ₗ[D] V) v)
        (fun h0 => hv (g.1.toLinearEquiv.injective (by simpa using h0))) := by
  apply Subtype.ext
  simp [HSMul.hSMul, SMul.smul, glMapLine, mkLine, Submodule.map_span]

lemma smul_line_eq_self_iff (g : SL D V) {v : V} (hv : v ≠ 0) :
    g • mkLine (D := D) v hv = mkLine (D := D) v hv ↔
      (g.1 : V →ₗ[D] V) v ∈ Submodule.span D ({v} : Set V) := by
  rw [smul_mkLine, eq_comm, mkLine_eq_iff]

lemma scalar_of_forall_mem_span (hr : 3 ≤ Module.rank D V) (g : V →ₗ[D] V)
    (hg : ∀ v : V, g v ∈ Submodule.span D ({v} : Set V)) :
    ∃ c : D, (∀ a : D, c * a = a * c) ∧ ∀ x : V, g x = c • x := by
  obtain ⟨v₀, hv₀⟩ := exists_ne_zero_of_rank (D := D) (V := V) hr
  have hscalar : ∀ v : V, ∃ c : D, g v = c • v := fun v => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hg v)
    exact ⟨c, hc.symm⟩
  have hsame : ∀ {v w : V}, v ≠ 0 → w ∉ Submodule.span D ({v} : Set V) →
      ∀ {c₁ c₂ : D}, g v = c₁ • v → g w = c₂ • w → c₁ = c₂ := by
    intro v w hv hw c₁ c₂ h1 h2
    obtain ⟨c₃, h3⟩ := hscalar (v + w)
    have hlin : (c₁ - c₃) • v + (c₂ - c₃) • w = 0 := by
      have heq : c₁ • v + c₂ • w = c₃ • v + c₃ • w := by
        rw [← h1, ← h2, ← map_add, h3, smul_add]
      rw [sub_smul, sub_smul]
      calc c₁ • v - c₃ • v + (c₂ • w - c₃ • w)
          = (c₁ • v + c₂ • w) - (c₃ • v + c₃ • w) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hli := Fintype.linearIndependent_iff.mp (linearIndependent_fin2 hv hw)
      ![c₁ - c₃, c₂ - c₃] (by simpa [Fin.sum_univ_two] using hlin)
    have hc1 : c₁ = c₃ := sub_eq_zero.mp (hli 0)
    have hc2 : c₂ = c₃ := sub_eq_zero.mp (hli 1)
    exact hc1.trans hc2.symm
  obtain ⟨c, hc⟩ := hscalar v₀
  obtain ⟨w₀, hw₀⟩ := exists_notMem_span_singleton hr v₀
  obtain ⟨cw, hcw⟩ := hscalar w₀
  have hcw_eq : c = cw := hsame hv₀ hw₀ hc hcw
  have hcomm : ∀ a : D, c * a = a * c := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · have hav : a • v₀ ≠ 0 := smul_ne_zero ha hv₀
      have hw0' : w₀ ∉ Submodule.span D ({a • v₀} : Set V) := by
        intro hmem
        apply hw₀
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem
        rw [← hb, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))
      have hgav : g (a • v₀) = (a * c) • v₀ := by
        rw [map_smul, hc, smul_smul]
      obtain ⟨ca, hca⟩ := hscalar (a • v₀)
      have hca_eq : ca = cw := hsame hav hw0' hca hcw
      have h1 : (ca * a) • v₀ = (a * c) • v₀ := by
        rw [mul_smul, ← hca, hgav]
      have h2 : (ca * a - a * c) • v₀ = 0 := by
        rw [sub_smul, h1, sub_self]
      have h3 : ca * a = a * c := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀)
      calc c * a = cw * a := by rw [hcw_eq]
        _ = ca * a := by rw [hca_eq]
        _ = a * c := h3
  refine ⟨c, hcomm, fun x => ?_⟩
  by_cases hx : x ∈ Submodule.span D ({v₀} : Set V)
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hc, smul_smul, smul_smul, hcomm a]
  · obtain ⟨cx, hcx⟩ := hscalar x
    rw [hcx, ← hsame hv₀ hx hc hcx]

lemma mem_center_iff_forall_smul_line (hr : 3 ≤ Module.rank D V) (g : SL D V) :
    g ∈ Subgroup.center (SL D V) ↔ ∀ L : Line D V, g • L = L := by
  constructor
  · intro hg L
    obtain ⟨v, hv, hL⟩ := L.2
    have hLeq : L = mkLine (D := D) v hv := Subtype.ext hL
    rw [hLeq, smul_line_eq_self_iff]
    by_contra hnot
    obtain ⟨f, hfv, hfgv⟩ := exists_linearForm_two hv hnot 0 1
    let t : SL D V := transvectionSL f v hv hfv
    have hcomm : t * g = g * t := Subgroup.mem_center_iff.mp hg t
    have hact : ((t * g : SL D V).1 : V →ₗ[D] V) v = ((g * t : SL D V).1 : V →ₗ[D] V) v := by
      rw [hcomm]
    have hlhs : ((t * g : SL D V).1 : V →ₗ[D] V) v = (g.1 : V →ₗ[D] V) v + v := by
      change (t.1 : V →ₗ[D] V) ((g.1 : V →ₗ[D] V) v) = (g.1 : V →ₗ[D] V) v + v
      simp [t, hfgv]
    have hrhs : ((g * t : SL D V).1 : V →ₗ[D] V) v = (g.1 : V →ₗ[D] V) v := by
      change (g.1 : V →ₗ[D] V) ((t.1 : V →ₗ[D] V) v) = (g.1 : V →ₗ[D] V) v
      simp [t, hfv]
    rw [hlhs, hrhs] at hact
    exact hv (by simpa using hact)
  · intro hfix
    have hspan : ∀ v : V, (g.1 : V →ₗ[D] V) v ∈ Submodule.span D ({v} : Set V) := by
      intro v
      by_cases hv : v = 0
      · simp [hv]
      · exact (smul_line_eq_self_iff g hv).mp (hfix (mkLine v hv))
    obtain ⟨c, hcomm, hc⟩ := scalar_of_forall_mem_span hr (g.1 : V →ₗ[D] V) hspan
    rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext
    apply Units.ext
    apply LinearMap.ext
    intro x
    change (h.1 : V →ₗ[D] V) ((g.1 : V →ₗ[D] V) x) = (g.1 : V →ₗ[D] V) ((h.1 : V →ₗ[D] V) x)
    rw [hc, hc, map_smul]

abbrev PSL (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module D V] :=
  SL D V ⧸ Subgroup.center (SL D V)

def pslAction (hr : 3 ≤ Module.rank D V) : MulAction (PSL D V) (Line D V) where
  smul q L := Quotient.liftOn' q (fun g : SL D V => g • L) (by
    intro g₁ g₂ hrel
    have hmem : g₁⁻¹ * g₂ ∈ Subgroup.center (SL D V) :=
      QuotientGroup.leftRel_apply.mp hrel
    have hfix : (g₁⁻¹ * g₂) • L = L := (mem_center_iff_forall_smul_line hr _).mp hmem L
    calc g₁ • L = g₁ • ((g₁⁻¹ * g₂) • L) := by rw [hfix]
      _ = (g₁ * (g₁⁻¹ * g₂)) • L := by rw [← mul_smul]
      _ = g₂ • L := by rw [mul_inv_cancel_left])
  one_smul L := one_smul (SL D V) L
  mul_smul q₁ q₂ L := by
    refine Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ => ?_)
    exact mul_smul g₁ g₂ L

lemma pslAction_mk (hr : 3 ≤ Module.rank D V) (g : SL D V) (L : Line D V) :
    letI := pslAction hr
    (QuotientGroup.mk g : PSL D V) • L = g • L := rfl

lemma pslAction_faithful (hr : 3 ≤ Module.rank D V) :
    letI := pslAction hr
    FaithfulSMul (PSL D V) (Line D V) := by
  letI := pslAction hr
  refine ⟨fun {q₁ q₂} h => ?_⟩
  refine Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h => ?_) h
  change QuotientGroup.mk g₁ = QuotientGroup.mk g₂
  rw [QuotientGroup.eq]
  rw [mem_center_iff_forall_smul_line hr]
  intro L
  have hL : g₁ • L = g₂ • L := h L
  calc (g₁⁻¹ * g₂) • L = g₁⁻¹ • (g₂ • L) := mul_smul _ _ _
    _ = g₁⁻¹ • (g₁ • L) := by rw [hL]
    _ = (g₁⁻¹ * g₁) • L := by rw [← mul_smul]
    _ = L := by rw [inv_mul_cancel, one_smul]

end LinesAndAction

section TwoTransitivity

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

lemma exists_transvection_map_of_indep {x y : V} (hx : x ≠ 0)
    (hy : y ∉ Submodule.span D ({x} : Set V)) :
    ∃ g : SL D V, (g.1 : V →ₗ[D] V) x = y := by
  obtain ⟨f, hfx, hfy⟩ := exists_linearForm_two hx hy 1 1
  have hne : y - x ≠ 0 := by
    intro h0
    have hxy : y = x := sub_eq_zero.mp h0
    exact hy (by rw [hxy]; exact Submodule.subset_span (Set.mem_singleton x))
  have hfv : f (y - x) = 0 := by
    rw [map_sub, hfy, hfx, sub_self]
  refine ⟨transvectionSL f (y - x) hne hfv, ?_⟩
  simp [hfx]

lemma exists_SL_map_vec (hr : 3 ≤ Module.rank D V) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : SL D V, (g.1 : V →ₗ[D] V) x = y := by
  by_cases hxy : y ∈ Submodule.span D ({x} : Set V)
  · obtain ⟨z, hz⟩ := exists_notMem_span_singleton hr x
    have hzy : y ∉ Submodule.span D ({z} : Set V) := by
      intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hy (by simpa using hc.symm)
      apply hz
      have hz_eq : z = c⁻¹ • y := by rw [← hc, inv_smul_smul₀ hc0]
      rw [hz_eq]
      exact Submodule.smul_mem _ _ hxy
    have hz0 : z ≠ 0 := fun h0 => hz (by simp [h0])
    obtain ⟨g₁, hg₁⟩ := exists_transvection_map_of_indep hx hz
    obtain ⟨g₂, hg₂⟩ := exists_transvection_map_of_indep hz0 hzy
    refine ⟨g₂ * g₁, ?_⟩
    change (g₂.1 : V →ₗ[D] V) ((g₁.1 : V →ₗ[D] V) x) = y
    rw [hg₁, hg₂]
  · exact exists_transvection_map_of_indep hx hxy

lemma exists_transvection_fix_map_of_indep {u x y : V} (hu : u ≠ 0)
    (hx : x ∉ Submodule.span D ({u} : Set V))
    (hy : y ∉ Submodule.span D ({u, x} : Set V)) :
    ∃ g : SL D V, (g.1 : V →ₗ[D] V) u = u ∧ (g.1 : V →ₗ[D] V) x = y := by
  obtain ⟨f, hfu, hfx, hfy⟩ := exists_linearForm_three hu hx hy 0 1 1
  have hne : y - x ≠ 0 := by
    intro h0
    have hxy : y = x := sub_eq_zero.mp h0
    exact hy (by rw [hxy]; exact Submodule.subset_span (by simp))
  have hfv : f (y - x) = 0 := by
    rw [map_sub, hfy, hfx, sub_self]
  refine ⟨transvectionSL f (y - x) hne hfv, ?_, ?_⟩
  · simp [hfu]
  · simp [hfx]

lemma exists_SL_fix_map_vec (hr : 3 ≤ Module.rank D V) {u x y : V} (hu : u ≠ 0)
    (hx : x ∉ Submodule.span D ({u} : Set V))
    (hy : y ∉ Submodule.span D ({u} : Set V)) :
    ∃ g : SL D V, (g.1 : V →ₗ[D] V) u = u ∧ (g.1 : V →ₗ[D] V) x = y := by
  by_cases hxy : y ∈ Submodule.span D ({u, x} : Set V)
  · obtain ⟨z, hz⟩ := exists_notMem_span_pair hr u x
    have hzu : z ∉ Submodule.span D ({u} : Set V) := fun hmem =>
      hz (Submodule.span_mono (by simp) hmem)
    have hspan_eq : Submodule.span D ({u, x} : Set V) ≤ Submodule.span D ({u, y} : Set V) := by
      have hli : LinearIndependent D ![u, x] := linearIndependent_fin2 hu hx
      rw [Submodule.mem_span_pair] at hxy
      obtain ⟨a, b, hab⟩ := hxy
      have hb0 : b ≠ 0 := by
        rintro rfl
        apply hy
        rw [← hab, zero_smul, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
      have hx_mem : x ∈ Submodule.span D ({u, y} : Set V) := by
        have hx_eq : x = (-(b⁻¹ * a)) • u + b⁻¹ • y := by
          have h1 : b • x = y - a • u := eq_sub_of_add_eq' hab
          calc x = b⁻¹ • (b • x) := by rw [inv_smul_smul₀ hb0]
            _ = b⁻¹ • (y - a • u) := by rw [h1]
            _ = b⁻¹ • y - (b⁻¹ * a) • u := by rw [smul_sub, smul_smul]
            _ = (-(b⁻¹ * a)) • u + b⁻¹ • y := by rw [neg_smul, sub_eq_add_neg, add_comm]
        rw [hx_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      rw [Submodule.span_le]
      rintro w (rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact hx_mem
    have hyz : y ∉ Submodule.span D ({u, z} : Set V) := by
      intro hmem
      rw [Submodule.mem_span_pair] at hmem
      obtain ⟨a, b, hab⟩ := hmem
      have hb0 : b ≠ 0 := by
        rintro rfl
        apply hy
        rw [← hab, zero_smul, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
      have hz_mem : z ∈ Submodule.span D ({u, y} : Set V) := by
        have hz_eq : z = (-(b⁻¹ * a)) • u + b⁻¹ • y := by
          have h1 : b • z = y - a • u := eq_sub_of_add_eq' hab
          calc z = b⁻¹ • (b • z) := by rw [inv_smul_smul₀ hb0]
            _ = b⁻¹ • (y - a • u) := by rw [h1]
            _ = b⁻¹ • y - (b⁻¹ * a) • u := by rw [smul_sub, smul_smul]
            _ = (-(b⁻¹ * a)) • u + b⁻¹ • y := by rw [neg_smul, sub_eq_add_neg, add_comm]
        rw [hz_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hspan_le : Submodule.span D ({u, y} : Set V) ≤ Submodule.span D ({u, x} : Set V) := by
        rw [Submodule.span_le]
        rintro w (rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · exact hxy
      exact hz (hspan_le hz_mem)
    obtain ⟨g₁, hg₁u, hg₁x⟩ := exists_transvection_fix_map_of_indep hu hx hz
    obtain ⟨g₂, hg₂u, hg₂z⟩ := exists_transvection_fix_map_of_indep hu hzu hyz
    refine ⟨g₂ * g₁, ?_, ?_⟩
    · change (g₂.1 : V →ₗ[D] V) ((g₁.1 : V →ₗ[D] V) u) = u
      rw [hg₁u, hg₂u]
    · change (g₂.1 : V →ₗ[D] V) ((g₁.1 : V →ₗ[D] V) x) = y
      rw [hg₁x, hg₂z]
  · exact exists_transvection_fix_map_of_indep hu hx hxy

lemma sl_two_transitive (hr : 3 ≤ Module.rank D V)
    {L₁ L₂ M₁ M₂ : Line D V} (hL : L₁ ≠ L₂) (hM : M₁ ≠ M₂) :
    ∃ g : SL D V, g • L₁ = M₁ ∧ g • L₂ = M₂ := by
  obtain ⟨v₁, hv₁, hL₁⟩ := L₁.2
  obtain ⟨v₂, hv₂, hL₂⟩ := L₂.2
  obtain ⟨w₁, hw₁, hM₁⟩ := M₁.2
  obtain ⟨w₂, hw₂, hM₂⟩ := M₂.2
  have hL1 : L₁ = mkLine v₁ hv₁ := Subtype.ext hL₁
  have hL2 : L₂ = mkLine v₂ hv₂ := Subtype.ext hL₂
  have hM1 : M₁ = mkLine w₁ hw₁ := Subtype.ext hM₁
  have hM2 : M₂ = mkLine w₂ hw₂ := Subtype.ext hM₂
  rw [hL1, hL2] at hL ⊢
  rw [hM1, hM2] at hM ⊢
  have hv12 : v₂ ∉ Submodule.span D ({v₁} : Set V) := fun h =>
    hL ((mkLine_eq_iff hv₁ hv₂).mpr h)
  have hw12 : w₂ ∉ Submodule.span D ({w₁} : Set V) := fun h =>
    hM ((mkLine_eq_iff hw₁ hw₂).mpr h)
  obtain ⟨g₁, hg₁⟩ := exists_SL_map_vec hr hv₁ hw₁
  let v₂' : V := (g₁.1 : V →ₗ[D] V) v₂
  have hv₂'_indep : v₂' ∉ Submodule.span D ({w₁} : Set V) := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    apply hv12
    have hge : (g₁.1 : V →ₗ[D] V) (c • v₁) = (g₁.1 : V →ₗ[D] V) v₂ := by
      rw [map_smul, hg₁, hc]
    have hv2_eq : c • v₁ = v₂ := g₁.1.toLinearEquiv.injective hge
    exact Submodule.mem_span_singleton.mpr ⟨c, hv2_eq⟩
  obtain ⟨g₂, hg₂w₁, hg₂v₂⟩ := exists_SL_fix_map_vec hr hw₁ hv₂'_indep hw12
  refine ⟨g₂ * g₁, ?_, ?_⟩
  · rw [smul_mkLine]
    apply Subtype.ext
    change Submodule.span D ({(g₂.1 : V →ₗ[D] V) ((g₁.1 : V →ₗ[D] V) v₁)} : Set V) = _
    rw [hg₁, hg₂w₁]
    rfl
  · rw [smul_mkLine]
    apply Subtype.ext
    change Submodule.span D ({(g₂.1 : V →ₗ[D] V) ((g₁.1 : V →ₗ[D] V) v₂)} : Set V) = _
    rw [hg₂v₂]
    rfl

lemma psl_isPreprimitive (hr : 3 ≤ Module.rank D V) :
    letI := pslAction hr
    MulAction.IsPreprimitive (PSL D V) (Line D V) := by
  letI := pslAction hr
  have h2t : ∀ {L₁ L₂ M₁ M₂ : Line D V}, L₁ ≠ L₂ → M₁ ≠ M₂ →
      ∃ q : PSL D V, q • L₁ = M₁ ∧ q • L₂ = M₂ := by
    intro L₁ L₂ M₁ M₂ hL hM
    obtain ⟨g, hg₁, hg₂⟩ := sl_two_transitive hr hL hM
    exact ⟨QuotientGroup.mk g, hg₁, hg₂⟩
  have htrans : MulAction.IsPretransitive (PSL D V) (Line D V) := by
    refine ⟨fun L₁ L₂ => ?_⟩
    by_cases h : L₁ = L₂
    · exact ⟨1, by simp [h]⟩
    · obtain ⟨q, hq₁, _⟩ := h2t h (Ne.symm h)
      exact ⟨q, hq₁⟩
  refine { toIsPretransitive := htrans, isTrivialBlock_of_isBlock := fun {B} hB => ?_ }
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · right
    rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨a, ha, b, hb, hab⟩ := hsub
    ext x
    simp only [Set.mem_univ, iff_true]
    by_cases hxa : x = a
    · rwa [hxa]
    · obtain ⟨q, hqa, hqb⟩ := h2t hab (Ne.symm hxa)
      have hne : (q • B ∩ B).Nonempty := ⟨a, ⟨a, ha, hqa⟩, ha⟩
      have heq : q • B = B := by
        by_contra hne_eq
        have hdisj : Disjoint (q • B) ((1 : PSL D V) • B) :=
          hB (by simpa [one_smul] using hne_eq)
        rw [one_smul] at hdisj
        exact Set.not_disjoint_iff_nonempty_inter.mpr hne hdisj
      rw [← heq]
      exact ⟨b, hb, hqb⟩

end TwoTransitivity

section Iwasawa

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

def T_SL (L : Line D V) : Subgroup (SL D V) where
  carrier := { g : SL D V | (∀ x : V, (g.1 : V →ₗ[D] V) x - x ∈ L.1) ∧
    (∀ y ∈ L.1, (g.1 : V →ₗ[D] V) y = y) }
  one_mem' := by
    constructor
    · intro x
      change x - x ∈ L.1
      simp
    · intro y _
      rfl
  mul_mem' {g h} hg hh := by
    constructor
    · intro x
      have h1 : (g.1 : V →ₗ[D] V) ((h.1 : V →ₗ[D] V) x) - (h.1 : V →ₗ[D] V) x ∈ L.1 := hg.1 _
      have h2 : (h.1 : V →ₗ[D] V) x - x ∈ L.1 := hh.1 x
      have h3 := L.1.add_mem h1 h2
      convert h3 using 1
      change (g.1 : V →ₗ[D] V) ((h.1 : V →ₗ[D] V) x) - x = _
      abel
    · intro y hy
      change (g.1 : V →ₗ[D] V) ((h.1 : V →ₗ[D] V) y) = y
      rw [hh.2 y hy, hg.2 y hy]
  inv_mem' {g} hg := by
    have hfix : ∀ y ∈ L.1, (g⁻¹.1 : V →ₗ[D] V) y = y := by
      intro y hy
      apply g.1.toLinearEquiv.injective
      change (g.1 : V →ₗ[D] V) ((g⁻¹.1 : V →ₗ[D] V) y) = (g.1 : V →ₗ[D] V) y
      have hgg : (g.1 : V →ₗ[D] V) ((g⁻¹.1 : V →ₗ[D] V) y) = y :=
        g.1.toLinearEquiv.apply_symm_apply y
      rw [hgg, hg.2 y hy]
    refine ⟨fun x => ?_, hfix⟩
    have h1 : (g.1 : V →ₗ[D] V) ((g⁻¹.1 : V →ₗ[D] V) x) - (g⁻¹.1 : V →ₗ[D] V) x ∈ L.1 := hg.1 _
    have hgg : (g.1 : V →ₗ[D] V) ((g⁻¹.1 : V →ₗ[D] V) x) = x :=
      g.1.toLinearEquiv.apply_symm_apply x
    rw [hgg] at h1
    simpa using L.1.neg_mem h1

lemma T_SL_isMulCommutative (L : Line D V) : IsMulCommutative (T_SL L) := by
  refine ⟨⟨fun ⟨g, hg⟩ ⟨h, hh⟩ => ?_⟩⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  apply LinearMap.ext
  intro x
  change (g.1 : V →ₗ[D] V) ((h.1 : V →ₗ[D] V) x) = (h.1 : V →ₗ[D] V) ((g.1 : V →ₗ[D] V) x)
  have hgh : (g.1 : V →ₗ[D] V) ((h.1 : V →ₗ[D] V) x) =
      (g.1 : V →ₗ[D] V) x + ((h.1 : V →ₗ[D] V) x - x) := by
    have hsplit : (h.1 : V →ₗ[D] V) x = x + ((h.1 : V →ₗ[D] V) x - x) := by abel
    conv_lhs => rw [hsplit, map_add, hg.2 _ (hh.1 x)]
  have hhg : (h.1 : V →ₗ[D] V) ((g.1 : V →ₗ[D] V) x) =
      (h.1 : V →ₗ[D] V) x + ((g.1 : V →ₗ[D] V) x - x) := by
    have hsplit : (g.1 : V →ₗ[D] V) x = x + ((g.1 : V →ₗ[D] V) x - x) := by abel
    conv_lhs => rw [hsplit, map_add, hh.2 _ (hg.1 x)]
  rw [hgh, hhg]
  abel

lemma T_SL_smul (g : SL D V) (L : Line D V) :
    T_SL (g • L) = MulAut.conj g • T_SL L := by
  ext h
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
    MulAut.inv_def, MulAut.conj_apply]
  change ((∀ x, (h.1 : V →ₗ[D] V) x - x ∈ Submodule.map (g.1 : V →ₗ[D] V) L.1) ∧
      (∀ y ∈ Submodule.map (g.1 : V →ₗ[D] V) L.1, (h.1 : V →ₗ[D] V) y = y)) ↔
    ((∀ x, ((g⁻¹ * h * g : SL D V).1 : V →ₗ[D] V) x - x ∈ L.1) ∧
      (∀ y ∈ L.1, ((g⁻¹ * h * g : SL D V).1 : V →ₗ[D] V) y = y))
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro x
      obtain ⟨z, hz, hgz⟩ := h1 ((g.1 : V →ₗ[D] V) x)
      have hact : ((g⁻¹ * h * g : SL D V).1 : V →ₗ[D] V) x - x = z := by
        apply g.1.toLinearEquiv.injective
        change (g.1 : V →ₗ[D] V) (((g⁻¹ * h * g : SL D V).1 : V →ₗ[D] V) x - x) =
          (g.1 : V →ₗ[D] V) z
        rw [map_sub, hgz]
        have hmul : (g.1 : V →ₗ[D] V) (((g⁻¹ * h * g : SL D V).1 : V →ₗ[D] V) x) =
            (h.1 : V →ₗ[D] V) ((g.1 : V →ₗ[D] V) x) := by
          change ((g * (g⁻¹ * h * g) : SL D V).1 : V →ₗ[D] V) x =
            ((h * g : SL D V).1 : V →ₗ[D] V) x
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [hmul]
      rwa [hact]
    · intro y hy
      have hhy := h2 ((g.1 : V →ₗ[D] V) y) ⟨y, hy, rfl⟩
      apply g.1.toLinearEquiv.injective
      change ((g * (g⁻¹ * h * g) : SL D V).1 : V →ₗ[D] V) y = (g.1 : V →ₗ[D] V) y
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      exact hhy
  · rintro ⟨h1, h2⟩
    constructor
    · intro x
      let x₀ : V := (g⁻¹.1 : V →ₗ[D] V) x
      refine ⟨((g⁻¹ * h * g : SL D V).1 : V →ₗ[D] V) x₀ - x₀, h1 x₀, ?_⟩
      rw [map_sub]
      have hgx₀ : (g.1 : V →ₗ[D] V) x₀ = x := g.1.toLinearEquiv.apply_symm_apply x
      have hmul : (g.1 : V →ₗ[D] V) (((g⁻¹ * h * g : SL D V).1 : V →ₗ[D] V) x₀) =
          (h.1 : V →ₗ[D] V) x := by
        change ((g * (g⁻¹ * h * g) : SL D V).1 : V →ₗ[D] V) x₀ = (h.1 : V →ₗ[D] V) x
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        change (h.1 : V →ₗ[D] V) ((g.1 : V →ₗ[D] V) x₀) = (h.1 : V →ₗ[D] V) x
        rw [hgx₀]
      rw [hmul, hgx₀]
    · rintro _ ⟨y, hy, rfl⟩
      have hy' := h2 y hy
      have hmul : (g.1 : V →ₗ[D] V) (((g⁻¹ * h * g : SL D V).1 : V →ₗ[D] V) y) =
          (g.1 : V →ₗ[D] V) y := congrArg (g.1 : V →ₗ[D] V) hy'
      change ((g * (g⁻¹ * h * g) : SL D V).1 : V →ₗ[D] V) y = (g.1 : V →ₗ[D] V) y at hmul
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at hmul
      exact hmul

lemma iSup_T_SL_eq_top : (⨆ L : Line D V, T_SL L) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ _
  have hgen : ∀ k (hk : k ∈ SL D V), (⟨k, hk⟩ : SL D V) ∈ ⨆ L : Line D V, T_SL L := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨f, v, hv, hfv, hfx⟩ := hx
      refine Subgroup.mem_iSup_of_mem (mkLine v hv) ?_
      refine ⟨fun w => ?_, fun y hy => ?_⟩
      · change (x : V →ₗ[D] V) w - w ∈ Submodule.span D ({v} : Set V)
        rw [hfx w, add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        change (x : V →ₗ[D] V) (c • v) = c • v
        rw [hfx, map_smul, hfv, smul_zero, zero_smul, add_zero]
    | one => exact Subgroup.one_mem _
    | mul x y hx hy ihx ihy => exact Subgroup.mul_mem _ ihx ihy
    | inv x hx ihx => exact Subgroup.inv_mem _ ihx
  exact hgen g hg

def iwasawaPSL (hr : 3 ≤ Module.rank D V) :
    letI := pslAction hr
    MulAction.IwasawaStructure (PSL D V) (Line D V) := by
  letI := pslAction hr
  let π : SL D V →* PSL D V := QuotientGroup.mk' (Subgroup.center (SL D V))
  refine
    { T := fun L => Subgroup.map π (T_SL L)
      is_comm := fun L => ?_
      is_conj := fun q L => ?_
      is_generator := ?_ }
  · haveI := T_SL_isMulCommutative L
    refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩⟩
    obtain ⟨g, hg, rfl⟩ := ha
    obtain ⟨h, hh, rfl⟩ := hb
    apply Subtype.ext
    change π g * π h = π h * π g
    rw [← map_mul, ← map_mul]
    have hgh : (⟨g, hg⟩ : T_SL L) * ⟨h, hh⟩ = ⟨h, hh⟩ * ⟨g, hg⟩ :=
      IsMulCommutative.is_comm.comm (⟨g, hg⟩ : T_SL L) (⟨h, hh⟩ : T_SL L)
    have hgh' : g * h = h * g := congrArg Subtype.val hgh
    rw [hgh']
  · refine Quotient.inductionOn' q (fun g => ?_)
    change Subgroup.map π (T_SL (g • L)) = MulAut.conj (π g) • Subgroup.map π (T_SL L)
    rw [T_SL_smul]
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      MulAut.smul_def, MulAut.inv_def, MulAut.conj_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g⁻¹ * x * g, hx, by simp [map_mul, map_inv]⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨g * x * g⁻¹, ?_, ?_⟩
      · simpa [mul_assoc] using hx
      · have h1 : π g * π x * (π g)⁻¹ = y := by
          have := congrArg (fun z => π g * z * (π g)⁻¹) hxy
          simpa [mul_assoc] using this
        simpa [map_mul, map_inv] using h1
  · rw [← Subgroup.map_iSup, iSup_T_SL_eq_top, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]

end Iwasawa

section PerfectAndNontrivial

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

lemma transvection_mem_commutator (hr : 3 ≤ Module.rank D V)
    (g : SL D V) (hg : IsTransvection D V g.1) :
    g ∈ commutator (SL D V) := by
  obtain ⟨f, v, hv, hfv, hfx⟩ := hg
  by_cases hf0 : f = 0
  · have hg1 : g = 1 := by
      apply Subtype.ext
      apply Units.ext
      apply LinearMap.ext
      intro x
      change (g.1 : V →ₗ[D] V) x = x
      rw [hfx, hf0]
      simp
    rw [hg1]
    exact Subgroup.one_mem _
  · have hex : ∃ x : V, f x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf0 (LinearMap.ext h)
    obtain ⟨x₀, hx₀⟩ := hex
    let w : V := (f x₀)⁻¹ • x₀
    have hfw : f w = 1 := by
      simp [w, map_smul, inv_mul_cancel₀ hx₀]
    obtain ⟨u₀, hu₀⟩ := exists_notMem_span_pair hr v w
    let u : V := u₀ - f u₀ • w
    have hfu : f u = 0 := by
      simp [u, map_sub, map_smul, hfw]
    have hu_not : u ∉ Submodule.span D ({v} : Set V) := by
      intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      apply hu₀
      have hu0_eq : u₀ = c • v + f u₀ • w := by
        calc u₀ = u + f u₀ • w := by simp [u]
          _ = c • v + f u₀ • w := by rw [← hc]
      rw [hu0_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hu0_ne : u ≠ 0 := fun h0 => hu_not (by simp [h0])
    obtain ⟨k, hkv, hku⟩ := exists_linearForm_two hv hu_not 0 1
    let a : SL D V := transvectionSL k v hv hkv
    let b : SL D V := transvectionSL f u hu0_ne hfu
    have hcomm_eq : ⁅a, b⁆ = g := by
      apply Subtype.ext
      apply Units.ext
      apply LinearMap.ext
      intro x
      rw [commutatorElement_def]
      change (a.1 : V →ₗ[D] V) ((b.1 : V →ₗ[D] V) ((a⁻¹.1 : V →ₗ[D] V) ((b⁻¹.1 : V →ₗ[D] V) x))) =
        (g.1 : V →ₗ[D] V) x
      have h1 : (b⁻¹.1 : V →ₗ[D] V) x = x - f x • u := transvectionGL_inv_apply f u hfu x
      have h2 : (a⁻¹.1 : V →ₗ[D] V) (x - f x • u) = x - f x • u - (k x - f x) • v := by
        rw [show (a⁻¹.1 : V →ₗ[D] V) (x - f x • u) = (x - f x • u) - k (x - f x • u) • v from
          transvectionGL_inv_apply k v hkv (x - f x • u),
          map_sub, map_smul, hku, smul_eq_mul, mul_one]
      have h3 : (b.1 : V →ₗ[D] V) (x - f x • u - (k x - f x) • v) = x - (k x - f x) • v := by
        rw [transvectionSL_apply, map_sub, map_sub, map_smul, map_smul, hfu, hfv,
          smul_zero, smul_zero, sub_zero, sub_zero]
        abel
      have h4 : (a.1 : V →ₗ[D] V) (x - (k x - f x) • v) = x + f x • v := by
        rw [transvectionSL_apply, map_sub, map_smul, hkv, smul_zero, sub_zero, sub_smul]
        abel
      rw [h1, h2, h3, h4, hfx x]
    rw [← hcomm_eq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

lemma commutator_SL_eq_top (hr : 3 ≤ Module.rank D V) : commutator (SL D V) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ _
  have hgen : ∀ k (hk : k ∈ SL D V), (⟨k, hk⟩ : SL D V) ∈ commutator (SL D V) := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx => exact transvection_mem_commutator hr ⟨x, Subgroup.subset_closure hx⟩ hx
    | one => exact Subgroup.one_mem _
    | mul x y hx hy ihx ihy => exact Subgroup.mul_mem _ ihx ihy
    | inv x hx ihx => exact Subgroup.inv_mem _ ihx
  exact hgen g hg

lemma commutator_PSL_eq_top (hr : 3 ≤ Module.rank D V) : commutator (PSL D V) = ⊤ := by
  let π : SL D V →* PSL D V := QuotientGroup.mk' (Subgroup.center (SL D V))
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective _
  have htop : Subgroup.map π (⊤ : Subgroup (SL D V)) = ⊤ :=
    by rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hsurj]
  rw [← htop, ← commutator_SL_eq_top hr, _root_.commutator_def, _root_.commutator_def,
    Subgroup.map_commutator, htop]

lemma nontrivial_PSL (hr : 3 ≤ Module.rank D V) : Nontrivial (PSL D V) := by
  obtain ⟨v, hv⟩ := exists_ne_zero_of_rank (D := D) (V := V) hr
  obtain ⟨w, hw⟩ := exists_notMem_span_singleton hr v
  have hw0 : w ≠ 0 := fun h0 => hw (by simp [h0])
  obtain ⟨f, hfv, hfw⟩ := exists_linearForm_two hv hw 0 1
  let t : SL D V := transvectionSL f v hv hfv
  refine ⟨⟨QuotientGroup.mk t, 1, fun h => ?_⟩⟩
  have hmem : t ∈ Subgroup.center (SL D V) := by
    change (QuotientGroup.mk t : PSL D V) = QuotientGroup.mk 1 at h
    rw [QuotientGroup.eq] at h
    simpa using h
  have hfix := (mem_center_iff_forall_smul_line hr t).mp hmem (mkLine w hw0)
  have hspan : (t.1 : V →ₗ[D] V) w ∈ Submodule.span D ({w} : Set V) :=
    (smul_line_eq_self_iff t hw0).mp hfix
  have htw : (t.1 : V →ₗ[D] V) w = w + v := by simp [t, hfw]
  rw [htw] at hspan
  have hv_mem : v ∈ Submodule.span D ({w} : Set V) := by
    have h1 := Submodule.sub_mem _ hspan (Submodule.subset_span (Set.mem_singleton w))
    simpa using h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hv (by simpa using hc.symm)
  apply hw
  have hw_eq : w = c⁻¹ • v := by rw [← hc, inv_smul_smul₀ hc0]
  rw [hw_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))

end PerfectAndNontrivial

end OMA.P_mo_432424

theorem OMA.solution : type_of% @OMA.S_mo_432424.main := by
  intro D V _ _ _ hr
  letI := OMA.P_mo_432424.pslAction hr
  haveI := OMA.P_mo_432424.nontrivial_PSL hr
  haveI := OMA.P_mo_432424.psl_isPreprimitive hr
  exact (OMA.P_mo_432424.iwasawaPSL hr).isSimpleGroup
    (OMA.P_mo_432424.commutator_PSL_eq_top hr)
    (OMA.P_mo_432424.pslAction_faithful hr)
