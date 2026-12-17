import OMAStatements.S_mo_369828
import Mathlib

open OMA.S_mo_369828

namespace OMA.P_mo_369828

open Bundle

theorem part3 {X : Type} [TopologicalSpace X] (μ : ℝ × X → X) (hc : Continuous μ)
    (h1 : ∀ x, μ (1, x) = x) (hm : ∀ s t x, μ (s, μ (t, x)) = μ (s * t, x)) :
    let p : X → X := fun x => μ (0, x)
    Continuous p ∧ (∀ x, p (p x) = p x) ∧
      Nonempty (ContinuousMap.HomotopyEquiv X (Set.range p)) ∧
      (ConnectedSpace X ↔ ConnectedSpace (Set.range p)) := by
  intro p
  have hp : Continuous p := hc.comp (continuous_const.prodMk continuous_id)
  have hpp : ∀ x, p (p x) = p x := fun x => by simp only [p]; rw [hm, mul_zero]
  let f : C(X, Set.range p) := ⟨fun x => ⟨p x, x, rfl⟩, hp.subtype_mk _⟩
  let g : C(Set.range p, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hfs : Function.Surjective f := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  let Hh : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X) :=
    { toFun := fun q => μ ((q.1 : ℝ), q.2)
      continuous_toFun := hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)
      map_zero_left := fun x => by simp [f, g, p]
      map_one_left := fun x => by simpa using h1 x }
  refine ⟨hp, hpp, ⟨⟨f, g, ⟨Hh⟩, ?_⟩⟩, ?_⟩
  · have : f.comp g = ContinuousMap.id _ := by
      ext ⟨y, x, rfl⟩
      simp [f, g, hpp]
    rw [this]
  · constructor
    · intro hX
      exact hfs.connectedSpace f.continuous
    · intro hR
      obtain ⟨⟨_, x0, rfl⟩⟩ := hR.toNonempty
      have hC : IsConnected (Set.range p) := isConnected_iff_connectedSpace.2 hR
      refine connectedSpace_iff_univ.2 ⟨⟨x0, trivial⟩, ?_⟩
      refine isPreconnected_of_forall (p x0) fun y _ =>
        ⟨Set.range p ∪ Set.range (fun t : ℝ => μ (t, y)), Set.subset_univ _,
          Or.inl ⟨x0, rfl⟩, Or.inr ⟨1, h1 y⟩, ?_⟩
      exact hC.isPreconnected.union (p y) ⟨y, rfl⟩ ⟨0, rfl⟩
        (isPreconnected_range (hc.comp (continuous_id.prodMk continuous_const)))

section VB

variable {B F : Type} {E : B → Type} [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

theorem triv_smul (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet)
    (c : ℝ) (v : E b) : (e ⟨b, c • v⟩).2 = c • (e ⟨b, v⟩).2 := by
  rw [e.apply_eq_prod_continuousLinearEquivAt ℝ b hb, e.apply_eq_prod_continuousLinearEquivAt ℝ b hb,
    map_smul]

theorem cont_smul : Continuous (fun q : ℝ × TotalSpace F E =>
    (TotalSpace.mk q.2.proj (q.1 • q.2.snd) : TotalSpace F E)) := by
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨((FiberBundle.continuous_proj F E).comp continuous_snd).continuousAt, ?_⟩
  have hq0 : q0.2 ∈ (trivializationAt F E q0.2.proj).source :=
    FiberBundle.mem_trivializationAt_proj_source
  refine ContinuousAt.congr (f := fun q : ℝ × TotalSpace F E =>
    q.1 • ((trivializationAt F E q0.2.proj) q.2).2) ?_ ?_
  · exact continuousAt_fst.smul ((continuous_snd.continuousAt.comp
      ((trivializationAt F E q0.2.proj).toOpenPartialHomeomorph.continuousAt hq0)).comp
      continuousAt_snd)
  · filter_upwards [((trivializationAt F E q0.2.proj).open_source.preimage continuous_snd).mem_nhds
      hq0] with q hq
    exact (triv_smul _ ((trivializationAt F E q0.2.proj).mem_source.1 hq) q.1 q.2.snd).symm

theorem part1 :
      Continuous (Bundle.zeroSection F E) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Bundle.TotalSpace F E) B) ∧
      (ConnectedSpace (Bundle.TotalSpace F E) ↔ ConnectedSpace B) ∧
      (let μ : ℝ × Bundle.TotalSpace F E → Bundle.TotalSpace F E :=
        fun q => Bundle.TotalSpace.mk q.2.proj (q.1 • q.2.snd)
       Continuous μ ∧
       (∀ x, μ (1, x) = x) ∧
       (∀ s t x, μ (s, μ (t, x)) = μ (s * t, x)) ∧
       Set.range (fun x => μ (0, x)) = Set.range (Bundle.zeroSection F E)) := by
  let μ : ℝ × Bundle.TotalSpace F E → Bundle.TotalSpace F E :=
    fun q => Bundle.TotalSpace.mk q.2.proj (q.1 • q.2.snd)
  have hc : Continuous μ := cont_smul
  have h1 : ∀ x, μ (1, x) = x := fun x => by simp [μ]
  have hm : ∀ s t x, μ (s, μ (t, x)) = μ (s * t, x) := fun s t x => by simp [μ, mul_smul]
  have hr : Set.range (fun x => μ (0, x)) = Set.range (Bundle.zeroSection F E) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.proj, by simp [μ, zeroSection]⟩
    · rintro ⟨b, rfl⟩
      exact ⟨zeroSection F E b, by simp [μ, zeroSection]⟩
  obtain ⟨-, -, ⟨H⟩, hconn⟩ := part3 μ hc h1 hm
  let φ : Set.range (fun x => μ (0, x)) ≃ₜ B :=
    { toFun := fun y => y.1.proj
      invFun := fun b => ⟨zeroSection F E b, hr ▸ ⟨b, rfl⟩⟩
      left_inv := by
        rintro ⟨y, x, rfl⟩
        apply Subtype.ext
        simp [μ, zeroSection]
      right_inv := fun b => rfl
      continuous_toFun := (FiberBundle.continuous_proj F E).comp continuous_subtype_val
      continuous_invFun := (Bundle.Trivialization.continuous_zeroSection ℝ (F := F) (E := E)).subtype_mk _ }
  exact ⟨Bundle.Trivialization.continuous_zeroSection ℝ (F := F) (E := E), ⟨H.trans φ.toHomotopyEquiv⟩, hconn.trans φ.connectedSpace_iff,
    hc, h1, hm, hr⟩

theorem part2 [T1Space B] [Nonempty B] [Nontrivial F] : ¬ CompactSpace (TotalSpace F E) := by
  intro hK
  obtain ⟨b⟩ := ‹Nonempty B›
  have hb : b ∈ (trivializationAt F E b).baseSet := FiberBundle.mem_baseSet_trivializationAt F E b
  have hS : IsCompact (TotalSpace.proj ⁻¹' {b} : Set (TotalSpace F E)) :=
    (isClosed_singleton.preimage (FiberBundle.continuous_proj F E)).isCompact
  have hsub : (TotalSpace.proj ⁻¹' {b} : Set (TotalSpace F E)) ⊆ (trivializationAt F E b).source := by
    intro z hz
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
    exact (trivializationAt F E b).mem_source.2 (hz ▸ hb)
  have hK2 : IsCompact ((fun z => ((trivializationAt F E b) z).2) ''
      (TotalSpace.proj ⁻¹' {b} : Set (TotalSpace F E))) :=
    hS.image_of_continuousOn ((continuous_snd.comp_continuousOn
      (trivializationAt F E b).continuousOn).mono hsub)
  apply noncompact_univ F
  convert hK2
  symm
  refine Set.eq_univ_of_forall fun v => ⟨_, ?_, congrArg Prod.snd
    ((trivializationAt F E b).apply_symm_apply' (x := v) hb)⟩
  exact (trivializationAt F E b).proj_symm_apply' hb

end VB

theorem mobius_vanish (σ : CircleBase → MobiusTotal) (hσ : Continuous σ)
    (hs : ∀ b, mobiusProj (σ b) = b) : ∃ b, σ b = mobiusZero b := by
  have hk1 : ∀ k : ℤ, ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := fun k => by rw [← mul_zpow]; norm_num
  obtain ⟨f, hfc, hf⟩ : ∃ f : MobiusTotal → ℝ, Continuous f ∧
      ∀ t v, f (Quotient.mk mobiusSetoid (t, v)) = v * Real.cos (Real.pi * t) := by
    refine ⟨Quotient.lift (fun p : ℝ × ℝ => p.2 * Real.cos (Real.pi * p.1)) ?_, ?_, fun _ _ => rfl⟩
    · rintro ⟨t1, v1⟩ ⟨t2, v2⟩ ⟨k, h1, h2⟩
      simp only at h1 h2 ⊢
      rw [h1, h2, show Real.pi * (t1 + k) = Real.pi * t1 + k * Real.pi by ring,
        Real.cos_add_int_mul_pi]
      linear_combination (-(v1 * Real.cos (Real.pi * t1))) * hk1 k
    · exact (continuous_snd.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_fst))).quotient_lift _
  obtain ⟨g, hgc, hg⟩ : ∃ g : MobiusTotal → ℝ, Continuous g ∧
      ∀ t v, g (Quotient.mk mobiusSetoid (t, v)) = v * Real.sin (Real.pi * t) := by
    refine ⟨Quotient.lift (fun p : ℝ × ℝ => p.2 * Real.sin (Real.pi * p.1)) ?_, ?_, fun _ _ => rfl⟩
    · rintro ⟨t1, v1⟩ ⟨t2, v2⟩ ⟨k, h1, h2⟩
      simp only at h1 h2 ⊢
      rw [h1, h2, show Real.pi * (t1 + k) = Real.pi * t1 + k * Real.pi by ring,
        Real.sin_add_int_mul_pi]
      linear_combination (-(v1 * Real.sin (Real.pi * t1))) * hk1 k
    · exact (continuous_snd.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_fst))).quotient_lift _
  have hw : ∀ t : ℝ, ∃ w, σ (Quotient.mk circleSetoid t) = Quotient.mk mobiusSetoid (t, w) := by
    intro t
    obtain ⟨q, hq⟩ := Quotient.exists_rep (σ (Quotient.mk circleSetoid t))
    have h := hs (Quotient.mk circleSetoid t)
    rw [← hq] at h
    change Quotient.mk circleSetoid q.1 = Quotient.mk circleSetoid t at h
    obtain ⟨k, hk⟩ := Quotient.exact h
    refine ⟨(-1 : ℝ) ^ k * q.2, ?_⟩
    rw [← hq]
    exact Quotient.sound ⟨k, hk, rfl⟩
  let H : ℝ → ℝ := fun t => f (σ (Quotient.mk circleSetoid t)) * Real.cos (Real.pi * t) +
    g (σ (Quotient.mk circleSetoid t)) * Real.sin (Real.pi * t)
  have hcont : Continuous H := by
    have h1 : Continuous fun t : ℝ => σ (Quotient.mk circleSetoid t) :=
      hσ.comp continuous_quotient_mk'
    exact ((hfc.comp h1).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      ((hgc.comp h1).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hval : ∀ t w, σ (Quotient.mk circleSetoid t) = Quotient.mk mobiusSetoid (t, w) → H t = w := by
    intro t w htw
    simp only [H, htw, hf, hg]
    linear_combination w * Real.sin_sq_add_cos_sq (Real.pi * t)
  have h01 : H 1 = - H 0 := by
    have e1 : Quotient.mk circleSetoid 1 = Quotient.mk circleSetoid 0 :=
      Quotient.sound ⟨-1, by norm_num⟩
    simp only [H, e1, mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
    ring
  have hmem : (0 : ℝ) ∈ Set.uIcc (H 0) (H 1) := by
    rw [h01, Set.mem_uIcc]
    rcases le_total (H 0) 0 with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont.continuousOn hmem
  obtain ⟨w, hw'⟩ := hw t
  refine ⟨Quotient.mk circleSetoid t, ?_⟩
  rw [hw', show w = 0 by rw [← hval t w hw']; exact ht]
  rfl

theorem part4 :
    (ConnectedSpace (CircleBase × ℝ) ∧
     ConnectedSpace MobiusTotal ∧
     Continuous mobiusProj ∧
     Continuous mobiusZero ∧
     (∀ b, mobiusProj (mobiusZero b) = b) ∧
     Continuous mobiusScale ∧
     (∀ x, mobiusScale (1, x) = x) ∧
     (∀ s t x, mobiusScale (s, mobiusScale (t, x)) = mobiusScale (s * t, x)) ∧
     Nonempty (Set.range (fun x => mobiusScale (0, x)) ≃ₜ CircleBase) ∧
     (∃ σ : CircleBase → CircleBase × ℝ,
       Continuous σ ∧ (∀ b, (σ b).1 = b) ∧ (∀ b, (σ b).2 ≠ 0)) ∧
     (∀ σ : CircleBase → MobiusTotal,
       Continuous σ → (∀ b, mobiusProj (σ b) = b) → ∃ b, σ b = mobiusZero b)) := by
  have hP : Continuous mobiusProj :=
    (continuous_quotient_mk'.comp continuous_fst).quotient_lift _
  have hZ : Continuous mobiusZero :=
    (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)).quotient_lift _
  have hPZ : ∀ b, mobiusProj (mobiusZero b) = b := fun b => Quotient.inductionOn b fun t => rfl
  have hS : Continuous mobiusScale := by
    refine (isQuotientMap_quotient_mk' (s := mobiusSetoid)).continuous_lift_prod_right ?_
    show Continuous fun p : ℝ × (ℝ × ℝ) => Quotient.mk mobiusSetoid (p.2.1, p.1 * p.2.2)
    exact continuous_quotient_mk'.comp (continuous_snd.fst.prodMk
      (continuous_fst.mul continuous_snd.snd))
  have hZmem : ∀ b, mobiusZero b ∈ Set.range (fun x => mobiusScale (0, x)) := fun b =>
    ⟨mobiusZero b, Quotient.inductionOn b fun t => by
      show Quotient.mk mobiusSetoid (t, 0 * 0) = Quotient.mk mobiusSetoid (t, 0)
      rw [mul_zero]⟩
  refine ⟨inferInstance, inferInstance, hP, hZ, hPZ, hS, ?_, ?_, ⟨?_⟩,
    ⟨fun b => (b, 1), continuous_id.prodMk continuous_const, fun _ => rfl, fun _ => one_ne_zero⟩,
    mobius_vanish⟩
  · intro x
    induction x using Quotient.inductionOn with
    | h p =>
      show Quotient.mk mobiusSetoid (p.1, 1 * p.2) = Quotient.mk mobiusSetoid p
      rw [one_mul]
  · intro s t x
    induction x using Quotient.inductionOn with
    | h p =>
      show Quotient.mk mobiusSetoid (p.1, s * (t * p.2)) =
        Quotient.mk mobiusSetoid (p.1, s * t * p.2)
      rw [mul_assoc]
  · exact
    { toFun := fun y => mobiusProj y.1
      invFun := fun b => ⟨mobiusZero b, hZmem b⟩
      left_inv := by
        rintro ⟨y, x, rfl⟩
        apply Subtype.ext
        induction x using Quotient.inductionOn with
        | h p =>
          show Quotient.mk mobiusSetoid (p.1, 0) = Quotient.mk mobiusSetoid (p.1, 0 * p.2)
          rw [zero_mul]
      right_inv := hPZ
      continuous_toFun := hP.comp continuous_subtype_val
      continuous_invFun := hZ.subtype_mk _ }

end OMA.P_mo_369828

open OMA.P_mo_369828 in
theorem OMA.solution : type_of% @OMA.S_mo_369828.main := by
  refine ⟨?_, ?_, ?_, part4⟩
  · intro B F E _ _ _ _ _ _ _ _ _
    exact part1
  · intro B F E _ _ _ _ _ _ _ _ _ _ _ _
    exact part2
  · intro X _ μ hc h1 hm
    exact part3 μ hc h1 hm
