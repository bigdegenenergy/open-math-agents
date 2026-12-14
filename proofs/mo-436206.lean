import OMAStatements.S_mo_436206
import Mathlib.SetTheory.Cardinal.Continuum

open Cardinal Set Function OMA.S_mo_436206

namespace OMA.P_mo_436206

def Good {α : Type} (μ : Cardinal) (F : Set (Set α)) : Prop :=
  (∀ s ∈ F, #s < μ) ∧ ∀ a : Set α, #a < μ → ∃ s ∈ F, a ⊆ s

theorem allGood (α : Type) (μ : Cardinal) : Good μ {a : Set α | #a < μ} :=
  ⟨fun _ h ↦ h, fun a h ↦ ⟨a, h, Subset.rfl⟩⟩

theorem exactCover (c μ : Cardinal) :
    ∃ F : Set (Set c.out), #F = coveringNumber c μ ∧ Good μ F := by
  let S := {k : Cardinal | ∃ F : Set (Set c.out), #F = k ∧ Good μ F}
  have hS : S.Nonempty := ⟨_, _, rfl, allGood c.out μ⟩
  exact csInf_mem hS

theorem coverLe {c μ d : Cardinal} {F : Set (Set c.out)}
    (hF : Good μ F) (h : #F ≤ d) : coveringNumber c μ ≤ d := by
  let S := {k : Cardinal | ∃ G : Set (Set c.out), #G = k ∧ Good μ G}
  have hS : #F ∈ S := ⟨F, rfl, hF⟩
  exact (csInf_le (OrderBot.bddBelow S) hS).trans h

theorem pullCover {α β : Type} {μ d : Cardinal} (e : α ↪ β)
    (h : ∃ F : Set (Set β), #F ≤ d ∧ Good μ F) :
    ∃ F : Set (Set α), #F ≤ d ∧ Good μ F := by
  obtain ⟨F, hF, hG⟩ := h
  refine ⟨(fun s ↦ e ⁻¹' s) '' F, mk_image_le.trans hF, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (mk_preimage_of_injective _ _ e.injective).trans_lt (hG.1 s hs)
  · intro a ha
    obtain ⟨s, hs, has⟩ := hG.2 (e '' a) (mk_image_le.trans_lt ha)
    exact ⟨_, ⟨s, hs, rfl⟩, fun x hx ↦ has ⟨x, hx, rfl⟩⟩

theorem rawCover {α : Type} {μ ν d : Cardinal} (hd : ℵ₀ ≤ d) (hα : #α ≤ d)
    (hν : ∀ a : Cardinal, a < μ → a ≤ ν) :
    ∃ F : Set (Set α), #F ≤ d ^ ν ∧ Good μ F := by
  classical
  let g (f : ν.out → Option α) : Set α := Option.some ⁻¹' range f
  refine ⟨_, (mk_le_mk_of_subset (t := range g) ?_).trans ?_, allGood α μ⟩
  · intro a ha
    obtain ⟨e⟩ : Nonempty (a ↪ ν.out) := by
      apply (Cardinal.le_def _ _).mp
      simpa using hν _ ha
    let f := extend e (fun x : a ↦ some x.val) (fun _ ↦ none)
    refine ⟨f, Set.ext fun x ↦ ?_⟩
    change (∃ i, f i = some x) ↔ x ∈ a
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : ∃ y, e y = i
      · obtain ⟨y, rfl⟩ := h
        have hy : f (e y) = some y.val := e.injective.extend_apply _ _ _
        simpa [← Option.some.inj (hy.symm.trans hi)] using y.property
      · have hy : f i = none := extend_apply' _ _ _ h
        simp [hy] at hi
    · intro hx
      exact ⟨e ⟨x, hx⟩, e.injective.extend_apply _ _ _⟩
  · refine mk_range_le.trans ?_
    rw [← power_def, mk_out, mk_option]
    exact power_le_power_right (add_le_of_le hd hα (one_le_aleph0.trans hd))

theorem cofInfinite {c : Cardinal} (hc : ℵ₀ ≤ c) : ℵ₀ ≤ c.ord.cof :=
  Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (isSuccLimit_ord hc))

theorem lower {c μ : Cardinal} (hr : μ.IsRegular) (hμ : μ ≤ c) :
    c ≤ coveringNumber c μ ∧ (c.ord.cof < μ → Order.succ c ≤ coveringNumber c μ) := by
  classical
  obtain ⟨F, hF, hG⟩ := exactCover c μ
  have hc := hr.aleph0_le.trans hμ
  have hu : (⋃ s : F, (s : Set c.out)) = Set.univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨s, hs, hxs⟩ := hG.2 {x} (by simpa using hr.nat_lt 1)
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hxs (mem_singleton x)⟩
  have hu' : #(⋃ s : F, (s : Set c.out)) = c := by rw [hu, mk_univ, mk_out]
  have bound {ι : Type} (f : ι → Set c.out) (h : ∀ i, #(f i) < μ) :
      #(⋃ i, f i) ≤ #ι * μ :=
    (mk_iUnion_le f).trans (mul_le_mul_right (ciSup_le' fun i ↦ (h i).le) _)
  constructor
  · rw [← hF]
    by_contra! h
    have hl : #(⋃ s : F, (s : Set c.out)) < c := by
      rcases hμ.lt_or_eq with hm | rfl
      · exact (bound _ fun s : F ↦ hG.1 s s.property).trans_lt (mul_lt_of_lt hc h hm)
      · exact (card_iUnion_lt_iff_forall_of_isRegular hr h).mpr fun s : F ↦ hG.1 s s.property
    exact hl.ne hu'
  · intro hcof
    rw [← hF]
    apply Order.succ_le_of_lt
    by_contra! h
    have hm : μ < c := hμ.lt_of_ne fun he ↦ by
      subst μ
      exact hcof.ne hr.cof_ord
    obtain ⟨e⟩ : Nonempty (F ↪ c.ord.ToType) := by
      apply (Cardinal.le_def _ _).mp
      simpa using h
    letI : Nonempty c.ord.ToType := by
      apply mk_ne_zero_iff.mp
      simpa using (aleph0_pos.trans_le hc).ne'
    letI : NoTopOrder c.ord.ToType :=
      Order.one_lt_cof_iff.mp (by simpa using (one_lt_aleph0.trans_le (cofInfinite hc)))
    obtain ⟨T, hT, hTc⟩ := Order.exists_cof_eq c.ord.ToType
    let U (i : c.ord.ToType) := ⋃ s : {s : F // e s < i}, (s.val : Set c.out)
    have hU (i : c.ord.ToType) : (U i)ᶜ.Nonempty := by
      apply nonempty_compl.mpr
      intro hu
      have hi : #{s : F // e s < i} < c :=
        (mk_le_of_injective (f := fun s : {s : F // e s < i} ↦
          (⟨e s.val, s.property⟩ : Iio i)) fun _ _ hxy ↦
          Subtype.ext (e.injective (congrArg Subtype.val hxy))).trans_lt (mk_Iio_toType_ord_lt i)
      have hsmall := (bound (fun s : {s : F // e s < i} ↦ (s.val : Set c.out))
        (fun s ↦ hG.1 s.val s.val.property)).trans_lt (mul_lt_of_lt hc hi hm)
      change #(U i) < c at hsmall
      simp [hu] at hsmall
    let p (i : T) := (hU i).choose
    have hp : #(range p) < μ := mk_range_le.trans_lt (by simpa [hTc] using hcof)
    obtain ⟨s, hs, hps⟩ := hG.2 (range p) hp
    obtain ⟨j, hj⟩ := exists_not_le (e ⟨s, hs⟩)
    obtain ⟨i, hi, hji⟩ := hT j
    exact (hU i).choose_spec
      (mem_iUnion.mpr ⟨⟨⟨s, hs⟩, (lt_of_not_ge hj).trans_le hji⟩, hps ⟨⟨i, hi⟩, rfl⟩⟩)

theorem countableCover {c : Cardinal} (hc : (2 : Cardinal) ^ ℵ₀ ≤ c) :
    coveringNumber c ℵ₁ = c ^ ℵ₀ := by
  have hc₁ : ℵ₁ ≤ c := aleph_one_le_continuum.trans hc
  have hc₀ := aleph0_lt_aleph_one.le.trans hc₁
  obtain ⟨G, hG, hg⟩ := rawCover (α := c.out) hc₀ (by simp) (fun _ h ↦ lt_aleph_one_iff.mp h)
  refine (coverLe hg hG).antisymm ?_
  obtain ⟨F, hF, hf⟩ := exactCover c ℵ₁
  let f (g : Σ s : F, ℕ → (s : Set c.out)) (n : ℕ) : c.out := (g.2 n).val
  have hs : Surjective f := by
    intro g
    obtain ⟨s, hsf, hgs⟩ := hf.2 (range g) (lt_aleph_one_iff.mpr (mk_range_le.trans_eq mk_nat))
    exact ⟨⟨⟨s, hsf⟩, fun n ↦ ⟨g n, hgs ⟨n, rfl⟩⟩⟩, rfl⟩
  have hsum : (sum fun s : F ↦ #(ℕ → (s : Set c.out))) ≤ #F * (2 ^ ℵ₀) := by
    refine (sum_le_mk_mul_iSup _).trans (mul_le_mul_right (ciSup_le' fun s ↦ ?_) _)
    rw [← power_def, mk_nat]
    exact (power_le_power_right (lt_aleph_one_iff.mp (hf.1 s s.property))).trans_eq (by
      rw [aleph0_power_aleph0, two_power_aleph0])
  have hlarge : (2 : Cardinal) ^ ℵ₀ ≤ #F := hc.trans ((lower isRegular_aleph_one hc₁).1.trans_eq hF.symm)
  rw [← hF]
  have hp : #(ℕ → c.out) = c ^ ℵ₀ := by rw [← power_def, mk_nat, mk_out]
  rw [← hp]
  refine (mk_le_of_surjective hs).trans ?_
  rw [mk_sigma]
  exact hsum.trans (mul_le_of_le (hc₀.trans ((lower isRegular_aleph_one hc₁).1.trans_eq hF.symm)) le_rfl hlarge)

theorem formula {μ ν θ : Cardinal} (hr : μ.IsRegular) (hμ : μ ≤ θ) (hθ : θ ^ ν = θ)
    (hν : ∀ a : Cardinal, a < μ → a ≤ ν)
    (hsmall : ∀ c : Cardinal, θ ≤ c → c.ord.cof < μ → coveringNumber c μ ≤ Order.succ c) :
    ∀ c : Cardinal, θ ≤ c →
      coveringNumber c μ = if μ ≤ c.ord.cof then c else Order.succ c := by
  classical
  have hb {α : Type} (ha : #α ≤ θ) : ∃ F : Set (Set α), #F ≤ θ ∧ Good μ F := by
    rw [← hθ] at ⊢
    exact rawCover (hr.aleph0_le.trans hμ) ha hν
  intro c
  induction c using Cardinal.lt_wf.induction with
  | h c ih =>
    intro hc
    have hl := lower hr (hμ.trans hc)
    split_ifs with hcf
    · refine le_antisymm ?_ hl.1
      apply Exists.elim (pullCover (α := c.out) (β := c.ord.ToType) (μ := μ) (d := c)
        (Classical.choice ((Cardinal.le_def _ _).mp (by simp))) ?_) fun F hF ↦ coverLe hF.2 hF.1
      have hlocal (i : c.ord.ToType) : ∃ F : Set (Set (Iio i)), #F ≤ c ∧ Good μ F := by
        let d := #(Iio i)
        have hdc : d < c := mk_Iio_toType_ord_lt i
        by_cases hd : θ ≤ d
        · obtain ⟨F, hF, hgood⟩ := exactCover d μ
          have hFc : #F ≤ c := by
            rw [hF, ih d hdc hd]
            split_ifs
            · exact hdc.le
            · exact Order.succ_le_of_lt hdc
          exact pullCover (outMkEquiv (α := Iio i)).symm.toEmbedding ⟨F, hFc, hgood⟩
        · obtain ⟨F, hF, hgood⟩ := hb (le_of_not_ge hd)
          exact ⟨F, hF.trans hc, hgood⟩
      choose F hF hgood using hlocal
      let f (p : Σ i, F i) : Set c.ord.ToType := Subtype.val '' p.2.val
      refine ⟨range f, (mk_range_le.trans ?_), ?_, ?_⟩
      · rw [mk_sigma]
        refine (sum_le_mk_mul_iSup _).trans ?_
        rw [mk_ord_toType]
        exact mul_le_of_le (hr.aleph0_le.trans (hμ.trans hc)) le_rfl (ciSup_le' hF)
      · rintro _ ⟨⟨i, s⟩, rfl⟩
        exact mk_image_le.trans_lt ((hgood i).1 s s.property)
      · intro a ha
        obtain ⟨i, hi⟩ := (not_isCofinal_iff (s := a)).mp (fun hf ↦
          (ha.trans_le hcf).not_ge (by simpa using Order.cof_le hf))
        obtain ⟨s, hs, hsub⟩ := (hgood i).2 (Subtype.val ⁻¹' a)
          ((mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt ha)
        exact ⟨_, ⟨⟨i, ⟨s, hs⟩⟩, rfl⟩, fun x hx ↦ ⟨⟨x, hi x hx⟩, hsub hx, rfl⟩⟩
    · exact (hsmall c hc (lt_of_not_ge hcf)).antisymm (hl.2 (lt_of_not_ge hcf))

theorem powerClosed (b ν : Cardinal) (hν : ℵ₀ ≤ ν) : (b ^ ν) ^ ν = b ^ ν := by
  rw [← power_mul, mul_eq_self hν]

end OMA.P_mo_436206

open OMA.P_mo_436206

theorem OMA.solution : type_of% @OMA.S_mo_436206.main := by
  classical
  refine ⟨fun _ _ ↦ lower, fun _ ↦ countableCover, ?_, ?_⟩
  · intro κ
    let θ := max κ 2 ^ ℵ₀
    have hθ : (2 : Cardinal) ^ ℵ₀ ≤ θ := power_le_power_right (le_max_right _ _)
    have hμ : ℵ₁ ≤ θ := aleph_one_le_continuum.trans hθ
    constructor
    · constructor
      · intro h c hc hcf
        exact (countableCover (hθ.trans hc)).trans_le (h c hc hcf).le
      · intro h c hc hcf
        rw [← countableCover (hθ.trans hc)]
        exact (h c hc hcf).antisymm ((lower isRegular_aleph_one (hμ.trans hc)).2
          (hcf.symm ▸ aleph0_lt_aleph_one))
    · constructor
      · intro h
        apply formula isRegular_aleph_one hμ (powerClosed _ _ le_rfl)
          (fun _ ha ↦ lt_aleph_one_iff.mp ha)
        intro c hc hcf
        exact h c hc ((lt_aleph_one_iff.mp hcf).antisymm
          (cofInfinite (aleph0_lt_aleph_one.le.trans (hμ.trans hc))))
      · intro h c hc hcf
        rw [h c hc, hcf, if_neg aleph0_lt_aleph_one.not_ge]
  · intro κ μ hr
    let θ := max (max κ μ) 2 ^ μ
    have hμ : μ ≤ θ := ((le_max_right κ μ).trans (le_max_left _ 2)).trans
      (self_le_power _ (one_le_aleph0.trans hr.aleph0_le))
    constructor
    · exact formula hr hμ (powerClosed _ _ hr.aleph0_le) (fun _ h ↦ h.le)
    · intro h c hc hcf
      rw [h c hc, if_neg hcf.not_ge]
