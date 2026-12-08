import OMAStatements.S_mo_151069

open OMA.S_mo_151069
open Topology Filter Set

namespace OMA.P_mo_151069

section IntervalCharts

structure IChart (F : Type) [TopologicalSpace F] where
  toFun : Ioo (0 : ℝ) 1 → F
  isOpenEmbedding : IsOpenEmbedding toFun

variable {F : Type} [TopologicalSpace F]

def IChart.range (c : IChart F) : Set F := Set.range c.toFun

lemma IChart.isOpen_range (c : IChart F) : IsOpen c.range :=
  c.isOpenEmbedding.isOpen_range

lemma IChart.nonempty_range (c : IChart F) : c.range.Nonempty :=
  ⟨c.toFun ⟨1 / 2, by norm_num⟩, mem_range_self _⟩

lemma IChart.isConnected_range (c : IChart F) : IsConnected c.range := by
  have h01 : IsConnected (Ioo (0 : ℝ) 1) := isConnected_Ioo (by norm_num)
  have : ConnectedSpace (Ioo (0 : ℝ) 1) := Subtype.connectedSpace h01
  exact _root_.isConnected_range c.isOpenEmbedding.continuous

open Classical in
noncomputable def IChart.inv (c : IChart F) (x : F) : ℝ :=
  if h : x ∈ c.range then (Classical.choose h).1 else 0

lemma IChart.inv_mem (c : IChart F) {x : F} (hx : x ∈ c.range) :
    c.inv x ∈ Ioo (0 : ℝ) 1 := by
  simp only [IChart.inv, dif_pos hx]
  exact (Classical.choose hx).2

lemma IChart.apply_inv (c : IChart F) {x : F} (hx : x ∈ c.range) :
    c.toFun ⟨c.inv x, c.inv_mem hx⟩ = x := by
  simp only [IChart.inv, dif_pos hx]
  exact Classical.choose_spec hx

lemma IChart.inv_apply (c : IChart F) (t : Ioo (0 : ℝ) 1) :
    c.inv (c.toFun t) = t.1 := by
  have hx : c.toFun t ∈ c.range := mem_range_self t
  have h := c.apply_inv hx
  exact congrArg Subtype.val (c.isOpenEmbedding.injective h)

lemma IChart.injOn_inv (c : IChart F) : InjOn c.inv c.range := by
  intro x hx y hy hxy
  have h1 := c.apply_inv hx
  have h2 := c.apply_inv hy
  rw [← h1, ← h2]
  exact congrArg c.toFun (Subtype.ext hxy)

lemma IChart.continuousOn_inv (c : IChart F) : ContinuousOn c.inv c.range := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let t : Ioo (0 : ℝ) 1 := ⟨c.inv x, c.inv_mem hx⟩
  have ht : c.toFun t = x := c.apply_inv hx
  let V : Set (Ioo (0 : ℝ) 1) := {s | dist s.1 t.1 < ε}
  have hV_open : IsOpen V := by
    have : V = Subtype.val ⁻¹' Metric.ball t.1 ε := by
      ext s; simp only [V, mem_setOf_eq, mem_preimage, Metric.mem_ball]
    rw [this]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  have hU_open : IsOpen (c.toFun '' V) := c.isOpenEmbedding.isOpenMap V hV_open
  have hxU : x ∈ c.toFun '' V := ⟨t, by simp [V, hε], ht⟩
  have hmem : c.toFun '' V ∈ 𝓝[c.range] x :=
    nhdsWithin_le_nhds (hU_open.mem_nhds hxU)
  filter_upwards [hmem] with y hy
  rcases hy with ⟨s, hs, rfl⟩
  simpa [V, t, c.inv_apply s] using hs

def IChart.flip (c : IChart F) : IChart F where
  toFun := fun t => c.toFun ⟨1 - t.1, by
    constructor <;> linarith [t.2.1, t.2.2]⟩
  isOpenEmbedding := by
    let fl : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 :=
      { toFun := fun t => ⟨1 - t.1, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
        invFun := fun t => ⟨1 - t.1, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
        left_inv := fun t => Subtype.ext (by ring)
        right_inv := fun t => Subtype.ext (by ring)
        continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _ }
    exact c.isOpenEmbedding.comp fl.isOpenEmbedding

lemma IChart.flip_range (c : IChart F) : c.flip.range = c.range := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact mem_range_self _
  · rintro ⟨t, rfl⟩
    refine ⟨⟨1 - t.1, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩, ?_⟩
    simp only [IChart.flip]
    congr 1
    exact Subtype.ext (by ring)

lemma IChart.flip_inv (c : IChart F) {x : F} (hx : x ∈ c.range) :
    c.flip.inv x = 1 - c.inv x := by
  have hx' : x ∈ c.flip.range := by rwa [c.flip_range]
  have h := c.flip.apply_inv hx'
  have h' : c.toFun ⟨1 - c.flip.inv x, by
      have hm := c.flip.inv_mem hx'
      constructor <;> linarith [hm.1, hm.2]⟩ = x := h
  have hinv := c.inv_apply ⟨1 - c.flip.inv x, by
      have hm := c.flip.inv_mem hx'
      constructor <;> linarith [hm.1, hm.2]⟩
  rw [h'] at hinv
  linarith

end IntervalCharts

section MaximalInterval

lemma exists_max_Ioo {S : Set ℝ} (hS_open : IsOpen S) (hS_sub : S ⊆ Ioo (0 : ℝ) 1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < x₀ ∧ x₀ < b ∧ b ≤ 1 ∧ Ioo a b ⊆ S ∧ a ∉ S ∧ b ∉ S := by
  let A : Set ℝ := {t | Icc t x₀ ⊆ S}
  let B : Set ℝ := {t | Icc x₀ t ⊆ S}
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open x₀ hx₀
  have hA_ne : A.Nonempty := ⟨x₀, by simp [A, hx₀]⟩
  have hB_ne : B.Nonempty := ⟨x₀, by simp [B, hx₀]⟩
  have hA_bdd : BddBelow A := ⟨0, fun t ht => by
    by_contra hlt
    push Not at hlt
    have h0 : (0 : ℝ) ∈ Icc t x₀ := ⟨hlt.le, (hS_sub hx₀).1.le⟩
    exact (hS_sub (ht h0)).1.ne' rfl⟩
  have hB_bdd : BddAbove B := ⟨1, fun t ht => by
    by_contra hlt
    push Not at hlt
    have h1 : (1 : ℝ) ∈ Icc x₀ t := ⟨(hS_sub hx₀).2.le, hlt.le⟩
    exact (hS_sub (ht h1)).2.ne rfl⟩
  let a := sInf A
  let b := sSup B
  have ha0 : 0 ≤ a := le_csInf hA_ne (fun t ht => by
    by_contra hlt
    push Not at hlt
    have h0 : (0 : ℝ) ∈ Icc t x₀ := ⟨hlt.le, (hS_sub hx₀).1.le⟩
    exact (hS_sub (ht h0)).1.ne' rfl)
  have hb1 : b ≤ 1 := csSup_le hB_ne (fun t ht => by
    by_contra hlt
    push Not at hlt
    have h1 : (1 : ℝ) ∈ Icc x₀ t := ⟨(hS_sub hx₀).2.le, hlt.le⟩
    exact (hS_sub (ht h1)).2.ne rfl)
  have hax₀ : a < x₀ := by
    have hmem : x₀ - ε / 2 ∈ A := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, hε]
    exact lt_of_le_of_lt (csInf_le hA_bdd hmem) (by linarith)
  have hx₀b : x₀ < b := by
    have hmem : x₀ + ε / 2 ∈ B := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, hε]
    exact lt_of_lt_of_le (by linarith) (le_csSup hB_bdd hmem)
  have hIoo : Ioo a b ⊆ S := by
    intro y hy
    rcases le_total y x₀ with hyx | hxy
    · obtain ⟨t, htA, hty⟩ := exists_lt_of_csInf_lt hA_ne hy.1
      exact htA ⟨hty.le, hyx⟩
    · obtain ⟨t, htB, hyt⟩ := exists_lt_of_lt_csSup hB_ne hy.2
      exact htB ⟨hxy, hyt.le⟩
  have ha_not : a ∉ S := by
    intro haS
    obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hS_open a haS
    have hmem : a - δ / 2 ∈ A := by
      intro y hy
      rcases le_or_gt y (a + δ / 2) with hya | hya
      · apply hδball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hδ]
      · exact hIoo ⟨by linarith, lt_of_le_of_lt hy.2 hx₀b⟩
    have := csInf_le hA_bdd hmem
    linarith
  have hb_not : b ∉ S := by
    intro hbS
    obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hS_open b hbS
    have hmem : b + δ / 2 ∈ B := by
      intro y hy
      rcases le_or_gt (b - δ / 2) y with hby | hby
      · apply hδball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.2, hδ]
      · exact hIoo ⟨lt_of_lt_of_le hax₀ hy.1, by linarith⟩
    have := le_csSup hB_bdd hmem
    linarith
  exact ⟨a, b, ha0, hax₀, hx₀b, hb1, hIoo, ha_not, hb_not⟩

lemma max_Ioo_eq_of_inter {S : Set ℝ} {a b a' b' : ℝ}
    (h1 : Ioo a b ⊆ S) (ha : a ∉ S) (hb : b ∉ S)
    (h2 : Ioo a' b' ⊆ S) (ha' : a' ∉ S) (hb' : b' ∉ S)
    (hinter : (Ioo a b ∩ Ioo a' b').Nonempty) : a = a' ∧ b = b' := by
  rcases hinter with ⟨x, ⟨hax, hxb⟩, ⟨ha'x, hxb'⟩⟩
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ha' (h1 ⟨hlt, lt_trans ha'x hxb⟩)
    · exact ha (h2 ⟨hgt, lt_trans hax hxb'⟩)
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hb (h2 ⟨lt_trans ha'x hxb, hlt⟩)
    · exact hb' (h1 ⟨lt_trans hax hxb', hgt⟩)

end MaximalInterval

section TransitionAnalysis

variable {F : Type} [TopologicalSpace F]

def overlapSet (f g : IChart F) : Set ℝ :=
  {t : ℝ | ∃ ht : t ∈ Ioo (0 : ℝ) 1, f.toFun ⟨t, ht⟩ ∈ g.range}

noncomputable def transMap (f g : IChart F) (t : ℝ) : ℝ :=
  if ht : t ∈ Ioo (0 : ℝ) 1 then g.inv (f.toFun ⟨t, ht⟩) else 0

lemma isOpen_overlapSet (f g : IChart F) : IsOpen (overlapSet f g) := by
  have h1 : IsOpen (f.toFun ⁻¹' g.range) :=
    g.isOpen_range.preimage f.isOpenEmbedding.continuous
  rw [isOpen_induced_iff] at h1
  rcases h1 with ⟨U, hU, hEq⟩
  have h2 : overlapSet f g = U ∩ Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨ht, hmem⟩
      have : (⟨t, ht⟩ : Ioo (0 : ℝ) 1) ∈ Subtype.val ⁻¹' U := by
        rw [hEq]; exact hmem
      exact ⟨this, ht⟩
    · rintro ⟨htU, ht⟩
      refine ⟨ht, ?_⟩
      have : (⟨t, ht⟩ : Ioo (0 : ℝ) 1) ∈ f.toFun ⁻¹' g.range := by
        rw [← hEq]; exact htU
      exact this
  rw [h2]
  exact hU.inter isOpen_Ioo

lemma overlapSet_subset (f g : IChart F) : overlapSet f g ⊆ Ioo (0 : ℝ) 1 :=
  fun _ ⟨ht, _⟩ => ht

lemma transMap_mem (f g : IChart F) {t : ℝ} (ht : t ∈ overlapSet f g) :
    transMap f g t ∈ Ioo (0 : ℝ) 1 := by
  rcases ht with ⟨ht01, hmem⟩
  simp only [transMap, dif_pos ht01]
  exact g.inv_mem hmem

lemma apply_transMap (f g : IChart F) {t : ℝ} (ht : t ∈ overlapSet f g) :
    g.toFun ⟨transMap f g t, transMap_mem f g ht⟩ = f.toFun ⟨t, ht.1⟩ := by
  rcases ht with ⟨ht01, hmem⟩
  simp only [transMap, dif_pos ht01]
  exact g.apply_inv hmem

lemma continuousOn_transMap (f g : IChart F) : ContinuousOn (transMap f g) (overlapSet f g) := by
  intro t ht
  have h01 : t ∈ Ioo (0 : ℝ) 1 := ht.1
  let φ : ℝ → F := fun s => if hs : s ∈ Ioo (0 : ℝ) 1 then f.toFun ⟨s, hs⟩ else f.toFun ⟨t, h01⟩
  have hφ_eq : ∀ s ∈ overlapSet f g, transMap f g s = g.inv (φ s) := by
    intro s hs
    simp only [transMap, φ, dif_pos hs.1]
  have hφ_cont : ContinuousAt φ t := by
    have hcont_sub : ContinuousAt (fun s : Ioo (0 : ℝ) 1 => f.toFun s) ⟨t, h01⟩ :=
      f.isOpenEmbedding.continuous.continuousAt
    let ι : ℝ → Ioo (0 : ℝ) 1 := fun s =>
      ⟨if s ∈ Ioo (0 : ℝ) 1 then s else t, by
        split_ifs with hs
        · exact hs
        · exact h01⟩
    have hι_cont : ContinuousAt ι t := by
      rw [ContinuousAt, tendsto_subtype_rng]
      have heq : (fun s : ℝ => (ι s).1) =ᶠ[𝓝 t] id := by
        filter_upwards [isOpen_Ioo.mem_nhds h01] with s hs
        simp only [ι, if_pos hs, id_eq]
      have ht_eq : (ι t).1 = t := by simp only [ι, if_pos h01]
      rw [ht_eq]
      exact tendsto_id.congr' heq.symm
    have hι_t : ι t = ⟨t, h01⟩ := Subtype.ext (by simp only [ι, if_pos h01])
    have hcomp1 : ContinuousAt (f.toFun ∘ ι) t := by
      rw [← hι_t] at hcont_sub
      exact hcont_sub.comp hι_cont
    have heq_φ : φ =ᶠ[𝓝 t] f.toFun ∘ ι := by
      filter_upwards [isOpen_Ioo.mem_nhds h01] with s hs
      simp only [φ, ι, dif_pos hs, if_pos hs, Function.comp_apply]
    exact hcomp1.congr heq_φ.symm
  have hcomp : ContinuousWithinAt (g.inv ∘ φ) (overlapSet f g) t := by
    refine (g.continuousOn_inv (φ t) ?_).comp hφ_cont.continuousWithinAt ?_
    · simp only [φ, dif_pos h01]; exact ht.2
    · intro s hs; simp only [φ, dif_pos hs.1]; exact hs.2
  exact hcomp.congr hφ_eq (hφ_eq t ht)

lemma injOn_transMap (f g : IChart F) : InjOn (transMap f g) (overlapSet f g) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 := apply_transMap f g ht₁
  have h2 := apply_transMap f g ht₂
  have h3 : g.toFun ⟨transMap f g t₁, transMap_mem f g ht₁⟩ =
      g.toFun ⟨transMap f g t₂, transMap_mem f g ht₂⟩ := by
    congr 1; exact Subtype.ext heq
  rw [h1, h2] at h3
  exact congrArg Subtype.val (f.isOpenEmbedding.injective h3)

lemma transMap_flip_right (f g : IChart F) {t : ℝ} (ht : t ∈ overlapSet f g) :
    transMap f g.flip t = 1 - transMap f g t := by
  rcases ht with ⟨ht01, hmem⟩
  simp only [transMap, dif_pos ht01]
  exact g.flip_inv hmem

lemma overlapSet_flip_right (f g : IChart F) : overlapSet f g.flip = overlapSet f g := by
  ext t
  simp [overlapSet, g.flip_range]

lemma image_Ioo_of_strictMonoOn {τ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn τ (Ioo a b)) (hmono : StrictMonoOn τ (Ioo a b))
    (hbdd_below : BddBelow (τ '' Ioo a b)) (hbdd_above : BddAbove (τ '' Ioo a b)) :
    let c := sInf (τ '' Ioo a b)
    let d := sSup (τ '' Ioo a b)
    c < d ∧ τ '' Ioo a b = Ioo c d := by
  intro c d
  have hne : (Ioo a b).Nonempty := nonempty_Ioo.mpr hab
  have himg_ne : (τ '' Ioo a b).Nonempty := hne.image τ
  have hcd : c < d := by
    have hx₁ : (2 * a + b) / 3 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hx₂ : (a + 2 * b) / 3 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hlt : τ ((2 * a + b) / 3) < τ ((a + 2 * b) / 3) := hmono hx₁ hx₂ (by linarith)
    calc c ≤ τ ((2 * a + b) / 3) := csInf_le hbdd_below (mem_image_of_mem τ hx₁)
      _ < τ ((a + 2 * b) / 3) := hlt
      _ ≤ d := le_csSup hbdd_above (mem_image_of_mem τ hx₂)
  refine ⟨hcd, subset_antisymm ?_ ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · have hx₁ : (a + x) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact lt_of_le_of_lt (csInf_le hbdd_below (mem_image_of_mem τ hx₁))
        (hmono hx₁ hx (by linarith [hx.1]))
    · have hx₂ : (x + b) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact lt_of_lt_of_le (hmono hx hx₂ (by linarith [hx.2]))
        (le_csSup hbdd_above (mem_image_of_mem τ hx₂))
  · intro y hy
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, h₁⟩ := exists_lt_of_csInf_lt himg_ne hy.1
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, h₂⟩ := exists_lt_of_lt_csSup himg_ne hy.2
    have hx₁₂ : x₁ < x₂ := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith
      · linarith [hmono hx₂ hx₁ hgt]
    have hIcc : Icc x₁ x₂ ⊆ Ioo a b := fun z hz => ⟨lt_of_lt_of_le hx₁.1 hz.1, lt_of_le_of_lt hz.2 hx₂.2⟩
    have hyIcc : y ∈ Icc (τ x₁) (τ x₂) := ⟨h₁.le, h₂.le⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hx₁₂.le (hcont.mono hIcc) hyIcc
    exact ⟨x, hIcc hx, rfl⟩

lemma strictMonoOn_endpoints [T2Space F] (f g : IChart F) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hIoo : Ioo a b ⊆ overlapSet f g) (ha : a ∉ overlapSet f g) (hb : b ∉ overlapSet f g)
    (hmono : StrictMonoOn (transMap f g) (Ioo a b)) :
    let c := sInf (transMap f g '' Ioo a b)
    let d := sSup (transMap f g '' Ioo a b)
    0 ≤ c ∧ c < d ∧ d ≤ 1 ∧ transMap f g '' Ioo a b = Ioo c d ∧
      (0 < a → c = 0) ∧ (b < 1 → d = 1) ∧
      Tendsto (transMap f g) (𝓝[>] a) (𝓝 c) ∧
      Tendsto (transMap f g) (𝓝[<] b) (𝓝 d) := by
  intro c d
  have hne : (Ioo a b).Nonempty := nonempty_Ioo.mpr hab
  have hbdd_below : BddBelow (transMap f g '' Ioo a b) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (transMap_mem f g (hIoo ht)).1.le⟩
  have hbdd_above : BddAbove (transMap f g '' Ioo a b) :=
    ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (transMap_mem f g (hIoo ht)).2.le⟩
  have hc0 : 0 ≤ c := le_csInf (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact (transMap_mem f g (hIoo ht)).1.le)
  have hd1 : d ≤ 1 := csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact (transMap_mem f g (hIoo ht)).2.le)
  obtain ⟨hcd, himg⟩ := image_Ioo_of_strictMonoOn hab ((continuousOn_transMap f g).mono hIoo)
    hmono hbdd_below hbdd_above
  have htend_a : Tendsto (transMap f g) (𝓝[>] a) (𝓝 c) :=
    hmono.monotoneOn.tendsto_nhdsWithin_Ioo_right hne hbdd_below
  have htend_b : Tendsto (transMap f g) (𝓝[<] b) (𝓝 d) :=
    hmono.monotoneOn.tendsto_nhdsWithin_Ioo_left hne hbdd_above
  have hleft : 0 < a → c = 0 := by
    intro ha_pos
    by_contra hc_ne
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_ne)
    have hc_mem : c ∈ Ioo (0 : ℝ) 1 := ⟨hc_pos, lt_of_lt_of_le hcd hd1⟩
    have ha_mem : a ∈ Ioo (0 : ℝ) 1 := ⟨ha_pos, lt_of_lt_of_le hab hb1⟩
    have htend_f : Tendsto (fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then f.toFun ⟨t, ht⟩ else f.toFun ⟨a, ha_mem⟩)
        (𝓝[>] a) (𝓝 (f.toFun ⟨a, ha_mem⟩)) := by
      have h1 : Tendsto (fun s : Ioo (0 : ℝ) 1 => f.toFun s) (𝓝 ⟨a, ha_mem⟩) (𝓝 (f.toFun ⟨a, ha_mem⟩)) :=
        f.isOpenEmbedding.continuous.continuousAt
      have h2 : Tendsto (fun t : ℝ => (⟨if t ∈ Ioo (0 : ℝ) 1 then t else a, by
            split_ifs with ht; exact ht; exact ha_mem⟩ : Ioo (0 : ℝ) 1))
          (𝓝[>] a) (𝓝 ⟨a, ha_mem⟩) := by
        rw [tendsto_subtype_rng]
        refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hab] with t ht
        have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha_pos ht.1, lt_of_lt_of_le ht.2 hb1⟩
        simp only [id_eq, if_pos ht01]
      refine (h1.comp h2).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha_pos ht.1, lt_of_lt_of_le ht.2 hb1⟩
      simp only [Function.comp_apply, dif_pos ht01, if_pos ht01]
    have htend_g : Tendsto (fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then f.toFun ⟨t, ht⟩ else f.toFun ⟨a, ha_mem⟩)
        (𝓝[>] a) (𝓝 (g.toFun ⟨c, hc_mem⟩)) := by
      have h1 : Tendsto (fun s : Ioo (0 : ℝ) 1 => g.toFun s) (𝓝 ⟨c, hc_mem⟩) (𝓝 (g.toFun ⟨c, hc_mem⟩)) :=
        g.isOpenEmbedding.continuous.continuousAt
      have h2 : Tendsto (fun t : ℝ => (⟨if transMap f g t ∈ Ioo (0 : ℝ) 1 then transMap f g t else c, by
            split_ifs with ht; exact ht; exact hc_mem⟩ : Ioo (0 : ℝ) 1))
          (𝓝[>] a) (𝓝 ⟨c, hc_mem⟩) := by
        rw [tendsto_subtype_rng]
        refine htend_a.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hab] with t ht
        have hτ01 : transMap f g t ∈ Ioo (0 : ℝ) 1 := transMap_mem f g (hIoo ht)
        simp only [if_pos hτ01]
      refine (h1.comp h2).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      have htS : t ∈ overlapSet f g := hIoo ht
      have hτ01 : transMap f g t ∈ Ioo (0 : ℝ) 1 := transMap_mem f g htS
      simp only [Function.comp_apply, dif_pos htS.1, if_pos hτ01]
      exact apply_transMap f g htS
    have heq : f.toFun ⟨a, ha_mem⟩ = g.toFun ⟨c, hc_mem⟩ :=
      tendsto_nhds_unique htend_f htend_g
    exact ha ⟨ha_mem, ⟨⟨c, hc_mem⟩, heq.symm⟩⟩
  have hright : b < 1 → d = 1 := by
    intro hb_lt
    by_contra hd_ne
    have hd_lt : d < 1 := lt_of_le_of_ne hd1 hd_ne
    have hd_mem : d ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hc0 hcd, hd_lt⟩
    have hb_mem : b ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha0 hab, hb_lt⟩
    have htend_f : Tendsto (fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then f.toFun ⟨t, ht⟩ else f.toFun ⟨b, hb_mem⟩)
        (𝓝[<] b) (𝓝 (f.toFun ⟨b, hb_mem⟩)) := by
      have h1 : Tendsto (fun s : Ioo (0 : ℝ) 1 => f.toFun s) (𝓝 ⟨b, hb_mem⟩) (𝓝 (f.toFun ⟨b, hb_mem⟩)) :=
        f.isOpenEmbedding.continuous.continuousAt
      have h2 : Tendsto (fun t : ℝ => (⟨if t ∈ Ioo (0 : ℝ) 1 then t else b, by
            split_ifs with ht; exact ht; exact hb_mem⟩ : Ioo (0 : ℝ) 1))
          (𝓝[<] b) (𝓝 ⟨b, hb_mem⟩) := by
        rw [tendsto_subtype_rng]
        refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hab] with t ht
        have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha0 ht.1, lt_trans ht.2 hb_lt⟩
        simp only [id_eq, if_pos ht01]
      refine (h1.comp h2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha0 ht.1, lt_trans ht.2 hb_lt⟩
      simp only [Function.comp_apply, dif_pos ht01, if_pos ht01]
    have htend_g : Tendsto (fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then f.toFun ⟨t, ht⟩ else f.toFun ⟨b, hb_mem⟩)
        (𝓝[<] b) (𝓝 (g.toFun ⟨d, hd_mem⟩)) := by
      have h1 : Tendsto (fun s : Ioo (0 : ℝ) 1 => g.toFun s) (𝓝 ⟨d, hd_mem⟩) (𝓝 (g.toFun ⟨d, hd_mem⟩)) :=
        g.isOpenEmbedding.continuous.continuousAt
      have h2 : Tendsto (fun t : ℝ => (⟨if transMap f g t ∈ Ioo (0 : ℝ) 1 then transMap f g t else d, by
            split_ifs with ht; exact ht; exact hd_mem⟩ : Ioo (0 : ℝ) 1))
          (𝓝[<] b) (𝓝 ⟨d, hd_mem⟩) := by
        rw [tendsto_subtype_rng]
        refine htend_b.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hab] with t ht
        have hτ01 : transMap f g t ∈ Ioo (0 : ℝ) 1 := transMap_mem f g (hIoo ht)
        simp only [if_pos hτ01]
      refine (h1.comp h2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      have htS : t ∈ overlapSet f g := hIoo ht
      have hτ01 : transMap f g t ∈ Ioo (0 : ℝ) 1 := transMap_mem f g htS
      simp only [Function.comp_apply, dif_pos htS.1, if_pos hτ01]
      exact apply_transMap f g htS
    have heq : f.toFun ⟨b, hb_mem⟩ = g.toFun ⟨d, hd_mem⟩ :=
      tendsto_nhds_unique htend_f htend_g
    exact hb ⟨hb_mem, ⟨⟨d, hd_mem⟩, heq.symm⟩⟩
  exact ⟨hc0, hcd, hd1, himg, hleft, hright, htend_a, htend_b⟩

end TransitionAnalysis

section Gluing

variable {F : Type} [TopologicalSpace F]

def PosTrans (f g : IChart F) : Prop :=
  ∀ x ∈ f.range ∩ g.range,
    ∃ δ > 0,
      Ioo (f.inv x - δ) (f.inv x + δ) ⊆ overlapSet f g ∧
      StrictMonoOn (transMap f g) (Ioo (f.inv x - δ) (f.inv x + δ))

lemma PosTrans.refl (f : IChart F) : PosTrans f f := by
  intro x ⟨hx, _⟩
  have hmem := f.inv_mem hx
  let δ := min (f.inv x) (1 - f.inv x)
  have hδ : 0 < δ := lt_min hmem.1 (by linarith [hmem.2])
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1, min_le_left (f.inv x) (1 - f.inv x)],
      by linarith [ht.2, min_le_right (f.inv x) (1 - f.inv x)]⟩
    exact ⟨ht01, mem_range_self _⟩
  · intro u hu v hv huv
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1, min_le_left (f.inv x) (1 - f.inv x)],
      by linarith [hu.2, min_le_right (f.inv x) (1 - f.inv x)]⟩
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.1, min_le_left (f.inv x) (1 - f.inv x)],
      by linarith [hv.2, min_le_right (f.inv x) (1 - f.inv x)]⟩
    simp only [transMap, dif_pos hu01, dif_pos hv01, f.inv_apply]
    exact huv

lemma PosTrans.flip_both {f g : IChart F} (h : PosTrans f g) : PosTrans f.flip g.flip := by
  intro x ⟨hxf, hxg⟩
  rw [f.flip_range] at hxf
  rw [g.flip_range] at hxg
  obtain ⟨δ, hδ, hsub, hmono⟩ := h x ⟨hxf, hxg⟩
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro t ht
    have ht' : 1 - t ∈ Ioo (f.inv x - δ) (f.inv x + δ) := by
      rw [f.flip_inv hxf] at ht
      constructor <;> linarith [ht.1, ht.2]
    have hmem := hsub ht'
    refine ⟨⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩, ?_⟩
    rw [g.flip_range]
    exact hmem.2
  · intro u hu v hv huv
    have hu' : 1 - u ∈ Ioo (f.inv x - δ) (f.inv x + δ) := by
      rw [f.flip_inv hxf] at hu; constructor <;> linarith [hu.1, hu.2]
    have hv' : 1 - v ∈ Ioo (f.inv x - δ) (f.inv x + δ) := by
      rw [f.flip_inv hxf] at hv; constructor <;> linarith [hv.1, hv.2]
    have huS := hsub hu'
    have hvS := hsub hv'
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [huS.1.2], by linarith [huS.1.1]⟩
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hvS.1.2], by linarith [hvS.1.1]⟩
    have hlt := hmono hv' hu' (by linarith)
    simp only [transMap, dif_pos hu01, dif_pos hv01]
    change g.flip.inv (f.toFun ⟨1 - u, huS.1⟩) < g.flip.inv (f.toFun ⟨1 - v, hvS.1⟩)
    rw [g.flip_inv huS.2, g.flip_inv hvS.2]
    simp only [transMap, dif_pos huS.1, dif_pos hvS.1] at hlt
    linarith

lemma PosTrans.symm {f g : IChart F} (h : PosTrans f g) : PosTrans g f := by
  intro x ⟨hxg, hxf⟩
  obtain ⟨δ, hδ, hsub, hmono⟩ := h x ⟨hxf, hxg⟩
  let t₀ := f.inv x
  let s₀ := g.inv x
  have ht₀ : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hτt₀ : transMap f g t₀ = s₀ := by
    simp only [transMap, t₀, s₀, dif_pos (f.inv_mem hxf), f.apply_inv hxf]
  have hbdd_b : BddBelow (transMap f g '' Ioo (t₀ - δ) (t₀ + δ)) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (transMap_mem f g (hsub ht)).1.le⟩
  have hbdd_a : BddAbove (transMap f g '' Ioo (t₀ - δ) (t₀ + δ)) :=
    ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (transMap_mem f g (hsub ht)).2.le⟩
  obtain ⟨_, himg⟩ := image_Ioo_of_strictMonoOn (by linarith : t₀ - δ < t₀ + δ)
    ((continuousOn_transMap f g).mono hsub) hmono hbdd_b hbdd_a
  have hs₀_mem : s₀ ∈ Ioo (sInf (transMap f g '' Ioo (t₀ - δ) (t₀ + δ)))
      (sSup (transMap f g '' Ioo (t₀ - δ) (t₀ + δ))) := by
    rw [← himg]; exact ⟨t₀, ht₀, hτt₀⟩
  let ε := min (s₀ - sInf (transMap f g '' Ioo (t₀ - δ) (t₀ + δ)))
    (sSup (transMap f g '' Ioo (t₀ - δ) (t₀ + δ)) - s₀)
  have hε : 0 < ε := lt_min (by linarith [hs₀_mem.1]) (by linarith [hs₀_mem.2])
  have hε1 : ε ≤ s₀ - sInf (transMap f g '' Ioo (t₀ - δ) (t₀ + δ)) := min_le_left _ _
  have hε2 : ε ≤ sSup (transMap f g '' Ioo (t₀ - δ) (t₀ + δ)) - s₀ := min_le_right _ _
  have hIoo_sub : Ioo (s₀ - ε) (s₀ + ε) ⊆ transMap f g '' Ioo (t₀ - δ) (t₀ + δ) := by
    rw [himg]
    intro s hs
    exact ⟨by linarith [hs.1, hε1], by linarith [hs.2, hε2]⟩
  refine ⟨ε, hε, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := hIoo_sub hs
    have htS := hsub ht
    refine ⟨transMap_mem f g htS, ?_⟩
    rw [apply_transMap f g htS]
    exact mem_range_self _
  · intro u hu v hv huv
    obtain ⟨tu, htu, htu_eq⟩ := hIoo_sub hu
    obtain ⟨tv, htv, htv_eq⟩ := hIoo_sub hv
    have htuS := hsub htu
    have htvS := hsub htv
    have hgu : transMap g f u = tu := by
      have hu01 : u ∈ Ioo (0 : ℝ) 1 := by rw [← htu_eq]; exact transMap_mem f g htuS
      simp only [transMap, dif_pos hu01]
      have : g.toFun ⟨u, hu01⟩ = f.toFun ⟨tu, htuS.1⟩ := by
        have h1 := apply_transMap f g htuS
        rw [← h1]; congr 1; exact Subtype.ext htu_eq.symm
      rw [this, f.inv_apply]
    have hgv : transMap g f v = tv := by
      have hv01 : v ∈ Ioo (0 : ℝ) 1 := by rw [← htv_eq]; exact transMap_mem f g htvS
      simp only [transMap, dif_pos hv01]
      have : g.toFun ⟨v, hv01⟩ = f.toFun ⟨tv, htvS.1⟩ := by
        have h1 := apply_transMap f g htvS
        rw [← h1]; congr 1; exact Subtype.ext htv_eq.symm
      rw [this, f.inv_apply]
    rw [hgu, hgv]
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · linarith [hmono htv htu hgt]

lemma glue_single_overlap [T2Space F] (f g : IChart F) {a d : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hd0 : 0 < d) (hd1 : d < 1)
    (hS : overlapSet f g = Ioo a 1)
    (hmono : StrictMonoOn (transMap f g) (Ioo a 1))
    (himg : transMap f g '' Ioo a 1 = Ioo 0 d)
    (htend : Tendsto (transMap f g) (𝓝[<] 1) (𝓝 d)) :
    ∃ h : IChart F, h.range = f.range ∪ g.range := by
  let L : ℝ := 2 - d
  have hL1 : 1 < L := by simp only [L]; linarith
  have hL0 : 0 < L := by linarith
  let α : ℝ → ℝ := fun t => if t < 1 then transMap f g t else d + (t - 1)
  have hα_mem : ∀ t ∈ Ioo a L, α t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    by_cases hlt : t < 1
    · simp only [α, if_pos hlt]
      have htS : t ∈ overlapSet f g := by rw [hS]; exact ⟨ht.1, hlt⟩
      exact transMap_mem f g htS
    · push Not at hlt
      simp only [α, if_neg (not_lt.mpr hlt)]
      exact ⟨by linarith, by linarith [ht.2]⟩
  have hα_cont : ContinuousOn α (Ioo a L) := by
    intro t ht
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have hnhds : Ioo a 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht.1, hlt⟩
      have hcont_t : ContinuousAt (transMap f g) t :=
        ((continuousOn_transMap f g).mono (by rw [hS])).continuousAt hnhds
      have heq : α =ᶠ[𝓝 t] transMap f g := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        have hs' : s < 1 := hs
        simp [α, if_pos hs']
      exact (hcont_t.congr heq.symm).continuousWithinAt
    · rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)]
      have hleft : Tendsto α (𝓝[<] 1) (𝓝 d) := by
        refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s < 1 := hs
        simp [α, if_pos hs']
      have hright : Tendsto α (𝓝[≥] 1) (𝓝 d) := by
        have h1 : Tendsto (fun s : ℝ => d + (s - 1)) (𝓝[≥] 1) (𝓝 (d + (1 - 1))) :=
          (continuous_const.add (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simp only [sub_self, add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : 1 ≤ s := hs
        simp [α, if_neg (not_lt.mpr hs')]
      have hboth : Tendsto α (𝓝[<] 1 ⊔ 𝓝[≥] 1) (𝓝 d) := hleft.sup hright
      rw [nhdsLT_sup_nhdsGE] at hboth
      simpa [α] using hboth
    · have hcont_t : ContinuousAt (fun s : ℝ => d + (s - 1)) t :=
        (continuous_const.add (continuous_id.sub continuous_const)).continuousAt
      have heq : α =ᶠ[𝓝 t] (fun s => d + (s - 1)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        have hs' : 1 < s := hs
        simp [α, if_neg (not_lt.mpr hs'.le)]
      exact (hcont_t.congr heq.symm).continuousWithinAt
  have hα_strict : StrictMonoOn α (Ioo a L) := by
    intro u hu v hv huv
    by_cases hu1 : u < 1 <;> by_cases hv1 : v < 1
    · simp only [α, if_pos hu1, if_pos hv1]
      exact hmono ⟨hu.1, hu1⟩ ⟨hv.1, hv1⟩ huv
    · push Not at hv1
      simp only [α, if_pos hu1, if_neg (not_lt.mpr hv1)]
      have hu_img : transMap f g u ∈ Ioo 0 d := by rw [← himg]; exact ⟨u, ⟨hu.1, hu1⟩, rfl⟩
      linarith [hu_img.2]
    · exfalso; linarith
    · push Not at hu1 hv1
      simp only [α, if_neg (not_lt.mpr hu1), if_neg (not_lt.mpr hv1)]
      linarith
  have hα_img : α '' Ioo a L = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩; exact hα_mem t ht
    · intro hy
      rcases lt_or_ge y d with hlt | hge
      · have : y ∈ transMap f g '' Ioo a 1 := by rw [himg]; exact ⟨hy.1, hlt⟩
        rcases this with ⟨t, ht, rfl⟩
        exact ⟨t, ⟨ht.1, lt_trans ht.2 hL1⟩, by simp [α, if_pos ht.2]⟩
      · refine ⟨1 + (y - d), ⟨by linarith, by linarith [hy.2]⟩, ?_⟩
        simp only [α, if_neg (not_lt.mpr (by linarith : (1 : ℝ) ≤ 1 + (y - d)))]
        ring
  let φ : Ioo (0 : ℝ) L → F := fun t =>
    if ht : t.1 < 1 then f.toFun ⟨t.1, t.2.1, ht⟩
    else g.toFun ⟨d + (t.1 - 1), by linarith [not_lt.mp ht], by linarith [t.2.2]⟩
  have hφ_eq_g : ∀ (t : Ioo (0 : ℝ) L) (hat : a < t.1),
      φ t = g.toFun ⟨α t.1, hα_mem t.1 ⟨hat, t.2.2⟩⟩ := by
    intro t hat
    by_cases hlt : t.1 < 1
    · simp only [φ, α, dif_pos hlt, if_pos hlt]
      have htS : t.1 ∈ overlapSet f g := by rw [hS]; exact ⟨hat, hlt⟩
      exact (apply_transMap f g htS).symm
    · simp only [φ, α, dif_neg hlt, if_neg hlt]
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases hlt : t.1 < 1
    · let U : Set (Ioo (0 : ℝ) L) := {s | s.1 < 1}
      have hU_open : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
      have htU : t ∈ U := hlt
      let ι : Ioo (0 : ℝ) L → Ioo (0 : ℝ) 1 := fun s =>
        ⟨if s.1 < 1 then s.1 else t.1, by
          split_ifs with hs
          · exact ⟨s.2.1, hs⟩
          · exact ⟨t.2.1, hlt⟩⟩
      have hι_cont : ContinuousAt ι t := by
        rw [ContinuousAt, tendsto_subtype_rng]
        have heq : (fun s : Ioo (0 : ℝ) L => (ι s).1) =ᶠ[𝓝 t] Subtype.val := by
          filter_upwards [hU_open.mem_nhds htU] with s hs
          have hs1 : s.1 < 1 := hs
          simp [ι, if_pos hs1]
        have ht_eq : (ι t).1 = t.1 := by simp [ι, if_pos hlt]
        rw [ht_eq]
        exact continuous_subtype_val.continuousAt.tendsto.congr' heq.symm
      have hι_t : ι t = ⟨t.1, t.2.1, hlt⟩ := Subtype.ext (by simp [ι, if_pos hlt])
      have h1 : ContinuousAt (f.toFun ∘ ι) t := by
        have hf := f.isOpenEmbedding.continuous.continuousAt (x := ⟨t.1, t.2.1, hlt⟩)
        rw [← hι_t] at hf
        exact hf.comp hι_cont
      have heq_φ : φ =ᶠ[𝓝 t] f.toFun ∘ ι := by
        filter_upwards [hU_open.mem_nhds htU] with s hs
        have hs1 : s.1 < 1 := hs
        simp [φ, ι, dif_pos hs1, if_pos hs1]
      exact h1.congr heq_φ.symm
    · push Not at hlt
      have hat : a < t.1 := lt_of_lt_of_le ha1 hlt
      let U : Set (Ioo (0 : ℝ) L) := {s | a < s.1}
      have hU_open : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
      have htU : t ∈ U := hat
      let ι : Ioo (0 : ℝ) L → Ioo (0 : ℝ) 1 := fun s =>
        ⟨if a < s.1 then α s.1 else α t.1, by
          split_ifs with hs
          · exact hα_mem s.1 ⟨hs, s.2.2⟩
          · exact hα_mem t.1 ⟨hat, t.2.2⟩⟩
      have hι_cont : ContinuousAt ι t := by
        rw [ContinuousAt, tendsto_subtype_rng]
        have hαt : ContinuousAt α t.1 :=
          hα_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨hat, t.2.2⟩)
        have hcomp : ContinuousAt (fun s : Ioo (0 : ℝ) L => α s.1) t :=
          hαt.comp continuous_subtype_val.continuousAt
        have heq : (fun s : Ioo (0 : ℝ) L => (ι s).1) =ᶠ[𝓝 t] (fun s => α s.1) := by
          filter_upwards [hU_open.mem_nhds htU] with s hs
          have hsa : a < s.1 := hs
          simp [ι, if_pos hsa]
        have ht_eq : (ι t).1 = α t.1 := by simp [ι, if_pos hat]
        rw [ht_eq]
        exact hcomp.tendsto.congr' heq.symm
      have hι_t : ι t = ⟨α t.1, hα_mem t.1 ⟨hat, t.2.2⟩⟩ := Subtype.ext (by simp [ι, if_pos hat])
      have h1 : ContinuousAt (g.toFun ∘ ι) t := by
        have hg := g.isOpenEmbedding.continuous.continuousAt (x := ⟨α t.1, hα_mem t.1 ⟨hat, t.2.2⟩⟩)
        rw [← hι_t] at hg
        exact hg.comp hι_cont
      have heq_φ : φ =ᶠ[𝓝 t] g.toFun ∘ ι := by
        filter_upwards [hU_open.mem_nhds htU] with s hs
        have hsa : a < s.1 := hs
        simp [hφ_eq_g s hsa, ι, if_pos hsa]
      exact h1.congr heq_φ.symm
  have hφ_inj : Function.Injective φ := by
    intro s t hst
    by_cases hs1 : s.1 < 1 <;> by_cases ht1 : t.1 < 1
    · simp only [φ, dif_pos hs1, dif_pos ht1] at hst
      have h := congrArg (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (f.isOpenEmbedding.injective hst)
      exact Subtype.ext h
    · by_cases hsa : a < s.1
      · have hta : a < t.1 := lt_of_lt_of_le ha1 (not_lt.mp ht1)
        rw [hφ_eq_g s hsa, hφ_eq_g t hta] at hst
        have heq := congrArg Subtype.val (g.isOpenEmbedding.injective hst)
        exact Subtype.ext (hα_strict.injOn ⟨hsa, s.2.2⟩ ⟨hta, t.2.2⟩ heq)
      · exfalso
        simp only [φ, dif_pos hs1, dif_neg ht1] at hst
        have hsS : s.1 ∈ overlapSet f g := ⟨⟨s.2.1, hs1⟩, ⟨_, hst.symm⟩⟩
        rw [hS] at hsS
        exact hsa hsS.1
    · by_cases hta : a < t.1
      · have hsa : a < s.1 := lt_of_lt_of_le ha1 (not_lt.mp hs1)
        rw [hφ_eq_g s hsa, hφ_eq_g t hta] at hst
        have heq := congrArg Subtype.val (g.isOpenEmbedding.injective hst)
        exact Subtype.ext (hα_strict.injOn ⟨hsa, s.2.2⟩ ⟨hta, t.2.2⟩ heq)
      · exfalso
        simp only [φ, dif_neg hs1, dif_pos ht1] at hst
        have htS : t.1 ∈ overlapSet f g := ⟨⟨t.2.1, ht1⟩, ⟨_, hst⟩⟩
        rw [hS] at htS
        exact hta htS.1
    · have hsa : a < s.1 := lt_of_lt_of_le ha1 (not_lt.mp hs1)
      have hta : a < t.1 := lt_of_lt_of_le ha1 (not_lt.mp ht1)
      rw [hφ_eq_g s hsa, hφ_eq_g t hta] at hst
      have heq := congrArg Subtype.val (g.isOpenEmbedding.injective hst)
      exact Subtype.ext (hα_strict.injOn ⟨hsa, s.2.2⟩ ⟨hta, t.2.2⟩ heq)
  have hφ_open : IsOpenMap φ := by
    intro O hO
    let O₁ : Set (Ioo (0 : ℝ) L) := O ∩ {s | s.1 < 1}
    let O₂ : Set (Ioo (0 : ℝ) L) := O ∩ {s | a < s.1}
    have hO_eq : O = O₁ ∪ O₂ := by
      ext s
      simp only [O₁, O₂, mem_union, mem_inter_iff, mem_setOf_eq]
      constructor
      · intro hs
        by_cases h1 : s.1 < 1
        · exact Or.inl ⟨hs, h1⟩
        · exact Or.inr ⟨hs, lt_of_lt_of_le ha1 (not_lt.mp h1)⟩
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    rw [hO_eq, image_union]
    apply IsOpen.union
    · have hO₁_open : IsOpen O₁ := hO.inter (isOpen_Iio.preimage continuous_subtype_val)
      let P₁ : Set (Ioo (0 : ℝ) 1) := {u | ∃ s ∈ O₁, s.1 = u.1}
      have hP₁_open : IsOpen P₁ := by
        let incl : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) L := fun u => ⟨u.1, u.2.1, lt_trans u.2.2 hL1⟩
        have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
        have hP₁_eq : P₁ = incl ⁻¹' O₁ := by
          ext u
          simp only [P₁, incl, mem_setOf_eq, mem_preimage]
          constructor
          · rintro ⟨s, hs, hsu⟩; convert hs; exact Subtype.ext hsu.symm
          · intro hu; exact ⟨incl u, hu, rfl⟩
        rw [hP₁_eq]; exact hO₁_open.preimage hincl
      have himg₁ : φ '' O₁ = f.toFun '' P₁ := by
        ext x
        constructor
        · rintro ⟨s, hs, rfl⟩
          have hs1 : s.1 < 1 := hs.2
          refine ⟨⟨s.1, s.2.1, hs1⟩, ⟨s, hs, rfl⟩, ?_⟩
          simp [φ, dif_pos hs1]
        · rintro ⟨u, ⟨s, hs, hsu⟩, rfl⟩
          have hs1 : s.1 < 1 := hs.2
          refine ⟨s, hs, ?_⟩
          simp only [φ, dif_pos hs1]
          congr 1; exact Subtype.ext hsu
      rw [himg₁]
      exact f.isOpenEmbedding.isOpenMap P₁ hP₁_open
    · have hO₂_open : IsOpen O₂ := hO.inter (isOpen_Ioi.preimage continuous_subtype_val)
      let P₂ : Set (Ioo (0 : ℝ) 1) := {u | ∃ s ∈ O₂, α s.1 = u.1}
      have hP₂_open : IsOpen P₂ := by
        rw [isOpen_induced_iff]
        have hα_homeo : IsOpen (α '' {t : ℝ | ∃ s ∈ O₂, s.1 = t}) := by
          have hO₂_real : IsOpen {t : ℝ | ∃ s ∈ O₂, s.1 = t} := by
            rw [isOpen_induced_iff] at hO₂_open
            rcases hO₂_open with ⟨V, hV, hVeq⟩
            have : {t : ℝ | ∃ s ∈ O₂, s.1 = t} = V ∩ Ioo 0 L := by
              ext t; constructor
              · rintro ⟨s, hs, rfl⟩
                have : s ∈ Subtype.val ⁻¹' V := by rw [hVeq]; exact hs
                exact ⟨this, s.2⟩
              · rintro ⟨htV, ht0L⟩
                refine ⟨⟨t, ht0L⟩, ?_, rfl⟩
                rw [← hVeq]; exact htV
            rw [this]; exact hV.inter isOpen_Ioo
          have hsub_aL : {t : ℝ | ∃ s ∈ O₂, s.1 = t} ⊆ Ioo a L := by
            rintro t ⟨s, hs, rfl⟩; exact ⟨hs.2, s.2.2⟩
          rw [Metric.isOpen_iff]
          intro y hy
          rcases hy with ⟨t, ht, rfl⟩
          obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hO₂_real t ht
          have ht_aL := hsub_aL ht
          let δ' := min δ (min (t - a) (L - t)) / 2
          have hmin_pos : 0 < min δ (min (t - a) (L - t)) :=
            lt_min hδ (lt_min (by linarith [ht_aL.1]) (by linarith [ht_aL.2]))
          have hδ' : 0 < δ' := half_pos hmin_pos
          have hIcc_sub : Icc (t - δ') (t + δ') ⊆ {t : ℝ | ∃ s ∈ O₂, s.1 = t} := by
            intro r hr
            apply hδball
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have h1 : δ' < δ := lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left _ _)
            constructor <;> linarith [hr.1, hr.2]
          have hIcc_aL : Icc (t - δ') (t + δ') ⊆ Ioo a L := fun r hr => hsub_aL (hIcc_sub hr)
          have hlt1 : α (t - δ') < α t := hα_strict (hIcc_aL ⟨le_rfl, by linarith⟩) ht_aL (by linarith)
          have hlt2 : α t < α (t + δ') := hα_strict ht_aL (hIcc_aL ⟨by linarith, le_rfl⟩) (by linarith)
          let ε := min (α t - α (t - δ')) (α (t + δ') - α t)
          refine ⟨ε, lt_min (by linarith) (by linarith), ?_⟩
          intro z hz
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
          have hε1 : ε ≤ α t - α (t - δ') := min_le_left _ _
          have hε2 : ε ≤ α (t + δ') - α t := min_le_right _ _
          have hzIcc : z ∈ Icc (α (t - δ')) (α (t + δ')) :=
            ⟨by linarith [hz.1, hε1], by linarith [hz.2, hε2]⟩
          obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc (by linarith : t - δ' ≤ t + δ')
            (hα_cont.mono hIcc_aL) hzIcc
          exact ⟨r, hIcc_sub hr, rfl⟩
        refine ⟨α '' {t : ℝ | ∃ s ∈ O₂, s.1 = t}, hα_homeo, ?_⟩
        ext u
        simp only [P₂, mem_preimage, mem_image, mem_setOf_eq]
        constructor
        · rintro ⟨t, ⟨s, hs, rfl⟩, htu⟩; exact ⟨s, hs, htu⟩
        · rintro ⟨s, hs, hsu⟩; exact ⟨s.1, ⟨s, hs, rfl⟩, hsu⟩
      have himg₂ : φ '' O₂ = g.toFun '' P₂ := by
        ext x
        constructor
        · rintro ⟨s, hs, rfl⟩
          refine ⟨⟨α s.1, hα_mem s.1 ⟨hs.2, s.2.2⟩⟩, ⟨s, hs, rfl⟩, ?_⟩
          exact (hφ_eq_g s hs.2).symm
        · rintro ⟨u, ⟨s, hs, hsu⟩, rfl⟩
          refine ⟨s, hs, ?_⟩
          rw [hφ_eq_g s hs.2]
          congr 1; exact Subtype.ext hsu
      rw [himg₂]
      exact g.isOpenEmbedding.isOpenMap P₂ hP₂_open
  have hφ_range : Set.range φ = f.range ∪ g.range := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.1 < 1
      · left; simp only [φ, dif_pos hlt]; exact mem_range_self _
      · right; simp only [φ, dif_neg hlt]; exact mem_range_self _
    · rintro (⟨t, rfl⟩ | ⟨u, rfl⟩)
      · refine ⟨⟨t.1, t.2.1, lt_trans t.2.2 hL1⟩, ?_⟩
        simp [φ, dif_pos t.2.2]
      · have hu : u.1 ∈ α '' Ioo a L := by rw [hα_img]; exact u.2
        rcases hu with ⟨t, ht, htu⟩
        refine ⟨⟨t, lt_trans ha0 ht.1, ht.2⟩, ?_⟩
        rw [hφ_eq_g ⟨t, lt_trans ha0 ht.1, ht.2⟩ ht.1]
        congr 1; exact Subtype.ext htu
  let scale : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) L :=
    { toFun := fun t => ⟨L * t.1, mul_pos hL0 t.2.1, by nlinarith [t.2.2]⟩
      invFun := fun t => ⟨t.1 / L, div_pos t.2.1 hL0, (div_lt_one hL0).mpr t.2.2⟩
      left_inv := fun t => Subtype.ext (mul_div_cancel_left₀ t.1 hL0.ne')
      right_inv := fun t => Subtype.ext (mul_div_cancel₀ t.1 hL0.ne')
      continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.div_const L).subtype_mk _ }
  let h : IChart F :=
    { toFun := φ ∘ scale
      isOpenEmbedding :=
        (IsOpenEmbedding.of_continuous_injective_isOpenMap hφ_cont hφ_inj hφ_open).comp
          scale.isOpenEmbedding }
  refine ⟨h, ?_⟩
  change Set.range (φ ∘ scale) = f.range ∪ g.range
  rw [Set.range_comp, scale.surjective.range_eq, image_univ, hφ_range]

lemma isCompact_preimage_Icc_Ioo {p q : ℝ} (hp : 0 < p) (hq : q < 1) :
    IsCompact ((Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ⁻¹' Icc p q) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have heq : (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) '' (Subtype.val ⁻¹' Icc p q) = Icc p q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      exact ⟨⟨x, lt_of_lt_of_le hp hx.1, lt_of_le_of_lt hx.2 hq⟩, hx, rfl⟩
  rw [heq]
  exact isCompact_Icc

lemma glue_charts_right [T2Space F] (f g : IChart F) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hIoo : Ioo a 1 ⊆ overlapSet f g) (ha : a ∉ overlapSet f g)
    (hmono : StrictMonoOn (transMap f g) (Ioo a 1)) :
    (∃ h : IChart F, h.range = f.range ∪ g.range) ∨
    (IsCompact (f.range ∪ g.range) ∧ PosTrans f g) := by
  have h1_not : (1 : ℝ) ∉ overlapSet f g := fun h => (overlapSet_subset f g h).2.ne rfl
  obtain ⟨hc0, hcd, hd1, himg, hc_eq, _, _, htend_1⟩ :=
    strictMonoOn_endpoints f g ha0.le ha1 le_rfl hIoo ha h1_not hmono
  have hc : sInf (transMap f g '' Ioo a 1) = 0 := hc_eq ha0
  set d := sSup (transMap f g '' Ioo a 1) with hd_def
  rw [hc] at himg hcd
  rcases eq_or_lt_of_le hd1 with hd_eq | hd_lt
  · left
    rw [hd_eq] at himg
    refine ⟨f, ?_⟩
    symm
    refine union_eq_left.mpr ?_
    rintro x ⟨u, rfl⟩
    have hu : u.1 ∈ transMap f g '' Ioo a 1 := by rw [himg]; exact u.2
    rcases hu with ⟨t, ht, htu⟩
    have h1 := apply_transMap f g (hIoo ht)
    refine ⟨⟨t, (hIoo ht).1⟩, ?_⟩
    rw [← h1]; congr 1; exact Subtype.ext htu
  · by_cases hex : ∃ t₁ ∈ overlapSet f g, t₁ ≤ a
    · rcases hex with ⟨t₁, ht₁, ht₁a⟩
      have ht₁_lt : t₁ < a := lt_of_le_of_ne ht₁a (fun h => ha (h ▸ ht₁))
      obtain ⟨a', b', ha'0, ha't₁, ht₁b', hb'1, hIoo', ha', hb'⟩ :=
        exists_max_Ioo (isOpen_overlapSet f g) (overlapSet_subset f g) ht₁
      have hb'a : b' ≤ a := by
        by_contra hgt
        push Not at hgt
        exact ha (hIoo' ⟨lt_trans ha't₁ ht₁_lt, hgt⟩)
      have hb'lt1 : b' < 1 := lt_of_le_of_lt hb'a ha1
      have hmono_or_anti' := ((continuousOn_transMap f g).mono hIoo').strictMonoOn_of_injOn_Ioo
        (lt_trans ha't₁ ht₁b') ((injOn_transMap f g).mono hIoo')
      have hdisj_Ioo : Disjoint (Ioo a' b') (Ioo a 1) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2; linarith [ht1.2, ht2.1]
      have hdisj_img : Disjoint (transMap f g '' Ioo a' b') (Ioo 0 d) := by
        rw [← himg, Set.disjoint_left]
        rintro y ⟨t1, ht1', rfl⟩ ⟨t2, ht2', heq⟩
        have := injOn_transMap f g (hIoo' ht1') (hIoo ht2') heq.symm
        exact Set.disjoint_left.mp hdisj_Ioo ht1' (this ▸ ht2')
      have hmono' : StrictMonoOn (transMap f g) (Ioo a' b') := by
        rcases hmono_or_anti' with hm | hanti
        · exact hm
        · exfalso
          have hm_flip : StrictMonoOn (transMap f g.flip) (Ioo a' b') := by
            intro u hu v hv huv
            rw [transMap_flip_right f g (hIoo' hu), transMap_flip_right f g (hIoo' hv)]
            linarith [hanti hu hv huv]
          have hIoo'_f : Ioo a' b' ⊆ overlapSet f g.flip := by
            rw [overlapSet_flip_right]; exact hIoo'
          have ha'_f : a' ∉ overlapSet f g.flip := by rw [overlapSet_flip_right]; exact ha'
          have hb'_f : b' ∉ overlapSet f g.flip := by rw [overlapSet_flip_right]; exact hb'
          obtain ⟨_, hcd_f, _, himg_f, _, hd_f, _, _⟩ :=
            strictMonoOn_endpoints f g.flip ha'0 (lt_trans ha't₁ ht₁b') hb'1 hIoo'_f ha'_f hb'_f hm_flip
          have h1_f : sSup (transMap f g.flip '' Ioo a' b') = 1 := hd_f hb'lt1
          set c_f := sInf (transMap f g.flip '' Ioo a' b')
          rw [h1_f] at himg_f hcd_f
          let y := min (d / 2) ((1 - c_f) / 2)
          have hy0 : 0 < y := lt_min (by linarith) (by linarith)
          have hyd : y < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have h1y : 1 - y ∈ Ioo c_f 1 :=
            ⟨by linarith [min_le_right (d / 2) ((1 - c_f) / 2), hcd_f], by linarith⟩
          rw [← himg_f] at h1y
          rcases h1y with ⟨t, ht, hteq⟩
          rw [transMap_flip_right f g (hIoo' ht)] at hteq
          have hy_img : y ∈ transMap f g '' Ioo a' b' := ⟨t, ht, by linarith⟩
          exact Set.disjoint_left.mp hdisj_img hy_img ⟨hy0, hyd⟩
      obtain ⟨hc'0, hc'd', hd'1, himg', hc'_eq, hd'_eq, _, _⟩ :=
        strictMonoOn_endpoints f g ha'0 (lt_trans ha't₁ ht₁b') hb'1 hIoo' ha' hb' hmono'
      have hd' : sSup (transMap f g '' Ioo a' b') = 1 := hd'_eq hb'lt1
      set c' := sInf (transMap f g '' Ioo a' b')
      rw [hd'] at himg' hc'd'
      have ha'_eq : a' = 0 := by
        by_contra hne
        have ha'_pos : 0 < a' := lt_of_le_of_ne ha'0 (Ne.symm hne)
        have hc'_zero : c' = 0 := hc'_eq ha'_pos
        rw [hc'_zero] at himg'
        have hmem : d / 2 ∈ transMap f g '' Ioo a' b' := by
          rw [himg']; exact ⟨by linarith, by linarith⟩
        exact Set.disjoint_left.mp hdisj_img hmem ⟨by linarith, by linarith⟩
      subst ha'_eq
      have hdc' : d ≤ c' := by
        by_contra hgt
        push Not at hgt
        let y := (c' + d) / 2
        have hy1 : y ∈ transMap f g '' Ioo 0 b' := by
          rw [himg']; exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
        have hy2 : y ∈ Ioo 0 d := ⟨by dsimp [y]; linarith [hc'0], by dsimp [y]; linarith⟩
        exact Set.disjoint_left.mp hdisj_img hy1 hy2
      have hS_eq : overlapSet f g = Ioo 0 b' ∪ Ioo a 1 := by
        refine subset_antisymm ?_ (union_subset hIoo' hIoo)
        intro t ht
        by_contra hnot
        obtain ⟨a'', b'', ha''0, ha''t, htb'', hb''1, hIoo'', ha'', hb''⟩ :=
          exists_max_Ioo (isOpen_overlapSet f g) (overlapSet_subset f g) ht
        have ha''_pos : 0 < a'' := by
          by_contra hle
          have ha''_zero : a'' = 0 := le_antisymm (not_lt.mp hle) ha''0
          subst ha''_zero
          have hinter : (Ioo 0 b' ∩ Ioo 0 b'').Nonempty :=
            ⟨min b' b'' / 2, ⟨by linarith [lt_min (lt_trans ha't₁ ht₁b') (lt_trans ha''t htb'')],
              by linarith [min_le_left b' b'', lt_min (lt_trans ha't₁ ht₁b') (lt_trans ha''t htb'')]⟩,
              ⟨by linarith [lt_min (lt_trans ha't₁ ht₁b') (lt_trans ha''t htb'')],
              by linarith [min_le_right b' b'', lt_min (lt_trans ha't₁ ht₁b') (lt_trans ha''t htb'')]⟩⟩
          obtain ⟨_, rfl⟩ := max_Ioo_eq_of_inter hIoo' ha' hb' hIoo'' ha'' hb'' hinter
          exact hnot (Or.inl ⟨ha''t, htb''⟩)
        have hb''_lt : b'' < 1 := by
          by_contra hge
          have hb''_one : b'' = 1 := le_antisymm hb''1 (not_lt.mp hge)
          subst hb''_one
          have hinter : (Ioo a 1 ∩ Ioo a'' 1).Nonempty :=
            ⟨(max a a'' + 1) / 2, ⟨by linarith [le_max_left a a'', max_lt ha1 (lt_trans ha''t htb'')],
              by linarith [max_lt ha1 (lt_trans ha''t htb'')]⟩,
              ⟨by linarith [le_max_right a a'', max_lt ha1 (lt_trans ha''t htb'')],
              by linarith [max_lt ha1 (lt_trans ha''t htb'')]⟩⟩
          obtain ⟨rfl, _⟩ := max_Ioo_eq_of_inter hIoo ha h1_not hIoo'' ha'' hb'' hinter
          exact hnot (Or.inr ⟨ha''t, htb''⟩)
        have hdisj'' : Disjoint (Ioo a'' b'') (Ioo a 1) := by
          rw [Set.disjoint_left]
          intro r hr1 hr2
          obtain ⟨rfl, rfl⟩ := max_Ioo_eq_of_inter hIoo ha h1_not hIoo'' ha'' hb'' ⟨r, hr2, hr1⟩
          exact hb''_lt.ne rfl
        have hmono_or_anti'' := ((continuousOn_transMap f g).mono hIoo'').strictMonoOn_of_injOn_Ioo
          (lt_trans ha''t htb'') ((injOn_transMap f g).mono hIoo'')
        have hfull : transMap f g '' Ioo a'' b'' = Ioo 0 1 := by
          rcases hmono_or_anti'' with hm'' | hanti''
          · obtain ⟨_, _, _, himg'', hc''0, hd''1, _, _⟩ :=
              strictMonoOn_endpoints f g ha''0 (lt_trans ha''t htb'') hb''1 hIoo'' ha'' hb'' hm''
            rw [hc''0 ha''_pos, hd''1 hb''_lt] at himg''
            exact himg''
          · have hm_f : StrictMonoOn (transMap f g.flip) (Ioo a'' b'') := by
              intro u hu v hv huv
              rw [transMap_flip_right f g (hIoo'' hu), transMap_flip_right f g (hIoo'' hv)]
              linarith [hanti'' hu hv huv]
            have hIoo''_f : Ioo a'' b'' ⊆ overlapSet f g.flip := by rw [overlapSet_flip_right]; exact hIoo''
            have ha''_f : a'' ∉ overlapSet f g.flip := by rw [overlapSet_flip_right]; exact ha''
            have hb''_f : b'' ∉ overlapSet f g.flip := by rw [overlapSet_flip_right]; exact hb''
            obtain ⟨_, _, _, himg''_f, hc''0, hd''1, _, _⟩ :=
              strictMonoOn_endpoints f g.flip ha''0 (lt_trans ha''t htb'') hb''1 hIoo''_f ha''_f hb''_f hm_f
            rw [hc''0 ha''_pos, hd''1 hb''_lt] at himg''_f
            ext y
            constructor
            · rintro ⟨r, hr, rfl⟩; exact transMap_mem f g (hIoo'' hr)
            · intro hy
              have h1y : 1 - y ∈ transMap f g.flip '' Ioo a'' b'' := by
                rw [himg''_f]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
              rcases h1y with ⟨r, hr, hreq⟩
              rw [transMap_flip_right f g (hIoo'' hr)] at hreq
              exact ⟨r, hr, by linarith⟩
        have hmem1 : d / 2 ∈ transMap f g '' Ioo a'' b'' := by
          rw [hfull]; exact ⟨by linarith, by linarith⟩
        have hmem2 : d / 2 ∈ transMap f g '' Ioo a 1 := by
          rw [himg]; exact ⟨by linarith, by linarith⟩
        rcases hmem1 with ⟨r1, hr1, heq1⟩
        rcases hmem2 with ⟨r2, hr2, heq2⟩
        have := injOn_transMap f g (hIoo'' hr1) (hIoo hr2) (heq1.trans heq2.symm)
        exact Set.disjoint_left.mp hdisj'' hr1 (this ▸ hr2)
      right
      constructor
      · let p := b' / 2
        let q := (a + 1) / 2
        have hp : p ∈ Ioo 0 b' := ⟨by dsimp [p]; linarith [lt_trans ha't₁ ht₁b'], by dsimp [p]; linarith [lt_trans ha't₁ ht₁b']⟩
        have hq : q ∈ Ioo a 1 := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
        let u := transMap f g q
        let v := transMap f g p
        have hu : u ∈ Ioo 0 d := by rw [← himg]; exact ⟨q, hq, rfl⟩
        have hv : v ∈ Ioo c' 1 := by rw [← himg']; exact ⟨p, hp, rfl⟩
        let Kp : Set (Ioo (0 : ℝ) 1) := Subtype.val ⁻¹' Icc p q
        let Ku : Set (Ioo (0 : ℝ) 1) := Subtype.val ⁻¹' Icc u v
        have hKp_comp : IsCompact Kp := isCompact_preimage_Icc_Ioo hp.1 hq.2
        have hKu_comp : IsCompact Ku := isCompact_preimage_Icc_Ioo hu.1 hv.2
        have hcov : f.range ∪ g.range = f.toFun '' Kp ∪ g.toFun '' Ku := by
          refine subset_antisymm ?_ (union_subset_union (image_subset_range _ _) (image_subset_range _ _))
          rintro x (⟨t, rfl⟩ | ⟨s, rfl⟩)
          · by_cases h1 : t.1 < p
            · right
              have ht1 : t.1 ∈ Ioo 0 b' := ⟨t.2.1, lt_trans h1 hp.2⟩
              have hτt : transMap f g t.1 ∈ Ioo c' 1 := by rw [← himg']; exact ⟨t.1, ht1, rfl⟩
              have hlt : transMap f g t.1 < v := hmono' ht1 hp h1
              refine ⟨⟨transMap f g t.1, transMap_mem f g (hIoo' ht1)⟩, ?_, apply_transMap f g (hIoo' ht1)⟩
              exact ⟨by linarith [hu.2, hdc', hτt.1], hlt.le⟩
            · push Not at h1
              by_cases h2 : t.1 ≤ q
              · left; exact ⟨t, ⟨h1, h2⟩, rfl⟩
              · push Not at h2
                right
                have ht2 : t.1 ∈ Ioo a 1 := ⟨lt_trans hq.1 h2, t.2.2⟩
                have hτt : transMap f g t.1 ∈ Ioo 0 d := by rw [← himg]; exact ⟨t.1, ht2, rfl⟩
                have hgt : u < transMap f g t.1 := hmono hq ht2 h2
                refine ⟨⟨transMap f g t.1, transMap_mem f g (hIoo ht2)⟩, ?_, apply_transMap f g (hIoo ht2)⟩
                exact ⟨hgt.le, by linarith [hv.1, hdc', hτt.2]⟩
          · by_cases h1 : s.1 < u
            · left
              have hs1 : s.1 ∈ transMap f g '' Ioo a 1 := by rw [himg]; exact ⟨s.2.1, lt_trans h1 hu.2⟩
              rcases hs1 with ⟨t, ht, hst⟩
              have htq : t < q := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with rfl | hgt
                · linarith
                · linarith [hmono hq ht hgt]
              have hts : f.toFun ⟨t, (hIoo ht).1⟩ = g.toFun s := by
                have := apply_transMap f g (hIoo ht)
                rw [← this]; congr 1; exact Subtype.ext hst
              exact ⟨⟨t, (hIoo ht).1⟩, ⟨by linarith [hp.2, hb'a, ht.1], htq.le⟩, hts⟩
            · push Not at h1
              by_cases h2 : s.1 ≤ v
              · right; exact ⟨s, ⟨h1, h2⟩, rfl⟩
              · push Not at h2
                left
                have hs2 : s.1 ∈ transMap f g '' Ioo 0 b' := by rw [himg']; exact ⟨lt_trans hv.1 h2, s.2.2⟩
                rcases hs2 with ⟨t, ht, hst⟩
                have hpt : p < t := by
                  by_contra hge; push Not at hge
                  rcases eq_or_lt_of_le hge with rfl | hgt
                  · linarith
                  · linarith [hmono' ht hp hgt]
                have hts : f.toFun ⟨t, (hIoo' ht).1⟩ = g.toFun s := by
                  have := apply_transMap f g (hIoo' ht)
                  rw [← this]; congr 1; exact Subtype.ext hst
                exact ⟨⟨t, (hIoo' ht).1⟩, ⟨hpt.le, by linarith [ht.2, hb'a, hq.1]⟩, hts⟩
        rw [hcov]
        exact (hKp_comp.image f.isOpenEmbedding.continuous).union
          (hKu_comp.image g.isOpenEmbedding.continuous)
      · intro x ⟨hxf, hxg⟩
        have hxS : f.inv x ∈ overlapSet f g := ⟨f.inv_mem hxf, by rw [f.apply_inv hxf]; exact hxg⟩
        rw [hS_eq] at hxS
        rcases hxS with hx1 | hx2
        · let δ := min (f.inv x) (b' - f.inv x)
          refine ⟨δ, lt_min hx1.1 (by linarith [hx1.2]), ?_, ?_⟩
          · intro t ht
            rw [hS_eq]; left
            exact ⟨by linarith [ht.1, min_le_left (f.inv x) (b' - f.inv x)],
              by linarith [ht.2, min_le_right (f.inv x) (b' - f.inv x)]⟩
          · exact hmono'.mono (fun t ht => ⟨by linarith [ht.1, min_le_left (f.inv x) (b' - f.inv x)],
              by linarith [ht.2, min_le_right (f.inv x) (b' - f.inv x)]⟩)
        · let δ := min (f.inv x - a) (1 - f.inv x)
          refine ⟨δ, lt_min (by linarith [hx2.1]) (by linarith [hx2.2]), ?_, ?_⟩
          · intro t ht
            rw [hS_eq]; right
            exact ⟨by linarith [ht.1, min_le_left (f.inv x - a) (1 - f.inv x)],
              by linarith [ht.2, min_le_right (f.inv x - a) (1 - f.inv x)]⟩
          · exact hmono.mono (fun t ht => ⟨by linarith [ht.1, min_le_left (f.inv x - a) (1 - f.inv x)],
              by linarith [ht.2, min_le_right (f.inv x - a) (1 - f.inv x)]⟩)
    · push Not at hex
      have hS_eq : overlapSet f g = Ioo a 1 := by
        refine subset_antisymm ?_ hIoo
        intro t ht
        exact ⟨hex t ht, (overlapSet_subset f g ht).2⟩
      left
      exact glue_single_overlap f g ha0 ha1 hcd hd_lt hS_eq hmono himg htend_1

lemma glue_charts [T2Space F] (f g : IChart F) (hne : (f.range ∩ g.range).Nonempty) :
    (∃ h : IChart F, h.range = f.range ∪ g.range) ∨
    (∃ g' : IChart F, g'.range = g.range ∧ IsCompact (f.range ∪ g'.range) ∧ PosTrans f g') := by
  rcases hne with ⟨x₀, hxf₀, hxg₀⟩
  have ht₀ : f.inv x₀ ∈ overlapSet f g := ⟨f.inv_mem hxf₀, by rw [f.apply_inv hxf₀]; exact hxg₀⟩
  obtain ⟨a, b, ha0, hat₀, ht₀b, hb1, hIoo, ha, hb⟩ :=
    exists_max_Ioo (isOpen_overlapSet f g) (overlapSet_subset f g) ht₀
  have hab : a < b := lt_trans hat₀ ht₀b
  have hmono_or_anti := ((continuousOn_transMap f g).mono hIoo).strictMonoOn_of_injOn_Ioo
    hab ((injOn_transMap f g).mono hIoo)
  suffices hmain : ∀ g₁ : IChart F, g₁.range = g.range →
      Ioo a b ⊆ overlapSet f g₁ → a ∉ overlapSet f g₁ → b ∉ overlapSet f g₁ →
      StrictMonoOn (transMap f g₁) (Ioo a b) →
      (∃ h : IChart F, h.range = f.range ∪ g.range) ∨
      (∃ g' : IChart F, g'.range = g.range ∧ IsCompact (f.range ∪ g'.range) ∧ PosTrans f g') by
    rcases hmono_or_anti with hmono | hanti
    · exact hmain g rfl hIoo ha hb hmono
    · refine hmain g.flip g.flip_range (by rw [overlapSet_flip_right]; exact hIoo)
        (by rw [overlapSet_flip_right]; exact ha) (by rw [overlapSet_flip_right]; exact hb) ?_
      intro u hu v hv huv
      rw [transMap_flip_right f g (hIoo hu), transMap_flip_right f g (hIoo hv)]
      linarith [hanti hu hv huv]
  intro g₁ hg₁_range hIoo₁ ha₁ hb₁ hmono₁
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · rcases eq_or_lt_of_le hb1 with rfl | hb_lt
    · left
      refine ⟨g₁, ?_⟩
      rw [hg₁_range]
      symm
      refine union_eq_right.mpr ?_
      rintro x ⟨t, rfl⟩
      rw [← hg₁_range]
      exact (hIoo₁ t.2).2
    · -- a = 0, b < 1: flip both f and g₁ to reduce to glue_charts_right
      have hIoo_f : Ioo (1 - b) 1 ⊆ overlapSet f.flip g₁.flip := by
        intro t ht
        have h1t : 1 - t ∈ Ioo 0 b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hS := hIoo₁ h1t
        refine ⟨⟨by linarith [ht.1, hb_lt], ht.2⟩, ?_⟩
        rw [g₁.flip_range]
        exact hS.2
      have ha_f : (1 - b) ∉ overlapSet f.flip g₁.flip := by
        rintro ⟨h01, hmem⟩
        rw [g₁.flip_range] at hmem
        have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨hab, hb_lt⟩
        have hmem' : f.toFun ⟨b, hb01⟩ ∈ g₁.range := by
          convert hmem using 1
          simp only [IChart.flip]
          congr 1; exact Subtype.ext (by ring)
        exact hb₁ ⟨hb01, hmem'⟩
      have hmono_f : StrictMonoOn (transMap f.flip g₁.flip) (Ioo (1 - b) 1) := by
        intro u hu v hv huv
        have hu' : 1 - u ∈ Ioo 0 b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have hv' : 1 - v ∈ Ioo 0 b := ⟨by linarith [hv.2], by linarith [hv.1]⟩
        have huS := hIoo₁ hu'
        have hvS := hIoo₁ hv'
        have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1, hb_lt], hu.2⟩
        have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.1, hb_lt], hv.2⟩
        simp only [transMap, dif_pos hu01, dif_pos hv01]
        change g₁.flip.inv (f.toFun ⟨1 - u, huS.1⟩) < g₁.flip.inv (f.toFun ⟨1 - v, hvS.1⟩)
        rw [g₁.flip_inv huS.2, g₁.flip_inv hvS.2]
        have hlt := hmono₁ hv' hu' (by linarith)
        simp only [transMap, dif_pos huS.1, dif_pos hvS.1] at hlt
        linarith
      rcases glue_charts_right f.flip g₁.flip (by linarith) (by linarith) hIoo_f ha_f hmono_f with
        ⟨h, hh⟩ | ⟨hcomp, hpos⟩
      · left
        rw [f.flip_range, g₁.flip_range, hg₁_range] at hh
        exact ⟨h, hh⟩
      · right
        rw [f.flip_range, g₁.flip_range] at hcomp
        have hpos' : PosTrans f g₁ := by
          have := hpos.flip_both
          -- f.flip.flip = f, g₁.flip.flip = g₁
          intro x ⟨hxf, hxg⟩
          have hxf' : x ∈ f.flip.flip.range := by rw [IChart.flip_range, IChart.flip_range]; exact hxf
          have hxg' : x ∈ g₁.flip.flip.range := by rw [IChart.flip_range, IChart.flip_range]; exact hxg
          obtain ⟨δ, hδ, hsub, hmono⟩ := this x ⟨hxf', hxg'⟩
          have hinv_eq : f.flip.flip.inv x = f.inv x := by
            rw [IChart.flip_inv _ (by rw [IChart.flip_range]; exact hxf), IChart.flip_inv _ hxf]; ring
          rw [hinv_eq] at hsub hmono
          refine ⟨δ, hδ, ?_, ?_⟩
          · intro t ht
            have htS := hsub ht
            refine ⟨htS.1, ?_⟩
            have hmem := htS.2
            rw [IChart.flip_range, IChart.flip_range] at hmem
            convert hmem using 1
            simp only [IChart.flip]
            congr 1; exact Subtype.ext (by ring)
          · intro u hu v hv huv
            have hlt := hmono hu hv huv
            have huS := hsub hu
            have hvS := hsub hv
            have hu_eq : transMap f.flip.flip g₁.flip.flip u = transMap f g₁ u := by
              simp only [transMap, dif_pos huS.1]
              have hfu : f.flip.flip.toFun ⟨u, huS.1⟩ = f.toFun ⟨u, huS.1⟩ := by
                simp only [IChart.flip]; congr 1; exact Subtype.ext (by ring)
              rw [hfu]
              have hmem : f.toFun ⟨u, huS.1⟩ ∈ g₁.range := by
                rw [← hfu]; have := huS.2; rwa [IChart.flip_range, IChart.flip_range] at this
              rw [IChart.flip_inv _ (by rw [IChart.flip_range]; exact hmem), IChart.flip_inv _ hmem]; ring
            have hv_eq : transMap f.flip.flip g₁.flip.flip v = transMap f g₁ v := by
              simp only [transMap, dif_pos hvS.1]
              have hfv : f.flip.flip.toFun ⟨v, hvS.1⟩ = f.toFun ⟨v, hvS.1⟩ := by
                simp only [IChart.flip]; congr 1; exact Subtype.ext (by ring)
              rw [hfv]
              have hmem : f.toFun ⟨v, hvS.1⟩ ∈ g₁.range := by
                rw [← hfv]; have := hvS.2; rwa [IChart.flip_range, IChart.flip_range] at this
              rw [IChart.flip_inv _ (by rw [IChart.flip_range]; exact hmem), IChart.flip_inv _ hmem]; ring
            linarith
        exact ⟨g₁, hg₁_range, hcomp, hpos'⟩
  · rcases eq_or_lt_of_le hb1 with rfl | hb_lt
    · rcases glue_charts_right f g₁ ha_pos hab hIoo₁ ha₁ hmono₁ with ⟨h, hh⟩ | ⟨hcomp, hpos⟩
      · left; rw [hg₁_range] at hh; exact ⟨h, hh⟩
      · right; exact ⟨g₁, hg₁_range, hcomp, hpos⟩
    · left
      obtain ⟨_, _, _, himg₁, hc0, hd1, _, _⟩ :=
        strictMonoOn_endpoints f g₁ ha0 hab hb1 hIoo₁ ha₁ hb₁ hmono₁
      rw [hc0 ha_pos, hd1 hb_lt] at himg₁
      refine ⟨f, ?_⟩
      symm
      refine union_eq_left.mpr ?_
      rw [← hg₁_range]
      rintro x ⟨u, rfl⟩
      have hu : u.1 ∈ transMap f g₁ '' Ioo a b := by rw [himg₁]; exact u.2
      rcases hu with ⟨t, ht, htu⟩
      have h1 := apply_transMap f g₁ (hIoo₁ ht)
      refine ⟨⟨t, (hIoo₁ ht).1⟩, ?_⟩
      rw [← h1]; congr 1; exact Subtype.ext htu

lemma oriented_atlas_of_list [T2Space F] :
    ∀ (n : ℕ) (L : List (IChart F)), L.length = n → L ≠ [] →
      IsPreconnected (⋃ c ∈ L, c.range) →
      ∃ (φ₀ φ₁ : IChart F),
        (⋃ c ∈ L, c.range) ⊆ φ₀.range ∪ φ₁.range ∧ PosTrans φ₀ φ₁ := by
  intro n
  induction n with
  | zero =>
    intro L hlen hne
    exact absurd (List.eq_nil_of_length_eq_zero hlen) hne
  | succ m ih =>
    intro L hlen hne hconn
    cases L with
    | nil => exact absurd rfl hne
    | cons c₀ rest =>
      cases rest with
      | nil =>
        refine ⟨c₀, c₀, ?_, PosTrans.refl c₀⟩
        simp
      | cons c₁ tail =>
        let U := c₀.range
        let V := ⋃ c ∈ (c₁ :: tail), c.range
        have hW : (⋃ c ∈ (c₀ :: c₁ :: tail), c.range) = U ∪ V := by
          ext x; simp [U, V]
        have hU_open : IsOpen U := c₀.isOpen_range
        have hV_open : IsOpen V := isOpen_biUnion (fun c _ => c.isOpen_range)
        have hU_ne : (U ∩ (U ∪ V)).Nonempty := by
          rcases c₀.nonempty_range with ⟨x, hx⟩
          exact ⟨x, hx, Or.inl hx⟩
        have hV_ne : (V ∩ (U ∪ V)).Nonempty := by
          rcases c₁.nonempty_range with ⟨x, hx⟩
          have hxV : x ∈ V := mem_biUnion List.mem_cons_self hx
          exact ⟨x, hxV, Or.inr hxV⟩
        rw [hW] at hconn
        have hinter : ((U ∪ V) ∩ (U ∩ V)).Nonempty :=
          hconn U V hU_open hV_open subset_rfl (by rwa [inter_comm]) (by rwa [inter_comm])
        rcases hinter with ⟨x, _, hxU, hxV⟩
        simp only [V, mem_iUnion] at hxV
        rcases hxV with ⟨cⱼ, hcⱼ_mem, hxcⱼ⟩
        obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hcⱼ_mem
        rcases glue_charts c₀ cⱼ ⟨x, hxU, hxcⱼ⟩ with ⟨h, hh⟩ | ⟨g', hg'_range, hcomp, hpos⟩
        · let L' := h :: (L₁ ++ L₂)
          have hlen' : L'.length = m := by
            have h1 : (c₀ :: c₁ :: tail).length = m + 1 := hlen
            have h2 := congrArg List.length hsplit
            simp only [L', List.length_cons, List.length_append] at h1 h2 ⊢
            omega
          have hU_eq : (⋃ c ∈ L', c.range) = U ∪ V := by
            ext y
            simp only [L', U, V, mem_union, mem_iUnion]
            rw [hsplit]
            simp only [List.mem_cons, List.mem_append]
            constructor
            · rintro ⟨c, rfl | hc₁ | hc₂, hy⟩
              · rw [hh] at hy
                rcases hy with hy | hy
                · exact Or.inl hy
                · exact Or.inr ⟨cⱼ, Or.inr (Or.inl rfl), hy⟩
              · exact Or.inr ⟨c, Or.inl hc₁, hy⟩
              · exact Or.inr ⟨c, Or.inr (Or.inr hc₂), hy⟩
            · rintro (hy | ⟨c, hc₁ | rfl | hc₂, hy⟩)
              · exact ⟨h, Or.inl rfl, by rw [hh]; exact Or.inl hy⟩
              · exact ⟨c, Or.inr (Or.inl hc₁), hy⟩
              · exact ⟨h, Or.inl rfl, by rw [hh]; exact Or.inr hy⟩
              · exact ⟨c, Or.inr (Or.inr hc₂), hy⟩
          have hconn' : IsPreconnected (⋃ c ∈ L', c.range) := by rwa [hU_eq]
          obtain ⟨φ₀, φ₁, hsub, hpos⟩ := ih L' hlen' (List.cons_ne_nil _ _) hconn'
          rw [hU_eq, ← hW] at hsub
          exact ⟨φ₀, φ₁, hsub, hpos⟩
        · let W := U ∪ V
          let A := c₀.range ∪ g'.range
          have hA_open : IsOpen A := c₀.isOpen_range.union g'.isOpen_range
          have hA_closed : IsClosed A := hcomp.isClosed
          have hA_sub : A ⊆ W := by
            rintro y (hy | hy)
            · exact Or.inl hy
            · rw [hg'_range] at hy
              exact Or.inr (mem_biUnion hcⱼ_mem hy)
          have hW_sub_A : W ⊆ A := by
            by_contra hnot
            rw [not_subset] at hnot
            rcases hnot with ⟨y, hyW, hyA⟩
            have h1 : W ⊆ A ∪ Aᶜ := fun _ _ => em _
            have hWA : (W ∩ A).Nonempty := ⟨x, Or.inl hxU, Or.inl hxU⟩
            have hWAc : (W ∩ Aᶜ).Nonempty := ⟨y, hyW, hyA⟩
            have := hconn A Aᶜ hA_open hA_closed.isOpen_compl h1 hWA hWAc
            rcases this with ⟨z, _, hzA, hzAc⟩
            exact hzAc hzA
          refine ⟨c₀, g', ?_, hpos⟩
          rw [hW]
          exact hW_sub_A

end Gluing

section ManifoldCharts

lemma exists_ichart_around {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) F] (x : F) :
    ∃ c : IChart F, x ∈ c.range := by
  let e := chartAt (EuclideanSpace ℝ (Fin 1)) x
  have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x
  have hy : e x ∈ e.target := e.map_source hx
  let iso : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun r => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => r)
      invFun := fun v => v 0
      left_inv := fun r => rfl
      right_inv := fun v => by
        ext i; fin_cases i; rfl
      continuous_toFun :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)
      continuous_invFun :=
        (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous }
  have hopen : IsOpen (iso ⁻¹' e.target) := e.open_target.preimage iso.continuous
  have hmem : iso.symm (e x) ∈ iso ⁻¹' e.target := by simpa using hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (iso.symm (e x)) hmem
  let y₀ := iso.symm (e x)
  let affine : Ioo (0 : ℝ) 1 ≃ₜ Ioo (y₀ - r) (y₀ + r) :=
    { toFun := fun t => ⟨(y₀ - r) + 2 * r * t.1, by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
      invFun := fun s => ⟨(s.1 - (y₀ - r)) / (2 * r),
        div_pos (by linarith [s.2.1]) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith [s.2.2])⟩
      left_inv := fun t => Subtype.ext (by field_simp [hr.ne']; ring)
      right_inv := fun s => Subtype.ext (by field_simp [hr.ne']; ring)
      continuous_toFun :=
        (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.sub continuous_const).div_const (2 * r)).subtype_mk _ }
  have hsub : Ioo (y₀ - r) (y₀ + r) ⊆ iso ⁻¹' e.target := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  let incl : Ioo (y₀ - r) (y₀ + r) → e.target := fun s => ⟨iso s.1, hsub s.2⟩
  have hincl_open : IsOpenEmbedding incl := by
    have h1 : IsOpenEmbedding (Subtype.val : Ioo (y₀ - r) (y₀ + r) → ℝ) :=
      isOpen_Ioo.isOpenEmbedding_subtypeVal
    have h2 : IsOpenEmbedding (iso ∘ (Subtype.val : Ioo (y₀ - r) (y₀ + r) → ℝ)) :=
      iso.isOpenEmbedding.comp h1
    have h3 : IsOpenEmbedding (Subtype.val : e.target → EuclideanSpace ℝ (Fin 1)) :=
      e.open_target.isOpenEmbedding_subtypeVal
    rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
    refine ⟨(iso.continuous.comp continuous_subtype_val).subtype_mk _, ?_, ?_⟩
    · intro a b hab
      exact Subtype.ext (iso.injective (congrArg Subtype.val hab))
    · intro U hU
      have hU_open : IsOpen ((iso ∘ Subtype.val) '' U) := h2.isOpenMap U hU
      rw [isOpen_induced_iff]
      refine ⟨(iso ∘ Subtype.val) '' U, hU_open, ?_⟩
      ext ⟨z, hz⟩
      simp only [mem_preimage, mem_image, Function.comp_apply, incl]
      constructor
      · rintro ⟨a, ha, haeq⟩
        exact ⟨a, ha, Subtype.ext haeq⟩
      · rintro ⟨a, ha, haeq⟩
        exact ⟨a, ha, congrArg Subtype.val haeq⟩
  have he_symm_open : IsOpenEmbedding (fun v : e.target => e.symm v.1) := by
    have h1 := e.toHomeomorphSourceTarget.symm.isOpenEmbedding
    have h2 := e.open_source.isOpenEmbedding_subtypeVal
    exact h2.comp h1
  let c : IChart F :=
    { toFun := (fun v : e.target => e.symm v.1) ∘ incl ∘ affine
      isOpenEmbedding := he_symm_open.comp (hincl_open.comp affine.isOpenEmbedding) }
  refine ⟨c, ?_⟩
  refine ⟨⟨1 / 2, by norm_num⟩, ?_⟩
  change e.symm (iso ((y₀ - r) + 2 * r * (1 / 2 : ℝ))) = x
  have hmid : (y₀ - r) + 2 * r * (1 / 2 : ℝ) = y₀ := by ring
  rw [hmid]
  simp only [y₀, Homeomorph.apply_symm_apply]
  exact e.left_inv hx

end ManifoldCharts

end OMA.P_mo_151069

open OMA.P_mo_151069 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151069.main) := by
  classical
  intro hmain
  obtain ⟨G, hGrp, hTopG, hTopGrp, F, hTopF, hChartF, hAct, ι, e,
    hConn, hT2F, hSecF, hContSMul, hEmbι, hOpenEmbe, hCompat⟩ :=
    hmain 1 1 (by decide) (by decide) (by decide)
  have : PathConnectedSpace G := hConn.1
  let A : Matrix.GeneralLinearGroup (Fin 1) ℝ := -1
  have hA_val : (A : Matrix (Fin 1) (Fin 1) ℝ) = -1 := rfl
  let γ : Path (1 : G) (ι A) := PathConnectedSpace.somePath (1 : G) (ι A)
  let e' : ℝ → F := fun r => e (fun _ => r)
  have he'_cont : Continuous e' :=
    hOpenEmbe.continuous.comp (continuous_pi fun _ => continuous_id)
  have he'_inj : Function.Injective e' := by
    intro r₁ r₂ h
    have := hOpenEmbe.injective h
    exact congrFun this 0
  have hγ0 : ∀ r : ℝ, γ 0 • e' r = e' r := by
    intro r
    rw [γ.source, one_smul]
  have hγ1 : ∀ r : ℝ, γ 1 • e' r = e' (-r) := by
    intro r
    rw [γ.target]
    have h := hCompat A (fun _ => r)
    rw [hA_val, Matrix.neg_mulVec, Matrix.one_mulVec] at h
    exact h
  let c : unitInterval → F := fun t => γ t • e' 0
  have hc_cont : Continuous c :=
    hContSMul.continuous_smul.comp (γ.continuous.prodMk continuous_const)
  let K : Set F := Set.range c
  have hK_comp : IsCompact K := isCompact_range hc_cont
  have hK_conn : IsConnected K := isConnected_range hc_cont
  have hcover : K ⊆ ⋃ x : F, (Classical.choose (exists_ichart_around x)).range := by
    intro x _
    exact mem_iUnion.mpr ⟨x, Classical.choose_spec (exists_ichart_around x)⟩
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover
    (fun x : F => (Classical.choose (exists_ichart_around x)).range)
    (fun x => (Classical.choose (exists_ichart_around x)).isOpen_range) hcover
  let s' : Finset F := s.filter (fun x => (K ∩ (Classical.choose (exists_ichart_around x)).range).Nonempty)
  let L : List (IChart F) := s'.toList.map (fun x => Classical.choose (exists_ichart_around x))
  have hK_sub_L : K ⊆ ⋃ ch ∈ L, ch.range := by
    intro y hyK
    have hy := hs hyK
    simp only [mem_iUnion] at hy
    rcases hy with ⟨x, hxs, hyx⟩
    have hxs' : x ∈ s' := Finset.mem_filter.mpr ⟨hxs, ⟨y, hyK, hyx⟩⟩
    exact mem_biUnion (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hxs', rfl⟩) hyx
  have hL_ne : L ≠ [] := by
    intro hnil
    have h0 : c 0 ∈ K := mem_range_self 0
    have := hK_sub_L h0
    simp [hnil] at this
  have hW_conn : IsPreconnected (⋃ ch ∈ L, ch.range) := by
    intro U V hU hV hcov hneU hneV
    by_cases hKU : (K ∩ U).Nonempty
    · by_cases hKV : (K ∩ V).Nonempty
      · obtain ⟨z, hzK, hzUV⟩ := hK_conn.isPreconnected U V hU hV (hK_sub_L.trans hcov) hKU hKV
        exact ⟨z, hK_sub_L hzK, hzUV⟩
      · rcases hneV with ⟨y, hyW, hyV⟩
        simp only [mem_iUnion] at hyW
        rcases hyW with ⟨ch, hchL, hych⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hchL
        obtain ⟨z₀, hz₀K, hz₀ch⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
        have hz₀U : z₀ ∈ U := by
          rcases hcov (hK_sub_L hz₀K) with h | h
          · exact h
          · exact absurd ⟨z₀, hz₀K, h⟩ hKV
        have hch_sub : (Classical.choose (exists_ichart_around x)).range ⊆ ⋃ ch ∈ L, ch.range :=
          subset_biUnion_of_mem hchL
        obtain ⟨z, hzch, hzUV⟩ := (Classical.choose (exists_ichart_around x)).isConnected_range.isPreconnected
          U V hU hV (hch_sub.trans hcov) ⟨z₀, hz₀ch, hz₀U⟩ ⟨y, hych, hyV⟩
        exact ⟨z, hch_sub hzch, hzUV⟩
    · rcases hneU with ⟨y, hyW, hyU⟩
      simp only [mem_iUnion] at hyW
      rcases hyW with ⟨ch, hchL, hych⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hchL
      obtain ⟨z₀, hz₀K, hz₀ch⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
      have hz₀V : z₀ ∈ V := by
        rcases hcov (hK_sub_L hz₀K) with h | h
        · exact absurd ⟨z₀, hz₀K, h⟩ hKU
        · exact h
      have hch_sub : (Classical.choose (exists_ichart_around x)).range ⊆ ⋃ ch ∈ L, ch.range :=
        subset_biUnion_of_mem hchL
      obtain ⟨z, hzch, hzUV⟩ := (Classical.choose (exists_ichart_around x)).isConnected_range.isPreconnected
        U V hU hV (hch_sub.trans hcov) ⟨y, hych, hyU⟩ ⟨z₀, hz₀ch, hz₀V⟩
      exact ⟨z, hch_sub hzch, hzUV⟩
  obtain ⟨φ₀, φ₁, hW_sub, hpos01⟩ := oriented_atlas_of_list L.length L rfl hL_ne hW_conn
  have hK_sub : K ⊆ φ₀.range ∪ φ₁.range := hK_sub_L.trans hW_sub
  let φ : Fin 2 → IChart F := ![φ₀, φ₁]
  have hpos_all : ∀ i j : Fin 2, PosTrans (φ i) (φ j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact PosTrans.refl φ₀
    · exact hpos01
    · exact hpos01.symm
    · exact PosTrans.refl φ₁
  let Pos : Set unitInterval :=
    {t | ∃ (i : Fin 2) (δ : ℝ), 0 < δ ∧
      (∀ r ∈ Ioo (-δ) δ, γ t • e' r ∈ (φ i).range) ∧
      StrictMonoOn (fun r => (φ i).inv (γ t • e' r)) (Ioo (-δ) δ)}
  let Neg : Set unitInterval :=
    {t | ∃ (i : Fin 2) (δ : ℝ), 0 < δ ∧
      (∀ r ∈ Ioo (-δ) δ, γ t • e' r ∈ (φ i).range) ∧
      StrictAntiOn (fun r => (φ i).inv (γ t • e' r)) (Ioo (-δ) δ)}
  have hPos_or_Neg : ∀ t : unitInterval, t ∈ Pos ∨ t ∈ Neg := by
    intro t
    have hct : γ t • e' 0 ∈ φ₀.range ∪ φ₁.range := hK_sub (mem_range_self t)
    have hex_i : ∃ i : Fin 2, γ t • e' 0 ∈ (φ i).range := by
      rcases hct with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    rcases hex_i with ⟨i, hi⟩
    have hcont_r : Continuous (fun r : ℝ => γ t • e' r) :=
      (continuous_const_smul (γ t)).comp he'_cont
    have hopen_pre : IsOpen ((fun r : ℝ => γ t • e' r) ⁻¹' (φ i).range) :=
      (φ i).isOpen_range.preimage hcont_r
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_pre 0 hi
    have hmem_Ioo : ∀ r ∈ Ioo (-δ) δ, γ t • e' r ∈ (φ i).range := by
      intro r hr
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact hr
    have hcont_comp : ContinuousOn (fun r => (φ i).inv (γ t • e' r)) (Ioo (-δ) δ) :=
      (φ i).continuousOn_inv.comp hcont_r.continuousOn hmem_Ioo
    have hinj_comp : InjOn (fun r => (φ i).inv (γ t • e' r)) (Ioo (-δ) δ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (φ i).injOn_inv (hmem_Ioo r₁ hr₁) (hmem_Ioo r₂ hr₂) heq
      exact he'_inj (MulAction.injective (γ t) h1)
    rcases hcont_comp.strictMonoOn_of_injOn_Ioo (by linarith) hinj_comp with hm | ha
    · exact Or.inl ⟨i, δ, hδ, hmem_Ioo, hm⟩
    · exact Or.inr ⟨i, δ, hδ, hmem_Ioo, ha⟩
  have hDisj : ∀ t : unitInterval, ¬ (t ∈ Pos ∧ t ∈ Neg) := by
    rintro t ⟨⟨i, δ₁, hδ₁, hmem₁, hmono⟩, ⟨j, δ₂, hδ₂, hmem₂, hanti⟩⟩
    let x := γ t • e' 0
    have hxi : x ∈ (φ i).range := hmem₁ 0 ⟨by linarith, hδ₁⟩
    have hxj : x ∈ (φ j).range := hmem₂ 0 ⟨by linarith, hδ₂⟩
    obtain ⟨ε, hε, hsub, htr_mono⟩ := hpos_all i j x ⟨hxi, hxj⟩
    have hcont_i : ContinuousAt (fun r => (φ i).inv (γ t • e' r)) 0 := by
      have h1 : ContinuousOn (fun r => (φ i).inv (γ t • e' r)) (Ioo (-δ₁) δ₁) :=
        (φ i).continuousOn_inv.comp ((continuous_const_smul (γ t)).comp he'_cont).continuousOn hmem₁
      exact h1.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ₁⟩)
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont_i ε hε
    let r := min (min δ₁ δ₂) η / 2
    have hr_pos : 0 < r := half_pos (lt_min (lt_min hδ₁ hδ₂) hη)
    have hr_lt_min : r < min (min δ₁ δ₂) η := half_lt_self (lt_min (lt_min hδ₁ hδ₂) hη)
    have hr1 : r ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith, lt_of_lt_of_le hr_lt_min ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hr2 : r ∈ Ioo (-δ₂) δ₂ :=
      ⟨by linarith, lt_of_lt_of_le hr_lt_min ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hr_η : dist r 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact lt_of_lt_of_le (half_lt_self (lt_min (lt_min hδ₁ hδ₂) hη)) (min_le_right _ _)
    have hdist := hη_ball hr_η
    rw [Real.dist_eq, abs_lt] at hdist
    have h0_in : (φ i).inv x ∈ Ioo ((φ i).inv x - ε) ((φ i).inv x + ε) :=
      ⟨by linarith, by linarith⟩
    have hr_in : (φ i).inv (γ t • e' r) ∈ Ioo ((φ i).inv x - ε) ((φ i).inv x + ε) :=
      ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
    have hlt_i : (φ i).inv x < (φ i).inv (γ t • e' r) :=
      hmono ⟨by linarith, hδ₁⟩ hr1 hr_pos
    have hlt_tr := htr_mono h0_in hr_in hlt_i
    have htr0 : transMap (φ i) (φ j) ((φ i).inv x) = (φ j).inv x := by
      simp only [transMap, dif_pos ((φ i).inv_mem hxi), (φ i).apply_inv hxi]
    have htrr : transMap (φ i) (φ j) ((φ i).inv (γ t • e' r)) = (φ j).inv (γ t • e' r) := by
      simp only [transMap, dif_pos ((φ i).inv_mem (hmem₁ r hr1)), (φ i).apply_inv (hmem₁ r hr1)]
    rw [htr0, htrr] at hlt_tr
    have hgt_j : (φ j).inv (γ t • e' r) < (φ j).inv x :=
      hanti ⟨by linarith, hδ₂⟩ hr2 hr_pos
    linarith
  have hPos_open : IsOpen Pos := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    rcases ht₀ with ⟨i, δ, hδ, hmem, hmono⟩
    have hcont_pair : Continuous (fun p : unitInterval × ℝ => γ p.1 • e' p.2) :=
      hContSMul.continuous_smul.comp ((γ.continuous.comp continuous_fst).prodMk (he'_cont.comp continuous_snd))
    have hopen_pair : IsOpen ((fun p : unitInterval × ℝ => γ p.1 • e' p.2) ⁻¹' (φ i).range) :=
      (φ i).isOpen_range.preimage hcont_pair
    have hmem_0 : (t₀, (0 : ℝ)) ∈ (fun p : unitInterval × ℝ => γ p.1 • e' p.2) ⁻¹' (φ i).range :=
      hmem 0 ⟨by linarith, hδ⟩
    rw [isOpen_iff_mem_nhds] at hopen_pair
    have hnhds := hopen_pair (t₀, 0) hmem_0
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩
    obtain ⟨δ', hδ', hδ'_ball⟩ := Metric.mem_nhds_iff.mp hU₂
    let δ₁ := min δ δ'
    have hδ₁ : 0 < δ₁ := lt_min hδ hδ'
    let r₁ := δ₁ / 2
    have hr₁_pos : 0 < r₁ := half_pos hδ₁
    have hr₁_lt : r₁ < δ := lt_of_lt_of_le (half_lt_self hδ₁) (min_le_left δ δ')
    have hlt₀ : (φ i).inv (γ t₀ • e' 0) < (φ i).inv (γ t₀ • e' r₁) :=
      hmono ⟨by linarith, hδ⟩ ⟨by linarith, hr₁_lt⟩ hr₁_pos
    have hcont_0 : ContinuousAt (fun t : unitInterval => (φ i).inv (γ t • e' 0)) t₀ := by
      have h1 : Continuous (fun t : unitInterval => γ t • e' 0) := hc_cont
      exact ContinuousAt.comp (g := (φ i).inv) (f := fun t : unitInterval => γ t • e' 0)
        ((φ i).continuousOn_inv.continuousAt ((φ i).isOpen_range.mem_nhds (hmem 0 ⟨by linarith, hδ⟩)))
        h1.continuousAt
    have hcont_r₁ : ContinuousAt (fun t : unitInterval => (φ i).inv (γ t • e' r₁)) t₀ := by
      have h1 : Continuous (fun t : unitInterval => γ t • e' r₁) :=
        hContSMul.continuous_smul.comp (γ.continuous.prodMk continuous_const)
      exact ContinuousAt.comp (g := (φ i).inv) (f := fun t : unitInterval => γ t • e' r₁)
        ((φ i).continuousOn_inv.continuousAt ((φ i).isOpen_range.mem_nhds (hmem r₁ ⟨by linarith, hr₁_lt⟩)))
        h1.continuousAt
    have hlt_ev : ∀ᶠ t in 𝓝 t₀, (φ i).inv (γ t • e' 0) < (φ i).inv (γ t • e' r₁) :=
      (hcont_r₁.sub hcont_0).eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr hlt₀)) |> fun h =>
        h.mono fun t ht => sub_pos.mp ht
    filter_upwards [hU₁, hlt_ev] with t htU₁ htlt
    have hmem_t : ∀ r ∈ Ioo (-δ₁) δ₁, γ t • e' r ∈ (φ i).range := by
      intro r hr
      have hrU₂ : r ∈ U₂ := hδ'_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hr.1, min_le_right δ δ'], by linarith [hr.2, min_le_right δ δ']⟩)
      exact hU_sub (mk_mem_prod htU₁ hrU₂)
    have hcont_t : ContinuousOn (fun r => (φ i).inv (γ t • e' r)) (Ioo (-δ₁) δ₁) :=
      (φ i).continuousOn_inv.comp ((continuous_const_smul (γ t)).comp he'_cont).continuousOn hmem_t
    have hinj_t : InjOn (fun r => (φ i).inv (γ t • e' r)) (Ioo (-δ₁) δ₁) := by
      intro a ha b hb hab
      exact he'_inj (MulAction.injective (γ t) ((φ i).injOn_inv (hmem_t a ha) (hmem_t b hb) hab))
    rcases hcont_t.strictMonoOn_of_injOn_Ioo (by linarith) hinj_t with hm | ha
    · exact ⟨i, δ₁, hδ₁, hmem_t, hm⟩
    · exfalso
      have hr₁_lt₁ : r₁ < δ₁ := half_lt_self hδ₁
      have := ha ⟨by linarith, hδ₁⟩ ⟨by linarith, hr₁_lt₁⟩ hr₁_pos
      linarith
  have hNeg_open : IsOpen Neg := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    rcases ht₀ with ⟨i, δ, hδ, hmem, hanti⟩
    have hcont_pair : Continuous (fun p : unitInterval × ℝ => γ p.1 • e' p.2) :=
      hContSMul.continuous_smul.comp ((γ.continuous.comp continuous_fst).prodMk (he'_cont.comp continuous_snd))
    have hopen_pair : IsOpen ((fun p : unitInterval × ℝ => γ p.1 • e' p.2) ⁻¹' (φ i).range) :=
      (φ i).isOpen_range.preimage hcont_pair
    have hmem_0 : (t₀, (0 : ℝ)) ∈ (fun p : unitInterval × ℝ => γ p.1 • e' p.2) ⁻¹' (φ i).range :=
      hmem 0 ⟨by linarith, hδ⟩
    rw [isOpen_iff_mem_nhds] at hopen_pair
    have hnhds := hopen_pair (t₀, 0) hmem_0
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩
    obtain ⟨δ', hδ', hδ'_ball⟩ := Metric.mem_nhds_iff.mp hU₂
    let δ₁ := min δ δ'
    have hδ₁ : 0 < δ₁ := lt_min hδ hδ'
    let r₁ := δ₁ / 2
    have hr₁_pos : 0 < r₁ := half_pos hδ₁
    have hr₁_lt : r₁ < δ := lt_of_lt_of_le (half_lt_self hδ₁) (min_le_left δ δ')
    have hgt₀ : (φ i).inv (γ t₀ • e' r₁) < (φ i).inv (γ t₀ • e' 0) :=
      hanti ⟨by linarith, hδ⟩ ⟨by linarith, hr₁_lt⟩ hr₁_pos
    have hcont_0 : ContinuousAt (fun t : unitInterval => (φ i).inv (γ t • e' 0)) t₀ := by
      have h1 : Continuous (fun t : unitInterval => γ t • e' 0) := hc_cont
      exact ContinuousAt.comp (g := (φ i).inv) (f := fun t : unitInterval => γ t • e' 0)
        ((φ i).continuousOn_inv.continuousAt ((φ i).isOpen_range.mem_nhds (hmem 0 ⟨by linarith, hδ⟩)))
        h1.continuousAt
    have hcont_r₁ : ContinuousAt (fun t : unitInterval => (φ i).inv (γ t • e' r₁)) t₀ := by
      have h1 : Continuous (fun t : unitInterval => γ t • e' r₁) :=
        hContSMul.continuous_smul.comp (γ.continuous.prodMk continuous_const)
      exact ContinuousAt.comp (g := (φ i).inv) (f := fun t : unitInterval => γ t • e' r₁)
        ((φ i).continuousOn_inv.continuousAt ((φ i).isOpen_range.mem_nhds (hmem r₁ ⟨by linarith, hr₁_lt⟩)))
        h1.continuousAt
    have hgt_ev : ∀ᶠ t in 𝓝 t₀, (φ i).inv (γ t • e' r₁) < (φ i).inv (γ t • e' 0) :=
      (hcont_0.sub hcont_r₁).eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr hgt₀)) |> fun h =>
        h.mono fun t ht => sub_pos.mp ht
    filter_upwards [hU₁, hgt_ev] with t htU₁ htgt
    have hmem_t : ∀ r ∈ Ioo (-δ₁) δ₁, γ t • e' r ∈ (φ i).range := by
      intro r hr
      have hrU₂ : r ∈ U₂ := hδ'_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hr.1, min_le_right δ δ'], by linarith [hr.2, min_le_right δ δ']⟩)
      exact hU_sub (mk_mem_prod htU₁ hrU₂)
    have hcont_t : ContinuousOn (fun r => (φ i).inv (γ t • e' r)) (Ioo (-δ₁) δ₁) :=
      (φ i).continuousOn_inv.comp ((continuous_const_smul (γ t)).comp he'_cont).continuousOn hmem_t
    have hinj_t : InjOn (fun r => (φ i).inv (γ t • e' r)) (Ioo (-δ₁) δ₁) := by
      intro a ha b hb hab
      exact he'_inj (MulAction.injective (γ t) ((φ i).injOn_inv (hmem_t a ha) (hmem_t b hb) hab))
    rcases hcont_t.strictMonoOn_of_injOn_Ioo (by linarith) hinj_t with hm | ha
    · exfalso
      have hr₁_lt₁ : r₁ < δ₁ := by simp only [r₁]; linarith
      have := hm ⟨by linarith, hδ₁⟩ ⟨by linarith, hr₁_lt₁⟩ hr₁_pos
      linarith
    · exact ⟨i, δ₁, hδ₁, hmem_t, ha⟩
  have hPos_iff : (0 : unitInterval) ∈ Pos ↔ (1 : unitInterval) ∈ Pos := by
    have hconn_I : IsPreconnected (univ : Set unitInterval) := isPreconnected_univ
    constructor
    · intro h0
      by_contra h1
      have h1N : (1 : unitInterval) ∈ Neg := (hPos_or_Neg 1).resolve_left h1
      have hsub : (univ : Set unitInterval) ⊆ Pos ∪ Neg := fun t _ => hPos_or_Neg t
      obtain ⟨t, _, htP, htN⟩ := hconn_I Pos Neg hPos_open hNeg_open hsub ⟨0, trivial, h0⟩ ⟨1, trivial, h1N⟩
      exact hDisj t ⟨htP, htN⟩
    · intro h1
      by_contra h0
      have h0N : (0 : unitInterval) ∈ Neg := (hPos_or_Neg 0).resolve_left h0
      have hsub : (univ : Set unitInterval) ⊆ Pos ∪ Neg := fun t _ => hPos_or_Neg t
      obtain ⟨t, _, htP, htN⟩ := hconn_I Pos Neg hPos_open hNeg_open hsub ⟨1, trivial, h1⟩ ⟨0, trivial, h0N⟩
      exact hDisj t ⟨htP, htN⟩
  have h01_flip : (0 : unitInterval) ∈ Pos ↔ (1 : unitInterval) ∈ Neg := by
    constructor
    · rintro ⟨i, δ, hδ, hmem, hmono⟩
      refine ⟨i, δ, hδ, ?_, ?_⟩
      · intro r hr
        rw [hγ1 r]
        simpa [hγ0 (-r)] using hmem (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      · intro u hu v hv huv
        dsimp only
        rw [hγ1 u, hγ1 v]
        have hu' : -u ∈ Ioo (-δ) δ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have hv' : -v ∈ Ioo (-δ) δ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
        have := hmono hv' hu' (by linarith)
        simpa [hγ0 (-v), hγ0 (-u)] using this
    · rintro ⟨i, δ, hδ, hmem, hanti⟩
      refine ⟨i, δ, hδ, ?_, ?_⟩
      · intro r hr
        rw [hγ0 r]
        have h := hmem (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
        rwa [hγ1 (-r), neg_neg] at h
      · intro u hu v hv huv
        dsimp only
        rw [hγ0 u, hγ0 v]
        have hu' : -u ∈ Ioo (-δ) δ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have hv' : -v ∈ Ioo (-δ) δ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
        have := hanti hv' hu' (by linarith)
        dsimp only at this
        rw [hγ1 (-v), hγ1 (-u), neg_neg, neg_neg] at this
        exact this
  rcases hPos_or_Neg 0 with h0P | h0N
  · exact hDisj 1 ⟨hPos_iff.mp h0P, h01_flip.mp h0P⟩
  · have h1P : (1 : unitInterval) ∈ Pos := by
      rcases hPos_or_Neg 1 with h1P | h1N
      · exact h1P
      · exact absurd (h01_flip.mpr h1N) (fun h => hDisj 0 ⟨h, h0N⟩)
    exact hDisj 0 ⟨hPos_iff.mpr h1P, h0N⟩
