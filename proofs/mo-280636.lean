import OMAStatements.S_mo_280636

open OMA.S_mo_280636
open scoped ContDiff

namespace OMA.P_mo_280636

noncomputable def bend (x : ℝ) : ℝ := (x ^ 2 + x) / 2

noncomputable def unbend (x : ℝ) : ℝ := (Real.sqrt (1 + 8 * x) - 1) / 2

def reflect (x : ℝ) : ℝ := 1 - x

lemma bend_smooth : ContDiff ℝ ∞ bend := by
  unfold bend
  fun_prop

lemma reflect_smooth : ContDiff ℝ ∞ reflect := by
  unfold reflect
  fun_prop

lemma smoothOnInterval_of_global {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    SmoothOnInterval f :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, hf.contDiffOn⟩

lemma bend_diffeomorphism : IntervalDiffeomorphism bend unbend := by
  have hu (x : ℝ) (hx : x ∈ UnitInterval) :
      unbend x ∈ UnitInterval ∧ bend (unbend x) = x := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + 8 * x by linarith [hx.1])
    have hnonneg := Real.sqrt_nonneg (1 + 8 * x)
    have h₁ : 1 ≤ Real.sqrt (1 + 8 * x) := by
      by_contra! hn
      nlinarith [hx.1, mul_nonneg hnonneg (sub_nonneg.mpr hn.le)]
    have h₃ : Real.sqrt (1 + 8 * x) ≤ 3 := by
      by_contra! hn
      nlinarith [hx.2, sq_nonneg (Real.sqrt (1 + 8 * x) - 3)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold unbend
      linarith
    · unfold unbend
      linarith
    · unfold bend unbend
      nlinarith
  refine ⟨smoothOnInterval_of_global bend_smooth, ?_, ?_, fun x hx => (hu x hx).1, ?_,
    fun x hx => (hu x hx).2⟩
  · refine ⟨Set.Ioi (-(1 / 8 : ℝ)), isOpen_Ioi, ?_, ?_⟩
    · intro x hx
      change -(1 / 8 : ℝ) < x
      linarith [hx.1]
    · unfold unbend
      have hs : ContDiffOn ℝ ∞ (fun x : ℝ => 1 + 8 * x) (Set.Ioi (-(1 / 8 : ℝ))) := by
        fun_prop
      have hroot := hs.sqrt (fun x hx => show 1 + 8 * x ≠ 0 by
        linarith [Set.mem_Ioi.mp hx])
      fun_prop
  · intro x hx
    have hx₂ : x ^ 2 ≤ x := by
      nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    exact ⟨by unfold bend; nlinarith [hx.1, sq_nonneg x],
      by unfold bend; linarith [hx.2]⟩
  · intro x hx
    have hs : 1 + 8 * bend x = (2 * x + 1) ^ 2 := by unfold bend; ring
    unfold unbend
    rw [hs, Real.sqrt_sq (by linarith [hx.1])]
    ring

lemma reflect_diffeomorphism : IntervalDiffeomorphism reflect reflect := by
  have hmap : Set.MapsTo reflect UnitInterval UnitInterval := by
    intro x hx
    exact ⟨by unfold reflect; linarith [hx.2], by unfold reflect; linarith [hx.1]⟩
  have hinv : Set.LeftInvOn reflect reflect UnitInterval := by
    intro x _
    unfold reflect
    ring
  have hs := smoothOnInterval_of_global reflect_smooth
  exact ⟨hs, hs, hmap, hmap, hinv, hinv⟩

/-- A strictly increasing map with a preimage for every element of a finite set
fixes every element of that set. -/
lemma fixes_of_preimages {f : ℝ → ℝ} {s : Finset ℝ}
    (hmono : StrictMonoOn f (s : Set ℝ))
    (hpre : ∀ x ∈ s, ∃ y ∈ s, f y = x) :
    ∀ x ∈ s, f x = x := by
  classical
  intro x hx
  rcases lt_trichotomy x (f x) with hlt | heq | hgt
  · let t := s.filter (fun y => y < f y)
    have hn : t.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩
    let m := t.min' hn
    have hm : m ∈ t := t.min'_mem hn
    have hms := Finset.mem_filter.mp hm
    obtain ⟨y, hys, hy⟩ := hpre m hms.1
    have hlt' : y < m := by
      by_contra! hle
      exact (not_lt_of_ge (hmono.monotoneOn hms.1 hys hle)) (hy ▸ hms.2)
    have hyt : y ∈ t := Finset.mem_filter.mpr ⟨hys, hy.symm ▸ hlt'⟩
    exact (not_lt_of_ge (t.min'_le y hyt) hlt').elim
  · exact heq.symm
  · let t := s.filter (fun y => f y < y)
    have hn : t.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hgt⟩⟩
    let m := t.max' hn
    have hm : m ∈ t := t.max'_mem hn
    have hms := Finset.mem_filter.mp hm
    obtain ⟨y, hys, hy⟩ := hpre m hms.1
    have hlt' : m < y := by
      by_contra! hle
      exact (not_lt_of_ge (hmono.monotoneOn hys hms.1 hle)) (hy.symm ▸ hms.2)
    have hyt : y ∈ t := Finset.mem_filter.mpr ⟨hys, hy.symm ▸ hlt'⟩
    exact (not_lt_of_ge (t.le_max' y hyt) hlt').elim

lemma support_coordinates {c : Coefficients}
    (hc : Finsupp.mapDomain (pairMap bend) c = c)
    (π : (ℝ × ℝ) → ℝ) (hπ : ∀ p, π (pairMap bend p) = bend (π p))
    {p : ℝ × ℝ} (hp : p ∈ c.support) :
    π p = 0 ∨ π p = 1 := by
  classical
  let s := c.support.image π
  have hpre : ∀ x ∈ s, ∃ y ∈ s, bend y = x := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hq' : q ∈ (c.mapDomain (pairMap bend)).support := hc.symm ▸ hq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq')
    exact ⟨π z, Finset.mem_image_of_mem π hz, (hπ z).symm⟩
  have hbound : ∀ x ∈ s, -(1 / 8 : ℝ) ≤ x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hpre x hx
    unfold bend
    nlinarith [sq_nonneg (y + 1 / 2)]
  have hmono : StrictMonoOn bend (s : Set ℝ) := by
    intro x hx y hy hxy
    have hsum : 0 < y + x + 1 := by linarith [hbound x hx, hbound y hy]
    unfold bend
    nlinarith [mul_pos (sub_pos.mpr hxy) hsum]
  have hfix := fixes_of_preimages hmono hpre (π p) (Finset.mem_image_of_mem π hp)
  have hprod : π p * (π p - 1) = 0 := by unfold bend at hfix; nlinarith
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

noncomputable def corners : Finset (ℝ × ℝ) := {(0, 0), (0, 1), (1, 0), (1, 1)}

lemma support_corners {c : Coefficients} (hc : c.mapDomain (pairMap bend) = c) :
    c.support ⊆ corners := by
  intro p hp
  have h₁ := support_coordinates hc Prod.fst (fun _ => rfl) hp
  have h₂ := support_coordinates hc Prod.snd (fun _ => rfl) hp
  obtain ⟨x, y⟩ := p
  change x = 0 ∨ x = 1 at h₁
  change y = 0 ∨ y = 1 at h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [corners]

lemma map_at_zero (c : Coefficients) (hc : c.support ⊆ corners)
    (π : (ℝ × ℝ) → ℝ) :
    c.mapDomain π 0 =
      ∑ p ∈ corners, (Finsupp.single (π p) (c p) : ℝ →₀ ZMod 2) 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact c.sum_of_support_subset hc _ (fun p _ => by simp)

lemma row_at_zero {c : Coefficients} (hc : c.support ⊆ corners) :
    c.mapDomain Prod.fst 0 = c (0, 0) + c (0, 1) := by
  classical
  simpa [corners, Finset.sum_insert, Finsupp.single_apply] using
    map_at_zero c hc Prod.fst

lemma col_at_zero {c : Coefficients} (hc : c.support ⊆ corners) :
    c.mapDomain Prod.snd 0 = c (0, 0) + c (1, 0) := by
  classical
  simpa [corners, Finset.sum_insert, Finsupp.single_apply] using
    map_at_zero c hc Prod.snd

lemma reflect_off_diagonal {c : Coefficients} (hc : c.mapDomain (pairMap reflect) = c) :
    c (1, 0) = c (0, 1) := by
  have hi : Function.Injective (pairMap reflect) := by
    intro p q h
    apply Prod.ext
    · have h₁ := congrArg Prod.fst h
      change 1 - p.1 = 1 - q.1 at h₁
      linarith
    · have h₂ := congrArg Prod.snd h
      change 1 - p.2 = 1 - q.2 at h₂
      linarith
  have he := Finsupp.mapDomain_apply hi c (0, 1)
  rw [hc] at he
  convert he using 1
  norm_num [pairMap, reflect]

end OMA.P_mo_280636

open OMA.P_mo_280636

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280636.main) := by
  rintro ⟨data⟩
  have hid : SmoothOnInterval id := smoothOnInterval_of_global contDiff_id
  have hbn := data.natural id bend hid bend_smooth
  have hbr := data.reparametrize id bend unbend hid bend_diffeomorphism
  have hrn := data.natural id reflect hid reflect_smooth
  have hrr := data.reparametrize id reflect reflect hid reflect_diffeomorphism
  let l := data.left id
  let r := data.right id
  have hl : l.mapDomain (pairMap bend) = l := hbn.1.symm.trans hbr.1
  have hr : r.mapDomain (pairMap bend) = r := hbn.2.symm.trans hbr.2
  have hrf : r.mapDomain (pairMap reflect) = r := hrn.2.symm.trans hrr.2
  have hrow : l (0, 0) + l (0, 1) = 0 := by
    rw [← row_at_zero (support_corners hl), data.rowSum id hid]
    rfl
  have hcol : r (0, 0) + r (0, 1) = 0 := by
    rw [← reflect_off_diagonal hrf, ← col_at_zero (support_corners hr), data.colSum id hid]
    rfl
  have hdiag : l (0, 0) + r (0, 0) = 1 := by
    simpa [l, r, diagonalPoint, Finsupp.single_apply] using
      DFunLike.congr_fun (data.boundary id hid) (0, 0)
  have hoff : l (0, 1) + r (0, 1) = 0 := by
    simpa [l, r, diagonalPoint, Finsupp.single_apply] using
      DFunLike.congr_fun (data.boundary id hid) (0, 1)
  have h : (1 : ZMod 2) = 0 := by
    linear_combination -hdiag - hoff + hrow + hcol
  exact one_ne_zero h
