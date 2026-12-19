import OMAStatements.S_mo_394764

open OMA.S_mo_394764

private theorem side_along (c s : Chord) (t : ℝ) :
    side c (along s t) = (1 - t) * side c s.a + t * side c s.b := by
  unfold side along
  dsimp
  ring

private theorem side_self (c : Chord) (t : ℝ) : side c (along c t) = 0 := by
  rw [side_along]
  simp [side, mul_comm]

private theorem bracket_of_zero (c s : Chord) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hz : side c (along s t) = 0) : Brackets c s := by
  rw [side_along] at hz
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have lower := add_le_add
    (mul_le_mul_of_nonneg_left (min_le_left (side c s.a) (side c s.b)) ht1)
    (mul_le_mul_of_nonneg_left (min_le_right (side c s.a) (side c s.b)) ht0)
  have upper := add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left (side c s.a) (side c s.b)) ht1)
    (mul_le_mul_of_nonneg_left (le_max_right (side c s.a) (side c s.b)) ht0)
  exact ⟨by linarith only [lower, hz], by linarith only [upper, hz]⟩

private theorem side_bounds (c : Chord) (T : Triangle) {p : Point} (hp : Inside p T) :
    low c T ≤ side c p ∧ side c p ≤ high c T := by
  obtain ⟨a, b, d, ha, hb, hd, hsum, hx, hy⟩ := hp
  have hside : side c p = a * side c T.a + b * side c T.b + d * side c T.d := by
    unfold side
    rw [hx, hy]
    linear_combination
      (-(c.b.1 - c.a.1) * c.a.2 + (c.b.2 - c.a.2) * c.a.1) * (-hsum)
  have lower := add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left (side c T.a) (min (side c T.b) (side c T.d))) ha)
      (mul_le_mul_of_nonneg_left ((min_le_right (side c T.a) _).trans
        (min_le_left (side c T.b) (side c T.d))) hb))
    (mul_le_mul_of_nonneg_left ((min_le_right (side c T.a) _).trans
      (min_le_right (side c T.b) (side c T.d))) hd)
  have upper := add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left (side c T.a) (max (side c T.b) (side c T.d))) ha)
      (mul_le_mul_of_nonneg_left ((le_max_left (side c T.b) (side c T.d)).trans
        (le_max_right (side c T.a) _)) hb))
    (mul_le_mul_of_nonneg_left ((le_max_right (side c T.b) (side c T.d)).trans
      (le_max_right (side c T.a) _)) hd)
  change a * low c T + b * low c T + d * low c T ≤ _ at lower
  change _ ≤ a * high c T + b * high c T + d * high c T at upper
  constructor
  · nlinarith only [lower, hside, congrArg (fun x => x * low c T) hsum]
  · nlinarith only [upper, hside, congrArg (fun x => x * high c T) hsum]

private theorem corridor_unique_zero (c s : Chord)
    (hp : ¬ (side c s.a = 0 ∧ side c s.b = 0)) {t u : ℝ}
    (ht : side c (along s t) = 0) (hu : side c (along s u) = 0) : t = u := by
  rw [side_along] at ht hu
  have hd : (t - u) * (side c s.b - side c s.a) = 0 := by
    linear_combination ht - hu
  rcases mul_eq_zero.mp hd with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have he := sub_eq_zero.mp h
    rw [he] at ht
    have ha : side c s.a = 0 := by linarith only [ht]
    exact hp ⟨ha, he.trans ha⟩

private theorem sketch_bound {W P F : Type} [DecidableEq F] (M : Sketch W P F)
    (c : Chord) (hp : ProperFor M c) :
    (possibleCounts M.pins M.path c).Nonempty ∧
      minCrossings M.pins M.path c ≤
        min (candidates c M.chord M.pieces).card (triangleLoad M c) := by
  classical
  let E := CrossingEvents c M.path
  let C := candidates c M.chord M.pieces
  have locate (z : E) : ∃ i ∈ C, M.net i = z.val.1 ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, M.timeOf i t = z.val.2 ∧
        side c (along (M.chord i) t) = 0 := by
    have hz := z.property
    change z.val.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ u ∈ Set.Icc (0 : ℝ) 1, M.path z.val.1 z.val.2 = along c u at hz
    obtain ⟨hzt, u, hu, hcu⟩ := hz
    obtain ⟨i, hi, hnet, t, ht, htime, hpt⟩ := M.follows _ _ hzt
    have hcross := hpt.symm.trans hcu
    have hzero : side c (along (M.chord i) t) = 0 := hcross ▸ side_self c u
    have hzero' : side (M.chord i) (along c u) = 0 := hcross ▸ side_self (M.chord i) t
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, hnet, t, ht, htime, hzero⟩
    exact ⟨bracket_of_zero _ _ ht hzero, bracket_of_zero _ _ hu hzero'⟩
  choose piece hmem hnet t ht htime hz using locate
  let f : E → C := fun z => ⟨piece z, hmem z⟩
  have hf : Function.Injective f := by
    intro z z' h
    have hi : piece z = piece z' := congrArg Subtype.val h
    have hip : piece z ∈ M.pieces := (Finset.mem_filter.mp (hmem z)).1
    have he := corridor_unique_zero c (M.chord (piece z)) (hp _ hip) (hz z) (hi ▸ hz z')
    apply Subtype.ext
    exact Prod.ext ((hnet z).symm.trans (hi ▸ hnet z'))
      ((htime z).symm.trans (by rw [he, hi]; exact htime z'))
  let _ : Fintype E := Fintype.ofInjective f hf
  have hfinite : E.Finite := Set.toFinite E
  have hcard : E.ncard ≤ C.card := by
    rw [Set.ncard_eq_toFinset_card']
    simpa using Fintype.card_le_of_injective f hf
  have hstrip : (C : Set P).MapsTo M.face (strip c M.triangle M.faces) := by
    intro i hi
    have hi' : i ∈ Finset.filter (fun k => Brackets c (M.chord k) ∧
        Brackets (M.chord k) c) M.pieces := hi
    obtain ⟨hip, hb, _⟩ := Finset.mem_filter.mp hi'
    obtain ⟨hif, ha, hd⟩ := M.inFace i hip
    obtain ⟨hla, hha⟩ := side_bounds c _ ha
    obtain ⟨hld, hhd⟩ := side_bounds c _ hd
    exact Finset.mem_filter.mpr ⟨hif, (le_min hla hld).trans hb.1,
      hb.2.trans (max_le hha hhd)⟩
  have hload : C.card ≤ triangleLoad M c := by
    rw [Finset.card_eq_sum_card_fiberwise hstrip, triangleLoad]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (fun _ hi => (Finset.mem_filter.mp hi).1)
  have hcount : E.ncard ∈ possibleCounts M.pins M.path c := by
    refine ⟨M.path, ?_, hfinite, rfl⟩
    intro w
    refine ⟨fun p => M.path w p.2, ?_, ?_, ?_, ?_⟩
    · exact (M.continuous w).comp continuous_snd.continuousOn (fun _ hp => hp.2)
    · simp
    · simp
    · intro s hs u hu
      exact M.avoids w u hu
  exact ⟨⟨_, hcount⟩, le_min ((Nat.sInf_le hcount).trans hcard)
    ((Nat.sInf_le hcount).trans (hcard.trans hload))⟩

theorem OMA.solution : type_of% @OMA.S_mo_394764.main := by
  intro W P F _ M width hw radius
  refine ⟨sketch_bound M, fun h c hc _ => h c hc, ?_⟩
  intro h c hc
  by_cases hs : Screened M width radius c
  · obtain ⟨hp, htri | hpieces⟩ := hs
    · obtain ⟨hn, hb⟩ := sketch_bound M c hp
      exact ⟨hn, (mul_le_mul_of_nonneg_left (by exact_mod_cast hb.trans (min_le_right _ _))
        hw.le).trans htri⟩
    · obtain ⟨hn, hb⟩ := sketch_bound M c hp
      exact ⟨hn, (mul_le_mul_of_nonneg_left (by exact_mod_cast hb.trans (min_le_left _ _))
        hw.le).trans hpieces⟩
  · exact h c hc hs

