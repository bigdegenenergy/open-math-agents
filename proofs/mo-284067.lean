import OMAStatements.S_mo_284067

namespace OMA.P_mo_284067

open OMA.S_mo_284067 Function Order ZFSet

universe u


private def values (x y : ZFSet.{u}) (i : ℕ) : ZFSet.{u} :=
  if i = 0 then x else y

private theorem values_mem {s x y : ZFSet} (hx : x ∈ s) (hy : y ∈ s) :
    ∀ i, values x y i ∈ s := by
  intro i
  unfold values
  split <;> assumption

private theorem comp_values (j : ZFSet → ZFSet) (x y : ZFSet) :
    j ∘ values x y = values (j x) (j y) := by
  funext i
  by_cases h : i = 0 <;> simp [values, h]

private theorem elem_values {s t x y : ZFSet} {j : ZFSet → ZFSet}
    (hj : Elementary s t j) (hx : x ∈ s) (hy : y ∈ s) (p : Formula) :
    p.Holds s (values x y) ↔ p.Holds t (values (j x) (j y)) := by
  rw [← comp_values]
  exact hj.2 p _ (values_mem hx hy)

private theorem elem_eq {s t x y : ZFSet} {j : ZFSet → ZFSet}
    (hj : Elementary s t j) (hx : x ∈ s) (hy : y ∈ s) :
    x = y ↔ j x = j y := by
  simpa [Formula.Holds, values] using elem_values hj hx hy (.eq 0 1)

private theorem elem_mem {s t x y : ZFSet} {j : ZFSet → ZFSet}
    (hj : Elementary s t j) (hx : x ∈ s) (hy : y ∈ s) :
    x ∈ y ↔ j x ∈ j y := by
  simpa [Formula.Holds, values] using elem_values hj hx hy (.mem 0 1)

private theorem ord_mem_stage {a b : Ordinal} :
    a.toZFSet ∈ vonNeumann b ↔ a < b := by
  rw [mem_vonNeumann, Ordinal.rank_toZFSet]

private def successorF : Formula :=
  .all 2 (.iff (.mem 2 1) (.or (.eq 2 0) (.mem 2 0)))

private theorem successorF_iff {s x y : ZFSet} (hs : s.IsTransitive)
    (hx : x ∈ s) (hy : y ∈ s) :
    successorF.Holds s (values x y) ↔ y = insert x x := by
  simp only [successorF, Formula.Holds, update_self, show (1 : ℕ) ≠ 2 by decide,
    show (0 : ℕ) ≠ 2 by decide, update_of_ne, values]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [mem_insert_iff]
    constructor
    · exact fun hz => (h z (hs.mem_trans hz hy)).mp hz
    · intro hz
      have hzs : z ∈ s := hz.elim (fun he => he.symm ▸ hx) (fun hm => hs.mem_trans hm hx)
      exact (h z hzs).mpr hz
  · rintro rfl z _
    exact mem_insert_iff

private theorem elem_succ {θ η a : Ordinal} {j : ZFSet → ZFSet}
    (hj : Elementary (vonNeumann θ) (vonNeumann η) j) (ha : succ a < θ) :
    j (succ a).toZFSet = insert (j a.toZFSet) (j a.toZFSet) := by
  have hx := ord_mem_stage.mpr ((lt_succ a).trans ha)
  have hy := ord_mem_stage.mpr ha
  exact (successorF_iff (isTransitive_vonNeumann _) (hj.1 _ hx) (hj.1 _ hy)).mp
    ((elem_values hj hx hy successorF).mp
      ((successorF_iff (isTransitive_vonNeumann _) hx hy).mpr (by rw [← Ordinal.add_one_eq_succ, Ordinal.toZFSet_add_one])))

private theorem crit_prelimit {θ η κ : Ordinal} {j : ZFSet → ZFSet}
    (hj : Elementary (vonNeumann θ) (vonNeumann η) j) (hκ : κ < θ)
    (hc : Critical j κ) : IsSuccPrelimit κ := by
  apply isSuccPrelimit_of_succ_ne
  intro a ha
  subst κ
  apply hc.1
  rw [elem_succ hj hκ, hc.2 _ (lt_succ a), ← Ordinal.add_one_eq_succ, Ordinal.toZFSet_add_one]

private def prelimitF : Formula :=
  .all 2 (.imp (.mem 2 0) (.ex 3 (.and (.mem 3 0) (.mem 2 3))))

private theorem prelimitF_iff {θ a : Ordinal} (ha : a < θ) :
    prelimitF.Holds (vonNeumann θ) (values a.toZFSet a.toZFSet) ↔ IsSuccPrelimit a := by
  simp only [prelimitF, Formula.Holds, update_self]
  rw [isSuccPrelimit_iff_succ_lt]
  constructor
  · intro h b hb
    obtain ⟨_, _, hc, hbc⟩ :=
      h _ (ord_mem_stage.mpr (hb.trans ha)) (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    obtain ⟨c, hca, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hc
    exact (succ_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp hbc)).trans_lt hca
  · intro h z _ hz
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    refine ⟨(succ b).toZFSet, ord_mem_stage.mpr ((h b hb).trans ha), ?_, ?_⟩
    · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (h b hb)
    · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ b)

private theorem elem_prelimit {θ η a b : Ordinal} {j : ZFSet → ZFSet}
    (hj : Elementary (vonNeumann θ) (vonNeumann η) j)
    (ha : a < θ) (hab : j a.toZFSet = b.toZFSet) (h : IsSuccPrelimit a) :
    IsSuccPrelimit b := by
  have hs := ord_mem_stage.mpr ha
  have ht := hj.1 _ hs
  rw [hab] at ht
  have hp := (elem_values hj hs hs prelimitF).mp ((prelimitF_iff ha).mpr h)
  rw [hab] at hp
  exact (prelimitF_iff (ord_mem_stage.mp ht)).mp hp


/-- Bounded membership conditions for the unordered pair, also allowing equal entries. -/
private def twoF (p a b : ℕ) : Formula :=
  .and (.mem a p) (.and (.mem b p)
    (.all 24 (.imp (.mem 24 p) (.or (.eq 24 a) (.eq 24 b)))))

private theorem eq_pair_of_members {s p a b : ZFSet} (hs : s.IsTransitive) (hp : p ∈ s)
    (ha : a ∈ p) (hb : b ∈ p) (h : ∀ z ∈ s, z ∈ p → z = a ∨ z = b) :
    p = ({a, b} : ZFSet) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_pair]
  refine ⟨fun hz => h z (hs.mem_trans hz hp) hz, ?_⟩
  rintro (rfl | rfl) <;> assumption

private theorem twoF_iff {s : ZFSet} (hs : s.IsTransitive) (v : ℕ → ZFSet)
    {p a b : ℕ} (hp : p < 24) (ha : a < 24) (hb : b < 24) (hv : v p ∈ s) :
    (twoF p a b).Holds s v ↔ v p = ({v a, v b} : ZFSet) := by
  simp only [twoF, Formula.Holds, update_self, update_of_ne (ne_of_lt hp),
    update_of_ne (ne_of_lt ha), update_of_ne (ne_of_lt hb)]
  refine ⟨fun h => eq_pair_of_members hs hv h.1 h.2.1 h.2.2, ?_⟩
  intro h
  rw [h]
  refine ⟨ZFSet.mem_pair.mpr (Or.inl rfl), ZFSet.mem_pair.mpr (Or.inr rfl), ?_⟩
  intro z _ hz
  exact ZFSet.mem_pair.mp hz

/-- The Kuratowski pair of x and r belongs to the graph g. -/
private def edgeF (g x r : ℕ) : Formula :=
  .ex 20 (.and (.mem 20 g)
    (.ex 21 (.and (.mem 21 20)
      (.ex 22 (.and (.mem 22 20)
        (.and (twoF 21 x x) (.and (twoF 22 x r) (twoF 20 21 22))))))))

private theorem edgeF_iff {s : ZFSet} (hs : s.IsTransitive) (v : ℕ → ZFSet)
    {g x r : ℕ} (hg : g < 20) (hx : x < 20) (hr : r < 20) :
    (edgeF g x r).Holds s v ↔
      ZFSet.pair (v x) (v r) ∈ s ∧ ZFSet.pair (v x) (v r) ∈ v g := by
  have hx20 : x ≠ 20 := by omega
  have hx21 : x ≠ 21 := by omega
  have hx22 : x ≠ 22 := by omega
  have hr20 : r ≠ 20 := by omega
  have hr21 : r ≠ 21 := by omega
  have hr22 : r ≠ 22 := by omega
  have condition (p one two : ZFSet) (hp : p ∈ s) (h₁ : one ∈ s) (h₂ : two ∈ s) :
      let w := update (update (update v 20 p) 21 one) 22 two
      (twoF 21 x x).Holds s w ∧ (twoF 22 x r).Holds s w ∧ (twoF 20 21 22).Holds s w ↔
        one = ({v x, v x} : ZFSet) ∧ two = ({v x, v r} : ZFSet) ∧
          p = ({one, two} : ZFSet) := by
    dsimp only
    rw [twoF_iff hs _ (by decide) (by omega) (by omega),
      twoF_iff hs _ (by decide) (by omega) (by omega),
      twoF_iff hs _ (by decide) (by decide) (by decide)]
    all_goals simp [Function.update, hx20, hx21, hx22, hr20, hr21, hr22, hp, h₁, h₂]
  simp only [edgeF, Formula.Holds, update_self, update_of_ne (ne_of_lt hg),
    update_of_ne (show (20 : ℕ) ≠ 21 by decide),
    update_of_ne (show (20 : ℕ) ≠ 22 by decide)]
  constructor
  · rintro ⟨p, hp, hpg, one, h₁, _, two, h₂, _, H⟩
    obtain ⟨rfl, rfl, rfl⟩ := (condition p one two hp h₁ h₂).mp H
    simpa [ZFSet.pair] using And.intro hp hpg
  · rintro ⟨hp, hpg⟩
    let p := ZFSet.pair (v x) (v r)
    let one : ZFSet := {v x, v x}
    let two : ZFSet := {v x, v r}
    have he : p = ({one, two} : ZFSet) := by simp [p, one, two, ZFSet.pair]
    have h₁p : one ∈ p := he.symm ▸ ZFSet.mem_pair.mpr (Or.inl rfl)
    have h₂p : two ∈ p := he.symm ▸ ZFSet.mem_pair.mpr (Or.inr rfl)
    have h₁ := hs.mem_trans h₁p hp
    have h₂ := hs.mem_trans h₂p hp
    exact ⟨p, hp, hpg, one, h₁, h₁p, two, h₂, h₂p,
      (condition p one two hp h₁ h₂).mpr ⟨rfl, rfl, he⟩⟩

/-- A set of ordinal labels that includes a label for x and gives each member
of each labelled set a strictly smaller label. All labels used lie below a. -/
private def rankBelowF : Formula :=
  .ex 3 (.and
    (.ex 4 (.and (.mem 4 1) (edgeF 3 2 4)))
    (.all 5 (.all 6 (.imp (.and (.mem 6 1) (edgeF 3 5 6))
      (.all 7 (.imp (.mem 7 5) (.ex 8 (.and (.mem 8 6) (edgeF 3 7 8)))))))))

private def Labels (s x a g : ZFSet) : Prop :=
  (∃ d ∈ a, ZFSet.pair x d ∈ g) ∧
  ∀ z ∈ s, ∀ d ∈ a, ZFSet.pair z d ∈ g →
    ∀ y ∈ z, ∃ e ∈ d, ZFSet.pair y e ∈ g

private theorem rankBelowF_labels {s : ZFSet} (hs : s.IsTransitive)
    (v : ℕ → ZFSet) (ha : v 1 ∈ s) :
    rankBelowF.Holds s v ↔ ∃ g ∈ s, Labels s (v 2) (v 1) g := by
  simp (disch := omega) only [rankBelowF, Formula.Holds, edgeF_iff hs,
    update_self, update_of_ne]
  constructor
  · rintro ⟨g, hg, ⟨d, _, hda, _, hdg⟩, H⟩
    refine ⟨g, hg, ⟨d, hda, hdg⟩, ?_⟩
    intro z hz d hda' hdg' y hy
    obtain ⟨e, _, hed, _, heg⟩ :=
      H z hz d (hs.mem_trans hda' ha) ⟨hda', hs.mem_trans hdg' hg, hdg'⟩ y
        (hs.mem_trans hy hz) hy
    exact ⟨e, hed, heg⟩
  · rintro ⟨g, hg, ⟨d, hda, hdg⟩, H⟩
    refine ⟨g, hg, ⟨d, hs.mem_trans hda ha, hda, hs.mem_trans hdg hg, hdg⟩, ?_⟩
    rintro z hz d hd ⟨hda', _, hdg'⟩ y _ hy
    obtain ⟨e, hed, heg⟩ := H z hz d hda' hdg' y hy
    exact ⟨e, hs.mem_trans hed hd, hed, hs.mem_trans heg hg, heg⟩

private theorem rank_pair_lt {a : Ordinal} (ha : IsSuccPrelimit a) {x y : ZFSet}
    (hx : rank x < a) (hy : rank y < a) : rank (ZFSet.pair x y) < a := by
  simp only [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton]
  exact max_lt (ha.succ_lt (ha.succ_lt hx)) (ha.succ_lt (max_lt (ha.succ_lt hx) (ha.succ_lt hy)))

private theorem labels_rank_lt {θ a : Ordinal} {x g : ZFSet} (hx : x ∈ vonNeumann θ)
    (h : Labels (vonNeumann θ) x a.toZFSet g) : rank x < a := by
  have bound : ∀ z : ZFSet, z ∈ vonNeumann θ →
      ∀ b < a, ZFSet.pair z (Ordinal.toZFSet b) ∈ g → rank z ≤ b := by
    intro z
    induction z using ZFSet.inductionOn with
    | _ z ih =>
      intro hz b hb hzb
      refine rank_le_iff.mpr fun y hy => ?_
      obtain ⟨e, he, heg⟩ := h.2 z hz _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb) hzb y hy
      obtain ⟨c, hcb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp he
      exact (ih y hy ((isTransitive_vonNeumann θ).mem_trans hy hz) c (hcb.trans hb) heg).trans_lt hcb
  obtain ⟨d, hd, hdg⟩ := h.1
  obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
  exact (bound x hx b hb hdg).trans_lt hb

private theorem rank_lt_labels {θ a : Ordinal} {x : ZFSet}
    (ha : a < θ) (hl : IsSuccPrelimit a) (hx : rank x < a) :
    ∃ g ∈ vonNeumann θ, Labels (vonNeumann θ) x a.toZFSet g := by
  let g := ZFSet.pairSep (fun z d => d = (rank z).toZFSet) (vonNeumann a) a.toZFSet
  have edge {z d : ZFSet} : ZFSet.pair z d ∈ g ↔ rank z < a ∧ d = (rank z).toZFSet := by
    change ZFSet.pair z d ∈ ZFSet.pairSep _ _ _ ↔ _
    rw [ZFSet.mem_pairSep]
    constructor
    · rintro ⟨z', hz', d', _, he, rfl⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact ⟨mem_vonNeumann.mp hz', rfl⟩
    · rintro ⟨hz, rfl⟩
      exact ⟨z, mem_vonNeumann.mpr hz, _, Ordinal.toZFSet_mem_toZFSet_iff.mpr hz, rfl, rfl⟩
  refine ⟨g, mem_vonNeumann.mpr (lt_of_le_of_lt (rank_le_iff.mpr ?_) ha), ?_⟩
  · intro p hp
    change p ∈ ZFSet.pairSep _ _ _ at hp
    obtain ⟨z, hz, d, hd, rfl, _⟩ := ZFSet.mem_pairSep.mp hp
    have hd' := rank_lt_of_mem hd
    rw [Ordinal.rank_toZFSet] at hd'
    exact rank_pair_lt hl (mem_vonNeumann.mp hz) hd'
  · refine ⟨⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr hx, edge.mpr ⟨hx, rfl⟩⟩, ?_⟩
    intro z _ d _ hzd y hy
    obtain ⟨hz, rfl⟩ := edge.mp hzd
    have h := rank_lt_of_mem hy
    exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr h, edge.mpr ⟨h.trans hz, rfl⟩⟩

private theorem rankBelowF_iff {θ a : Ordinal} (ha : a < θ) (hl : IsSuccPrelimit a)
    (v : ℕ → ZFSet) (hv : v 1 = a.toZFSet) (hx : v 2 ∈ vonNeumann θ) :
    rankBelowF.Holds (vonNeumann θ) v ↔ rank (v 2) < a := by
  rw [rankBelowF_labels (isTransitive_vonNeumann θ) v (hv.symm ▸ ord_mem_stage.mpr ha), hv]
  refine ⟨?_, rank_lt_labels ha hl⟩
  rintro ⟨g, _, hg⟩
  exact labels_rank_lt hx hg

private def hierarchyF : Formula :=
  .all 2 (.iff (.mem 2 0) rankBelowF)

private theorem hierarchyF_iff {θ a : Ordinal} {x : ZFSet}
    (ha : a < θ) (hl : IsSuccPrelimit a) (hx : x ∈ vonNeumann θ) :
    hierarchyF.Holds (vonNeumann θ) (values x a.toZFSet) ↔ x = vonNeumann a := by
  have local_iff (z : ZFSet) (hz : z ∈ vonNeumann θ) :
      (.iff (.mem 2 0) rankBelowF : Formula).Holds (vonNeumann θ)
          (update (values x a.toZFSet) 2 z) ↔ (z ∈ x ↔ z ∈ vonNeumann a) := by
    simp only [Formula.Holds, update_self, update_of_ne (show (0 : ℕ) ≠ 2 by decide),
      values, mem_vonNeumann]
    rw [rankBelowF_iff ha hl _]
    · simp [Function.update]
    · simp [Function.update, values]
    · simpa using hz
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzs := (isTransitive_vonNeumann θ).mem_trans hz hx
      exact ((local_iff z hzs).mp (h z hzs)).mp hz
    · intro hz
      have hzs := vonNeumann_subset_of_le ha.le hz
      exact ((local_iff z hzs).mp (h z hzs)).mpr hz
  · rintro rfl z hz
    exact (local_iff z hz).mpr Iff.rfl

private theorem elem_hierarchy {θ η a b : Ordinal} {j : ZFSet → ZFSet}
    (hj : Elementary (vonNeumann θ) (vonNeumann η) j) (ha : a < θ)
    (hl : IsSuccPrelimit a) (hab : j a.toZFSet = b.toZFSet) :
    j (vonNeumann a) = vonNeumann b := by
  have hx := vonNeumann_mem_of_lt ha
  have hsa := ord_mem_stage.mpr ha
  have hsb := hj.1 _ hsa
  rw [hab] at hsb
  have h := (elem_values hj hx hsa hierarchyF).mp ((hierarchyF_iff ha hl hx).mpr rfl)
  rw [hab] at h
  exact (hierarchyF_iff (ord_mem_stage.mp hsb) (elem_prelimit hj ha hab hl)
    (hj.1 _ hx)).mp h

private def subsetF (i j k : ℕ) : Formula :=
  .all k (.imp (.mem k i) (.mem k j))

private theorem subsetF_iff {s : ZFSet} (hs : s.IsTransitive) (v : ℕ → ZFSet)
    {i j k : ℕ} (hi : i ≠ k) (hj : j ≠ k) (hv : v i ∈ s) :
    (subsetF i j k).Holds s v ↔ v i ⊆ v j := by
  simp only [subsetF, Formula.Holds, update_self, update_of_ne hi, update_of_ne hj]
  exact ⟨fun h x hx => h x (hs.mem_trans hx hv) hx, fun h _ _ hx => h hx⟩

/-- Reserve variable 0 for the set of which all quantified sets must be subsets. -/
private def relativize : Formula → Formula
  | .mem i j => .mem i.succ j.succ
  | .eq i j => .eq i.succ j.succ
  | .and p q => .and (relativize p) (relativize q)
  | .or p q => .or (relativize p) (relativize q)
  | .imp p q => .imp (relativize p) (relativize q)
  | .iff p q => .iff (relativize p) (relativize q)
  | .neg p => .neg (relativize p)
  | .all i p => .all i.succ (.imp (subsetF i.succ 0 i.succ.succ) (relativize p))
  | .ex i p => .ex i.succ (.and (subsetF i.succ 0 i.succ.succ) (relativize p))

private theorem shift_update (v : ℕ → ZFSet) (i : ℕ) (x : ZFSet) :
    (fun k : ℕ => update v i.succ x k.succ) = update (fun k : ℕ => v k.succ) i x := by
  funext k
  simp [Function.update]

private theorem guard_iff {s b : ZFSet} (hs : s.IsTransitive) (v : ℕ → ZFSet)
    (hv : v 0 = b) (i : ℕ) {x : ZFSet} (hx : x ∈ s) :
    (subsetF i.succ 0 i.succ.succ).Holds s (update v i.succ x) ↔ x ⊆ b := by
  rw [subsetF_iff hs _ (by omega) (by omega)]
  · simp [hv]
  · simpa using hx

private theorem relativize_iff {s t b : ZFSet} (hs : s.IsTransitive) (ht : t ⊆ s)
    (hb : ∀ x ∈ s, x ∈ t ↔ x ⊆ b) (p : Formula) (v : ℕ → ZFSet) (hv : v 0 = b) :
    (relativize p).Holds s v ↔ p.Holds t (fun i => v i.succ) := by
  induction p generalizing v with
  | mem i j => rfl
  | eq i j => rfl
  | and p q hp hq => simp only [relativize, Formula.Holds, hp v hv, hq v hv]
  | or p q hp hq => simp only [relativize, Formula.Holds, hp v hv, hq v hv]
  | imp p q hp hq => simp only [relativize, Formula.Holds, hp v hv, hq v hv]
  | iff p q hp hq => simp only [relativize, Formula.Holds, hp v hv, hq v hv]
  | neg p hp => simp only [relativize, Formula.Holds, hp v hv]
  | all i p ih =>
    simp only [relativize, Formula.Holds]
    constructor
    · intro h x hxt
      have hxs := ht hxt
      have hh := h x hxs ((guard_iff hs v hv i hxs).mpr ((hb x hxs).mp hxt))
      rw [← shift_update]
      exact (ih _ (by simpa using hv)).mp hh
    · intro h x hxs hguard
      have hxt := (hb x hxs).mpr ((guard_iff hs v hv i hxs).mp hguard)
      apply (ih _ (by simpa using hv)).mpr
      rw [shift_update]
      exact h x hxt
  | ex i p ih =>
    simp only [relativize, Formula.Holds]
    constructor
    · rintro ⟨x, hxs, hguard, hh⟩
      refine ⟨x, (hb x hxs).mpr ((guard_iff hs v hv i hxs).mp hguard), ?_⟩
      rw [← shift_update]
      exact (ih _ (by simpa using hv)).mp hh
    · rintro ⟨x, hxt, hh⟩
      have hxs := ht hxt
      refine ⟨x, hxs, (guard_iff hs v hv i hxs).mpr ((hb x hxs).mp hxt), ?_⟩
      apply (ih _ (by simpa using hv)).mpr
      rw [shift_update]
      exact hh

private theorem stage_succ_iff {a : Ordinal} {x : ZFSet} :
    x ∈ vonNeumann (succ a) ↔ x ⊆ vonNeumann a := by
  rw [← Ordinal.add_one_eq_succ, vonNeumann_add_one, mem_powerset]

private theorem elem_restrict {θ η a b : Ordinal} {j : ZFSet → ZFSet}
    (hj : Elementary (vonNeumann θ) (vonNeumann η) j)
    (ha : a < θ) (hb : b < η) (hV : j (vonNeumann a) = vonNeumann b) :
    Elementary (vonNeumann (succ a)) (vonNeumann (succ b)) j := by
  have hsa := vonNeumann_subset_of_le (succ_le_of_lt ha)
  have hsb := vonNeumann_subset_of_le (succ_le_of_lt hb)
  have hVa := vonNeumann_mem_of_lt ha
  refine ⟨?_, ?_⟩
  · intro x hx
    have hxs := hsa hx
    have hh := (elem_values hj hxs hVa (subsetF 0 1 2)).mp
      ((subsetF_iff (isTransitive_vonNeumann θ) _ (by decide) (by decide)
        (by simpa [values] using hxs)).mpr (by simpa [values] using stage_succ_iff.mp hx))
    rw [hV] at hh
    apply stage_succ_iff.mpr
    simpa [values] using
      (subsetF_iff (isTransitive_vonNeumann η) _ (by decide) (by decide)
        (by simpa [values] using hj.1 _ hxs)).mp hh
  · intro p v hv
    let w : ℕ → ZFSet := fun i => Nat.casesOn i (vonNeumann a) v
    have ha' (x : ZFSet) (_ : x ∈ vonNeumann θ) :
        x ∈ vonNeumann (succ a) ↔ x ⊆ vonNeumann a := stage_succ_iff
    have hb' (x : ZFSet) (_ : x ∈ vonNeumann η) :
        x ∈ vonNeumann (succ b) ↔ x ⊆ vonNeumann b := stage_succ_iff
    have h₁ := relativize_iff (isTransitive_vonNeumann θ) hsa ha' p w rfl
    have h₂ := relativize_iff (isTransitive_vonNeumann η) hsb hb' p (j ∘ w) hV
    exact h₁.symm.trans ((hj.2 (relativize p) w (fun
      | 0 => hVa
      | i + 1 => hsa (hv i))).trans h₂)

private theorem normalize (n : ℕ) (κ θ η : Ordinal) (j : ZFSet → ZFSet)
    (a : ℕ → Ordinal) (h : Witness n κ θ η j a) :
    Witness n κ (succ (a n)) (succ (a (n + 1))) j a := by
  obtain ⟨hj, hc, hzero, hstep⟩ := h
  have ha₀ := (hstep 0 (Nat.zero_le n)).1
  have hκ : κ < θ := hzero ▸ ha₀
  have step₀ : a 0 < a 1 := by
    have he : j (a 0).toZFSet = (a 1).toZFSet := (hstep 0 (Nat.zero_le n)).2
    have hne : a 0 ≠ a 1 := by
      intro h
      rw [← h, hzero] at he
      exact hc.1 he
    rcases lt_trichotomy (a 0) (a 1) with h | h | h
    · exact h
    · exact (hne h).elim
    · have hf := hc.2 (a 1) (hzero ▸ h)
      have hh := (elem_eq hj (ord_mem_stage.mpr ha₀) (ord_mem_stage.mpr (h.trans ha₀))).mpr
        (he.trans hf.symm)
      exact (hne (Ordinal.toZFSet_injective hh)).elim
  have inc : ∀ i ≤ n, a i < a (i + 1) := by
    intro i
    induction i with
    | zero => exact fun _ => step₀
    | succ i ih =>
      intro hi
      have h₁ := hstep i (by omega)
      have h₂ := hstep (i + 1) hi
      have hm := (elem_mem hj (ord_mem_stage.mpr h₁.1) (ord_mem_stage.mpr h₂.1)).mp
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ih (by omega)))
      rw [h₁.2, h₂.2] at hm
      exact Ordinal.toZFSet_mem_toZFSet_iff.mp hm
  have upto : ∀ k ≤ n, ∀ i ≤ k, a i ≤ a k := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ k ih =>
      intro hk i hi
      by_cases h : i = k + 1
      · subst i
        exact le_rfl
      · exact (ih (by omega) i (by omega)).trans (inc k (by omega)).le
  have prelimit : ∀ i ≤ n + 1, IsSuccPrelimit (a i) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hzero]
      exact crit_prelimit hj hκ hc
    | succ i ih =>
      intro hi
      have h₁ := hstep i (by omega)
      exact elem_prelimit hj h₁.1 h₁.2 (ih (by omega))
  have hn := hstep n le_rfl
  have hη := hj.1 _ (ord_mem_stage.mpr hn.1)
  rw [hn.2] at hη
  have hV := elem_hierarchy hj hn.1 (prelimit n (by omega)) hn.2
  refine ⟨elem_restrict hj hn.1 (ord_mem_stage.mp hη) hV, hc, hzero, ?_⟩
  intro i hi
  exact ⟨lt_succ_of_le (upto n le_rfl i hi), (hstep i hi).2⟩

end OMA.P_mo_284067

theorem OMA.solution : type_of% @OMA.S_mo_284067.main := by
  intro n κ
  constructor
  · rintro ⟨θ, η, j, a, h⟩
    exact ⟨j, a, OMA.P_mo_284067.normalize n κ.ord θ η j a h⟩
  · rintro ⟨j, a, h⟩
    exact ⟨_, _, j, a, h⟩
