import OMAStatements.S_mo_225012

open OMA.S_mo_225012
open scoped BigOperators

namespace OMA.P_mo_225012

private def atFacet (i j : Face) : Edge :=
  (i, if neighbors i 0 = j then 0 else if neighbors i 1 = j then 1 else
    if neighbors i 2 = j then 2 else if neighbors i 3 = j then 3 else 4)

private def turn (e : Edge) : Edge := atFacet (adj e) (next e)
private def flip (e : Edge) : Edge := atFacet (adj e) e.1
private def before (e : Edge) : Edge := (e.1, e.2 - 1)

private lemma turn_indices (e : Edge) :
    (turn e).1 = adj e ∧ adj (turn e) = next e ∧ next (turn e) = e.1 := by
  have h : ∀ t : Edge,
      (turn t).1 = adj t ∧ adj (turn t) = next t ∧ next (turn t) = t.1 := by decide
  exact h e

set_option maxHeartbeats 2000000 in
private lemma flip_indices (e : Edge) :
    (flip e).1 = adj e ∧ adj (flip e) = e.1 ∧ next (flip e) = prev e ∧
      prev (flip e) = next e := by
  have h : ∀ t : Edge,
      (flip t).1 = adj t ∧ adj (flip t) = t.1 ∧ next (flip t) = prev t ∧
        prev (flip t) = next t := by decide
  exact h e

private lemma before_next (e : Edge) : next (before e) = adj e := by
  simp [next, before, adj]

private lemma prev_distinct (e : Edge) : prev e ≠ e.1 ∧ prev e ≠ adj e ∧ prev e ≠ next e := by
  have h : ∀ t : Edge, prev t ≠ t.1 ∧ prev t ≠ adj t ∧ prev t ≠ next t := by decide
  exact h e

set_option maxHeartbeats 2000000 in
private lemma far_indices (e : Edge) :
    e.2 + 2 ≠ e.2 ∧ neighbors e.1 (e.2 + 2) ≠ adj e ∧
      neighbors e.1 (e.2 + 2) ≠ next e ∧ neighbors e.1 (e.2 + 2) ≠ prev e ∧
      prev e ≠ adj (e.1, e.2 + 2) ∧ prev e ≠ next (e.1, e.2 + 2) ∧
      prev e ≠ prev (e.1, e.2 + 2) := by
  have h : ∀ t : Edge,
      t.2 + 2 ≠ t.2 ∧ neighbors t.1 (t.2 + 2) ≠ adj t ∧
        neighbors t.1 (t.2 + 2) ≠ next t ∧ neighbors t.1 (t.2 + 2) ≠ prev t ∧
        prev t ≠ adj (t.1, t.2 + 2) ∧ prev t ≠ next (t.1, t.2 + 2) ∧
        prev t ≠ prev (t.1, t.2 + 2) := by decide
  exact h e

private lemma dot_add (a x y : Vec ℝ) : dot a (x + y) = dot a x + dot a y := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

private lemma add_dot (x y a : Vec ℝ) : dot (x + y) a = dot x a + dot y a := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

private lemma dot_sub (a x y : Vec ℝ) : dot a (x - y) = dot a x - dot a y := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

private lemma dot_smul (a x : Vec ℝ) (c : ℝ) : dot a (c • x) = c * dot a x := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma smul_dot (a x : Vec ℝ) (c : ℝ) : dot (c • x) a = c * dot x a := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma dot_zero (u : Vec ℝ) : dot u 0 = 0 := by simp [dot]

private lemma cross_cycle (a b c : Vec ℝ) : dot a (cross b c) = dot b (cross c a) := by
  unfold dot cross
  ring

private lemma cross_reverse (a b c : Vec ℝ) : dot a (cross c b) = -dot a (cross b c) := by
  unfold dot cross
  ring

private lemma cross_first (a b : Vec ℝ) : dot a (cross a b) = 0 := by
  unfold dot cross
  ring

private lemma cross_second (a b : Vec ℝ) : dot b (cross a b) = 0 := by
  unfold dot cross
  ring

private lemma expand_vec (a b c x : Vec ℝ) :
    dot a x • cross b c + dot b x • cross c a + dot c x • cross a b =
      dot a (cross b c) • x := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    dot, cross]
  exact ⟨by ring, by ring, by ring⟩

private lemma expand_normal (a b c x : Vec ℝ) :
    dot x (cross b c) • a + dot x (cross c a) • b + dot x (cross a b) • c =
      dot a (cross b c) • x := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    dot, cross]
  exact ⟨by ring, by ring, by ring⟩

private lemma basis_eq {a b c x y : Vec ℝ} (hd : dot a (cross b c) = 1)
    (ha : dot a x = dot a y) (hb : dot b x = dot b y) (hc : dot c x = dot c y) :
    x = y := by
  have hx := expand_vec a b c x
  have hy := expand_vec a b c y
  rw [ha, hb, hc, hd, one_smul] at hx
  rw [hd, one_smul] at hy
  exact hx.symm.trans hy

variable {u : Face → Vec ℝ}

private def Oriented (u : Face → Vec ℝ) : Prop :=
  ∀ e : Edge, dot (u e.1) (cross (u (adj e)) (u (next e))) = 1

private def aCoeff (u : Face → Vec ℝ) (e : Edge) : ℝ :=
  dot (u (prev e)) (cross (u (next e)) (u e.1))

private def bCoeff (u : Face → Vec ℝ) (e : Edge) : ℝ :=
  dot (u (prev e)) (cross (u (adj e)) (u (next e)))

private def direction (u : Face → Vec ℝ) (e : Edge) : Vec ℝ :=
  cross (u e.1) (u (adj e))

private def wall (u : Face → Vec ℝ) (h : Face → ℝ) (e : Edge) : ℝ :=
  h (prev e) + h (next e) - aCoeff u e * h (adj e) - bCoeff u e * h e.1

private lemma prev_direction (hu : Oriented u) (e : Edge) :
    dot (u (prev e)) (direction u e) = -1 := by
  have hd := hu (before e)
  rw [before_next] at hd
  change dot (u e.1) (cross (u (prev e)) (u (adj e))) = 1 at hd
  rw [direction, cross_cycle, cross_reverse, hd]

private lemma next_direction (hu : Oriented u) (e : Edge) :
    dot (u (next e)) (direction u e) = 1 := by
  rw [direction, cross_cycle]
  exact hu e

private lemma prev_expansion (hu : Oriented u) (e : Edge) :
    u (prev e) =
      bCoeff u e • u e.1 + aCoeff u e • u (adj e) + (-1 : ℝ) • u (next e) := by
  have he := expand_normal (u e.1) (u (adj e)) (u (next e)) (u (prev e))
  change bCoeff u e • u e.1 + aCoeff u e • u (adj e) +
    dot (u (prev e)) (direction u e) • u (next e) = _ at he
  rw [prev_direction hu e, hu e, one_smul] at he
  exact he.symm

private lemma vertex_planes (hu : Oriented u) (h : Face → ℝ) (e : Edge) :
    dot (u e.1) (vertex u h e) = h e.1 ∧
      dot (u (adj e)) (vertex u h e) = h (adj e) ∧
      dot (u (next e)) (vertex u h e) = h (next e) := by
  have h₁ := hu e
  have h₂ := (cross_cycle (u e.1) (u (adj e)) (u (next e))).symm.trans h₁
  have h₃ := next_direction hu e
  change dot (u (next e)) (cross (u e.1) (u (adj e))) = 1 at h₃
  simp [vertex, dot_add, dot_smul, cross_first, cross_second, h₁, h₂, h₃]

private lemma turn_vertex (hu : Oriented u) (h : Face → ℝ) (e : Edge) :
    vertex u h (turn e) = vertex u h e := by
  obtain ⟨h₁, h₂, h₃⟩ := turn_indices e
  obtain ⟨p₁, p₂, p₃⟩ := vertex_planes hu h (turn e)
  rw [h₁] at p₁
  rw [h₂] at p₂
  rw [h₃] at p₃
  obtain ⟨q₁, q₂, q₃⟩ := vertex_planes hu h e
  exact basis_eq (hu e) (p₃.trans q₁.symm) (p₁.trans q₂.symm) (p₂.trans q₃.symm)

private lemma flip_vertex (hu : Oriented u) (h : Face → ℝ) (e : Edge) :
    vertex u h (flip e) = vertex u h (before e) := by
  obtain ⟨h₁, h₂, h₃, _⟩ := flip_indices e
  obtain ⟨p₁, p₂, p₃⟩ := vertex_planes hu h (flip e)
  rw [h₁] at p₁
  rw [h₂] at p₂
  rw [h₃] at p₃
  obtain ⟨q₁, q₂, q₃⟩ := vertex_planes hu h (before e)
  rw [before_next] at q₃
  apply basis_eq (hu (before e)) (p₂.trans q₁.symm) (p₃.trans q₂.symm)
  rw [before_next]
  exact p₁.trans q₃.symm

private lemma prev_slack (hu : Oriented u) (h : Face → ℝ) (e : Edge) :
    h (prev e) - dot (u (prev e)) (vertex u h e) = wall u h e := by
  obtain ⟨h₁, h₂, h₃⟩ := vertex_planes hu h e
  conv_lhs => arg 2; arg 1; rw [prev_expansion hu e]
  rw [add_dot, add_dot, smul_dot, smul_dot, smul_dot, h₁, h₂, h₃]
  unfold wall
  ring

private lemma vertex_difference (hu : Oriented u) (h : Face → ℝ) (e : Edge) :
    vertex u h e - vertex u h (before e) = wall u h e • direction u e := by
  obtain ⟨h₁, h₂, h₃⟩ := vertex_planes hu h e
  obtain ⟨p₁, p₂, p₃⟩ := vertex_planes hu h (before e)
  rw [before_next] at p₃
  change dot (u e.1) (vertex u h (before e)) = h e.1 at p₁
  change dot (u (prev e)) (vertex u h (before e)) = h (prev e) at p₂
  apply basis_eq (hu (before e))
  · change dot (u e.1) _ = dot (u e.1) _
    rw [dot_sub, h₁, p₁, dot_smul, direction, cross_first, mul_zero, sub_self]
  · change dot (u (prev e)) _ = dot (u (prev e)) _
    rw [dot_sub, p₂, dot_smul, prev_direction hu e, ← prev_slack hu h e]
    ring
  · rw [before_next, dot_sub, h₂, p₃, dot_smul, direction, cross_second, mul_zero, sub_self]

private lemma flip_wall (hu : Oriented u) (h : Face → ℝ) (e : Edge) :
    wall u h (flip e) = wall u h e := by
  obtain ⟨_, _, _, hp⟩ := flip_indices e
  calc
    wall u h (flip e) = h (next e) - dot (u (next e)) (vertex u h (before e)) := by
      rw [← prev_slack hu, hp, flip_vertex hu]
    _ = dot (u (next e)) (vertex u h e - vertex u h (before e)) := by
      rw [dot_sub, (vertex_planes hu h e).2.2]
    _ = wall u h e := by rw [vertex_difference hu, dot_smul, next_direction hu, mul_one]

private lemma flip_a (e : Edge) : aCoeff u (flip e) = bCoeff u e := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := flip_indices e
  rw [aCoeff, h₁, h₃, h₄, cross_cycle, bCoeff]

private lemma max_pair (f g : Edge → ℝ) :
    ∃ e, ∀ t, f t ≤ f e ∧ (f t = f e → g t ≤ g e) := by
  obtain ⟨e, _, he⟩ := Finset.exists_max_image Finset.univ
    (fun t => toLex (f t, g t)) Finset.univ_nonempty
  exact ⟨e, fun t => Prod.Lex.toLex_le_toLex'.mp (he t (Finset.mem_univ t))⟩

private lemma feasible (hu : Oriented u) (h : Face → ℝ)
    (hs : ∀ (e : Edge) (i : Face), i ≠ e.1 → i ≠ adj e → i ≠ next e →
      dot (u i) (vertex u h e) < h i) (e : Edge) (i : Face) :
    dot (u i) (vertex u h e) ≤ h i := by
  obtain ⟨h₁, h₂, h₃⟩ := vertex_planes hu h e
  by_cases p : i = e.1
  · simpa [p] using h₁.le
  by_cases q : i = adj e
  · simpa [q] using h₂.le
  by_cases r : i = next e
  · simpa [r] using h₃.le
  exact (hs e i p q r).le

/-- Nonnegative edge lengths preserve every supporting inequality. At a vertex
that maximizes the deformed linear functional, break ties by its original value. -/
private lemma deformed_feasible (hu : Oriented u) (h g : Face → ℝ)
    (hs : ∀ (e : Edge) (i : Face), i ≠ e.1 → i ≠ adj e → i ≠ next e →
      dot (u i) (vertex u h e) < h i)
    (hw : ∀ e, 0 < wall u h e) (hg : ∀ e, 0 ≤ wall u g e)
    (v : Edge) (i : Face) : dot (u i) (vertex u g v) ≤ g i := by
  have hh := feasible hu h hs
  let f : Edge → ℝ := fun e => dot (u i) (vertex u g e)
  let F : Edge → ℝ := fun e => dot (u i) (vertex u h e)
  obtain ⟨e, he⟩ := max_pair f F
  have mono : ∀ (t : Edge), f t = f e → F t = F e → 0 ≤ dot (u i) (direction u t) := by
    intro t hft hFt
    by_contra! hn
    have hdiff (s : Face → ℝ) :
        dot (u i) (vertex u s t) - dot (u i) (vertex u s (before t)) =
          wall u s t * dot (u i) (direction u t) := by
      rw [← dot_sub, vertex_difference hu, dot_smul]
    have hp : f (before t) = f e := by
      have h₁ := (he (before t)).1
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (hg t) hn.le
      have h₃ : f t - f (before t) = _ := hdiff g
      linarith
    have h₁ := (he (before t)).2 hp
    have h₂ := mul_neg_of_pos_of_neg (hw t) hn
    have h₃ : F t - F (before t) = _ := hdiff h
    linarith
  have hm₃ := mono e rfl rfl
  have hm₁ := mono (turn e) (by simp [f, turn_vertex hu]) (by simp [F, turn_vertex hu])
  have hm₂ := mono (turn (turn e)) (by simp [f, turn_vertex hu])
    (by simp [F, turn_vertex hu])
  obtain ⟨t₁, t₂, _⟩ := turn_indices e
  obtain ⟨s₁, s₂, _⟩ := turn_indices (turn e)
  rw [direction, t₁, t₂] at hm₁
  rw [direction, s₁, s₂, t₂, (turn_indices e).2.2] at hm₂
  have hit : i = e.1 ∨ i = adj e ∨ i = next e := by
    by_contra! hmiss
    obtain ⟨h₁, h₂, h₃⟩ := vertex_planes hu h e
    let x := vertex u h (i, 0) - vertex u h e
    have todo : dot (u i) x ≤ 0 := by
      have ha : dot (u e.1) x ≤ 0 := by
        dsimp [x]
        rw [dot_sub, h₁, sub_nonpos]
        exact hh _ _
      have hb : dot (u (adj e)) x ≤ 0 := by
        dsimp [x]
        rw [dot_sub, h₂, sub_nonpos]
        exact hh _ _
      have hc : dot (u (next e)) x ≤ 0 := by
        dsimp [x]
        rw [dot_sub, h₃, sub_nonpos]
        exact hh _ _
      have hx := expand_vec (u e.1) (u (adj e)) (u (next e)) x
      rw [hu e, one_smul] at hx
      rw [← hx, dot_add, dot_add, dot_smul, dot_smul, dot_smul]
      exact add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hm₁)
        (mul_nonpos_of_nonpos_of_nonneg hb hm₂)) (mul_nonpos_of_nonpos_of_nonneg hc hm₃)
    dsimp [x] at todo
    rw [dot_sub, (vertex_planes hu h (i, 0)).1] at todo
    have hstrict := hs e i hmiss.1 hmiss.2.1 hmiss.2.2
    linarith
  have h₁ := (he v).1
  obtain ⟨p₁, p₂, p₃⟩ := vertex_planes hu g e
  rcases hit with rfl | rfl | rfl
  · exact h₁.trans p₁.le
  · exact h₁.trans p₂.le
  · exact h₁.trans p₃.le

private lemma positive_wall (hu : Oriented u) (h : Face → ℝ)
    (hs : ∀ (e : Edge) (i : Face), i ≠ e.1 → i ≠ adj e → i ≠ next e →
      dot (u i) (vertex u h e) < h i) (hw : ∀ e, 0 < wall u h e)
    (hb : ∀ d : Vec ℝ, (∀ i, dot (u i) d ≤ 0) → d = 0) :
    ∃ e, 0 < wall u (fun _ => 1) e := by
  by_contra! hn
  let g : Face → ℝ := fun _ => -1
  have hgn : ∀ e, 0 ≤ wall u g e := by
    intro e
    have hne := hn e
    simp only [wall, mul_one] at hne
    simp only [wall, g, mul_neg, mul_one]
    linarith
  let x := vertex u g (0, 0)
  have hx (i : Face) : dot (u i) x ≤ -1 := deformed_feasible hu h g hs hw hgn (0, 0) i
  have hx0 := hb x (fun i => (hx i).trans (by norm_num))
  have hc := hx 0
  rw [hx0, dot_zero] at hc
  norm_num at hc

private lemma neighbors_injective (i : Face) : Function.Injective (neighbors i) := by
  have h : ∀ (j : Face) (s t : Slot), neighbors j s = neighbors j t → s = t := by decide
  exact h i

private lemma neighbor_ne_self (i : Face) (k : Slot) : neighbors i k ≠ i := by
  have h : ∀ (j : Face) (t : Slot), neighbors j t ≠ j := by decide
  exact h i k

private noncomputable def testVector (u : Face → Vec ℝ) (e : Edge) : Vec ℝ :=
  u (next e) - (aCoeff u e / 2) • u (adj e)

private noncomputable def projection (u : Face → Vec ℝ) (e : Edge) (t : Slot) : ℝ :=
  dot (direction u (e.1, t)) (testVector u e)

private lemma projection_eq (e : Edge) (t : Slot) :
    projection u e t =
      dot (u (neighbors e.1 t)) (cross (u (next e)) (u e.1)) +
      (aCoeff u e / 2) * dot (u (neighbors e.1 t)) (direction u e) := by
  simp only [projection, direction, testVector, adj, dot, cross, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma projection_center (hu : Oriented u) (e : Edge) :
    projection u e e.2 = 1 := by
  rw [projection_eq]
  change dot (u (adj e)) (cross (u (next e)) (u e.1)) +
    (aCoeff u e / 2) * dot (u (adj e)) (cross (u e.1) (u (adj e))) = 1
  rw [← cross_cycle, hu e, cross_second, mul_zero, add_zero]

private lemma projection_neighbors (hu : Oriented u) (e : Edge) (t : Slot) (ha : aCoeff u e ≤ 0)
    (ht' : neighbors e.1 t = next e ∨ neighbors e.1 t = prev e) :
    projection u e t ≤ 0 := by
  rcases ht' with ht' | ht'
  · rw [projection_eq, ht', cross_first, next_direction hu, zero_add, mul_one]
    linarith
  · rw [projection_eq, ht', prev_direction hu]
    change aCoeff u e + (aCoeff u e / 2) * (-1) ≤ 0
    linarith

/-- A different neighbor cannot lie in either cone adjacent to the selected ray
after projecting along the central normal. The strict supporting inequalities
give this exclusion in each of the two coordinate bases. -/
private lemma projection_other (hu : Oriented u) (h : Face → ℝ)
    (hs : ∀ (e : Edge) (i : Face), i ≠ e.1 → i ≠ adj e → i ≠ next e →
      dot (u i) (vertex u h e) < h i)
    (e : Edge) (t : Slot) (ha : aCoeff u e ≤ 0)
    (hj : neighbors e.1 t ≠ adj e) (hn : neighbors e.1 t ≠ next e)
    (hp : neighbors e.1 t ≠ prev e) :
    projection u e t < 0 := by
  by_contra! hm
  let i := e.1
  let ℓ := neighbors i t
  let x := u ℓ
  let p := dot x (cross (u (adj e)) (u (next e)))
  let q := dot x (cross (u (next e)) (u i))
  let r := dot x (direction u e)
  have hx : p • u i + q • u (adj e) + r • u (next e) = x := by
    have hdet : dot (u i) (cross (u (adj e)) (u (next e))) = 1 := hu e
    simpa only [p, q, r, direction, hdet, one_smul] using expand_normal (u i) (u (adj e)) (u (next e)) x
  have hm' : 0 ≤ q + aCoeff u e / 2 * r := by simpa only [projection_eq] using hm
  let v := vertex u h (i, t)
  have hv : dot x v = h ℓ := (vertex_planes hu h (i, t)).2.1
  have hv₁ : dot (u i) v = h i := (vertex_planes hu h (i, t)).1
  have hl : ℓ ≠ i := neighbor_ne_self i t
  have hf := feasible hu h hs
  by_cases hr : 0 ≤ r
  · have hq : 0 ≤ q := by
      have := mul_nonpos_of_nonpos_of_nonneg (show aCoeff u e / 2 ≤ 0 by linarith) hr
      linarith
    let y := vertex u h e
    obtain ⟨hy₁, hy₂, hy₃⟩ := vertex_planes hu h e
    have hc : dot x v ≤ dot x y := by
      rw [← hx]
      change dot (p • u i + q • u (adj e) + r • u (next e)) v ≤
        dot (p • u e.1 + q • u (adj e) + r • u (next e)) (vertex u h e)
      simp only [add_dot, smul_dot, hv₁, hy₁, hy₂, hy₃]
      have hq' := mul_le_mul_of_nonneg_left (hf (i, t) (adj e)) hq
      have hr' := mul_le_mul_of_nonneg_left (hf (i, t) (next e)) hr
      change q * dot (u (adj e)) v ≤ q * h (adj e) at hq'
      change r * dot (u (next e)) v ≤ r * h (next e) at hr'
      linarith
    rw [hv] at hc
    exact (not_lt_of_ge hc) (hs e ℓ hl hj hn)
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have hq : 0 ≤ q + r * aCoeff u e := by
      have hm₂ := mul_nonneg_of_nonpos_of_nonpos
        (show aCoeff u e / 2 ≤ 0 by linarith) hr'
      nlinarith only [hm', hm₂]
    have hx' : (p + r * bCoeff u e) • u i + (q + r * aCoeff u e) • u (adj e) +
        (-r) • u (prev e) = x := by
      rw [prev_expansion hu e, ← hx]
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨by ring, by ring, by ring⟩
    let y := vertex u h (before e)
    obtain ⟨hy₁, hy₂, hy₃⟩ := vertex_planes hu h (before e)
    rw [before_next] at hy₃
    have hy₁' : dot (u i) y = h i := hy₁
    have hy₂' : dot (u (prev e)) y = h (prev e) := hy₂
    have hy₃' : dot (u (adj e)) y = h (adj e) := hy₃
    have hc : dot x v ≤ dot x y := by
      rw [← hx']
      simp only [add_dot, smul_dot, hv₁, hy₁', hy₂', hy₃']
      have hq' := mul_le_mul_of_nonneg_left (hf (i, t) (adj e)) hq
      have hr'' := mul_le_mul_of_nonneg_left (hf (i, t) (prev e)) (neg_nonneg.mpr hr')
      change (q + r * aCoeff u e) * dot (u (adj e)) v ≤ _ at hq'
      change (-r) * dot (u (prev e)) v ≤ _ at hr''
      linarith
    have hnext : ℓ ≠ next (before e) := by rwa [before_next]
    rw [hv] at hc
    exact (not_lt_of_ge hc) (hs (before e) ℓ hl hp hnext)

private noncomputable def balanceWeight (u : Face → Vec ℝ) (e : Edge) (t : Slot) : ℝ :=
  if t = e.2 then 0 else -projection u e t

private lemma balance_nonneg (hu : Oriented u) (h : Face → ℝ)
    (hs : ∀ (e : Edge) (i : Face), i ≠ e.1 → i ≠ adj e → i ≠ next e →
      dot (u i) (vertex u h e) < h i)
    (e : Edge) (ha : aCoeff u e ≤ 0) (t : Slot) : 0 ≤ balanceWeight u e t := by
  by_cases ht : t = e.2
  · simp [balanceWeight, ht]
  rw [balanceWeight, if_neg ht, neg_nonneg]
  by_cases hnp : neighbors e.1 t = next e ∨ neighbors e.1 t = prev e
  · exact projection_neighbors hu e t ha hnp
  push Not at hnp
  have hj : neighbors e.1 t ≠ adj e := fun hj => ht (neighbors_injective e.1 hj)
  exact (projection_other hu h hs e t ha hj hnp.1 hnp.2).le

private lemma balance_far (hu : Oriented u) (h : Face → ℝ)
    (hs : ∀ (e : Edge) (i : Face), i ≠ e.1 → i ≠ adj e → i ≠ next e →
      dot (u i) (vertex u h e) < h i)
    (e : Edge) (ha : aCoeff u e ≤ 0) :
    0 < balanceWeight u e (e.2 + 2) := by
  obtain ⟨ht, hj, hn, hp, _⟩ := far_indices e
  rw [balanceWeight, if_neg ht, neg_pos]
  exact projection_other hu h hs e (e.2 + 2) ha hj hn hp

/-- The oriented edges of a facet sum to zero for every choice of supports. -/
private lemma balance (hu : Oriented u) (e : Edge) (g : Face → ℝ) :
    ∑ t : Slot, balanceWeight u e t * wall u g (e.1, t) = wall u g e := by
  let f : Slot → ℝ := fun t => dot (vertex u g (e.1, t)) (testVector u e)
  let shift : Slot ≃ Slot := {
    toFun := fun t => t - 1
    invFun := fun t => t + 1
    left_inv := fun t => sub_add_cancel t 1
    right_inv := fun t => add_sub_cancel_right t 1 }
  have ht : ∑ t : Slot, projection u e t * wall u g (e.1, t) = 0 := by
    calc
      _ = ∑ t : Slot, (f t - f (shift t)) := by
        apply Finset.sum_congr rfl
        intro t _
        dsimp [f, shift]
        change _ = dot (vertex u g (e.1, t)) (testVector u e) -
          dot (vertex u g (before (e.1, t))) (testVector u e)
        have hdot (x y z : Vec ℝ) : dot (x - y) z = dot x z - dot y z := by
          simp only [dot, Prod.fst_sub, Prod.snd_sub]
          ring
        rw [← hdot, vertex_difference hu, smul_dot, projection, mul_comm]
      _ = 0 := by rw [Finset.sum_sub_distrib, shift.sum_comp f, sub_self]
  have hp (t : Slot) : balanceWeight u e t + projection u e t =
      if t = e.2 then 1 else 0 := by
    by_cases hte : t = e.2
    · subst t
      simp [balanceWeight, projection_center hu]
    · simp [balanceWeight, hte]
  calc
    _ = (∑ t : Slot, balanceWeight u e t * wall u g (e.1, t)) +
        ∑ t : Slot, projection u e t * wall u g (e.1, t) := by rw [ht, add_zero]
    _ = ∑ t : Slot, (balanceWeight u e t + projection u e t) * wall u g (e.1, t) := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ = _ := by simp [hp, ite_mul]

private lemma weighted_eq_of_max {α : Type} [Fintype α] (w f : α → ℝ) (m : ℝ)
    (hw : ∀ t, 0 ≤ w t) (hs : ∑ t, w t = 1) (hm : ∀ t, 0 < w t → f t ≤ m)
    (ha : ∑ t, w t * f t = m) (t : α) (ht : 0 < w t) : f t = m := by
  have hn (s : α) : 0 ≤ w s * (m - f s) := by
    rcases (hw s).eq_or_lt with h | h
    · simp [← h]
    · exact mul_nonneg h.le (sub_nonneg.mpr (hm s h))
  have hz : ∑ s, w s * (m - f s) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, ha, sub_self]
  have ht₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hn s)).mp hz t (Finset.mem_univ t)
  rcases mul_eq_zero.mp ht₀ with h | h
  · exact (ht.ne' h).elim
  · exact (sub_eq_zero.mp h).symm

private def delta (i : Face) (j : Face) : ℝ := if j = i then 1 else 0

private lemma no_dodecahedron (z : Face → Vec ℤ) (h : Face → ℝ)
    (hz : DelzantDodecahedron z h) : False := by
  let u : Face → Vec ℝ := fun i => realVec (z i)
  obtain ⟨hz, hs, hb⟩ := hz
  have hu : Oriented u := by
    intro e
    have hdet := hz e
    simp only [u, dot, cross, realVec]
    simp only [dot, cross] at hdet
    exact_mod_cast hdet
  have hw (e : Edge) : 0 < wall u h e := by
    obtain ⟨h₁, h₂, h₃⟩ := prev_distinct e
    rw [← prev_slack hu]
    exact sub_pos.mpr (hs e _ h₁ h₂ h₃)
  have integral (e : Edge) :
      ∃ a : ℤ, aCoeff u e = (a : ℝ) := by
    refine ⟨dot (z (prev e)) (cross (z (next e)) (z e.1)), ?_⟩
    push_cast [u, aCoeff, realVec, dot, cross]
    rfl
  obtain ⟨v, hv⟩ := positive_wall hu h hs hw hb
  -- Select a normalized edge functional of positive curvature. Among maxima,
  -- use squared norm to rule out a nontrivial convex combination.
  let f : Edge → ℝ := fun t => wall u (fun _ => 1) t / wall u h t
  let c : Edge → Face → ℝ := fun t i => wall u (delta i) t / wall u h t
  let g : Edge → ℝ := fun t => ∑ i : Face, c t i ^ 2
  obtain ⟨d, hd⟩ := max_pair f g
  have hdpos : 0 < f d := (div_pos hv (hw v)).trans_le (hd v).1
  have hdcurv : 0 < wall u (fun _ => 1) d := (div_pos_iff_of_pos_right (hw d)).mp hdpos
  have hdsmall : aCoeff u d ≤ 0 ∨ aCoeff u (flip d) ≤ 0 := by
    by_contra! hn
    obtain ⟨a, ha⟩ := integral d
    obtain ⟨b, hb'⟩ := integral (flip d)
    have ha' : 0 < a := by exact_mod_cast (ha ▸ hn.1)
    have hb'' : 0 < b := by exact_mod_cast (hb' ▸ hn.2)
    have hal : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
    have hbl : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ b by omega)
    rw [flip_a] at hb'
    simp only [wall, mul_one] at hdcurv
    linarith
  obtain ⟨e, ha, he⟩ : ∃ e, aCoeff u e ≤ 0 ∧
      (∀ t, f t ≤ f e ∧ (f t = f e → g t ≤ g e)) := by
    rcases hdsmall with h | h
    · exact ⟨d, h, hd⟩
    · have hff : f (flip d) = f d := by simp only [f, flip_wall hu]
      have hgg : g (flip d) = g d := by simp only [g, c, flip_wall hu]
      exact ⟨flip d, h, by simpa only [hff, hgg] using hd⟩
  let atSlot : Slot → Edge := fun t => (e.1, t)
  let w : Slot → ℝ := fun t => balanceWeight u e t * wall u h (atSlot t) / wall u h e
  have wn (t : Slot) : 0 ≤ w t :=
    div_nonneg (mul_nonneg (balance_nonneg hu h hs e ha t) (hw _).le) (hw e).le
  have avg (s : Face → ℝ) :
      ∑ t : Slot, w t * (wall u s (atSlot t) / wall u h (atSlot t)) =
        wall u s e / wall u h e := by
    calc
      _ = ∑ t : Slot, (balanceWeight u e t * wall u s (atSlot t)) / wall u h e := by
        apply Finset.sum_congr rfl
        intro t _
        have ht := (hw (atSlot t)).ne'
        have he' := (hw e).ne'
        dsimp [w]
        field_simp
      _ = _ := by rw [← Finset.sum_div, balance hu]
  have wsum : ∑ t : Slot, w t = 1 := by
    simpa only [div_self (hw _).ne', mul_one] using avg h
  have fe (t : Slot) (ht : 0 < w t) : f (atSlot t) = f e :=
    weighted_eq_of_max w (f ∘ atSlot) (f e) wn wsum (fun s _ => (he (atSlot s)).1)
      (avg (fun _ => 1)) t ht
  let score : Slot → ℝ := fun t => ∑ i : Face, c e i * c (atSlot t) i
  have hdiff (t : Slot) :
      2 * (g e - score t) =
        (∑ i : Face, (c (atSlot t) i - c e i) ^ 2) + (g e - g (atSlot t)) := by
    dsimp [g, score]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  have havg : ∑ t : Slot, w t * score t = g e := by
    calc
      _ = ∑ t : Slot, ∑ i : Face, c e i * (w t * c (atSlot t) i) := by
        simp only [score, Finset.mul_sum, mul_left_comm]
      _ = ∑ i : Face, c e i * (∑ t : Slot, w t * c (atSlot t) i) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = g e := by
        have havg' (i : Face) : ∑ t : Slot, w t * c (atSlot t) i = c e i := avg (delta i)
        simp only [havg', g, pow_two]
  have htmax (t : Slot) (ht : 0 < w t) : score t ≤ g e := by
    have hg := (he (atSlot t)).2 (fe t ht)
    have hn : 0 ≤ ∑ i : Face, (c (atSlot t) i - c e i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hdiff t]
  -- The edge two steps away has positive weight but lacks the predecessor
  -- coordinate of the selected edge functional.
  let t : Slot := e.2 + 2
  have ht : 0 < w t := div_pos (mul_pos (balance_far hu h hs e ha) (hw _)) (hw e)
  have hte := weighted_eq_of_max w score (g e) wn wsum htmax havg t ht
  have hg := (he (atSlot t)).2 (fe t ht)
  have hsum : ∑ i : Face, (c (atSlot t) i - c e i) ^ 2 = 0 := by
    have hn : 0 ≤ ∑ i : Face, (c (atSlot t) i - c e i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hdiff t]
  have hc : (c (atSlot t) (prev e) - c e (prev e)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum _ (Finset.mem_univ _)
  obtain ⟨h₁, h₂, h₃⟩ := prev_distinct e
  obtain ⟨_, _, _, _, h₄, h₅, h₆⟩ := far_indices e
  have hzero : wall u (delta (prev e)) (atSlot t) = 0 := by
    simp [wall, delta, atSlot, t, h₁.symm, h₄.symm, h₅.symm, h₆.symm]
  have hone : wall u (delta (prev e)) e = 1 := by
    simp [wall, delta, h₁.symm, h₂.symm, h₃.symm]
  have hc0 : c (atSlot t) (prev e) = 0 := by simp [c, hzero]
  have hcpos : 0 < c e (prev e) := by
    dsimp [c]
    rw [hone]
    exact div_pos one_pos (hw e)
  rw [hc0] at hc
  exact (ne_of_gt (pow_pos (show 0 < -(0 - c e (prev e)) by linarith) 2))
    (by simpa only [neg_sq] using hc)

end OMA.P_mo_225012

theorem OMA.solution : type_of% @OMA.S_mo_225012.main := by
  rintro ⟨z, h, hz⟩
  exact OMA.P_mo_225012.no_dodecahedron z h hz
