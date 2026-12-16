import OMAReductions.R_mo_506354_R1
import Mathlib.Order.Ideal
import Mathlib.Tactic

/-!
Credit: @bigdegenenergy.
Use finite strictly contracting matchings on the countable coordinates. The
common coordinate is left unchanged.
-/

open OMA.S_mo_506354 (Plane)

namespace PlanarProductMatching

private def Good {D E : Set ℝ} (s : Finset (D × E)) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    0 < dist p.2 q.2 ∧ dist p.2 q.2 < dist p.1 q.1

private lemma good_insert {D E : Set ℝ} [DecidableEq (D × E)]
    {s : Finset (D × E)} {a : D × E} (hs : Good s)
    (ha : ∀ p ∈ s, 0 < dist a.2 p.2 ∧ dist a.2 p.2 < dist a.1 p.1) :
    Good (insert a s) := by
  intro p hp q hq hne
  rcases Finset.mem_insert.mp hp with hp | hp
  · subst p
    rcases Finset.mem_insert.mp hq with hq | hq
    · exact (hne hq.symm).elim
    · exact ha q hq
  · rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      simpa only [dist_comm p.2 a.2, dist_comm p.1 a.1] using ha p hp
    · exact hs p hp q hq hne

private lemma extend_domain {D E : Set ℝ} (hE : Dense E)
    {s : Finset (D × E)} (hs : Good s) (x : D) (hx : ∀ p ∈ s, x ≠ p.1) :
    ∃ y : E, ∀ p ∈ s, 0 < dist y p.2 ∧ dist y p.2 < dist x p.1 := by
  classical
  by_cases hsne : s.Nonempty
  · let lo : D × E → ℝ := fun p => (p.2 : ℝ) - dist x p.1
    let hi : D × E → ℝ := fun p => (p.2 : ℝ) + dist x p.1
    have hbounds : s.sup' hsne lo < s.inf' hsne hi := by
      refine (Finset.sup'_lt_iff hsne).2 fun p hp => (Finset.lt_inf'_iff hsne).2 ?_
      intro q hq
      change (p.2 : ℝ) - dist x p.1 < (q.2 : ℝ) + dist x q.1
      by_cases hpq : p = q
      · subst q
        have hpos := dist_pos.mpr (hx p hp)
        linarith
      · have hcontract := (hs p hp q hq hpq).2
        have htriangle := dist_triangle p.1 x q.1
        rw [dist_comm p.1 x] at htriangle
        have habs : (p.2 : ℝ) - (q.2 : ℝ) ≤ dist p.2 q.2 := by
          change (p.2 : ℝ) - (q.2 : ℝ) ≤ dist (p.2 : ℝ) (q.2 : ℝ)
          rw [Real.dist_eq]
          exact le_abs_self _
        linarith
    let F : Finset ℝ := s.image fun p => (p.2 : ℝ)
    obtain ⟨y, hy, hyE, hyF⟩ := (hE.sdiff_finite F.finite_toSet).inter_open_nonempty
      (Set.Ioo (s.sup' hsne lo) (s.inf' hsne hi)) isOpen_Ioo
      (Set.nonempty_Ioo.mpr hbounds)
    refine ⟨⟨y, hyE⟩, fun p hp => ⟨?_, ?_⟩⟩
    · apply dist_pos.mpr
      intro heq
      exact hyF (Finset.mem_image.mpr ⟨p, hp, (congrArg Subtype.val heq).symm⟩)
    · have hlow : lo p < y := (Finset.le_sup' lo hp).trans_lt hy.1
      have hhigh : y < hi p := hy.2.trans_le (Finset.inf'_le hi hp)
      dsimp [lo] at hlow
      dsimp [hi] at hhigh
      change dist y (p.2 : ℝ) < dist x p.1
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hsne]
    obtain ⟨y, hy⟩ := hE.nonempty
    exact ⟨⟨y, hy⟩, by simp⟩

private lemma extend_range {D E : Set ℝ} (hD : Dense D)
    (s : Finset (D × E)) (y : E) (hy : ∀ p ∈ s, y ≠ p.2) :
    ∃ x : D, ∀ p ∈ s, 0 < dist y p.2 ∧ dist y p.2 < dist x p.1 := by
  by_cases hsne : s.Nonempty
  · let lo : D × E → ℝ := fun p => (p.1 : ℝ) + dist y p.2
    obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty (Set.Ioi (s.sup' hsne lo))
      isOpen_Ioi Set.nonempty_Ioi
    refine ⟨⟨x, hxD⟩, fun p hp => ⟨dist_pos.mpr (hy p hp), ?_⟩⟩
    have hlow : lo p < x := (Finset.le_sup' lo hp).trans_lt hx
    dsimp [lo] at hlow
    change dist y p.2 < dist x (p.1 : ℝ)
    rw [Real.dist_eq]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hsne]
    obtain ⟨x, hx⟩ := hD.nonempty
    exact ⟨⟨x, hx⟩, by simp⟩

private lemma matching {D E : Set ℝ} (hcD : D.Countable) (hD : Dense D)
    (hcE : E.Countable) (hE : Dense E) : ∃ g : D ≃ E, LipschitzWith 1 g := by
  classical
  let P := {s : Finset (D × E) // Good s}
  let base : P := ⟨∅, by simp [Good]⟩
  let forth (x : D) : Order.Cofinal P :=
    ⟨{s | ∃ y : E, (x, y) ∈ s.val}, by
      intro s
      by_cases hx : ∃ y : E, (x, y) ∈ s.val
      · exact ⟨s, hx, le_rfl⟩
      · have hnew : ∀ p ∈ s.val, x ≠ p.1 := by
          rintro ⟨a, b⟩ hp (rfl : x = a)
          exact hx ⟨b, hp⟩
        obtain ⟨y, hy⟩ := extend_domain hE s.prop x hnew
        exact ⟨⟨insert (x, y) s.val, good_insert s.prop hy⟩,
          ⟨y, Finset.mem_insert_self _ _⟩, Finset.subset_insert _ _⟩⟩
  let back (y : E) : Order.Cofinal P :=
    ⟨{s | ∃ x : D, (x, y) ∈ s.val}, by
      intro s
      by_cases hy : ∃ x : D, (x, y) ∈ s.val
      · exact ⟨s, hy, le_rfl⟩
      · have hnew : ∀ p ∈ s.val, y ≠ p.2 := by
          rintro ⟨a, b⟩ hp (rfl : y = b)
          exact hy ⟨a, hp⟩
        obtain ⟨x, hx⟩ := extend_range hD s.val y hnew
        exact ⟨⟨insert (x, y) s.val, good_insert s.prop hx⟩,
          ⟨x, Finset.mem_insert_self _ _⟩, Finset.subset_insert _ _⟩⟩
  letI : Countable ↥D := hcD
  letI : Countable ↥E := hcE
  letI : Encodable (D ⊕ E) := Encodable.ofCountable _
  let I := Order.idealOfCofinals base (Sum.elim forth back)
  let R (p : D × E) : Prop := ∃ s ∈ I, p ∈ s.val
  have hdom (x : D) : ∃ y : E, R (x, y) := by
    obtain ⟨s, hs, hsI⟩ := Order.cofinal_meets_idealOfCofinals base (Sum.elim forth back)
      (Sum.inl x)
    obtain ⟨y, hy⟩ : ∃ y : E, (x, y) ∈ s.val := hs
    exact ⟨y, s, hsI, hy⟩
  have hran (y : E) : ∃ x : D, R (x, y) := by
    obtain ⟨s, hs, hsI⟩ := Order.cofinal_meets_idealOfCofinals base (Sum.elim forth back)
      (Sum.inr y)
    obtain ⟨x, hx⟩ : ∃ x : D, (x, y) ∈ s.val := hs
    exact ⟨x, s, hsI, hx⟩
  have hpair {p q : D × E} (hp : R p) (hq : R q) (hne : p ≠ q) :
      0 < dist p.2 q.2 ∧ dist p.2 q.2 < dist p.1 q.1 := by
    obtain ⟨s, hs, hps⟩ := hp
    obtain ⟨t, ht, hqt⟩ := hq
    obtain ⟨u, _, hsu, htu⟩ := I.directed' s hs t ht
    exact u.prop p (hsu hps) q (htu hqt) hne
  choose g hg using hdom
  have hg_unique (x : D) (y : E) (hy : R (x, y)) : g x = y := by
    by_contra h
    have hne : (x, g x) ≠ (x, y) := fun hxy => h (congrArg Prod.snd hxy)
    have hshort := (hpair (hg x) hy hne).2
    exact (not_lt_of_ge dist_nonneg) (by simpa using hshort : dist (g x) y < 0)
  have hg_inj : Function.Injective g := by
    intro x y heq
    by_contra h
    have hne : (x, g x) ≠ (y, g y) := fun hpq => h (congrArg Prod.fst hpq)
    have hpos := (hpair (hg x) (hg y) hne).1
    simpa [heq] using hpos
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hran y
    exact ⟨x, hg_unique x y hx⟩
  refine ⟨Equiv.ofBijective g ⟨hg_inj, hg_surj⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (g x) (g y) ≤ (↑(1 : NNReal) : ℝ) * dist x y
  simp only [NNReal.coe_one, one_mul]
  by_cases he : x = y
  · subst y
    simp
  · exact (hpair (hg x) (hg y) (fun e => he (congrArg Prod.fst e))).2.le

private def Patch (C D : Set ℝ) : Set Plane := {p | p 0 ∈ C ∧ p 1 ∈ D}

private def liftMap {C D E : Set ℝ} (g : D → E) (p : Patch C D) : Patch C E :=
  ⟨WithLp.toLp 2 ![p.val 0, (g ⟨p.val 1, p.prop.2⟩ : ℝ)],
    p.prop.1, (g ⟨p.val 1, p.prop.2⟩).prop⟩

private def liftEquiv {C D E : Set ℝ} (g : D ≃ E) : Patch C D ≃ Patch C E where
  toFun := liftMap g
  invFun := liftMap g.symm
  left_inv := by
    intro p
    apply Subtype.ext
    apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).injective
    funext i
    fin_cases i
    · rfl
    · change (g.symm (g ⟨p.val 1, p.prop.2⟩) : ℝ) = p.val 1
      rw [g.symm_apply_apply]
  right_inv := by
    intro p
    apply Subtype.ext
    apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).injective
    funext i
    fin_cases i
    · rfl
    · change (g (g.symm ⟨p.val 1, p.prop.2⟩) : ℝ) = p.val 1
      rw [g.apply_symm_apply]

private lemma lift_nonexpansive {C D E : Set ℝ} {g : D ≃ E} (hg : LipschitzWith 1 g) :
    LipschitzWith 1 (liftEquiv (C := C) g) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul]
  have h := hg.dist_le_mul ⟨p.val 1, p.prop.2⟩ ⟨q.val 1, q.prop.2⟩
  simp only [NNReal.coe_one, one_mul] at h
  let F := liftEquiv (C := C) g
  change dist (F p).val (F q).val ≤ dist p.val q.val
  have hsq : dist (F p).val (F q).val ^ 2 ≤ dist p.val q.val ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change dist (p.val 0) (q.val 0) ^ 2 +
      dist (g ⟨p.val 1, p.prop.2⟩) (g ⟨q.val 1, q.prop.2⟩) ^ 2 ≤
      dist (p.val 0) (q.val 0) ^ 2 + dist (p.val 1) (q.val 1) ^ 2
    exact add_le_add (le_refl _) (pow_le_pow_left₀ dist_nonneg h 2)
  nlinarith [dist_nonneg (x := p.val) (y := q.val),
    dist_nonneg (x := (F p).val) (y := (F q).val)]

end PlanarProductMatching

theorem OMA.solution : OMA.R_mo_506354_R1.H1 := by
  intro C D E hcD hD hcE hE
  obtain ⟨g, hg⟩ := PlanarProductMatching.matching hcD hD hcE hE
  exact ⟨PlanarProductMatching.liftEquiv (C := C) g, PlanarProductMatching.lift_nonexpansive hg⟩
