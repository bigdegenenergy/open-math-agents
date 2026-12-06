import OMAStatements.S_mo_217538

open OMA.S_mo_217538
open Set

namespace OMA.P_mo_217538

lemma sub_ext {ι κ : Type} {p : Option ι} {q : Option κ} (s t : Substitution p q)
    (h : s.coord = t.coord) : s = t := by
  cases s
  cases t
  cases h
  rfl

lemma eval_bounds {ι κ : Type} {p : Option ι} {q : Option κ} (s : Substitution p q)
    (x : ι → ℝ) (a : Coord κ) :
    value x (s.onBounds a) = value (fun k => value x (s.coord k)) a := by
  cases a <;> rfl

lemma laws : categoryLaws := by
  classical
  unfold categoryLaws
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι κ p q s a b hab x hx
    rw [eval_bounds, eval_bounds]
    exact hab _ (s.admissible_pull x hx)
  · intro ι κ p q m h0 h1 hm
    let s : Substitution p q := ⟨fun k => m (.var k), by
      intro x hx
      refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
      · have h := hm .zero (.var k) (fun y hy => (hy.1 k).1) x hx
        simpa [h0, value] using h
      · have h := hm (.var k) .one (fun y hy => (hy.1 k).2) x hx
        simpa [h1, value] using h
      · cases q with
        | none => trivial
        | some i =>
          intro j
          exact hm (.var j) (.var i) (fun y hy => hy.2 j) x hx⟩
    refine ⟨s, ?_, ?_⟩
    · funext a
      cases a <;> simp [s, Substitution.onBounds, h0, h1]
    · intro t ht
      apply sub_ext
      funext k
      exact congrFun ht (.var k)
  · intro n i x
    exact ⟨⟨And.left, fun h => ⟨h, trivial⟩⟩, Iff.rfl⟩
  · intro ι κ p q s
    constructor
    · rfl
    · apply sub_ext
      funext k
      change (Substitution.id p).onBounds (s.coord k) = s.coord k
      cases s.coord k <;> rfl
  · intro ι κ μ ν p q r v s t u
    apply sub_ext
    funext k
    change (t.comp s).onBounds (u.coord k) = s.onBounds (t.onBounds (u.coord k))
    cases u.coord k <;> rfl
  · intro ι κ μ p q r s t x
    apply Subtype.ext
    funext j
    exact eval_bounds s x.val (t.coord j)
  · intro ι p n f
    let s : Substitution p (none : Option (Fin n)) :=
      ⟨fun j => (f j).coord (), fun x hx => ⟨fun j => ((f j).admissible_pull x hx).1 (), trivial⟩⟩
    refine ⟨s, ?_, ?_⟩
    · intro j
      apply sub_ext
      funext k
      cases k
      rfl
    · intro t ht
      apply sub_ext
      funext j
      exact congrFun (congrArg Substitution.coord (ht j)) ()
  · intro ι de i
    constructor
    · apply sub_ext
      funext k
      simp [Substitution.comp, projection, Substitution.onBounds, base, faceCoords, k.property, Substitution.id]
    · intro x
      constructor
      · intro hx
        refine ⟨(projection (some i) (fun k : Remove i => k.val)).realize x, ?_⟩
        apply Subtype.ext
        funext k
        by_cases h : k = i
        · subst k
          simp [Substitution.realize, base, faceCoords, value, hx]
        · simp [Substitution.realize, base, faceCoords, value, projection, h]
      · rintro ⟨y, rfl⟩
        simp [Substitution.realize, base, faceCoords, value]
  · intro ι de i j hij attached
    constructor
    · apply sub_ext
      funext k
      simp [Substitution.comp, forgetSide, Substitution.onBounds, side, faceCoords, k.property, Substitution.id]
    · intro x
      constructor
      · intro hx
        refine ⟨(forgetSide i j hij).realize x, ?_⟩
        apply Subtype.ext
        funext k
        by_cases h : k = j
        · subst k
          cases attached <;> simpa [Substitution.realize, side, faceCoords, value, forgetSide] using hx.symm
        · simp [Substitution.realize, side, faceCoords, value, forgetSide, h]
      · rintro ⟨y, rfl⟩
        cases attached <;> simp [Substitution.realize, side, faceCoords, value, hij]
  · intro ι de i upper
    constructor
    · apply sub_ext
      funext k
      simp [Substitution.comp, projection, Substitution.onBounds, cubeFace, faceCoords, k.property, Substitution.id]
    · intro x
      constructor
      · intro hx
        refine ⟨(projection (none : Option ι) (fun k : Remove i => k.val)).realize x, ?_⟩
        apply Subtype.ext
        funext k
        by_cases h : k = i
        · subst k
          cases upper <;> simpa [Substitution.realize, cubeFace, faceCoords, value] using hx.symm
        · simp [Substitution.realize, cubeFace, faceCoords, value, projection, h]
      · rintro ⟨y, rfl⟩
        cases upper <;> simp [Substitution.realize, cubeFace, faceCoords, value]
  · intro ι i x
    constructor
    · intro hx
      let y : Realization (none : Option Empty) := ⟨Empty.elim, ⟨fun k => k.elim, trivial⟩⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      funext k
      change 0 = x.val k
      have h := x.property.2 k
      have h' := (x.property.1 k).1
      linarith
    · rintro ⟨y, rfl⟩
      rfl
  · intro n i j hij
    ext x
    constructor
    · rintro ⟨hi, hj⟩
      exact ⟨hi, le_antisymm (hi.2 j) (hj.2 i)⟩
    · rintro ⟨hi, he⟩
      exact ⟨hi, hi.1, fun k => he.symm ▸ hi.2 k⟩

lemma geometric (n : ℕ) (hn : 0 < n) :
      (⋃ i : Fin n, pyramid n i) = cube n ∧
      (∀ i, Convex ℝ (pyramid n i) ∧ (interior (pyramid n i)).Nonempty) ∧
      (∀ i (x : Space n), x ∈ pyramid n i ↔
        ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ cube n, y i = 1 ∧ x = t • y) ∧
      (∀ i j : Fin n, i ≠ j →
        Disjoint (interior (pyramid n i)) (interior (pyramid n j))) ∧
      (∀ σ : Equiv.Perm (Fin n), ∀ i,
        permute σ '' pyramid n i = pyramid n (σ i)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.1
    · intro hx
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
      exact ⟨i, hx, fun j => hi j (Finset.mem_univ _)⟩
  · intro i
    constructor
    · intro x hx y hy a b ha hb hab
      refine ⟨fun j => ⟨?_, ?_⟩, fun j => ?_⟩
      · change 0 ≤ a * x j + b * y j
        exact add_nonneg (mul_nonneg ha (hx.1 j).1) (mul_nonneg hb (hy.1 j).1)
      · change a * x j + b * y j ≤ 1
        nlinarith [mul_le_mul_of_nonneg_left (hx.1 j).2 ha, mul_le_mul_of_nonneg_left (hy.1 j).2 hb]
      · change a * x j + b * y j ≤ a * x i + b * y i
        exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) ha) (mul_le_mul_of_nonneg_left (hy.2 j) hb)
    · let x : Space n := fun j => if j = i then 3/4 else 1/4
      refine ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩
      apply Filter.mem_of_superset (Metric.ball_mem_nhds x (show (0 : ℝ) < 1/8 by norm_num))
      intro y hy
      have hdist : ∀ j, |y j - x j| < 1/8 := fun j => by
        have h := lt_of_le_of_lt (dist_le_pi_dist y x j) (Metric.mem_ball.mp hy)
        simpa [Real.dist_eq] using h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have h := abs_lt.mp (hdist j)
        by_cases hji : j = i
        · subst j
          simp [x] at h
          exact ⟨by linarith, by linarith⟩
        · simp [x, hji] at h
          exact ⟨by linarith, by linarith⟩
      · by_cases hji : j = i
        · subst j; exact le_rfl
        · have h := abs_lt.mp (hdist j)
          have h' := abs_lt.mp (hdist i)
          simp [x, hji] at h h'
          linarith
  · intro i x
    constructor
    · intro hx
      by_cases hz : x i = 0
      · refine ⟨0, by simp, fun _ => 1, fun _ => by simp, rfl, ?_⟩
        funext j
        have h := hx.2 j
        have h' := (hx.1 j).1
        change x j = 0 * 1
        linarith
      · have hp : 0 < x i := lt_of_le_of_ne (hx.1 i).1 (Ne.symm hz)
        refine ⟨x i, hx.1 i, fun j => x j / x i, fun j => ⟨div_nonneg (hx.1 j).1 hp.le, (div_le_iff₀ hp).2 (by simpa using hx.2 j)⟩, div_self hz, ?_⟩
        funext j
        change x j = x i * (x j / x i)
        field_simp
    · rintro ⟨t, ht, y, hy, hiy, rfl⟩
      refine ⟨fun j => ⟨mul_nonneg ht.1 (hy j).1, ?_⟩, fun j => ?_⟩
      · change t * y j ≤ 1
        have hh := mul_le_mul_of_nonneg_left (hy j).2 ht.1
        rw [mul_one] at hh
        exact hh.trans ht.2
      · change t * y j ≤ t * y i
        exact mul_le_mul_of_nonneg_left (hiy ▸ (hy j).2) ht.1
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have hx := interior_subset hi
    have hy := interior_subset hj
    have he := le_antisymm (hx.2 j) (hy.2 i)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    let y : Space n := fun k => if k = j then x k + r/2 else x k
    have hym : y ∈ Metric.ball x r := by
      apply Metric.mem_ball.mpr
      apply (dist_pi_lt_iff hr).2
      intro k
      by_cases hk : k = j
      · simp [Real.dist_eq, y, hk, abs_lt]
        constructor <;> linarith
      · simpa [y, hk] using hr
    have h := (hball hym).2 j
    simp [y, hij] at h
    linarith
  · intro σ i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun j => hx.1 _, fun j => by simpa [permute] using hx.2 (σ.symm j)⟩
    · intro hy
      refine ⟨permute σ.symm y, ⟨fun j => hy.1 _, fun j => by simpa [permute] using hy.2 (σ j)⟩, ?_⟩
      funext j
      simp [permute]

lemma obstruction (U V : Set (Space 3)) (hne : U.Nonempty) (hc : IsPreconnected U)
    (hd : Disjoint U V) :
      ¬ (∀ i j : Fin 3, i ≠ j →
        permute (Equiv.swap i j) '' U = V ∧
        permute (Equiv.swap i j) '' V = U) := by
  classical
  intro h
  have hneq : ∀ x ∈ U, x 0 ≠ x 1 := by
    intro x hx he
    have hf : permute (Equiv.swap (0 : Fin 3) 1) x = x := by
      funext k
      change x ((Equiv.swap (0 : Fin 3) 1).symm k) = x k
      fin_cases k <;> simp [Equiv.swap_apply_def, he]
    have hm : x ∈ V := by
      rw [← (h 0 1 (by decide)).1, ← hf]
      exact mem_image_of_mem _ hx
    exact Set.disjoint_left.mp hd hx hm
  let A : Set (Space 3) := {x | x 0 < x 1}
  let B : Set (Space 3) := {x | x 1 < x 0}
  have ha : IsOpen A := isOpen_lt (continuous_apply 0) (continuous_apply 1)
  have hb : IsOpen B := isOpen_lt (continuous_apply 1) (continuous_apply 0)
  have hab : Disjoint A B := Set.disjoint_left.mpr (fun x hx hy => lt_asymm (show x 0 < x 1 from hx) (show x 1 < x 0 from hy))
  have hu : U ⊆ A ∪ B := fun x hx => lt_or_gt_of_ne (hneq x hx)
  have hcycle : ∀ x ∈ U, permute (Equiv.swap (1 : Fin 3) 2) (permute (Equiv.swap 0 1) x) ∈ U := by
    intro x hx
    rw [← (h 1 2 (by decide)).2]
    apply mem_image_of_mem
    rw [← (h 0 1 (by decide)).1]
    exact mem_image_of_mem _ hx
  have e0 (z : Space 3) : permute (Equiv.swap (1 : Fin 3) 2) (permute (Equiv.swap 0 1) z) 0 = z 1 := by
    unfold permute
    apply congrArg z
    decide
  have e1 (z : Space 3) : permute (Equiv.swap (1 : Fin 3) 2) (permute (Equiv.swap 0 1) z) 1 = z 2 := by
    unfold permute
    apply congrArg z
    decide
  have e2 (z : Space 3) : permute (Equiv.swap (1 : Fin 3) 2) (permute (Equiv.swap 0 1) z) 2 = z 0 := by
    unfold permute
    apply congrArg z
    decide
  obtain ⟨x, hx⟩ := hne
  have h1 := hcycle x hx
  have h2 := hcycle _ h1
  rcases IsPreconnected.subset_or_subset ha hb hab hu hc with hs | hs
  · have a : x 0 < x 1 := hs hx
    have b := hs h1
    have c := hs h2
    simp only [A, B, Set.mem_setOf_eq, e0, e1, e2] at b c
    linarith
  · have a : x 1 < x 0 := hs hx
    have b := hs h1
    have c := hs h2
    simp only [A, B, Set.mem_setOf_eq, e0, e1, e2] at b c
    linarith

end OMA.P_mo_217538

theorem OMA.solution : type_of% @OMA.S_mo_217538.main := by
  exact ⟨OMA.P_mo_217538.laws, OMA.P_mo_217538.geometric, OMA.P_mo_217538.obstruction⟩
