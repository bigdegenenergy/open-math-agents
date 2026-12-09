import OMAStatements.S_mo_257413

open OMA.S_mo_257413

namespace OMA.P_mo_257413

abbrev V : Type := (ℤ × ℤ) ⊕ Σ n : ℕ, Fin ((n + 1) ^ 3)

def base : V → ℤ × ℤ
  | Sum.inl p => p
  | Sum.inr ⟨n, _⟩ => ((n : ℤ), 0)

def l1 (p q : ℤ × ℤ) : ℕ :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

lemma l1_self (p : ℤ × ℤ) : l1 p p = 0 := by
  simp [l1]

lemma l1_symm (p q : ℤ × ℤ) : l1 p q = l1 q p := by
  simp only [l1]
  have h1 : (p.1 - q.1).natAbs = (q.1 - p.1).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  have h2 : (p.2 - q.2).natAbs = (q.2 - p.2).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  omega

lemma l1_triangle (p q r : ℤ × ℤ) : l1 p r ≤ l1 p q + l1 q r := by
  simp only [l1]
  have h1 : (p.1 - r.1).natAbs ≤ (p.1 - q.1).natAbs + (q.1 - r.1).natAbs := by
    have : p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) := by ring
    rw [this]
    exact Int.natAbs_add_le _ _
  have h2 : (p.2 - r.2).natAbs ≤ (p.2 - q.2).natAbs + (q.2 - r.2).natAbs := by
    have : p.2 - r.2 = (p.2 - q.2) + (q.2 - r.2) := by ring
    rw [this]
    exact Int.natAbs_add_le _ _
  omega

def GAdj : V → V → Prop
  | Sum.inl p, Sum.inl q => l1 p q = 1
  | Sum.inl p, Sum.inr ⟨n, _⟩ => p = ((n : ℤ), 0)
  | Sum.inr ⟨n, _⟩, Sum.inl p => p = ((n : ℤ), 0)
  | Sum.inr _, Sum.inr _ => False

def G : SimpleGraph V where
  Adj := GAdj
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [GAdj] at h ⊢
    · rwa [l1_symm]
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only [GAdj, l1_self] at h
    exact Nat.zero_ne_one h⟩

lemma l1_base_le_of_adj {u v : V} (h : G.Adj u v) : l1 (base u) (base v) ≤ 1 := by
  cases u with
  | inl p =>
    cases v with
    | inl q =>
      change l1 p q = 1 at h
      simp [base, h]
    | inr s =>
      rcases s with ⟨n, k⟩
      change p = ((n : ℤ), 0) at h
      simp [base, h, l1_self]
  | inr s =>
    rcases s with ⟨n, k⟩
    cases v with
    | inl q =>
      change q = ((n : ℤ), 0) at h
      simp [base, h, l1_self]
    | inr t => exact False.elim h

lemma l1_base_le_walk_length {u v : V} (w : G.Walk u v) : l1 (base u) (base v) ≤ w.length := by
  induction w with
  | nil => simp [l1_self]
  | @cons a b c hab w ih =>
    have h1 := l1_base_le_of_adj hab
    have h2 := l1_triangle (base a) (base b) (base c)
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma adj_inl_step_x_add (x y : ℤ) : G.Adj (Sum.inl (x, y)) (Sum.inl (x + 1, y)) := by
  change l1 (x, y) (x + 1, y) = 1
  simp [l1]

lemma adj_inl_step_x_sub (x y : ℤ) : G.Adj (Sum.inl (x, y)) (Sum.inl (x - 1, y)) := by
  change l1 (x, y) (x - 1, y) = 1
  simp [l1]

lemma adj_inl_step_y_add (x y : ℤ) : G.Adj (Sum.inl (x, y)) (Sum.inl (x, y + 1)) := by
  change l1 (x, y) (x, y + 1) = 1
  simp [l1]

lemma adj_inl_step_y_sub (x y : ℤ) : G.Adj (Sum.inl (x, y)) (Sum.inl (x, y - 1)) := by
  change l1 (x, y) (x, y - 1) = 1
  simp [l1]

lemma exists_walk_inl_x_add (x y : ℤ) (k : ℕ) :
    ∃ w : G.Walk (Sum.inl (x, y)) (Sum.inl (x + k, y)), w.length = k := by
  induction k generalizing x with
  | zero =>
    exact ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by simp⟩
  | succ k ih =>
    rcases ih (x + 1) with ⟨w, hw⟩
    have hcast : x + 1 + (k : ℤ) = x + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    refine ⟨(SimpleGraph.Walk.cons (adj_inl_step_x_add x y) w).copy rfl (by rw [hcast]), ?_⟩
    simp [hw]

lemma exists_walk_inl_x_sub (x y : ℤ) (k : ℕ) :
    ∃ w : G.Walk (Sum.inl (x, y)) (Sum.inl (x - k, y)), w.length = k := by
  induction k generalizing x with
  | zero =>
    exact ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by simp⟩
  | succ k ih =>
    rcases ih (x - 1) with ⟨w, hw⟩
    have hcast : x - 1 - (k : ℤ) = x - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    refine ⟨(SimpleGraph.Walk.cons (adj_inl_step_x_sub x y) w).copy rfl (by rw [hcast]), ?_⟩
    simp [hw]

lemma exists_walk_inl_y_add (x y : ℤ) (k : ℕ) :
    ∃ w : G.Walk (Sum.inl (x, y)) (Sum.inl (x, y + k)), w.length = k := by
  induction k generalizing y with
  | zero =>
    exact ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by simp⟩
  | succ k ih =>
    rcases ih (y + 1) with ⟨w, hw⟩
    have hcast : y + 1 + (k : ℤ) = y + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    refine ⟨(SimpleGraph.Walk.cons (adj_inl_step_y_add x y) w).copy rfl (by rw [hcast]), ?_⟩
    simp [hw]

lemma exists_walk_inl_y_sub (x y : ℤ) (k : ℕ) :
    ∃ w : G.Walk (Sum.inl (x, y)) (Sum.inl (x, y - k)), w.length = k := by
  induction k generalizing y with
  | zero =>
    exact ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by simp⟩
  | succ k ih =>
    rcases ih (y - 1) with ⟨w, hw⟩
    have hcast : y - 1 - (k : ℤ) = y - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    refine ⟨(SimpleGraph.Walk.cons (adj_inl_step_y_sub x y) w).copy rfl (by rw [hcast]), ?_⟩
    simp [hw]

lemma exists_walk_inl_x (x₁ x₂ y : ℤ) :
    ∃ w : G.Walk (Sum.inl (x₁, y)) (Sum.inl (x₂, y)), w.length = (x₁ - x₂).natAbs := by
  by_cases h : x₁ ≤ x₂
  · rcases exists_walk_inl_x_add x₁ y (x₂ - x₁).toNat with ⟨w, hw⟩
    have heq : x₁ + ((x₂ - x₁).toNat : ℤ) = x₂ := by omega
    have hlen : (x₂ - x₁).toNat = (x₁ - x₂).natAbs := by omega
    exact ⟨w.copy rfl (by rw [heq]), by rw [SimpleGraph.Walk.length_copy, hw, hlen]⟩
  · rcases exists_walk_inl_x_sub x₁ y (x₁ - x₂).toNat with ⟨w, hw⟩
    have heq : x₁ - ((x₁ - x₂).toNat : ℤ) = x₂ := by omega
    have hlen : (x₁ - x₂).toNat = (x₁ - x₂).natAbs := by omega
    exact ⟨w.copy rfl (by rw [heq]), by rw [SimpleGraph.Walk.length_copy, hw, hlen]⟩

lemma exists_walk_inl_y (x y₁ y₂ : ℤ) :
    ∃ w : G.Walk (Sum.inl (x, y₁)) (Sum.inl (x, y₂)), w.length = (y₁ - y₂).natAbs := by
  by_cases h : y₁ ≤ y₂
  · rcases exists_walk_inl_y_add x y₁ (y₂ - y₁).toNat with ⟨w, hw⟩
    have heq : y₁ + ((y₂ - y₁).toNat : ℤ) = y₂ := by omega
    have hlen : (y₂ - y₁).toNat = (y₁ - y₂).natAbs := by omega
    exact ⟨w.copy rfl (by rw [heq]), by rw [SimpleGraph.Walk.length_copy, hw, hlen]⟩
  · rcases exists_walk_inl_y_sub x y₁ (y₁ - y₂).toNat with ⟨w, hw⟩
    have heq : y₁ - ((y₁ - y₂).toNat : ℤ) = y₂ := by omega
    have hlen : (y₁ - y₂).toNat = (y₁ - y₂).natAbs := by omega
    exact ⟨w.copy rfl (by rw [heq]), by rw [SimpleGraph.Walk.length_copy, hw, hlen]⟩

lemma exists_walk_inl (p q : ℤ × ℤ) :
    ∃ w : G.Walk (Sum.inl p) (Sum.inl q), w.length = l1 p q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  rcases exists_walk_inl_x x₁ x₂ y₁ with ⟨wx, hwx⟩
  rcases exists_walk_inl_y x₂ y₁ y₂ with ⟨wy, hwy⟩
  exact ⟨wx.append wy, by simp [hwx, hwy, l1]⟩

lemma reachable_to_base (u : V) : G.Reachable u (Sum.inl (base u)) := by
  cases u with
  | inl p => exact SimpleGraph.Reachable.refl _
  | inr s =>
    rcases s with ⟨n, k⟩
    exact SimpleGraph.Adj.reachable (show G.Adj (Sum.inr ⟨n, k⟩) (Sum.inl ((n : ℤ), 0)) from rfl)

lemma G_connected : G.Connected where
  preconnected u v := by
    have h1 := reachable_to_base u
    have h2 := reachable_to_base v
    rcases exists_walk_inl (base u) (base v) with ⟨w, _⟩
    have hm : G.Reachable (Sum.inl (base u)) (Sum.inl (base v)) := ⟨w⟩
    exact h1.trans (hm.trans h2.symm)
  nonempty := ⟨Sum.inl (0, 0)⟩

lemma l1_base_le_dist (u v : V) : l1 (base u) (base v) ≤ G.dist u v := by
  rcases G_connected.exists_walk_length_eq_dist u v with ⟨w, hw⟩
  rw [← hw]
  exact l1_base_le_walk_length w

lemma dist_inl_le_l1 (p q : ℤ × ℤ) : G.dist (Sum.inl p) (Sum.inl q) ≤ l1 p q := by
  rcases exists_walk_inl p q with ⟨w, hw⟩
  rw [← hw]
  exact G.dist_le w

lemma dist_to_base_le_one (u : V) : G.dist u (Sum.inl (base u)) ≤ 1 := by
  cases u with
  | inl p => simp [base]
  | inr s =>
    rcases s with ⟨n, k⟩
    have hadj : G.Adj (Sum.inr ⟨n, k⟩) (Sum.inl ((n : ℤ), 0)) := rfl
    rw [show base (Sum.inr ⟨n, k⟩) = ((n : ℤ), 0) from rfl]
    rw [G.dist_eq_one_iff_adj.mpr hadj]

lemma dist_le_l1_base_add_two (u v : V) : G.dist u v ≤ l1 (base u) (base v) + 2 := by
  have h1 := G_connected.dist_triangle (u := u) (v := Sum.inl (base u)) (w := v)
  have h2 := G_connected.dist_triangle (u := Sum.inl (base u)) (v := Sum.inl (base v)) (w := v)
  have h3 := dist_to_base_le_one u
  have h4 : G.dist (Sum.inl (base v)) v ≤ 1 := by
    rw [G.dist_comm]
    exact dist_to_base_le_one v
  have h5 := dist_inl_le_l1 (base u) (base v)
  omega

lemma G_locally_finite (v : V) : (G.neighborSet v).Finite := by
  cases v with
  | inr s =>
    rcases s with ⟨n, k⟩
    refine (Set.finite_singleton (Sum.inl ((n : ℤ), 0) : V)).subset ?_
    intro w hw
    cases w with
    | inl p =>
      change p = ((n : ℤ), 0) at hw
      simp [hw]
    | inr _ => exact False.elim hw
  | inl p =>
    rcases p with ⟨x, y⟩
    let S1 : Set V :=
      {Sum.inl (x + 1, y), Sum.inl (x - 1, y), Sum.inl (x, y + 1), Sum.inl (x, y - 1)}
    let S2 : Set V := Set.range (fun k : Fin ((x.toNat + 1) ^ 3) => Sum.inr ⟨x.toNat, k⟩)
    have hfin : (S1 ∪ S2).Finite := by
      refine Set.Finite.union ?_ (Set.finite_range _)
      exact (((Set.finite_singleton _).insert _).insert _).insert _
    refine hfin.subset ?_
    intro w hw
    cases w with
    | inl q =>
      left
      rcases q with ⟨x', y'⟩
      change (x - x').natAbs + (y - y').natAbs = 1 at hw
      have hcases : (x' = x + 1 ∧ y' = y) ∨ (x' = x - 1 ∧ y' = y) ∨
          (x' = x ∧ y' = y + 1) ∨ (x' = x ∧ y' = y - 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [S1]
    | inr s =>
      right
      rcases s with ⟨n, k⟩
      change (x, y) = ((n : ℤ), 0) at hw
      have hxn : x = (n : ℤ) := congrArg Prod.fst hw
      have htn : x.toNat = n := by omega
      subst htn
      exact ⟨k, rfl⟩

-- Straight-line planar embedding

noncomputable def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp] lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
@[simp] lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

noncomputable def leafY (n : ℕ) (k : Fin ((n + 1) ^ 3)) : ℝ :=
  ((k : ℕ) + 1 : ℝ) / (2 * (((n + 1) ^ 3 + 1 : ℕ) : ℝ))

lemma leafY_pos (n : ℕ) (k : Fin ((n + 1) ^ 3)) : 0 < leafY n k := by
  unfold leafY
  positivity

lemma leafY_lt_half (n : ℕ) (k : Fin ((n + 1) ^ 3)) : leafY n k < 1 / 2 := by
  unfold leafY
  have hden : (0 : ℝ) < (((n + 1) ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have hnum : ((k : ℕ) + 1 : ℝ) < (((n + 1) ^ 3 + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right k.isLt 1
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma leafY_injective (n : ℕ) : Function.Injective (leafY n) := by
  intro k₁ k₂ h
  unfold leafY at h
  have hden : (2 * (((n + 1) ^ 3 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have h1 : ((k₁ : ℕ) + 1 : ℝ) = ((k₂ : ℕ) + 1 : ℝ) := (div_left_inj' hden).mp h
  have h2 : (k₁ : ℕ) = (k₂ : ℕ) := by
    have : (k₁ : ℕ) + 1 = (k₂ : ℕ) + 1 := by exact_mod_cast h1
    omega
  exact Fin.ext h2

noncomputable def pos : V → EuclideanSpace ℝ (Fin 2)
  | Sum.inl (x, y) => mkPt (x : ℝ) (y : ℝ)
  | Sum.inr ⟨n, k⟩ => mkPt ((n : ℝ) + 1 / 2) (leafY n k)

lemma not_int_between (m z : ℤ) (h1 : (m : ℝ) < (z : ℝ)) (h2 : (z : ℝ) < (m : ℝ) + 1) : False := by
  have h1' : m < z := by exact_mod_cast h1
  have h2' : z < m + 1 := by exact_mod_cast h2
  omega

lemma int_eq_of_mem_Ioo {m₁ m₂ : ℤ} {t : ℝ}
    (h1 : (m₁ : ℝ) < t) (h2 : t < (m₁ : ℝ) + 1)
    (h3 : (m₂ : ℝ) < t) (h4 : t < (m₂ : ℝ) + 1) : m₁ = m₂ := by
  have hlt1 : m₁ < m₂ + 1 := by exact_mod_cast (lt_trans h1 h4)
  have hlt2 : m₂ < m₁ + 1 := by exact_mod_cast (lt_trans h3 h2)
  omega

lemma nat_eq_of_mem_Ioo {n₁ n₂ : ℕ} {t : ℝ}
    (h1 : (n₁ : ℝ) < t) (h2 : t < (n₁ : ℝ) + 1)
    (h3 : (n₂ : ℝ) < t) (h4 : t < (n₂ : ℝ) + 1) : n₁ = n₂ := by
  have := int_eq_of_mem_Ioo (m₁ := (n₁ : ℤ)) (m₂ := (n₂ : ℤ))
    (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by exact_mod_cast h3) (by exact_mod_cast h4)
  exact Int.ofNat.inj this

lemma pos_injective : Function.Injective pos := by
  intro u v h
  have h0 : pos u 0 = pos v 0 := congrArg (fun p => p 0) h
  have h1 : pos u 1 = pos v 1 := congrArg (fun p => p 1) h
  cases u with
  | inl p =>
    rcases p with ⟨x₁, y₁⟩
    cases v with
    | inl q =>
      rcases q with ⟨x₂, y₂⟩
      simp only [pos, mkPt_zero, mkPt_one] at h0 h1
      have hx : x₁ = x₂ := by exact_mod_cast h0
      have hy : y₁ = y₂ := by exact_mod_cast h1
      simp [hx, hy]
    | inr s =>
      rcases s with ⟨n, k⟩
      simp only [pos, mkPt_zero] at h0
      exact False.elim (not_int_between (n : ℤ) x₁ (by push_cast; linarith) (by push_cast; linarith))
  | inr s =>
    rcases s with ⟨n₁, k₁⟩
    cases v with
    | inl q =>
      rcases q with ⟨x₂, y₂⟩
      simp only [pos, mkPt_zero] at h0
      exact False.elim (not_int_between (n₁ : ℤ) x₂ (by push_cast; linarith) (by push_cast; linarith))
    | inr t =>
      rcases t with ⟨n₂, k₂⟩
      simp only [pos, mkPt_zero, mkPt_one] at h0 h1
      have hn : n₁ = n₂ := by
        have : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
        exact_mod_cast this
      subst hn
      have hk : k₁ = k₂ := leafY_injective n₁ h1
      subst hk
      rfl

inductive EdgeKind (u v : V) : Prop
  | horiz (x y : ℤ) (h : (s(u, v) : Sym2 V) = s(Sum.inl (x, y), Sum.inl (x + 1, y)))
  | vert (x y : ℤ) (h : (s(u, v) : Sym2 V) = s(Sum.inl (x, y), Sum.inl (x, y + 1)))
  | leaf (n : ℕ) (k : Fin ((n + 1) ^ 3))
      (h : (s(u, v) : Sym2 V) = s(Sum.inl ((n : ℤ), 0), Sum.inr ⟨n, k⟩))

lemma classify_edge {u v : V} (hadj : G.Adj u v) : EdgeKind u v := by
  cases u with
  | inl p =>
    rcases p with ⟨x₁, y₁⟩
    cases v with
    | inl q =>
      rcases q with ⟨x₂, y₂⟩
      change (x₁ - x₂).natAbs + (y₁ - y₂).natAbs = 1 at hadj
      have hcases : (x₂ = x₁ + 1 ∧ y₂ = y₁) ∨ (x₁ = x₂ + 1 ∧ y₂ = y₁) ∨
          (x₂ = x₁ ∧ y₂ = y₁ + 1) ∨ (x₂ = x₁ ∧ y₁ = y₂ + 1) := by omega
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact EdgeKind.horiz x₁ y₁ rfl
      · rw [hx, hy]; exact EdgeKind.horiz x₂ y₁ (Sym2.eq_swap)
      · rw [hx, hy]; exact EdgeKind.vert x₁ y₁ rfl
      · rw [hx, hy]; exact EdgeKind.vert x₁ y₂ (Sym2.eq_swap)
    | inr s =>
      rcases s with ⟨n, k⟩
      change (x₁, y₁) = ((n : ℤ), 0) at hadj
      rw [hadj]
      exact EdgeKind.leaf n k rfl
  | inr s =>
    rcases s with ⟨n, k⟩
    cases v with
    | inl q =>
      change q = ((n : ℤ), 0) at hadj
      rw [hadj]
      exact EdgeKind.leaf n k (Sym2.eq_swap)
    | inr _ => exact False.elim hadj

lemma openSegment_eq_of_sym2_eq {u₁ v₁ u₂ v₂ : V}
    (h : (s(u₁, v₁) : Sym2 V) = s(u₂, v₂)) :
    openSegment ℝ (pos u₁) (pos v₁) = openSegment ℝ (pos u₂) (pos v₂) := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact openSegment_symm ℝ _ _

lemma mem_openSegment_horiz {x y : ℤ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openSegment ℝ (pos (Sum.inl (x, y))) (pos (Sum.inl (x + 1, y)))) :
    (x : ℝ) < p 0 ∧ p 0 < (x : ℝ) + 1 ∧ p 1 = (y : ℝ) := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, mkPt_zero, mkPt_one, Int.cast_add,
    Int.cast_one]
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  refine ⟨by linarith, by linarith, by ring⟩

lemma mem_openSegment_vert {x y : ℤ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openSegment ℝ (pos (Sum.inl (x, y))) (pos (Sum.inl (x, y + 1)))) :
    p 0 = (x : ℝ) ∧ (y : ℝ) < p 1 ∧ p 1 < (y : ℝ) + 1 := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, mkPt_zero, mkPt_one, Int.cast_add,
    Int.cast_one]
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  refine ⟨by ring, by linarith, by linarith⟩

lemma mem_openSegment_leaf {n : ℕ} {k : Fin ((n + 1) ^ 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openSegment ℝ (pos (Sum.inl ((n : ℤ), 0))) (pos (Sum.inr ⟨n, k⟩))) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ p 0 = (n : ℝ) + b / 2 ∧ p 1 = b * leafY n k := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨b, hb, by linarith, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, mkPt_zero, Int.cast_natCast]
    nlinarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, mkPt_one, Int.cast_zero]
    ring

lemma pos_not_mem_openSegment (u v w : V) (hadj : G.Adj u v) :
    pos w ∉ openSegment ℝ (pos u) (pos v) := by
  intro hp
  rcases classify_edge hadj with ⟨x, y, heq⟩ | ⟨x, y, heq⟩ | ⟨n, k, heq⟩
  · rw [openSegment_eq_of_sym2_eq heq] at hp
    rcases mem_openSegment_horiz hp with ⟨h0a, h0b, h1⟩
    cases w with
    | inl q =>
      rcases q with ⟨wx, wy⟩
      simp only [pos, mkPt_zero] at h0a h0b
      exact not_int_between x wx h0a h0b
    | inr s =>
      rcases s with ⟨m, j⟩
      simp only [pos, mkPt_one] at h1
      have hpos := leafY_pos m j
      have hlt := leafY_lt_half m j
      exact not_int_between 0 y (by push_cast; linarith) (by push_cast; linarith)
  · rw [openSegment_eq_of_sym2_eq heq] at hp
    rcases mem_openSegment_vert hp with ⟨h0, h1a, h1b⟩
    cases w with
    | inl q =>
      rcases q with ⟨wx, wy⟩
      simp only [pos, mkPt_one] at h1a h1b
      exact not_int_between y wy h1a h1b
    | inr s =>
      rcases s with ⟨m, j⟩
      simp only [pos, mkPt_zero] at h0
      exact not_int_between (m : ℤ) x (by push_cast; linarith) (by push_cast; linarith)
  · rw [openSegment_eq_of_sym2_eq heq] at hp
    rcases mem_openSegment_leaf hp with ⟨b, hb0, hb1, h0, h1⟩
    cases w with
    | inl q =>
      rcases q with ⟨wx, wy⟩
      simp only [pos, mkPt_zero] at h0
      exact not_int_between (n : ℤ) wx (by push_cast; linarith) (by push_cast; linarith)
    | inr s =>
      rcases s with ⟨m, j⟩
      simp only [pos, mkPt_zero] at h0
      have hmn : (m : ℝ) + 1 / 2 = (n : ℝ) + b / 2 := h0
      have hm1 : (m : ℝ) < (n : ℝ) + b / 2 := by linarith
      have hm2 : (n : ℝ) + b / 2 < (m : ℝ) + 1 := by linarith
      have hmn_eq : m = n := nat_eq_of_mem_Ioo hm1 hm2 (by linarith) (by linarith)
      subst hmn_eq
      linarith

lemma openSegment_disjoint (u₁ v₁ u₂ v₂ : V)
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hne : (s(u₁, v₁) : Sym2 V) ≠ s(u₂, v₂)) :
    Disjoint (openSegment ℝ (pos u₁) (pos v₁)) (openSegment ℝ (pos u₂) (pos v₂)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rcases classify_edge h₁ with ⟨x₁, y₁, heq1⟩ | ⟨x₁, y₁, heq1⟩ | ⟨n₁, k₁, heq1⟩
  · rw [openSegment_eq_of_sym2_eq heq1] at hp1
    rcases mem_openSegment_horiz hp1 with ⟨h1x0, h1x1, h1y⟩
    rcases classify_edge h₂ with ⟨x₂, y₂, heq2⟩ | ⟨x₂, y₂, heq2⟩ | ⟨n₂, k₂, heq2⟩
    · rw [openSegment_eq_of_sym2_eq heq2] at hp2
      rcases mem_openSegment_horiz hp2 with ⟨h2x0, h2x1, h2y⟩
      have hx : x₁ = x₂ := int_eq_of_mem_Ioo h1x0 h1x1 h2x0 h2x1
      have hy : y₁ = y₂ := Int.cast_injective (h1y.symm.trans h2y)
      subst hx; subst hy
      exact hne (heq1.trans heq2.symm)
    · rw [openSegment_eq_of_sym2_eq heq2] at hp2
      rcases mem_openSegment_vert hp2 with ⟨h2x, h2y0, h2y1⟩
      exact not_int_between y₂ y₁ (by linarith) (by linarith)
    · rw [openSegment_eq_of_sym2_eq heq2] at hp2
      rcases mem_openSegment_leaf hp2 with ⟨b, hb0, hb1, _, h2y⟩
      have hpos := leafY_pos n₂ k₂
      have hlt := leafY_lt_half n₂ k₂
      exact not_int_between 0 y₁ (by push_cast; nlinarith) (by push_cast; nlinarith)
  · rw [openSegment_eq_of_sym2_eq heq1] at hp1
    rcases mem_openSegment_vert hp1 with ⟨h1x, h1y0, h1y1⟩
    rcases classify_edge h₂ with ⟨x₂, y₂, heq2⟩ | ⟨x₂, y₂, heq2⟩ | ⟨n₂, k₂, heq2⟩
    · rw [openSegment_eq_of_sym2_eq heq2] at hp2
      rcases mem_openSegment_horiz hp2 with ⟨h2x0, h2x1, _⟩
      exact not_int_between x₂ x₁ (by linarith) (by linarith)
    · rw [openSegment_eq_of_sym2_eq heq2] at hp2
      rcases mem_openSegment_vert hp2 with ⟨h2x, h2y0, h2y1⟩
      have hx : x₁ = x₂ := Int.cast_injective (h1x.symm.trans h2x)
      have hy : y₁ = y₂ := int_eq_of_mem_Ioo h1y0 h1y1 h2y0 h2y1
      subst hx; subst hy
      exact hne (heq1.trans heq2.symm)
    · rw [openSegment_eq_of_sym2_eq heq2] at hp2
      rcases mem_openSegment_leaf hp2 with ⟨b, hb0, hb1, h2x, _⟩
      exact not_int_between (n₂ : ℤ) x₁ (by push_cast; linarith) (by push_cast; linarith)
  · rw [openSegment_eq_of_sym2_eq heq1] at hp1
    rcases mem_openSegment_leaf hp1 with ⟨b₁, hb10, hb11, h1x, h1y⟩
    rcases classify_edge h₂ with ⟨x₂, y₂, heq2⟩ | ⟨x₂, y₂, heq2⟩ | ⟨n₂, k₂, heq2⟩
    · rw [openSegment_eq_of_sym2_eq heq2] at hp2
      rcases mem_openSegment_horiz hp2 with ⟨_, _, h2y⟩
      have hpos := leafY_pos n₁ k₁
      have hlt := leafY_lt_half n₁ k₁
      exact not_int_between 0 y₂ (by push_cast; nlinarith) (by push_cast; nlinarith)
    · rw [openSegment_eq_of_sym2_eq heq2] at hp2
      rcases mem_openSegment_vert hp2 with ⟨h2x, _, _⟩
      exact not_int_between (n₁ : ℤ) x₂ (by push_cast; linarith) (by push_cast; linarith)
    · rw [openSegment_eq_of_sym2_eq heq2] at hp2
      rcases mem_openSegment_leaf hp2 with ⟨b₂, hb20, hb21, h2x, h2y⟩
      have hn : n₁ = n₂ := nat_eq_of_mem_Ioo (t := p 0)
        (by linarith) (by linarith) (by linarith) (by linarith)
      subst hn
      have hb : b₁ = b₂ := by linarith
      subst hb
      have hly : leafY n₁ k₁ = leafY n₁ k₂ := mul_left_cancel₀ (ne_of_gt hb10) (h1y.symm.trans h2y)
      have hk : k₁ = k₂ := leafY_injective n₁ hly
      subst hk
      exact hne (heq1.trans heq2.symm)

lemma G_planar : IsStraightLinePlanar G :=
  ⟨pos, pos_injective, pos_not_mem_openSegment, openSegment_disjoint⟩

-- Quasi-isometry to ℝ²

noncomputable def φ (v : V) : EuclideanSpace ℝ (Fin 2) :=
  mkPt ((base v).1 : ℝ) ((base v).2 : ℝ)

lemma dist_φ_sq (u v : V) :
    dist (φ u) (φ v) ^ 2 =
      (((base u).1 : ℝ) - ((base v).1 : ℝ)) ^ 2 + (((base u).2 : ℝ) - ((base v).2 : ℝ)) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [φ, mkPt_zero, mkPt_one, Real.dist_eq, sq_abs]

lemma natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rcases Int.natAbs_eq z with h | h
  · rw [h]; simp
  · rw [h]; simp

lemma cast_l1_eq (p q : ℤ × ℤ) :
    (l1 p q : ℝ) = |((p.1 : ℝ) - (q.1 : ℝ))| + |((p.2 : ℝ) - (q.2 : ℝ))| := by
  simp only [l1, Nat.cast_add, natAbs_cast_real, Int.cast_sub]

lemma G_qi : QuasiIsometricToPlane G := by
  refine ⟨φ, 2, 2, by norm_num, by norm_num, ?_, ?_⟩
  · intro u v
    have hsq := dist_φ_sq u v
    have hl1 := cast_l1_eq (base u) (base v)
    have hdist_nonneg : 0 ≤ dist (φ u) (φ v) := dist_nonneg
    have hlower_l1 : (l1 (base u) (base v) : ℝ) ≤ 2 * dist (φ u) (φ v) := by
      have hsq_le : (l1 (base u) (base v) : ℝ) ^ 2 ≤ (2 * dist (φ u) (φ v)) ^ 2 := by
        rw [hl1, mul_pow, hsq]
        have ha : |((base u).1 : ℝ) - ((base v).1 : ℝ)| ^ 2 =
            (((base u).1 : ℝ) - ((base v).1 : ℝ)) ^ 2 := sq_abs _
        have hb : |((base u).2 : ℝ) - ((base v).2 : ℝ)| ^ 2 =
            (((base u).2 : ℝ) - ((base v).2 : ℝ)) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|((base u).1 : ℝ) - ((base v).1 : ℝ)| -
            |((base u).2 : ℝ) - ((base v).2 : ℝ)|)]
      nlinarith
    have hupper_l1 : dist (φ u) (φ v) ≤ (l1 (base u) (base v) : ℝ) := by
      have hsq_le : dist (φ u) (φ v) ^ 2 ≤ (l1 (base u) (base v) : ℝ) ^ 2 := by
        rw [hl1, hsq]
        have ha : |((base u).1 : ℝ) - ((base v).1 : ℝ)| ^ 2 =
            (((base u).1 : ℝ) - ((base v).1 : ℝ)) ^ 2 := sq_abs _
        have hb : |((base u).2 : ℝ) - ((base v).2 : ℝ)| ^ 2 =
            (((base u).2 : ℝ) - ((base v).2 : ℝ)) ^ 2 := sq_abs _
        have hpa : 0 ≤ |((base u).1 : ℝ) - ((base v).1 : ℝ)| := abs_nonneg _
        have hpb : 0 ≤ |((base u).2 : ℝ) - ((base v).2 : ℝ)| := abs_nonneg _
        nlinarith
      have hl1_nonneg : 0 ≤ (l1 (base u) (base v) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hle1 : (G.dist u v : ℝ) ≤ (l1 (base u) (base v) : ℝ) + 2 := by
      exact_mod_cast dist_le_l1_base_add_two u v
    have hle2 : (l1 (base u) (base v) : ℝ) ≤ (G.dist u v : ℝ) := by
      exact_mod_cast l1_base_le_dist u v
    constructor <;> linarith
  · intro p
    refine ⟨Sum.inl (⌊p 0⌋, ⌊p 1⌋), ?_⟩
    have hsq : dist p (φ (Sum.inl (⌊p 0⌋, ⌊p 1⌋))) ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [φ, base, mkPt_zero, mkPt_one, Real.dist_eq, sq_abs]
      have h0a : (⌊p 0⌋ : ℝ) ≤ p 0 := Int.floor_le (p 0)
      have h0b : p 0 < (⌊p 0⌋ : ℝ) + 1 := Int.lt_floor_add_one (p 0)
      have h1a : (⌊p 1⌋ : ℝ) ≤ p 1 := Int.floor_le (p 1)
      have h1b : p 1 < (⌊p 1⌋ : ℝ) + 1 := Int.lt_floor_add_one (p 1)
      nlinarith
    have hd : 0 ≤ dist p (φ (Sum.inl (⌊p 0⌋, ⌊p 1⌋))) := dist_nonneg
    nlinarith

-- Growth exceeds quadratic

lemma ball_finite (r : ℕ) : {v : V | G.dist (Sum.inl (0, 0)) v ≤ r}.Finite := by
  let S1 : Set V := Sum.inl '' (((Finset.Icc (-(r : ℤ)) (r : ℤ)) ×ˢ
    (Finset.Icc (-(r : ℤ)) (r : ℤ)) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
  let S2 : Set V := ⋃ n ∈ (Finset.range (r + 1) : Set ℕ),
    Set.range (fun k : Fin ((n + 1) ^ 3) => (Sum.inr ⟨n, k⟩ : V))
  have hfin : (S1 ∪ S2).Finite := by
    refine Set.Finite.union (Set.Finite.image _ (Finset.finite_toSet _)) ?_
    exact (Finset.finite_toSet _).biUnion (fun n _ => Set.finite_range _)
  refine hfin.subset ?_
  intro v hv
  have hl1 : l1 (0, 0) (base v) ≤ r := le_trans (l1_base_le_dist (Sum.inl (0, 0)) v) hv
  cases v with
  | inl p =>
    left
    rcases p with ⟨x, y⟩
    simp only [base, l1, zero_sub, Int.natAbs_neg] at hl1
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    omega
  | inr s =>
    right
    rcases s with ⟨n, k⟩
    simp only [base, l1, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero,
      add_zero] at hl1
    refine Set.mem_biUnion (show n ∈ (Finset.range (r + 1) : Set ℕ) by
      simp only [Finset.mem_coe, Finset.mem_range]; omega) ⟨k, rfl⟩

lemma not_quadratic_growth : ¬ HasQuadraticGrowth G (Sum.inl (0, 0)) := by
  rintro ⟨c, C, _, hbound⟩
  let n : ℕ := Nat.floor (max C 0) + 1
  have hCn : C < (n : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 < (Nat.floor (max C 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (n : ℝ) = (Nat.floor (max C 0) : ℝ) + 1 := by simp [n]
    linarith
  let r : ℕ := n + 1
  have hr1 : 1 ≤ r := by omega
  have hupper := (hbound r hr1).2
  let f : Fin ((n + 1) ^ 3) → V := fun k => Sum.inr ⟨n, k⟩
  have hfinj : Function.Injective f := by
    intro k₁ k₂ h
    have h' : (⟨n, k₁⟩ : Σ m : ℕ, Fin ((m + 1) ^ 3)) = ⟨n, k₂⟩ := Sum.inr.inj h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
  have hsub : Set.range f ⊆ {v : V | G.dist (Sum.inl (0, 0)) v ≤ r} := by
    rintro _ ⟨k, rfl⟩
    show G.dist (Sum.inl (0, 0)) (Sum.inr ⟨n, k⟩) ≤ n + 1
    have htri := G_connected.dist_triangle
      (u := Sum.inl (0, 0)) (v := Sum.inl ((n : ℤ), 0)) (w := Sum.inr ⟨n, k⟩)
    have h1 : G.dist (Sum.inl (0, 0)) (Sum.inl ((n : ℤ), 0)) ≤ n := by
      have := dist_inl_le_l1 (0, 0) ((n : ℤ), 0)
      simpa [l1] using this
    have h2 : G.dist (Sum.inl ((n : ℤ), 0)) (Sum.inr ⟨n, k⟩) = 1 :=
      G.dist_eq_one_iff_adj.mpr rfl
    omega
  have hcard : r ^ 3 ≤ growth G (Sum.inl (0, 0)) r := by
    unfold growth
    have hnc : (Set.range f).ncard ≤ {v : V | G.dist (Sum.inl (0, 0)) v ≤ r}.ncard :=
      Set.ncard_le_ncard hsub (ball_finite r)
    have hrf : (Set.range f).ncard = r ^ 3 := by
      rw [Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hcardR : ((r : ℝ) ^ 3) ≤ (growth G (Sum.inl (0, 0)) r : ℝ) := by
    exact_mod_cast hcard
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hle : (r : ℝ) * (r : ℝ) ^ 2 ≤ C * (r : ℝ) ^ 2 := by
    have : (r : ℝ) ^ 3 ≤ C * (r : ℝ) ^ 2 := le_trans hcardR hupper
    linarith [show (r : ℝ) ^ 3 = (r : ℝ) * (r : ℝ) ^ 2 by ring]
  have hrC : (r : ℝ) ≤ C := le_of_mul_le_mul_right hle hr2
  have hnr : (n : ℝ) < (r : ℝ) := by
    simp only [r, Nat.cast_add, Nat.cast_one]
    linarith
  linarith

end OMA.P_mo_257413

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257413.main) := by
  intro hmain
  have hq := hmain OMA.P_mo_257413.V OMA.P_mo_257413.G
    OMA.P_mo_257413.G_connected
    OMA.P_mo_257413.G_locally_finite
    OMA.P_mo_257413.G_planar
    OMA.P_mo_257413.G_qi
    (Sum.inl (0, 0))
  exact OMA.P_mo_257413.not_quadratic_growth hq
