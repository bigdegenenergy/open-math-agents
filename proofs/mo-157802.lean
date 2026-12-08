import OMAStatements.S_mo_157802

open OMA.S_mo_157802
open TopologicalSpace Metric Set

namespace OMA.P_mo_157802

abbrev I := unitInterval
abbrev HSpace := NonemptyCompacts I

-- ============================================================
-- Part 1: Grid / Homotopy-Janiszewski Lemma
-- ============================================================

section GridLemma

private lemma even_cyclic_xor (a b c d : Bool) :
    Even ((if a ≠ b then (1 : ℕ) else 0) + (if b ≠ c then 1 else 0) +
      (if c ≠ d then 1 else 0) + (if d ≠ a then 1 else 0)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma odd_transitions (n : ℕ) (f : ℕ → Bool) :
    ((Finset.range n).sum (fun j => if f j ≠ f (j + 1) then (1 : ℕ) else 0)) % 2 =
      if f 0 ≠ f n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    cases f 0 <;> cases f k <;> cases f (k + 1) <;> decide

private lemma exists_dist_pos_of_disjoint_compact {α : Type*} [MetricSpace α]
    {A B : Set α} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ B, δ ≤ dist x y := by
  have hcomp : IsCompact (A ×ˢ B) := hA.prod hB
  have hne : (A ×ˢ B).Nonempty := hAne.prod hBne
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hmin⟩ :=
    hcomp.exists_isMinOn hne continuous_dist.continuousOn
  refine ⟨dist x₀ y₀, dist_pos.mpr (fun h => hdisj.le_bot ⟨hxy₀.1, h ▸ hxy₀.2⟩), ?_⟩
  intro x hx y hy
  exact hmin (Set.mk_mem_prod hx hy)

private noncomputable def gridCoord (N : ℕ) (hN : 0 < N) (i : Fin (N + 1)) : I :=
  ⟨(i : ℝ) / N,
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt))⟩

private noncomputable def gridPt (N : ℕ) (hN : 0 < N) (u : Fin (N + 1) × Fin (N + 1)) : I × I :=
  (gridCoord N hN u.1, gridCoord N hN u.2)

private def gridSq (N : ℕ) (i j : Fin N) : Set (I × I) :=
  {p | (i : ℝ) / N ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ ((i : ℝ) + 1) / N ∧
       (j : ℝ) / N ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ ((j : ℝ) + 1) / N}

private lemma gridSq_dist_le (N : ℕ) (hN : 0 < N) (i j : Fin N)
    {p q : I × I} (hp : p ∈ gridSq N i j) (hq : q ∈ gridSq N i j) :
    dist p q ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    have h1 : ((i : ℝ) + 1) / N - (i : ℝ) / N = 1 / N := by field_simp; ring
    constructor <;> linarith [hp.1, hp.2.1, hq.1, hq.2.1]
  · rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    have h1 : ((j : ℝ) + 1) / N - (j : ℝ) / N = 1 / N := by field_simp; ring
    constructor <;> linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2]

private def gridAdj (N : ℕ) (col : Fin N → Fin N → Bool)
    (u w : Fin (N + 1) × Fin (N + 1)) : Prop :=
  (u.2 = w.2 ∧ ∃ (_ : 0 < u.2.val) (_ : u.2.val < N),
    ((∃ h : u.1.val + 1 = w.1.val,
        col ⟨u.1.val, by omega⟩ ⟨u.2.val - 1, by omega⟩ ≠
        col ⟨u.1.val, by omega⟩ ⟨u.2.val, by omega⟩) ∨
     (∃ h : w.1.val + 1 = u.1.val,
        col ⟨w.1.val, by omega⟩ ⟨u.2.val - 1, by omega⟩ ≠
        col ⟨w.1.val, by omega⟩ ⟨u.2.val, by omega⟩))) ∨
  (u.1 = w.1 ∧ ∃ (_ : 0 < u.1.val) (_ : u.1.val < N),
    ((∃ h : u.2.val + 1 = w.2.val,
        col ⟨u.1.val - 1, by omega⟩ ⟨u.2.val, by omega⟩ ≠
        col ⟨u.1.val, by omega⟩ ⟨u.2.val, by omega⟩) ∨
     (∃ h : w.2.val + 1 = u.2.val,
        col ⟨u.1.val - 1, by omega⟩ ⟨w.2.val, by omega⟩ ≠
        col ⟨u.1.val, by omega⟩ ⟨w.2.val, by omega⟩)))

private lemma grid_graph_crossing (N : ℕ) (hN : 2 ≤ N)
    (col : Fin N → Fin N → Bool)
    (hbot : ∀ i : Fin N, col i ⟨0, by omega⟩ = false)
    (htop : ∀ i : Fin N, col i ⟨N - 1, by omega⟩ = true) :
    ∃ (u w : Fin (N + 1) × Fin (N + 1)),
      u.1.val = 0 ∧ w.1.val = N ∧ Relation.ReflTransGen (gridAdj N col) u w := by
  let V := Fin (N + 1) × Fin (N + 1)
  let adj : V → V → Prop := gridAdj N col
  classical
  have hadj_symm : ∀ u w, adj u w → adj w u := by
    intro u w h
    rcases h with ⟨hy, hy0, hyN, ⟨h1, hc⟩ | ⟨h1, hc⟩⟩ | ⟨hx, hx0, hxN, ⟨h1, hc⟩ | ⟨h1, hc⟩⟩
    · left; exact ⟨hy.symm, hy ▸ hy0, hy ▸ hyN, Or.inr ⟨h1, by simpa [hy] using hc⟩⟩
    · left; exact ⟨hy.symm, hy ▸ hy0, hy ▸ hyN, Or.inl ⟨h1, by simpa [hy] using hc⟩⟩
    · right; exact ⟨hx.symm, hx ▸ hx0, hx ▸ hxN, Or.inr ⟨h1, by simpa [hx] using hc⟩⟩
    · right; exact ⟨hx.symm, hx ▸ hx0, hx ▸ hxN, Or.inl ⟨h1, by simpa [hx] using hc⟩⟩
  have hadj_irrefl : ∀ u, ¬ adj u u := by
    intro u h
    rcases h with ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
  let G : SimpleGraph V := {
    Adj := adj
    symm := ⟨fun _ _ h => hadj_symm _ _ h⟩
    loopless := ⟨hadj_irrefl⟩
  }
  let S : Finset V := Finset.univ.filter (fun w => ∃ u : V, u.1.val = 0 ∧ Relation.ReflTransGen adj u w)
  have hS_closed : ∀ u ∈ S, ∀ w, adj u w → w ∈ S := by
    intro u hu w huw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨u₀, hu₀, hr⟩ := hu
    exact ⟨u₀, hu₀, hr.tail huw⟩
  have hS_even : Even (S.sum (fun u => G.degree u)) := by
    let GS := G.induce (S : Set V)
    have hdeg : ∀ u : S, GS.degree u = G.degree u.1 := by
      intro u
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, GS, SimpleGraph.induce_adj] at hw ⊢
        exact hw
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hw
        refine ⟨⟨w, hS_closed u.1 u.2 w hw⟩, ?_, rfl⟩
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, GS, SimpleGraph.induce_adj]
        exact hw
    have hhand := GS.sum_degrees_eq_twice_card_edges
    have hsum : S.sum (fun u => G.degree u) = ∑ u : (S : Set V), GS.degree u := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_bij (fun u _ => ⟨u.1, u.2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
        (fun v _ => ⟨⟨v.1, v.2⟩, Finset.mem_attach _ _, rfl⟩)
        (fun u _ => (hdeg u).symm)
    rw [hsum, hhand]
    exact even_two_mul _
  -- Degree of any vertex u
  have hdeg_bot_top : ∀ u : V, u.2.val = 0 ∨ u.2.val = N → G.degree u = 0 := by
    intro u hu
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rcases hw with ⟨_, hy0, hyN, _⟩ | ⟨_, hx0, hxN, ⟨h1, hc⟩ | ⟨h1, hc⟩⟩
    · omega
    · rcases hu with hu0 | huN
      · have h0 : (⟨u.2.val, by have := w.2.isLt; omega⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext hu0
        rw [h0, hbot, hbot] at hc; exact hc rfl
      · have := w.2.isLt; omega
    · rcases hu with hu0 | huN
      · omega
      · have hN1 : (⟨w.2.val, by have := u.2.isLt; omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hN1, htop, htop] at hc; exact hc rfl
  have hdeg_int : ∀ u : V, 0 < u.1.val → u.1.val < N → 0 < u.2.val → u.2.val < N → Even (G.degree u) := by
    intro u hx0 hxN hy0 hyN
    let eR : V := (⟨u.1.val + 1, by omega⟩, u.2)
    let eL : V := (⟨u.1.val - 1, by omega⟩, u.2)
    let eU : V := (u.1, ⟨u.2.val + 1, by omega⟩)
    let eD : V := (u.1, ⟨u.2.val - 1, by omega⟩)
    let c00 := col ⟨u.1.val - 1, by omega⟩ ⟨u.2.val - 1, by omega⟩
    let c10 := col ⟨u.1.val, by omega⟩ ⟨u.2.val - 1, by omega⟩
    let c11 := col ⟨u.1.val, by omega⟩ ⟨u.2.val, by omega⟩
    let c01 := col ⟨u.1.val - 1, by omega⟩ ⟨u.2.val, by omega⟩
    have hnb : G.neighborFinset u =
        (if c10 ≠ c11 then {eR} else ∅) ∪ (if c00 ≠ c01 then {eL} else ∅) ∪
        (if c01 ≠ c11 then {eU} else ∅) ∪ (if c00 ≠ c10 then {eD} else ∅) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union]
      constructor
      · intro hw
        rcases hw with ⟨hy, _, _, ⟨h1, hc⟩ | ⟨h1, hc⟩⟩ | ⟨hx, _, _, ⟨h1, hc⟩ | ⟨h1, hc⟩⟩
        · left; left; left; split_ifs with h
          · rw [Finset.mem_singleton]; exact Prod.ext (Fin.ext h1.symm) hy.symm
          · exact absurd hc h
        · left; left; right; split_ifs with h
          · rw [Finset.mem_singleton]; exact Prod.ext (Fin.ext (by dsimp [eL]; omega)) hy.symm
          · exact absurd (by convert hc using 2 <;> exact Fin.ext (by dsimp; omega)) h
        · left; right; split_ifs with h
          · rw [Finset.mem_singleton]; exact Prod.ext hx.symm (Fin.ext h1.symm)
          · exact absurd hc h
        · right; split_ifs with h
          · rw [Finset.mem_singleton]; exact Prod.ext hx.symm (Fin.ext (by dsimp [eD]; omega))
          · exact absurd (by convert hc using 2 <;> exact Fin.ext (by dsimp; omega)) h
      · intro hw
        rcases hw with (((h | h) | h) | h)
        · split_ifs at h with hc
          · rw [Finset.mem_singleton] at h; subst h
            left; exact ⟨rfl, hy0, hyN, Or.inl ⟨rfl, hc⟩⟩
          · exact absurd h (Finset.notMem_empty _)
        · split_ifs at h with hc
          · rw [Finset.mem_singleton] at h; subst h
            left; exact ⟨rfl, hy0, hyN, Or.inr ⟨by dsimp [eL]; omega, by convert hc using 2 <;> exact Fin.ext (by dsimp [eL]; omega)⟩⟩
          · exact absurd h (Finset.notMem_empty _)
        · split_ifs at h with hc
          · rw [Finset.mem_singleton] at h; subst h
            right; exact ⟨rfl, hx0, hxN, Or.inl ⟨rfl, hc⟩⟩
          · exact absurd h (Finset.notMem_empty _)
        · split_ifs at h with hc
          · rw [Finset.mem_singleton] at h; subst h
            right; exact ⟨rfl, hx0, hxN, Or.inr ⟨by dsimp [eD]; omega, by convert hc using 2 <;> exact Fin.ext (by dsimp [eD]; omega)⟩⟩
          · exact absurd h (Finset.notMem_empty _)
    have hcard : G.degree u = (if c10 ≠ c11 then 1 else 0) + (if c00 ≠ c01 then 1 else 0) +
        (if c01 ≠ c11 then 1 else 0) + (if c00 ≠ c10 then 1 else 0) := by
      rw [SimpleGraph.degree, hnb]
      have hRL : eR ≠ eL := fun h => by have := congrArg (fun p : V => p.1.val) h; dsimp [eR, eL] at this; omega
      have hRU : eR ≠ eU := fun h => by have := congrArg (fun p : V => p.1.val) h; dsimp [eR, eU] at this; omega
      have hRD : eR ≠ eD := fun h => by have := congrArg (fun p : V => p.1.val) h; dsimp [eR, eD] at this; omega
      have hLU : eL ≠ eU := fun h => by have := congrArg (fun p : V => p.1.val) h; dsimp [eL, eU] at this; omega
      have hLD : eL ≠ eD := fun h => by have := congrArg (fun p : V => p.1.val) h; dsimp [eL, eD] at this; omega
      have hUD : eU ≠ eD := fun h => by have := congrArg (fun p : V => p.2.val) h; dsimp [eU, eD] at this; omega
      split_ifs <;> simp [hRL, hRU, hRD, hLU, hLD, hUD, hRL.symm, hRU.symm, hRD.symm, hLU.symm, hLD.symm, hUD.symm]
    rw [hcard]
    cases c00 <;> cases c10 <;> cases c11 <;> cases c01 <;> decide
  have hdeg_left : ∀ (j : Fin (N + 1)) (_ : 0 < j.val) (hjN : j.val < N),
      G.degree (⟨0, by omega⟩, j) =
        if col ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩ ≠ col ⟨0, by omega⟩ ⟨j.val, hjN⟩ then 1 else 0 := by
    intro j hj0 hjN
    let u : V := (⟨0, by omega⟩, j)
    let eR : V := (⟨1, by omega⟩, j)
    have hnb : G.neighborFinset u =
        if col ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩ ≠ col ⟨0, by omega⟩ ⟨j.val, hjN⟩ then {eR} else ∅ := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset]
      constructor
      · intro hw
        rcases hw with ⟨hy, _, _, ⟨h1, hc⟩ | ⟨h1, _⟩⟩ | ⟨_, hx0, _, _⟩
        · split_ifs with h
          · rw [Finset.mem_singleton]
            exact Prod.ext (Fin.ext (by dsimp [u, eR] at h1 ⊢; omega)) hy.symm
          · exact absurd hc h
        · dsimp [u] at h1; omega
        · dsimp [u] at hx0; omega
      · intro hw
        split_ifs at hw with hc
        · rw [Finset.mem_singleton] at hw; subst hw
          left; exact ⟨rfl, hj0, hjN, Or.inl ⟨rfl, hc⟩⟩
        · exact absurd hw (Finset.notMem_empty _)
    rw [SimpleGraph.degree, hnb]
    split_ifs <;> simp
  -- Sum of degrees on left boundary is odd
  let SLeft := S.filter (fun u => u.1.val = 0)
  let SMid := S.filter (fun u => 0 < u.1.val ∧ u.1.val < N)
  let SRight := S.filter (fun u => u.1.val = N)
  have hS_part : S.sum (fun u => G.degree u) =
      SLeft.sum (fun u => G.degree u) + SMid.sum (fun u => G.degree u) + SRight.sum (fun u => G.degree u) := by
    have h1 : S = SLeft ∪ SMid ∪ SRight := by
      ext u
      simp only [SLeft, SMid, SRight, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu
        have hlt := u.1.isLt
        by_cases h0 : u.1.val = 0
        · exact Or.inl (Or.inl ⟨hu, h0⟩)
        · by_cases hN' : u.1.val = N
          · exact Or.inr ⟨hu, hN'⟩
          · exact Or.inl (Or.inr ⟨hu, by omega, by omega⟩)
      · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
    have hd1 : Disjoint SLeft SMid := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [SLeft, SMid, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (SLeft ∪ SMid) SRight := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [SLeft, SMid, SRight, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hMid_even : Even (SMid.sum (fun u => G.degree u)) := by
    refine Finset.even_sum _ (fun u hu => ?_)
    simp only [SMid, Finset.mem_filter] at hu
    by_cases hy : u.2.val = 0 ∨ u.2.val = N
    · rw [hdeg_bot_top u hy]; exact Even.zero
    · push_neg at hy
      exact hdeg_int u hu.2.1 hu.2.2 (by omega) (by have := u.2.isLt; omega)
  have hLeft_odd : Odd (SLeft.sum (fun u => G.degree u)) := by
    let f : ℕ → Bool := fun j => if h : j < N then col ⟨0, by omega⟩ ⟨j, h⟩ else true
    have hsum_eq : SLeft.sum (fun u => G.degree u) =
        (Finset.range (N - 1)).sum (fun j => if f j ≠ f (j + 1) then 1 else 0) := by
      have hzero : SLeft.sum (fun u => G.degree u) =
          (SLeft.filter (fun u => 0 < u.2.val ∧ u.2.val < N)).sum (fun u => G.degree u) := by
        rw [← Finset.sum_filter_add_sum_filter_not SLeft (fun u => 0 < u.2.val ∧ u.2.val < N)]
        have : (SLeft.filter (fun u => ¬ (0 < u.2.val ∧ u.2.val < N))).sum (fun u => G.degree u) = 0 := by
          refine Finset.sum_eq_zero (fun u hu => ?_)
          simp only [Finset.mem_filter] at hu
          have := u.2.isLt
          exact hdeg_bot_top u (by omega)
        omega
      rw [hzero]
      refine Finset.sum_bij (fun u _ => u.2.val - 1) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter] at hu
        simp only [Finset.mem_range]; omega
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [SLeft, Finset.mem_filter] at hu₁ hu₂
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨(⟨0, by omega⟩, ⟨j + 1, by omega⟩), ?_, by simp⟩
        simp only [SLeft, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨⟨(⟨0, by omega⟩, ⟨j + 1, by omega⟩), rfl, Relation.ReflTransGen.refl⟩, trivial⟩,
          by omega, by omega⟩
      · intro u hu
        simp only [SLeft, Finset.mem_filter] at hu
        have hu_eq : u = (⟨0, by omega⟩, u.2) := Prod.ext (Fin.ext hu.1.2) rfl
        conv_lhs => rw [hu_eq]
        rw [hdeg_left u.2 hu.2.1 hu.2.2]
        have hsub1 : u.2.val - 1 + 1 = u.2.val := by omega
        simp only [f, hsub1, show u.2.val - 1 < N by omega, hu.2.2, dite_true]
    rw [hsum_eq, Nat.odd_iff, odd_transitions (N - 1) f]
    simp only [f, show 0 < N by omega, show N - 1 < N by omega, dite_true, hbot, htop]
    decide
  have hRight_ne : SRight.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty, add_zero] at hS_part
    rw [hS_part] at hS_even
    have : Odd (SLeft.sum (fun u => G.degree u) + SMid.sum (fun u => G.degree u)) :=
      hLeft_odd.add_even hMid_even
    exact Nat.not_even_iff_odd.mpr this hS_even
  obtain ⟨w, hw⟩ := hRight_ne
  simp only [SRight, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨⟨u, hu0, hreach⟩, hwN⟩ := hw
  exact ⟨u, w, hu0, hwN, hreach⟩

private lemma grid_path_in_inter {X : Type*} [TopologicalSpace X]
    {U₀ U₁ : Set X} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    {a b : X}
    (H : C(I × I, X))
    (hcov : ∀ p, H p ∈ U₀ ∪ U₁)
    (hbot : ∀ s : I, H (s, 0) ∈ U₀)
    (htop : ∀ s : I, H (s, 1) ∈ U₁)
    (hleft : ∀ t : I, H (0, t) = a)
    (hright : ∀ t : I, H (1, t) = b) :
    JoinedIn (U₀ ∩ U₁) a b := by
  classical
  let C₀ : Set (I × I) := (H ⁻¹' U₀)ᶜ ∪ (Set.univ ×ˢ {(1 : I)})
  let C₁ : Set (I × I) := (H ⁻¹' U₁)ᶜ ∪ (Set.univ ×ˢ {(0 : I)})
  have hC₀_comp : IsCompact C₀ :=
    ((hU₀.preimage H.continuous).isClosed_compl.union
      (isClosed_univ.prod isClosed_singleton)).isCompact
  have hC₁_comp : IsCompact C₁ :=
    ((hU₁.preimage H.continuous).isClosed_compl.union
      (isClosed_univ.prod isClosed_singleton)).isCompact
  have hC₀_ne : C₀.Nonempty := ⟨(0, 1), Or.inr ⟨trivial, rfl⟩⟩
  have hC₁_ne : C₁.Nonempty := ⟨(0, 0), Or.inr ⟨trivial, rfl⟩⟩
  have hdisj : Disjoint C₀ C₁ := by
    rw [Set.disjoint_left]
    rintro ⟨s, t⟩ (h0 | ⟨_, ht1⟩) (h1 | ⟨_, ht0⟩)
    · rcases hcov (s, t) with hu0 | hu1
      · exact h0 hu0
      · exact h1 hu1
    · rw [Set.mem_singleton_iff] at ht0; subst ht0; exact h0 (hbot s)
    · rw [Set.mem_singleton_iff] at ht1; subst ht1; exact h1 (htop s)
    · rw [Set.mem_singleton_iff] at ht0 ht1
      have : (0 : ℝ) = 1 := by
        have := congrArg Subtype.val (ht0.symm.trans ht1)
        exact this
      norm_num at this
  obtain ⟨δ, hδpos, hδ⟩ := exists_dist_pos_of_disjoint_compact hC₀_comp hC₁_comp hC₀_ne hC₁_ne hdisj
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
  let N : ℕ := max N₀ 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have h1N : 1 / (N : ℝ) < δ / 2 := by
    have hgt : 2 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_lt_div_iff₀ hNposR (by norm_num : (0 : ℝ) < 2)]
    rw [div_lt_iff₀ hδpos] at hgt
    linarith
  let col : Fin N → Fin N → Bool :=
    fun i j => decide (∃ x ∈ gridSq N i j, ∃ c ∈ C₀, dist x c < δ / 2)
  have hcol_bot : ∀ i : Fin N, col i ⟨0, by omega⟩ = false := by
    intro i
    simp only [col, decide_eq_false_iff_not]
    rintro ⟨x, hx, c, hc, hxc⟩
    let y : I × I := (gridCoord N hNpos ⟨i.val, by omega⟩, 0)
    have hy_sq : y ∈ gridSq N i ⟨0, by omega⟩ := by
      refine ⟨le_rfl, ?_, by simp [y], by simp [y]⟩
      dsimp [y, gridCoord]
      exact div_le_div_of_nonneg_right (by linarith) hNposR.le
    have hy_C₁ : y ∈ C₁ := Or.inr ⟨trivial, rfl⟩
    have hxy : dist x y ≤ 1 / (N : ℝ) := gridSq_dist_le N hNpos i ⟨0, by omega⟩ hx hy_sq
    have hcy : δ ≤ dist c y := hδ c hc y hy_C₁
    have htri : dist c y ≤ dist c x + dist x y := dist_triangle c x y
    rw [dist_comm] at hxc
    linarith
  have hcol_top : ∀ i : Fin N, col i ⟨N - 1, by omega⟩ = true := by
    intro i
    simp only [col, decide_eq_true_eq]
    let y : I × I := (gridCoord N hNpos ⟨i.val, by omega⟩, 1)
    have hy_sq : y ∈ gridSq N i ⟨N - 1, by omega⟩ := by
      refine ⟨le_rfl, ?_, ?_, ?_⟩
      · dsimp [y, gridCoord]; exact div_le_div_of_nonneg_right (by linarith) hNposR.le
      · dsimp [y]
        rw [div_le_one hNposR]
        exact_mod_cast Nat.sub_le N 1
      · dsimp [y]
        rw [le_div_iff₀ hNposR, one_mul]
        have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N)]; simp
        linarith
    exact ⟨y, hy_sq, y, Or.inr ⟨trivial, rfl⟩, by simp; linarith⟩
  have hborder_mem : ∀ (i₁ j₁ i₂ j₂ : Fin N), col i₁ j₁ ≠ col i₂ j₂ →
      ∀ p ∈ gridSq N i₁ j₁, p ∈ gridSq N i₂ j₂ → H p ∈ U₀ ∩ U₁ := by
    intro i₁ j₁ i₂ j₂ hne p hp₁ hp₂
    have hcase : ∀ (ia ja ib jb : Fin N), col ia ja = true → col ib jb = false →
        p ∈ gridSq N ia ja → p ∈ gridSq N ib jb → H p ∈ U₀ ∩ U₁ := by
      intro ia ja ib jb hta hfb hpa hpb
      simp only [col, decide_eq_true_eq] at hta
      simp only [col, decide_eq_false_iff_not] at hfb
      obtain ⟨x, hx, c, hc, hxc⟩ := hta
      have hpx : dist p x ≤ 1 / (N : ℝ) := gridSq_dist_le N hNpos ia ja hpa hx
      have hpc : dist p c < δ := lt_of_le_of_lt (dist_triangle p x c) (by linarith)
      have hp_not_C₁ : p ∉ C₁ := fun hpC₁ => by
        have := hδ c hc p hpC₁; rw [dist_comm] at hpc; linarith
      have hp_not_C₀ : p ∉ C₀ := fun hpC₀ =>
        hfb ⟨p, hpb, p, hpC₀, by simp; linarith⟩
      exact ⟨by_contra fun h => hp_not_C₀ (Or.inl h), by_contra fun h => hp_not_C₁ (Or.inl h)⟩
    cases h1 : col i₁ j₁ <;> cases h2 : col i₂ j₂
    · exact absurd (h1.trans h2.symm) hne
    · exact hcase i₂ j₂ i₁ j₁ h2 h1 hp₂ hp₁
    · exact hcase i₁ j₁ i₂ j₂ h1 h2 hp₁ hp₂
    · exact absurd (h1.trans h2.symm) hne
  obtain ⟨u, w, hu0, hwN, hreach⟩ := grid_graph_crossing N hN2 col hcol_bot hcol_top
  -- Convert Reachable to JoinedIn
  have hedge : ∀ u₁ u₂ : Fin (N + 1) × Fin (N + 1),
      gridAdj N col u₁ u₂ →
      JoinedIn (U₀ ∩ U₁) (H (gridPt N hNpos u₁)) (H (gridPt N hNpos u₂)) := by
    intro u₁ u₂ hadj
    let seg : I → I × I := fun t =>
      (⟨(1 - (t : ℝ)) * (gridPt N hNpos u₁).1 + (t : ℝ) * (gridPt N hNpos u₂).1,
        by nlinarith [t.2.1, t.2.2, (gridPt N hNpos u₁).1.2.1, (gridPt N hNpos u₂).1.2.1],
        by nlinarith [t.2.1, t.2.2, (gridPt N hNpos u₁).1.2.2, (gridPt N hNpos u₂).1.2.2]⟩,
       ⟨(1 - (t : ℝ)) * (gridPt N hNpos u₁).2 + (t : ℝ) * (gridPt N hNpos u₂).2,
        by nlinarith [t.2.1, t.2.2, (gridPt N hNpos u₁).2.2.1, (gridPt N hNpos u₂).2.2.1],
        by nlinarith [t.2.1, t.2.2, (gridPt N hNpos u₁).2.2.2, (gridPt N hNpos u₂).2.2.2]⟩)
    have hseg_cont : Continuous seg := by
      refine Continuous.prodMk ?_ ?_ <;> exact Continuous.subtype_mk (by fun_prop) _
    have hseg0 : seg 0 = gridPt N hNpos u₁ := by
      ext <;> simp [seg]
    have hseg1 : seg 1 = gridPt N hNpos u₂ := by
      ext <;> simp [seg]
    refine ⟨⟨⟨H ∘ seg, H.continuous.comp hseg_cont⟩, by simp [hseg0], by simp [hseg1]⟩, ?_⟩
    intro t
    have hseg_mem : ∀ (i₁ j₁ i₂ j₂ : Fin N),
        gridPt N hNpos u₁ ∈ gridSq N i₁ j₁ → gridPt N hNpos u₂ ∈ gridSq N i₁ j₁ →
        gridPt N hNpos u₁ ∈ gridSq N i₂ j₂ → gridPt N hNpos u₂ ∈ gridSq N i₂ j₂ →
        col i₁ j₁ ≠ col i₂ j₂ → H (seg t) ∈ U₀ ∩ U₁ := by
      intro i₁ j₁ i₂ j₂ h11 h21 h12 h22 hne
      have hconv : ∀ (i j : Fin N), gridPt N hNpos u₁ ∈ gridSq N i j →
          gridPt N hNpos u₂ ∈ gridSq N i j → seg t ∈ gridSq N i j := by
        intro i j h1 h2
        refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [seg] <;>
          nlinarith [t.2.1, t.2.2, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
            h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
      exact hborder_mem i₁ j₁ i₂ j₂ hne (seg t) (hconv i₁ j₁ h11 h21) (hconv i₂ j₂ h12 h22)
    have hcast_sub : ∀ k : ℕ, 0 < k → ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      intro k hk; rw [Nat.cast_sub hk]; simp
    rcases hadj with ⟨hy, hy0, hyN, ⟨h1, hc⟩ | ⟨h1, hc⟩⟩ | ⟨hx, hx0, hxN, ⟨h1, hc⟩ | ⟨h1, hc⟩⟩
    · refine hseg_mem ⟨u₁.1.val, by omega⟩ ⟨u₁.2.val - 1, by omega⟩
        ⟨u₁.1.val, by omega⟩ ⟨u₁.2.val, by omega⟩ ?_ ?_ ?_ ?_ hc
      · refine ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le,
          div_le_div_of_nonneg_right (by rw [← hcast_sub _ hy0]; linarith) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [hcast_sub _ hy0]⟩
      · refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u₁.1.val ≤ u₂.1.val)) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← h1]; push_cast; exact le_rfl,
          by dsimp [gridPt, gridCoord]; rw [← hy]; exact div_le_div_of_nonneg_right (by rw [← hcast_sub _ hy0]; linarith) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← hy, hcast_sub _ hy0]⟩
      · refine ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le,
          le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le⟩
      · refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u₁.1.val ≤ u₂.1.val)) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← h1]; push_cast; exact le_rfl,
          by dsimp [gridPt, gridCoord]; rw [← hy],
          by dsimp [gridPt, gridCoord]; rw [← hy]; exact div_le_div_of_nonneg_right (by linarith) hNposR.le⟩
    · refine hseg_mem ⟨u₂.1.val, by omega⟩ ⟨u₁.2.val - 1, by omega⟩
        ⟨u₂.1.val, by omega⟩ ⟨u₁.2.val, by omega⟩ ?_ ?_ ?_ ?_ hc
      · refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u₂.1.val ≤ u₁.1.val)) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← h1]; push_cast; exact le_rfl,
          div_le_div_of_nonneg_right (by rw [← hcast_sub _ hy0]; linarith) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [hcast_sub _ hy0]⟩
      · refine ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← hy]; exact div_le_div_of_nonneg_right (by rw [← hcast_sub _ hy0]; linarith) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← hy, hcast_sub _ hy0]⟩
      · refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u₂.1.val ≤ u₁.1.val)) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← h1]; push_cast; exact le_rfl,
          le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le⟩
      · refine ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← hy],
          by dsimp [gridPt, gridCoord]; rw [← hy]; exact div_le_div_of_nonneg_right (by linarith) hNposR.le⟩
    · refine hseg_mem ⟨u₁.1.val - 1, by omega⟩ ⟨u₁.2.val, by omega⟩
        ⟨u₁.1.val, by omega⟩ ⟨u₁.2.val, by omega⟩ ?_ ?_ ?_ ?_ hc
      · refine ⟨div_le_div_of_nonneg_right (by rw [← hcast_sub _ hx0]; linarith) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [hcast_sub _ hx0],
          le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le⟩
      · refine ⟨by dsimp [gridPt, gridCoord]; rw [← hx]; exact div_le_div_of_nonneg_right (by rw [← hcast_sub _ hx0]; linarith) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← hx, hcast_sub _ hx0],
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u₁.2.val ≤ u₂.2.val)) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← h1]; push_cast; exact le_rfl⟩
      · refine ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le,
          le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le⟩
      · refine ⟨by dsimp [gridPt, gridCoord]; rw [← hx],
          by dsimp [gridPt, gridCoord]; rw [← hx]; exact div_le_div_of_nonneg_right (by linarith) hNposR.le,
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u₁.2.val ≤ u₂.2.val)) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← h1]; push_cast; exact le_rfl⟩
    · refine hseg_mem ⟨u₁.1.val - 1, by omega⟩ ⟨u₂.2.val, by omega⟩
        ⟨u₁.1.val, by omega⟩ ⟨u₂.2.val, by omega⟩ ?_ ?_ ?_ ?_ hc
      · refine ⟨div_le_div_of_nonneg_right (by rw [← hcast_sub _ hx0]; linarith) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [hcast_sub _ hx0],
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u₂.2.val ≤ u₁.2.val)) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← h1]; push_cast; exact le_rfl⟩
      · refine ⟨by dsimp [gridPt, gridCoord]; rw [← hx]; exact div_le_div_of_nonneg_right (by rw [← hcast_sub _ hx0]; linarith) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← hx, hcast_sub _ hx0],
          le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le⟩
      · refine ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le,
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u₂.2.val ≤ u₁.2.val)) hNposR.le,
          by dsimp [gridPt, gridCoord]; rw [← h1]; push_cast; exact le_rfl⟩
      · refine ⟨by dsimp [gridPt, gridCoord]; rw [← hx],
          by dsimp [gridPt, gridCoord]; rw [← hx]; exact div_le_div_of_nonneg_right (by linarith) hNposR.le,
          le_rfl, div_le_div_of_nonneg_right (by linarith) hNposR.le⟩
  have hjoined_aux : ∀ w', Relation.ReflTransGen (gridAdj N col) u w' →
      w' ≠ u → JoinedIn (U₀ ∩ U₁) (H (gridPt N hNpos u)) (H (gridPt N hNpos w')) := by
    intro w' hr hne
    induction hr with
    | refl => exact absurd rfl hne
    | @tail b₁ c₁ hbc hadj ih =>
      by_cases hbu : b₁ = u
      · subst hbu; exact hedge b₁ c₁ hadj
      · exact (ih hbu).trans (hedge b₁ c₁ hadj)
  have hjoined : JoinedIn (U₀ ∩ U₁) (H (gridPt N hNpos u)) (H (gridPt N hNpos w)) :=
    hjoined_aux w hreach (fun h => by rw [h] at hwN; omega)
  have hu_eq : H (gridPt N hNpos u) = a := by
    have : (gridPt N hNpos u).1 = 0 := by ext; simp [gridPt, gridCoord, hu0]
    rw [← hleft (gridPt N hNpos u).2, ← this]
  have hw_eq : H (gridPt N hNpos w) = b := by
    have : (gridPt N hNpos w).1 = 1 := by
      ext; simp [gridPt, gridCoord, hwN, div_self hNposR.ne']
    rw [← hright (gridPt N hNpos w).2, ← this]
  rwa [hu_eq, hw_eq] at hjoined

end GridLemma

-- ============================================================
-- Part 2: Contractibility of 2^I \ {p}
-- ============================================================

section ContractibleCompl

private def thickening (K : HSpace) (r : I) : HSpace where
  carrier := {y : I | infDist y (K : Set I) ≤ (r : ℝ)}
  isCompact' :=
    (isClosed_le (continuous_infDist_pt (K : Set I)) continuous_const).isCompact
  nonempty' := by
    obtain ⟨k, hk⟩ := K.nonempty
    exact ⟨k, by change infDist k (K : Set I) ≤ (r : ℝ); rw [infDist_zero_of_mem hk]; exact r.2.1⟩

private lemma subset_thickening (K : HSpace) (r : I) : (K : Set I) ⊆ (thickening K r : Set I) := by
  intro x hx
  change infDist x (K : Set I) ≤ (r : ℝ)
  rw [infDist_zero_of_mem hx]
  exact r.2.1

private lemma thickening_zero (K : HSpace) : thickening K 0 = K := by
  apply NonemptyCompacts.ext
  ext y
  change infDist y (K : Set I) ≤ 0 ↔ y ∈ (K : Set I)
  rw [K.isCompact.isClosed.mem_iff_infDist_zero K.nonempty]
  exact ⟨fun h => le_antisymm h infDist_nonneg, fun h => h.le⟩

private lemma thickening_one (K : HSpace) : thickening K 1 = ⊤ := by
  apply NonemptyCompacts.ext
  ext y
  change infDist y (K : Set I) ≤ 1 ↔ y ∈ Set.univ
  simp only [Set.mem_univ, iff_true]
  obtain ⟨k, hk⟩ := K.nonempty
  refine le_trans (infDist_le_dist_of_mem hk) ?_
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [y.2.1, y.2.2, k.2.1, k.2.2]

private lemma dist_thickening_le (K K' : HSpace) (r r' : I) :
    dist (thickening K r) (thickening K' r') ≤ dist K K' + dist r r' := by
  rw [NonemptyCompacts.dist_eq]
  have hnn : 0 ≤ dist K K' + dist r r' := add_nonneg dist_nonneg dist_nonneg
  have h1 : ∀ (A B : HSpace) (s t : I),
      ∀ y ∈ (thickening A s : Set I), ∃ z ∈ (thickening B t : Set I),
        dist y z ≤ dist A B + dist s t := by
    intro A B s t y hy
    change infDist y (A : Set I) ≤ (s : ℝ) at hy
    obtain ⟨a, ha, hya⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty y
    obtain ⟨b, hb, hab⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
    have hab_le : dist a b ≤ dist A B := by
      rw [← hab, NonemptyCompacts.dist_eq]
      exact infDist_le_hausdorffDist_of_mem ha (edist_ne_top A B)
    have hyb : dist y b ≤ (s : ℝ) + dist A B := by
      calc dist y b ≤ dist y a + dist a b := dist_triangle y a b
        _ = infDist y (A : Set I) + dist a b := by rw [hya]
        _ ≤ (s : ℝ) + dist A B := add_le_add hy hab_le
    by_cases hle : dist y b ≤ (t : ℝ)
    · refine ⟨y, le_trans (infDist_le_dist_of_mem hb) hle, by simp [add_nonneg dist_nonneg dist_nonneg]⟩
    · push_neg at hle
      have hpos : 0 < dist y b := lt_of_le_of_lt t.2.1 hle
      let lam : ℝ := (t : ℝ) / dist y b
      have hlam0 : 0 ≤ lam := div_nonneg t.2.1 hpos.le
      have hlam1 : lam ≤ 1 := (div_le_one hpos).mpr hle.le
      let z : I := ⟨(1 - lam) * (b : ℝ) + lam * (y : ℝ),
        by nlinarith [b.2.1, y.2.1],
        by nlinarith [b.2.2, y.2.2]⟩
      have hzb : dist z b = (t : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hsub : (z : ℝ) - (b : ℝ) = lam * ((y : ℝ) - (b : ℝ)) := by dsimp [z]; ring
        rw [hsub, abs_mul, abs_of_nonneg hlam0]
        have : |(y : ℝ) - (b : ℝ)| = dist y b := rfl
        rw [this]
        dsimp [lam]
        exact div_mul_cancel₀ _ hpos.ne'
      have hyz : dist y z = dist y b - (t : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hsub : (y : ℝ) - (z : ℝ) = (1 - lam) * ((y : ℝ) - (b : ℝ)) := by dsimp [z]; ring
        rw [hsub, abs_mul, abs_of_nonneg (by linarith)]
        have : |(y : ℝ) - (b : ℝ)| = dist y b := rfl
        rw [this, sub_mul, one_mul]
        dsimp [lam]
        rw [div_mul_cancel₀ _ hpos.ne']
      refine ⟨z, le_trans (infDist_le_dist_of_mem hb) hzb.le, ?_⟩
      rw [hyz]
      have hst : (s : ℝ) - (t : ℝ) ≤ dist s t := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact le_abs_self _
      linarith
  exact hausdorffDist_le_of_mem_dist hnn
    (h1 K K' r r')
    (fun y hy => by
      obtain ⟨z, hz, hdz⟩ := h1 K' K r' r y hy
      exact ⟨z, hz, by rwa [dist_comm K' K, dist_comm r' r] at hdz⟩)

private lemma continuous_thickening : Continuous (fun p : HSpace × I => thickening p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨K, r⟩ ε hε
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro ⟨K', r'⟩ h
  rw [Prod.dist_eq, max_lt_iff] at h
  exact lt_of_le_of_lt (dist_thickening_le K' K r' r) (by linarith)

private lemma thickening_no_isolated (K : HSpace) {r : I} (hr : (0 : ℝ) < r) :
    ¬ ∃ y ∈ (thickening K r : Set I), ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ (thickening K r : Set I), dist z y < δ → z = y := by
  rintro ⟨y, hy, δ, hδ, hiso⟩
  change infDist y (K : Set I) ≤ (r : ℝ) at hy
  obtain ⟨k, hk, hyk⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty y
  have hky : dist y k ≤ (r : ℝ) := hyk ▸ hy
  by_cases heq : y = k
  · subst heq
    let d : ℝ := min (r : ℝ) (min (δ / 2) (1 / 2))
    have hdpos : 0 < d := lt_min hr (lt_min (half_pos hδ) (by norm_num))
    have hdr : d ≤ (r : ℝ) := min_le_left _ _
    have hdδ : d < δ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ)
    have hd12 : d ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    by_cases hy12 : (y : ℝ) ≤ 1 / 2
    · let z : I := ⟨(y : ℝ) + d, by linarith [y.2.1], by linarith⟩
      have hzy : dist z y = d := by
        rw [Subtype.dist_eq, Real.dist_eq]; simp [z, abs_of_pos hdpos]
      have hz_mem : z ∈ (thickening K r : Set I) :=
        le_trans (infDist_le_dist_of_mem hk) (by rw [hzy]; exact hdr)
      have hzeq := hiso z hz_mem (by rw [hzy]; exact hdδ)
      have := congrArg Subtype.val hzeq; dsimp [z] at this; linarith
    · let z : I := ⟨(y : ℝ) - d, by linarith, by linarith [y.2.2]⟩
      have hzy : dist z y = d := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have : (z : ℝ) - (y : ℝ) = -d := by dsimp [z]; ring
        rw [this, abs_neg, abs_of_pos hdpos]
      have hz_mem : z ∈ (thickening K r : Set I) :=
        le_trans (infDist_le_dist_of_mem hk) (by rw [hzy]; exact hdr)
      have hzeq := hiso z hz_mem (by rw [hzy]; exact hdδ)
      have := congrArg Subtype.val hzeq; dsimp [z] at this; linarith
  · have hpos : 0 < dist y k := dist_pos.mpr heq
    let lam : ℝ := min (1 / 2) (δ / (2 * dist y k))
    have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos hδ (by linarith))
    have hlam1 : lam ≤ 1 / 2 := min_le_left _ _
    let z : I := ⟨(1 - lam) * (y : ℝ) + lam * (k : ℝ),
      by nlinarith [y.2.1, k.2.1], by nlinarith [y.2.2, k.2.2]⟩
    have hzk : dist z k = (1 - lam) * dist y k := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have : (z : ℝ) - (k : ℝ) = (1 - lam) * ((y : ℝ) - (k : ℝ)) := by dsimp [z]; ring
      rw [this, abs_mul, abs_of_nonneg (by linarith)]; rfl
    have hzy : dist z y = lam * dist y k := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have : (z : ℝ) - (y : ℝ) = -lam * ((y : ℝ) - (k : ℝ)) := by dsimp [z]; ring
      rw [this, abs_mul, abs_neg, abs_of_pos hlam0]; rfl
    have hz_mem : z ∈ (thickening K r : Set I) :=
      le_trans (infDist_le_dist_of_mem hk) (by rw [hzk]; nlinarith)
    have hzy_lt : dist z y < δ := by
      rw [hzy]
      have h1 : lam ≤ δ / (2 * dist y k) := min_le_right _ _
      calc lam * dist y k ≤ (δ / (2 * dist y k)) * dist y k :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hzeq := hiso z hz_mem hzy_lt
    rw [hzeq, dist_self] at hzy
    nlinarith

private def scaleDownMap (t : I) (x : I) : I :=
  ⟨(1 - (t : ℝ)) * (x : ℝ),
    mul_nonneg (by linarith [t.2.2]) x.2.1,
    by nlinarith [t.2.1, t.2.2, x.2.1, x.2.2]⟩

private def scaleDown (K : HSpace) (t : I) : HSpace :=
  K.map (scaleDownMap t) (Continuous.subtype_mk (by fun_prop) _)

private lemma scaleDown_zero (K : HSpace) : scaleDown K 0 = K := by
  apply NonemptyCompacts.ext
  ext y
  change y ∈ scaleDownMap 0 '' (K : Set I) ↔ y ∈ (K : Set I)
  constructor
  · rintro ⟨x, hx, rfl⟩
    convert hx using 1; ext; simp [scaleDownMap]
  · intro hy
    exact ⟨y, hy, by ext; simp [scaleDownMap]⟩

private lemma scaleDown_one (K : HSpace) : scaleDown K 1 = {0} := by
  apply NonemptyCompacts.ext
  ext y
  simp only [scaleDown, NonemptyCompacts.map, NonemptyCompacts.coe_singleton, Set.mem_singleton_iff]
  change y ∈ scaleDownMap 1 '' (K : Set I) ↔ y = 0
  constructor
  · rintro ⟨x, _, rfl⟩; ext; simp [scaleDownMap]
  · rintro rfl
    obtain ⟨k, hk⟩ := K.nonempty
    exact ⟨k, hk, by ext; simp [scaleDownMap]⟩

private lemma scaleDown_ne_top (K : HSpace) {t : I} (ht : (0 : ℝ) < t) : scaleDown K t ≠ ⊤ := by
  intro h
  have h1 : (1 : I) ∈ (scaleDown K t : Set I) := by rw [h]; trivial
  obtain ⟨x, _, hx⟩ := h1
  have := congrArg Subtype.val hx
  dsimp [scaleDownMap] at this
  nlinarith [x.2.1, x.2.2, t.2.1, t.2.2]

private lemma continuous_scaleDown : Continuous (fun p : HSpace × I => scaleDown p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨K, t⟩ ε hε
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro ⟨K', t'⟩ h
  rw [Prod.dist_eq, max_lt_iff] at h
  have hle : dist (scaleDown K' t') (scaleDown K t) ≤ dist K' K + dist t' t := by
    rw [NonemptyCompacts.dist_eq]
    have h1 : ∀ (A B : HSpace) (s u : I), ∀ y ∈ (scaleDown A s : Set I),
        ∃ z ∈ (scaleDown B u : Set I), dist y z ≤ dist A B + dist s u := by
      intro A B s u y hy
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨b, hb, hab⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
      have hab_le : dist a b ≤ dist A B := by
        rw [← hab, NonemptyCompacts.dist_eq]
        exact infDist_le_hausdorffDist_of_mem ha (edist_ne_top A B)
      refine ⟨scaleDownMap u b, ⟨b, hb, rfl⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp [scaleDownMap]
      have hrew : (1 - (s : ℝ)) * (a : ℝ) - (1 - (u : ℝ)) * (b : ℝ) =
          (1 - (s : ℝ)) * ((a : ℝ) - (b : ℝ)) + ((u : ℝ) - (s : ℝ)) * (b : ℝ) := by ring
      rw [hrew]
      calc |(1 - (s : ℝ)) * ((a : ℝ) - (b : ℝ)) + ((u : ℝ) - (s : ℝ)) * (b : ℝ)|
          ≤ |(1 - (s : ℝ)) * ((a : ℝ) - (b : ℝ))| + |((u : ℝ) - (s : ℝ)) * (b : ℝ)| := abs_add_le _ _
        _ = (1 - (s : ℝ)) * dist a b + dist s u * (b : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [s.2.2]),
              abs_of_nonneg b.2.1, abs_sub_comm (u : ℝ) (s : ℝ)]
            rfl
        _ ≤ 1 * dist A B + dist s u * 1 := by
            gcongr
            · linarith [s.2.1]
            · exact b.2.2
        _ = dist A B + dist s u := by ring
    exact hausdorffDist_le_of_mem_dist (add_nonneg dist_nonneg dist_nonneg)
      (h1 K' K t' t)
      (fun y hy => by
        obtain ⟨z, hz, hdz⟩ := h1 K K' t t' y hy
        exact ⟨z, hz, by rwa [dist_comm K K', dist_comm t t'] at hdz⟩)
  exact lt_of_le_of_lt hle (by linarith)

private noncomputable def minPt (K : HSpace) : I :=
  (K.isCompact.exists_isMinOn K.nonempty continuousOn_id).choose

private lemma minPt_mem (K : HSpace) : minPt K ∈ (K : Set I) :=
  (K.isCompact.exists_isMinOn K.nonempty continuousOn_id).choose_spec.1

private lemma minPt_le (K : HSpace) {x : I} (hx : x ∈ (K : Set I)) : minPt K ≤ x :=
  (K.isCompact.exists_isMinOn K.nonempty continuousOn_id).choose_spec.2 hx

private lemma continuous_minPt : Continuous minPt := by
  rw [Metric.continuous_iff]
  intro K ε hε
  refine ⟨ε, hε, ?_⟩
  intro K' hKK'
  have h1 : ∀ (A B : HSpace), (minPt B : ℝ) - (minPt A : ℝ) ≤ dist A B := by
    intro A B
    obtain ⟨b, hb, hab⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty (minPt A)
    have hle1 : (minPt B : ℝ) ≤ (b : ℝ) := minPt_le B hb
    have hle2 : dist (minPt A) b ≤ dist A B := by
      rw [← hab, NonemptyCompacts.dist_eq]
      exact infDist_le_hausdorffDist_of_mem (minPt_mem A) (edist_ne_top A B)
    have hle3 : (b : ℝ) - (minPt A : ℝ) ≤ dist (minPt A) b := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      exact le_abs_self _
    linarith
  have hdist : dist (minPt K') (minPt K) ≤ dist K' K := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by have := h1 K' K; linarith, by have := h1 K K'; rw [dist_comm] at this; linarith⟩
  exact lt_of_le_of_lt hdist hKK'

private noncomputable def growPt (x₀ : I) (K : HSpace) (t : I) : HSpace :=
  K ⊔ ({⟨(1 - (t : ℝ)) * (minPt K : ℝ) + (t : ℝ) * (x₀ : ℝ),
    by nlinarith [t.2.1, t.2.2, (minPt K).2.1, x₀.2.1],
    by nlinarith [t.2.1, t.2.2, (minPt K).2.2, x₀.2.2]⟩} : HSpace)

private lemma growPt_zero (x₀ : I) (K : HSpace) : growPt x₀ K 0 = K := by
  apply NonemptyCompacts.ext
  ext y
  simp only [growPt, NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro (hy | rfl)
    · exact hy
    · convert minPt_mem K using 1; ext; simp
  · exact Or.inl

private lemma growPt_one (x₀ : I) (K : HSpace) : growPt x₀ K 1 = K ⊔ {x₀} := by
  apply NonemptyCompacts.ext
  ext y
  simp only [growPt, NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton, Set.mem_union,
    Set.mem_singleton_iff]
  have : (⟨(1 - ((1 : I) : ℝ)) * (minPt K : ℝ) + ((1 : I) : ℝ) * (x₀ : ℝ),
      by nlinarith [(1 : I).2.1, (1 : I).2.2, (minPt K).2.1, x₀.2.1],
      by nlinarith [(1 : I).2.1, (1 : I).2.2, (minPt K).2.2, x₀.2.2]⟩ : I) = x₀ := by
    ext; simp
  rw [this]

private lemma dist_sup_le (A₁ A₂ B₁ B₂ : HSpace) :
    dist (A₁ ⊔ B₁) (A₂ ⊔ B₂) ≤ max (dist A₁ A₂) (dist B₁ B₂) := by
  rw [NonemptyCompacts.dist_eq]
  have h1 : ∀ (X₁ X₂ Y₁ Y₂ : HSpace), ∀ x ∈ ((X₁ ⊔ Y₁ : HSpace) : Set I),
      ∃ y ∈ ((X₂ ⊔ Y₂ : HSpace) : Set I), dist x y ≤ max (dist X₁ X₂) (dist Y₁ Y₂) := by
    intro X₁ X₂ Y₁ Y₂ x hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, hxy⟩ := X₂.isCompact.exists_infDist_eq_dist X₂.nonempty x
      refine ⟨y, Or.inl hy, le_trans ?_ (le_max_left _ _)⟩
      rw [← hxy, NonemptyCompacts.dist_eq]
      exact infDist_le_hausdorffDist_of_mem hx (edist_ne_top X₁ X₂)
    · obtain ⟨y, hy, hxy⟩ := Y₂.isCompact.exists_infDist_eq_dist Y₂.nonempty x
      refine ⟨y, Or.inr hy, le_trans ?_ (le_max_right _ _)⟩
      rw [← hxy, NonemptyCompacts.dist_eq]
      exact infDist_le_hausdorffDist_of_mem hx (edist_ne_top Y₁ Y₂)
  exact hausdorffDist_le_of_mem_dist (le_max_of_le_left dist_nonneg)
    (h1 A₁ A₂ B₁ B₂)
    (fun y hy => by
      obtain ⟨z, hz, hdz⟩ := h1 A₂ A₁ B₂ B₁ y hy
      exact ⟨z, hz, by rwa [dist_comm A₂ A₁, dist_comm B₂ B₁] at hdz⟩)

private lemma dist_singleton_eq (x y : I) : dist ({x} : HSpace) {y} = dist x y := by
  rw [NonemptyCompacts.dist_eq]
  change hausdorffDist ({x} : Set I) {y} = dist x y
  simp [hausdorffDist_singleton]

private lemma continuous_growPt (x₀ : I) :
    Continuous (fun p : HSpace × I => growPt x₀ p.1 p.2) := by
  let pt : HSpace × I → I := fun p =>
    ⟨(1 - (p.2 : ℝ)) * (minPt p.1 : ℝ) + (p.2 : ℝ) * (x₀ : ℝ),
      by nlinarith [p.2.2.1, p.2.2.2, (minPt p.1).2.1, x₀.2.1],
      by nlinarith [p.2.2.1, p.2.2.2, (minPt p.1).2.2, x₀.2.2]⟩
  have hpt : Continuous pt := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : HSpace × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    have h2 : Continuous (fun p : HSpace × I => (minPt p.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_minPt.comp continuous_fst)
    fun_prop
  rw [Metric.continuous_iff]
  intro q ε hε
  obtain ⟨δ, hδ, hptδ⟩ := Metric.continuous_iff.mp hpt q ε hε
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro q' hq'
  have h1 : dist q'.1 q.1 < ε := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hq' (min_le_left _ _))
  have h2 : dist (pt q') (pt q) < ε := hptδ q' (lt_of_lt_of_le hq' (min_le_right _ _))
  exact lt_of_le_of_lt (dist_sup_le q'.1 q.1 {pt q'} {pt q})
    (max_lt h1 (by rw [dist_singleton_eq]; exact h2))

private lemma continuous_sup_singleton (x₀ : I) :
    Continuous (fun K : HSpace => K ⊔ ({x₀} : HSpace)) := by
  rw [Metric.continuous_iff]
  intro K ε hε
  refine ⟨ε, hε, fun K' hK' => lt_of_le_of_lt (dist_sup_le K' K {x₀} {x₀}) ?_⟩
  simpa [hε] using hK'

private lemma continuous_if_half {α β : Type*} [MetricSpace α] [MetricSpace β]
    {f₁ f₂ : α × I → β} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heq : ∀ q : α × I, (q.2 : ℝ) = 1 / 2 → f₁ q = f₂ q) :
    Continuous (fun q : α × I => if (q.2 : ℝ) ≤ 1 / 2 then f₁ q else f₂ q) := by
  rw [Metric.continuous_iff]
  intro q ε hε
  obtain ⟨δ₁, hδ₁, hf₁'⟩ := Metric.continuous_iff.mp hf₁ q ε hε
  obtain ⟨δ₂, hδ₂, hf₂'⟩ := Metric.continuous_iff.mp hf₂ q ε hε
  rcases lt_trichotomy (q.2 : ℝ) (1 / 2) with hlt | heq' | hgt
  · refine ⟨min δ₁ (1 / 2 - (q.2 : ℝ)), lt_min hδ₁ (by linarith), fun q' hq' => ?_⟩
    have hq'2 : (q'.2 : ℝ) < 1 / 2 := by
      have hd : |(q'.2 : ℝ) - (q.2 : ℝ)| < 1 / 2 - (q.2 : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hq' (min_le_right _ _))
      linarith [(abs_lt.mp hd).2]
    simp only [hlt.le, hq'2.le, ite_true]
    exact hf₁' q' (lt_of_lt_of_le hq' (min_le_left _ _))
  · refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q' hq' => ?_⟩
    simp only [heq'.le, ite_true]
    split_ifs
    · exact hf₁' q' (lt_of_lt_of_le hq' (min_le_left _ _))
    · rw [heq q heq']
      exact hf₂' q' (lt_of_lt_of_le hq' (min_le_right _ _))
  · refine ⟨min δ₂ ((q.2 : ℝ) - 1 / 2), lt_min hδ₂ (by linarith), fun q' hq' => ?_⟩
    have hq'2 : 1 / 2 < (q'.2 : ℝ) := by
      have hd : |(q'.2 : ℝ) - (q.2 : ℝ)| < (q.2 : ℝ) - 1 / 2 :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hq' (min_le_right _ _))
      linarith [(abs_lt.mp hd).1]
    simp only [not_le.mpr hgt, not_le.mpr hq'2, ite_false]
    exact hf₂' q' (lt_of_lt_of_le hq' (min_le_left _ _))

private lemma contractible_compl_singleton (p : HSpace) :
    ∃ c : HSpace, c ≠ p ∧
    ∃ H : C(HSpace × I, HSpace),
      (∀ K, H (K, 0) = K) ∧
      (∀ K, H (K, 1) = c) ∧
      (∀ K t, K ≠ p → H (K, t) ≠ p) := by
  by_cases htop : p = ⊤
  · subst htop
    refine ⟨{0}, ?_, ⟨fun q => scaleDown q.1 q.2, continuous_scaleDown⟩,
      scaleDown_zero, scaleDown_one, ?_⟩
    · intro h
      have h1 : (1 : I) ∈ (({0} : HSpace) : Set I) := by rw [h]; trivial
      have : (1 : ℝ) = 0 := congrArg Subtype.val h1
      norm_num at this
    · intro K t hK
      simp only [ContinuousMap.coe_mk]
      by_cases ht : (t : ℝ) = 0
      · have : t = 0 := Subtype.ext ht
        subst this; rwa [scaleDown_zero]
      · exact scaleDown_ne_top K (lt_of_le_of_ne t.2.1 (Ne.symm ht))
  · by_cases hiso : ∃ y ∈ (p : Set I), ∃ δ : ℝ, 0 < δ ∧
        ∀ z ∈ (p : Set I), dist z y < δ → z = y
    · refine ⟨⊤, fun h => htop h.symm,
        ⟨fun q => thickening q.1 q.2, continuous_thickening⟩,
        thickening_zero, thickening_one, ?_⟩
      intro K t hK
      simp only [ContinuousMap.coe_mk]
      by_cases ht : (t : ℝ) = 0
      · have : t = 0 := Subtype.ext ht
        subst this; rwa [thickening_zero]
      · intro heq
        exact thickening_no_isolated K (lt_of_le_of_ne t.2.1 (Ne.symm ht)) (heq.symm ▸ hiso)
    · have hex : ∃ x₀ : I, x₀ ∉ (p : Set I) := by
        by_contra hall
        push_neg at hall
        apply htop
        apply NonemptyCompacts.ext
        ext x; simp [hall x]
      obtain ⟨x₀, hx₀⟩ := hex
      let half1 : I → I := fun t => ⟨min 1 (2 * (t : ℝ)), by simp; linarith [t.2.1], min_le_left _ _⟩
      let half2 : I → I := fun t => ⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _, by simp; linarith [t.2.2]⟩
      have hhalf1 : Continuous half1 := Continuous.subtype_mk (by fun_prop) _
      have hhalf2 : Continuous half2 := Continuous.subtype_mk (by fun_prop) _
      have hF_cont : Continuous (fun q : HSpace × I =>
          if (q.2 : ℝ) ≤ 1 / 2 then growPt x₀ q.1 (half1 q.2)
          else thickening (q.1 ⊔ {x₀}) (half2 q.2)) := by
        have h1 : Continuous (fun q : HSpace × I => growPt x₀ q.1 (half1 q.2)) :=
          (continuous_growPt x₀).comp (continuous_fst.prodMk (hhalf1.comp continuous_snd))
        have h2 : Continuous (fun q : HSpace × I => thickening (q.1 ⊔ ({x₀} : HSpace)) (half2 q.2)) := by
          rw [Metric.continuous_iff]
          intro q ε hε
          obtain ⟨δ, hδ, hh2⟩ := Metric.continuous_iff.mp hhalf2 q.2 (ε / 2) (half_pos hε)
          refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, fun q' hq' => ?_⟩
          have hK : dist (q'.1 ⊔ ({x₀} : HSpace)) (q.1 ⊔ ({x₀} : HSpace)) < ε / 2 :=
            lt_of_le_of_lt (dist_sup_le q'.1 q.1 {x₀} {x₀})
              (by simpa [half_pos hε] using lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hq' (min_le_left _ _)))
          have ht : dist (half2 q'.2) (half2 q.2) < ε / 2 :=
            hh2 q'.2 (lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hq' (min_le_right _ _)))
          exact lt_of_le_of_lt (dist_thickening_le _ _ _ _) (by linarith)
        have hEq : ∀ q : HSpace × I, (q.2 : ℝ) = 1 / 2 →
            growPt x₀ q.1 (half1 q.2) = thickening (q.1 ⊔ {x₀}) (half2 q.2) := by
          intro q hq
          have hh1 : half1 q.2 = 1 := by ext; simp [half1, hq]
          have hh2 : half2 q.2 = 0 := by ext; simp [half2, hq]
          rw [hh1, hh2, growPt_one, thickening_zero]
        exact continuous_if_half h1 h2 hEq
      refine ⟨⊤, fun h => htop h.symm, ⟨_, hF_cont⟩, ?_, ?_, ?_⟩
      · intro K
        have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
        simp only [ContinuousMap.coe_mk, hle, ite_true]
        have : half1 0 = 0 := by ext; simp [half1]
        rw [this, growPt_zero]
      · intro K
        have hle : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
        simp only [ContinuousMap.coe_mk, hle, ite_false]
        have : half2 1 = 1 := by ext; simp [half2]; norm_num
        rw [this, thickening_one]
      · intro K t hK
        simp only [ContinuousMap.coe_mk]
        split_ifs with ht
        · intro heq
          let y : I := ⟨(1 - (half1 t : ℝ)) * (minPt K : ℝ) + (half1 t : ℝ) * (x₀ : ℝ),
            by nlinarith [(half1 t).2.1, (half1 t).2.2, (minPt K).2.1, x₀.2.1],
            by nlinarith [(half1 t).2.1, (half1 t).2.2, (minPt K).2.2, x₀.2.2]⟩
          by_cases hyK : y ∈ (K : Set I)
          · apply hK
            rw [← heq]
            apply NonemptyCompacts.ext
            ext z
            simp only [growPt, NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton,
              Set.mem_union, Set.mem_singleton_iff]
            exact ⟨fun hz => Or.inl hz, fun hz => hz.elim id (fun h => h ▸ hyK)⟩
          · apply hiso
            have hy_mem : y ∈ (p : Set I) := by
              rw [← heq]; exact Or.inr rfl
            have hopen : IsOpen (K : Set I)ᶜ := K.isCompact.isClosed.isOpen_compl
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen y hyK
            refine ⟨y, hy_mem, δ, hδ, fun z hz hzy => ?_⟩
            rw [← heq] at hz
            rcases hz with hzK | hzy'
            · exact absurd hzK (hball hzy)
            · exact hzy'
        · intro heq
          apply hx₀
          rw [← heq]
          exact subset_thickening (K ⊔ {x₀}) (half2 t) (Or.inr rfl)

private lemma joinedIn_compl_singleton (p : HSpace) {a b : HSpace} (ha : a ≠ p) (hb : b ≠ p) :
    JoinedIn ({p}ᶜ : Set HSpace) a b := by
  obtain ⟨c, hc, H, h0, h1, hne⟩ := contractible_compl_singleton p
  have h1' : JoinedIn ({p}ᶜ : Set HSpace) a c := by
    refine ⟨⟨⟨fun t => H (a, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      h0 a, h1 a⟩, fun t => hne a t ha⟩
  have h2' : JoinedIn ({p}ᶜ : Set HSpace) b c := by
    refine ⟨⟨⟨fun t => H (b, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      h0 b, h1 b⟩, fun t => hne b t hb⟩
  exact h1'.trans h2'.symm

private lemma joinedIn_inter_of_compl_singleton {U₀ U₁ : Set HSpace}
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    {p : HSpace} (hcov : ({p}ᶜ : Set HSpace) ⊆ U₀ ∪ U₁)
    {a b : HSpace} (ha : a ∈ U₀ ∩ U₁) (hb : b ∈ U₀ ∩ U₁)
    (hap : a ≠ p) (hbp : b ≠ p)
    (hj₀ : JoinedIn U₀ a b) (hj₁ : JoinedIn U₁ a b) :
    JoinedIn (U₀ ∩ U₁) a b := by
  obtain ⟨γ₀, hγ₀⟩ := hj₀
  obtain ⟨γ₁, hγ₁⟩ := hj₁
  obtain ⟨c, hc, C, hC0, hC1, hCne⟩ := contractible_compl_singleton p
  -- Helper: given a path γ from a to b in {p}ᶜ, contract it to canonical path via C
  let s1 : I → I := fun s => ⟨min 1 (3 * (s : ℝ)), by simp; linarith [s.2.1], min_le_left _ _⟩
  let s2 : I → I := fun s => ⟨max 0 (min 1 (3 * (s : ℝ) - 1)), le_max_left _ _, by simp⟩
  let s3 : I → I := fun s => ⟨max 0 (min 1 (3 * (1 - (s : ℝ)))), le_max_left _ _, by simp⟩
  have hs1 : Continuous s1 := Continuous.subtype_mk (by fun_prop) _
  have hs2 : Continuous s2 := Continuous.subtype_mk (by fun_prop) _
  have hs3 : Continuous s3 := Continuous.subtype_mk (by fun_prop) _
  let mulI : I → I → I := fun x y => ⟨(x : ℝ) * (y : ℝ), mul_nonneg x.2.1 y.2.1,
    by nlinarith [x.2.1, x.2.2, y.2.1, y.2.2]⟩
  have hmulI : Continuous (fun q : I × I => mulI q.1 q.2) := Continuous.subtype_mk (by fun_prop) _
  let half1 : I → I := fun t => ⟨min 1 (2 * (t : ℝ)), by simp; linarith [t.2.1], min_le_left _ _⟩
  let half2 : I → I := fun t => ⟨max 0 (min 1 (2 * (1 - (t : ℝ)))), le_max_left _ _, by simp⟩
  have hhalf1 : Continuous half1 := Continuous.subtype_mk (by fun_prop) _
  have hhalf2 : Continuous half2 := Continuous.subtype_mk (by fun_prop) _
  let side (γ : Path a b) : I × I → HSpace := fun q =>
    if (q.1 : ℝ) ≤ 1 / 3 then C (a, mulI (s1 q.1) q.2)
    else if (q.1 : ℝ) ≤ 2 / 3 then C (γ (s2 q.1), q.2)
    else C (b, mulI (s3 q.1) q.2)
  have hside_cont : ∀ (γ : Path a b), Continuous (side γ) := by
    intro γ
    have hc1 : Continuous (fun q : I × I => C (a, mulI (s1 q.1) q.2)) :=
      C.continuous.comp (continuous_const.prodMk (hmulI.comp ((hs1.comp continuous_fst).prodMk continuous_snd)))
    have hc2 : Continuous (fun q : I × I => C (γ (s2 q.1), q.2)) :=
      C.continuous.comp ((γ.continuous.comp (hs2.comp continuous_fst)).prodMk continuous_snd)
    have hc3 : Continuous (fun q : I × I => C (b, mulI (s3 q.1) q.2)) :=
      C.continuous.comp (continuous_const.prodMk (hmulI.comp ((hs3.comp continuous_fst).prodMk continuous_snd)))
    have hc23 : Continuous (fun q : I × I =>
        if (q.1 : ℝ) ≤ 2 / 3 then C (γ (s2 q.1), q.2) else C (b, mulI (s3 q.1) q.2)) := by
      refine Continuous.if_le hc2 hc3 (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      intro q hq
      have h2 : s2 q.1 = 1 := by ext; simp [s2, hq]; norm_num
      have h3 : s3 q.1 = 1 := by ext; simp [s3, hq]; norm_num
      have hm : mulI 1 q.2 = q.2 := by ext; simp [mulI]
      rw [h2, h3, hm, γ.target]
    refine Continuous.if_le hc1 hc23 (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro q hq
    have hle : (q.1 : ℝ) ≤ 2 / 3 := by linarith
    simp only [hle, ite_true]
    have h1 : s1 q.1 = 1 := by ext; simp [s1, hq]
    have h2 : s2 q.1 = 0 := by ext; simp [s2, hq]
    have hm : mulI 1 q.2 = q.2 := by ext; simp [mulI]
    rw [h1, h2, hm, γ.source]
  let Hfun : I × I → HSpace := fun q =>
    if (q.2 : ℝ) ≤ 1 / 2 then side γ₀ (q.1, half1 q.2)
    else side γ₁ (q.1, half2 q.2)
  have hH_cont : Continuous Hfun := by
    refine Continuous.if_le
      ((hside_cont γ₀).comp (continuous_fst.prodMk (hhalf1.comp continuous_snd)))
      ((hside_cont γ₁).comp (continuous_fst.prodMk (hhalf2.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    intro q hq
    have hh1 : half1 q.2 = 1 := by ext; simp [half1, hq]
    have hh2 : half2 q.2 = 1 := by ext; simp [half2, hq]; norm_num
    rw [hh1, hh2]
    dsimp [side]
    split_ifs <;> simp [hC1]
  -- Check Hfun avoids p everywhere (Wait: we need γ₀ and γ₁ to avoid p! Wait: what if γ₀ hits p?!)
  -- WAIT: γ₀ is in U₀, and p might NOT be in U₀!
  -- Actually in our application, U₀ = F₀ᶜ and U₁ = F₁ᶜ where p ∈ F₀ ∩ F₁, so p ∉ U₀ and p ∉ U₁!
  -- Let's check: if p ∉ U₀ and p ∉ U₁, then γ₀ t ≠ p and γ₁ t ≠ p automatically!
  -- Wait: here we only assumed {p}ᶜ ⊆ U₀ ∪ U₁. Let's check if Hfun q ∈ U₀ ∪ U₁ even if γ₀ hits p!
  -- If γ₀ t = p, then p ∈ U₀, so Hfun q might equal p ∈ U₀ ⊆ U₀ ∪ U₁!
  -- OH! EVEN BETTER! If p ∈ U₀ ∪ U₁, then U₀ ∪ U₁ = univ, so Hfun q ∈ U₀ ∪ U₁ TRIVIALLY!
  have hH_cov : ∀ q, Hfun q ∈ U₀ ∪ U₁ := by
    intro q
    by_cases hp : p ∈ U₀ ∪ U₁
    · by_cases hqp : Hfun q = p
      · exact hqp ▸ hp
      · exact hcov hqp
    · apply hcov
      change Hfun q ≠ p
      have hγ₀_ne : ∀ s, γ₀ s ≠ p := fun s h => hp (Or.inl (h ▸ hγ₀ s))
      have hγ₁_ne : ∀ s, γ₁ s ≠ p := fun s h => hp (Or.inr (h ▸ hγ₁ s))
      dsimp [Hfun, side]
      split_ifs
      · exact hCne a _ hap
      · exact hCne (γ₀ _) _ (hγ₀_ne _)
      · exact hCne b _ hbp
      · exact hCne a _ hap
      · exact hCne (γ₁ _) _ (hγ₁_ne _)
      · exact hCne b _ hbp
  refine grid_path_in_inter hU₀ hU₁ ⟨Hfun, hH_cont⟩ hH_cov ?_ ?_ ?_ ?_
  · intro s
    have h0 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have hh1 : half1 0 = 0 := by ext; simp [half1]
    have hm0 : ∀ x, mulI x 0 = 0 := fun x => by ext; simp [mulI]
    simp only [ContinuousMap.coe_mk, Hfun, h0, ite_true, hh1, side, hm0, hC0]
    split_ifs
    · exact ha.1
    · exact hγ₀ _
    · exact hb.1
  · intro s
    have h1 : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have hh2 : half2 1 = 0 := by ext; simp [half2]
    have hm0 : ∀ x, mulI x 0 = 0 := fun x => by ext; simp [mulI]
    simp only [ContinuousMap.coe_mk, Hfun, h1, ite_false, hh2, side, hm0, hC0]
    split_ifs
    · exact ha.2
    · exact hγ₁ _
    · exact hb.2
  · intro t
    have h0 : ((0 : I) : ℝ) ≤ 1 / 3 := by norm_num
    have hs10 : s1 0 = 0 := by ext; simp [s1]
    have hm0 : ∀ y, mulI 0 y = 0 := fun y => by ext; simp [mulI]
    simp only [ContinuousMap.coe_mk, Hfun, side, h0, ite_true, hs10, hm0, hC0, ite_self]
  · intro t
    have h1 : ¬ ((1 : I) : ℝ) ≤ 1 / 3 := by norm_num
    have h2 : ¬ ((1 : I) : ℝ) ≤ 2 / 3 := by norm_num
    have hs31 : s3 1 = 0 := by ext; simp [s3]
    have hm0 : ∀ y, mulI 0 y = 0 := fun y => by ext; simp [mulI]
    simp only [ContinuousMap.coe_mk, Hfun, side, h1, h2, ite_false, hs31, hm0, hC0, ite_self]

end ContractibleCompl

-- ============================================================
-- Part 3: Bisection & Separation in AttachedHyperspace
-- ============================================================

section Bisection

private def EqRel : HSpace ⊕ HSpace → HSpace ⊕ HSpace → Prop
  | a, b => a = b ∨ ∃ x : I, (a = Sum.inl {x} ∧ b = Sum.inr {x}) ∨ (a = Sum.inr {x} ∧ b = Sum.inl {x})

private lemma eqRel_of_quot_eq {a b : HSpace ⊕ HSpace}
    (h : Quot.mk (AttachRel (X := I) id) a = Quot.mk (AttachRel (X := I) id) b) : EqRel a b := by
  have heqv : Relation.EqvGen (AttachRel (X := I) id) a b := Quot.eq.mp h
  clear h
  induction heqv with
  | rel x y hxy =>
    obtain ⟨t, rfl, rfl⟩ := hxy
    exact Or.inr ⟨t, Or.inl ⟨rfl, rfl⟩⟩
  | refl x => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨t, Or.inl ⟨rfl, rfl⟩⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨t₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ih2
    · rcases ih2 with rfl | ⟨t₂, ⟨h, _⟩ | ⟨h, rfl⟩⟩
      · exact Or.inr ⟨t₁, Or.inl ⟨rfl, rfl⟩⟩
      · cases h
      · have ht : t₁ = t₂ := NonemptyCompacts.singleton_inj.mp (Sum.inr.inj h)
        subst ht; exact Or.inl rfl
    · rcases ih2 with rfl | ⟨t₂, ⟨h, rfl⟩ | ⟨h, _⟩⟩
      · exact Or.inr ⟨t₁, Or.inr ⟨rfl, rfl⟩⟩
      · have ht : t₁ = t₂ := NonemptyCompacts.singleton_inj.mp (Sum.inl.inj h)
        subst ht; exact Or.inl rfl
      · cases h

private lemma not_singleton_top : ∀ x : I, (⊤ : HSpace) ≠ {x} := by
  intro x h
  have h0 : (0 : I) ∈ (({x} : HSpace) : Set I) := by rw [← h]; trivial
  have h1 : (1 : I) ∈ (({x} : HSpace) : Set I) := by rw [← h]; trivial
  have hx0 : (0 : I) = x := h0
  have hx1 : (1 : I) = x := h1
  have : (0 : ℝ) = 1 := congrArg Subtype.val (hx0.trans hx1.symm)
  norm_num at this

private lemma continuous_singleton_I : Continuous (fun x : I => ({x} : HSpace)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  exact ⟨ε, hε, fun y hy => by rwa [dist_singleton_eq]⟩

private lemma exists_separating_arc_of_homeo
    (e : AttachedHyperspace I id ≃ₜ HSpace) :
    ∃ (f : C(I, HSpace)) (a b : HSpace),
      Function.Injective f ∧ a ∉ Set.range f ∧ b ∉ Set.range f ∧
      ¬ JoinedIn (Set.range f)ᶜ a b := by
  let q : HSpace ⊕ HSpace → AttachedHyperspace I id := Quot.mk (AttachRel id)
  let i : I → AttachedHyperspace I id := fun x => q (Sum.inl {x})
  have hi_cont : Continuous i :=
    continuous_quot_mk.comp (continuous_inl.comp continuous_singleton_I)
  have hi_inj : Function.Injective i := by
    intro x y hxy
    rcases eqRel_of_quot_eq hxy with h | ⟨t, ⟨_, h⟩ | ⟨h, _⟩⟩
    · exact NonemptyCompacts.singleton_inj.mp (Sum.inl.inj h)
    · cases h
    · cases h
  let f : C(I, HSpace) := ⟨e ∘ i, e.continuous.comp hi_cont⟩
  let a : HSpace := e (q (Sum.inl ⊤))
  let b : HSpace := e (q (Sum.inr ⊤))
  have hf_inj : Function.Injective f := e.injective.comp hi_inj
  have ha_not : a ∉ Set.range f := by
    rintro ⟨x, hx⟩
    have hq := e.injective hx
    rcases eqRel_of_quot_eq hq with h | ⟨t, ⟨_, h⟩ | ⟨h, _⟩⟩
    · exact not_singleton_top x (Sum.inl.inj h).symm
    · cases h
    · cases h
  have hb_not : b ∉ Set.range f := by
    rintro ⟨x, hx⟩
    have hq := e.injective hx
    rcases eqRel_of_quot_eq hq with h | ⟨t, ⟨_, h⟩ | ⟨h, _⟩⟩
    · cases h
    · exact not_singleton_top t (Sum.inr.inj h)
    · cases h
  -- Open separation of (range f)ᶜ
  let Sing : Set HSpace := Set.range (fun x : I => ({x} : HSpace))
  have hSing_closed : IsClosed Sing := (isCompact_range continuous_singleton_I).isClosed
  let Uq : Set (AttachedHyperspace I id) := {z | ∃ K : HSpace, K ∉ Sing ∧ z = q (Sum.inl K)}
  let Vq : Set (AttachedHyperspace I id) := {z | ∃ K : HSpace, K ∉ Sing ∧ z = q (Sum.inr K)}
  have hUq_open : IsOpen Uq := by
    rw [isOpen_coinduced, isOpen_sum_iff]
    constructor
    · have : Sum.inl ⁻¹' (q ⁻¹' Uq) = Singᶜ := by
        ext K
        simp only [Set.mem_preimage, Set.mem_compl_iff, Uq, Set.mem_setOf_eq]
        constructor
        · rintro ⟨K', hK', heq⟩
          rcases eqRel_of_quot_eq heq with h | ⟨t, ⟨_, h⟩ | ⟨h, _⟩⟩
          · exact Sum.inl.inj h ▸ hK'
          · cases h
          · cases h
        · intro hK; exact ⟨K, hK, rfl⟩
      rw [this]; exact hSing_closed.isOpen_compl
    · have : Sum.inr ⁻¹' (q ⁻¹' Uq) = ∅ := by
        ext K
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Uq, Set.mem_setOf_eq]
        rintro ⟨K', hK', heq⟩
        rcases eqRel_of_quot_eq heq with h | ⟨t, ⟨h, _⟩ | ⟨_, h⟩⟩
        · cases h
        · cases h
        · exact hK' ⟨t, (Sum.inl.inj h).symm⟩
      rw [this]; exact isOpen_empty
  have hVq_open : IsOpen Vq := by
    rw [isOpen_coinduced, isOpen_sum_iff]
    constructor
    · have : Sum.inl ⁻¹' (q ⁻¹' Vq) = ∅ := by
        ext K
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Vq, Set.mem_setOf_eq]
        rintro ⟨K', hK', heq⟩
        rcases eqRel_of_quot_eq heq with h | ⟨t, ⟨_, h⟩ | ⟨h, _⟩⟩
        · cases h
        · exact hK' ⟨t, (Sum.inr.inj h).symm⟩
        · cases h
      rw [this]; exact isOpen_empty
    · have : Sum.inr ⁻¹' (q ⁻¹' Vq) = Singᶜ := by
        ext K
        simp only [Set.mem_preimage, Set.mem_compl_iff, Vq, Set.mem_setOf_eq]
        constructor
        · rintro ⟨K', hK', heq⟩
          rcases eqRel_of_quot_eq heq with h | ⟨t, ⟨h, _⟩ | ⟨_, h⟩⟩
          · exact Sum.inr.inj h ▸ hK'
          · cases h
          · cases h
        · intro hK; exact ⟨K, hK, rfl⟩
      rw [this]; exact hSing_closed.isOpen_compl
  refine ⟨f, a, b, hf_inj, ha_not, hb_not, ?_⟩
  rintro ⟨γ, hγ⟩
  let A : Set I := γ ⁻¹' (e '' Uq)
  let B : Set I := γ ⁻¹' (e '' Vq)
  have hA_open : IsOpen A := (e.isOpenMap Uq hUq_open).preimage γ.continuous
  have hB_open : IsOpen B := (e.isOpenMap Vq hVq_open).preimage γ.continuous
  have hcov : Set.univ ⊆ A ∪ B := by
    intro t _
    have hmem : γ t ∉ Set.range f := hγ t
    obtain ⟨w, hw⟩ := Quot.exists_rep (e.symm (γ t))
    rcases w with K | K
    · left
      change γ t ∈ e '' Uq
      refine ⟨q (Sum.inl K), ⟨K, ?_, rfl⟩, (congrArg e hw).trans (e.apply_symm_apply _)⟩
      rintro ⟨x, rfl⟩
      exact hmem ⟨x, (congrArg e hw).trans (e.apply_symm_apply _)⟩
    · right
      change γ t ∈ e '' Vq
      refine ⟨q (Sum.inr K), ⟨K, ?_, rfl⟩, (congrArg e hw).trans (e.apply_symm_apply _)⟩
      rintro ⟨x, rfl⟩
      have hrel : q (Sum.inl {x}) = q (Sum.inr {x}) := Quot.sound ⟨x, rfl, rfl⟩
      exact hmem ⟨x, by
        change e (q (Sum.inl {x})) = γ t
        rw [hrel]
        exact (congrArg e hw).trans (e.apply_symm_apply _)⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro t htA htB
    obtain ⟨z₁, ⟨K₁, hK₁, rfl⟩, hz₁⟩ := htA
    obtain ⟨z₂, ⟨K₂, hK₂, rfl⟩, hz₂⟩ := htB
    have hq := e.injective (hz₁.trans hz₂.symm)
    rcases eqRel_of_quot_eq hq with h | ⟨x, ⟨h, _⟩ | ⟨h, _⟩⟩
    · cases h
    · exact hK₁ ⟨x, (Sum.inl.inj h).symm⟩
    · cases h
  have hAne : A.Nonempty := ⟨0, by
    change γ 0 ∈ e '' Uq
    rw [γ.source]
    refine ⟨q (Sum.inl ⊤), ⟨⊤, ?_, rfl⟩, rfl⟩
    rintro ⟨x, hx⟩; exact not_singleton_top x hx.symm⟩
  have hBne : B.Nonempty := ⟨1, by
    change γ 1 ∈ e '' Vq
    rw [γ.target]
    refine ⟨q (Sum.inr ⊤), ⟨⊤, ?_, rfl⟩, rfl⟩
    rintro ⟨x, hx⟩; exact not_singleton_top x hx.symm⟩
  have hconn := isPreconnected_univ (α := I) A B hA_open hB_open hcov
    (by simpa using hAne) (by simpa using hBne)
  obtain ⟨t, _, htA, htB⟩ := hconn
  exact hdisj.le_bot ⟨htA, htB⟩

private lemma no_separating_arc (f : C(I, HSpace)) (a b : HSpace)
    (hf_inj : Function.Injective f) (ha : a ∉ Set.range f) (hb : b ∉ Set.range f) :
    JoinedIn (Set.range f)ᶜ a b := by
  by_contra hsep
  let subSet (l r : I) : Set HSpace := f '' Set.Icc l r
  have hstep : ∀ l r : I, l ≤ r → ¬ JoinedIn (subSet l r)ᶜ a b →
      let m : I := ⟨((l : ℝ) + (r : ℝ)) / 2, by linarith [l.2.1, r.2.1], by linarith [l.2.2, r.2.2]⟩
      ¬ JoinedIn (subSet l m)ᶜ a b ∨ ¬ JoinedIn (subSet m r)ᶜ a b := by
    intro l r hlr hnot m
    by_contra hboth
    push_neg at hboth
    obtain ⟨hj₀, hj₁⟩ := hboth
    apply hnot
    have hF₀ : IsClosed (subSet l m) := (isCompact_Icc.image f.continuous).isClosed
    have hF₁ : IsClosed (subSet m r) := (isCompact_Icc.image f.continuous).isClosed
    have hunion : subSet l m ∪ subSet m r = subSet l r := by
      rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc]
      · exact Subtype.mk_le_mk.mpr (by linarith [Subtype.coe_le_coe.mpr hlr])
      · exact Subtype.mk_le_mk.mpr (by linarith [Subtype.coe_le_coe.mpr hlr])
    have hinter : subSet l m ∩ subSet m r = {f m} := by
      ext y
      simp only [subSet, Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨x₁, ⟨_, hx₁m⟩, rfl⟩, ⟨x₂, ⟨hmx₂, _⟩, heq⟩⟩
        have h12 : x₁ = x₂ := hf_inj heq.symm
        subst h12
        have hxm : x₁ = m := le_antisymm hx₁m hmx₂
        rw [hxm]
      · rintro rfl
        have hlm : l ≤ m := Subtype.mk_le_mk.mpr (by linarith [Subtype.coe_le_coe.mpr hlr])
        have hmr : m ≤ r := Subtype.mk_le_mk.mpr (by linarith [Subtype.coe_le_coe.mpr hlr])
        exact ⟨⟨m, ⟨hlm, le_rfl⟩, rfl⟩, ⟨m, ⟨le_rfl, hmr⟩, rfl⟩⟩
    have hcov : ({f m}ᶜ : Set HSpace) ⊆ (subSet l m)ᶜ ∪ (subSet m r)ᶜ := by
      rw [← Set.compl_inter, hinter]
    rw [← hunion, Set.compl_union]
    exact joinedIn_inter_of_compl_singleton hF₀.isOpen_compl hF₁.isOpen_compl hcov
      ⟨fun h => ha (Set.image_subset_range _ _ h), fun h => ha (Set.image_subset_range _ _ h)⟩
      ⟨fun h => hb (Set.image_subset_range _ _ h), fun h => hb (Set.image_subset_range _ _ h)⟩
      (fun h => ha ⟨m, h.symm⟩) (fun h => hb ⟨m, h.symm⟩) hj₀ hj₁
  -- Construct bisection sequence
  have hseq : ∃ seq : ℕ → I × I,
      seq 0 = (0, 1) ∧
      (∀ n, (seq n).1 ≤ (seq n).2) ∧
      (∀ n, ((seq n).2 : ℝ) - ((seq n).1 : ℝ) = (1 / 2 : ℝ) ^ n) ∧
      (∀ n, (seq n).1 ≤ (seq (n + 1)).1 ∧ (seq (n + 1)).2 ≤ (seq n).2) ∧
      (∀ n, ¬ JoinedIn (subSet (seq n).1 (seq n).2)ᶜ a b) := by
    classical
    let next : {p : I × I // p.1 ≤ p.2 ∧ ¬ JoinedIn (subSet p.1 p.2)ᶜ a b} →
        {p : I × I // p.1 ≤ p.2 ∧ ¬ JoinedIn (subSet p.1 p.2)ᶜ a b} := fun ⟨⟨l, r⟩, hlr, hnot⟩ =>
      let m : I := ⟨((l : ℝ) + (r : ℝ)) / 2, by linarith [l.2.1, r.2.1], by linarith [l.2.2, r.2.2]⟩
      if h : ¬ JoinedIn (subSet l m)ᶜ a b then
        ⟨(l, m), Subtype.mk_le_mk.mpr (by linarith [Subtype.coe_le_coe.mpr hlr]), h⟩
      else
        ⟨(m, r), Subtype.mk_le_mk.mpr (by linarith [Subtype.coe_le_coe.mpr hlr]),
          (hstep l r hlr hnot).resolve_left h⟩
    have hinit : ¬ JoinedIn (subSet 0 1)ᶜ a b := by
      have : subSet 0 1 = Set.range f := by
        ext y
        simp only [subSet, Set.mem_image, Set.mem_Icc, Set.mem_range]
        exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, ⟨x.2.1, x.2.2⟩, h⟩⟩
      rwa [this]
    let recSeq : ℕ → {p : I × I // p.1 ≤ p.2 ∧ ¬ JoinedIn (subSet p.1 p.2)ᶜ a b} :=
      fun n => Nat.rec ⟨(0, 1), by norm_num, hinit⟩ (fun _ cur => next cur) n
    refine ⟨fun n => (recSeq n).1, rfl, fun n => (recSeq n).2.1, ?_, ?_, fun n => (recSeq n).2.2⟩
    · intro n
      induction n with
      | zero => simp [recSeq]
      | succ k ih =>
        change ((next (recSeq k)).1.2 : ℝ) - ((next (recSeq k)).1.1 : ℝ) = (1 / 2 : ℝ) ^ (k + 1)
        rcases hrc : recSeq k with ⟨⟨l, r⟩, hlr, hnot⟩
        dsimp only at ih
        rw [hrc] at ih
        dsimp only at ih
        dsimp [next]
        rw [pow_succ]
        split_ifs <;> dsimp <;> linarith
    · intro n
      change (recSeq n).1.1 ≤ (next (recSeq n)).1.1 ∧ (next (recSeq n)).1.2 ≤ (recSeq n).1.2
      rcases hrc : recSeq n with ⟨⟨l, r⟩, hlr, hnot⟩
      dsimp [next]
      split_ifs
      · exact ⟨Subtype.mk_le_mk.mpr (by linarith [Subtype.coe_le_coe.mpr hlr]), le_rfl⟩
      · exact ⟨le_rfl, Subtype.mk_le_mk.mpr (by linarith [Subtype.coe_le_coe.mpr hlr])⟩
  obtain ⟨seq, hseq0, hle, hlen, hnest, hnot⟩ := hseq
  have hl_mono : Monotone (fun n => ((seq n).1 : ℝ)) :=
    monotone_nat_of_le_succ (fun n => Subtype.coe_le_coe.mpr (hnest n).1)
  have hr_anti : Antitone (fun n => ((seq n).2 : ℝ)) :=
    antitone_nat_of_succ_le (fun n => Subtype.coe_le_coe.mpr (hnest n).2)
  let tstarR : ℝ := ⨆ n, ((seq n).1 : ℝ)
  have htstar_bdd : BddAbove (Set.range (fun n => ((seq n).1 : ℝ))) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (seq n).1.2.2⟩
  have hl_le_tstar : ∀ n, ((seq n).1 : ℝ) ≤ tstarR := fun n => le_ciSup htstar_bdd n
  have htstar_le_r : ∀ n, tstarR ≤ ((seq n).2 : ℝ) := by
    intro n
    refine ciSup_le (fun m => ?_)
    by_cases hmn : m ≤ n
    · exact le_trans (hl_mono hmn) (Subtype.coe_le_coe.mpr (hle n))
    · exact le_trans (Subtype.coe_le_coe.mpr (hle m)) (hr_anti (le_of_not_ge hmn))
  let tstar : I := ⟨tstarR, le_trans (seq 0).1.2.1 (hl_le_tstar 0),
    le_trans (htstar_le_r 0) (seq 0).2.2.2⟩
  let pstar : HSpace := f tstar
  have ha_ne : a ≠ pstar := fun h => ha ⟨tstar, h.symm⟩
  have hb_ne : b ≠ pstar := fun h => hb ⟨tstar, h.symm⟩
  obtain ⟨γ, hγ⟩ := joinedIn_compl_singleton pstar ha_ne hb_ne
  let C : Set HSpace := Set.range γ
  have hC_closed : IsClosed C := (isCompact_range γ.continuous).isClosed
  have htstar_not : tstar ∉ f ⁻¹' C := by
    rintro ⟨s, hs⟩
    exact hγ s hs
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hC_closed.preimage f.continuous).isOpen_compl tstar htstar_not
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  apply hnot n
  refine ⟨γ, fun s => ?_⟩
  rintro ⟨x, ⟨hx1, hx2⟩, hfx⟩
  have hdist : dist x tstar < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : ((seq n).1 : ℝ) ≤ (x : ℝ) := hx1
    have h2 : (x : ℝ) ≤ ((seq n).2 : ℝ) := hx2
    have h3 := hl_le_tstar n
    have h4 := htstar_le_r n
    have h5 := hlen n
    constructor <;> linarith
  exact hball hdist ⟨s, hfx.symm⟩

end Bisection

end OMA.P_mo_157802

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157802.main) := by
  rintro ⟨e⟩
  obtain ⟨f, a, b, hf_inj, ha, hb, hsep⟩ := OMA.P_mo_157802.exists_separating_arc_of_homeo e
  exact hsep (OMA.P_mo_157802.no_separating_arc f a b hf_inj ha hb)
