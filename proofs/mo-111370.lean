import OMAStatements.S_mo_111370
import Mathlib.SetTheory.Cardinal.Order

open OMA.S_mo_111370

namespace OMA.P_mo_111370

theorem sum_lin {U : Type} (d1 d2 : U → Prop) (l1 l2 : U → U → Prop)
    (h1 : StrictLinearOrderOn d1 l1) (h2 : StrictLinearOrderOn d2 l2)
    (disj : ∀ u, d1 u → ¬ d2 u) :
    StrictLinearOrderOn (fun u => d1 u ∨ d2 u)
      (fun a b => (d1 a ∧ d1 b ∧ l1 a b) ∨ (d1 a ∧ d2 b) ∨ (d2 a ∧ d2 b ∧ l2 a b)) := by
  obtain ⟨i1, t1, k1⟩ := h1
  obtain ⟨i2, t2, k2⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · intro x _ h
    rcases h with ⟨a, _, l⟩ | ⟨a, b⟩ | ⟨a, _, l⟩
    · exact i1 x a l
    · exact disj x a b
    · exact i2 x a l
  · intro x y z _ _ _ hxy hyz
    rcases hxy with ⟨a1, b1, l⟩ | ⟨a1, b2⟩ | ⟨a2, b2, l⟩ <;>
      rcases hyz with ⟨c1, e1, l'⟩ | ⟨c1, e2⟩ | ⟨c2, e2, l'⟩
    · exact Or.inl ⟨a1, e1, t1 x y z a1 b1 e1 l l'⟩
    · exact Or.inr (Or.inl ⟨a1, e2⟩)
    · exact absurd c2 (disj y b1)
    · exact absurd b2 (disj y c1)
    · exact absurd b2 (disj y c1)
    · exact Or.inr (Or.inl ⟨a1, e2⟩)
    · exact absurd b2 (disj y c1)
    · exact absurd b2 (disj y c1)
    · exact Or.inr (Or.inr ⟨a2, e2, t2 x y z a2 b2 e2 l l'⟩)
  · intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rcases k1 x y hx hy with h | h | h
      · exact Or.inl (Or.inl ⟨hx, hy, h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, h⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨hx, hy⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, hx⟩)))
    · rcases k2 x y hx hy with h | h | h
      · exact Or.inl (Or.inr (Or.inr ⟨hx, hy, h⟩))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hy, hx, h⟩)))

theorem sum_ext {U : Type} (d1 d2 : U → Prop) (l1 l2 : U → U → Prop)
    (disj : ∀ u, d1 u → ¬ d2 u) (x y : U) (hx : d1 x) (hy : d1 y) :
    ((d1 x ∧ d1 y ∧ l1 x y) ∨ (d1 x ∧ d2 y) ∨ (d2 x ∧ d2 y ∧ l2 x y)) ↔ l1 x y := by
  constructor
  · rintro (⟨_, _, l⟩ | ⟨_, b⟩ | ⟨a, _, _⟩)
    · exact l
    · exact absurd b (disj y hy)
    · exact absurd a (disj x hx)
  · intro l
    exact Or.inl ⟨hx, hy, l⟩

theorem tree_irrefl {A : Type} (ltA : A → A → Prop) (h : GlobalLinearOrder A ltA)
    (x : HFTree A) : ¬ treeLt ltA x x :=
  HFTree.rec (motive_1 := fun x => ¬ treeLt ltA x x) (motive_2 := fun xs => ¬ listLt ltA xs xs)
    (fun a => h.1 a trivial)
    (fun _ ih => ih)
    (fun h => h)
    (fun _ _ ihx ihxs => by
      rintro (h1 | ⟨_, h2⟩)
      · exact ihx h1
      · exact ihxs h2) x

theorem tree_tri {A : Type} (ltA : A → A → Prop) (h : GlobalLinearOrder A ltA)
    (x : HFTree A) : ∀ y, treeLt ltA x y ∨ x = y ∨ treeLt ltA y x :=
  HFTree.rec (motive_1 := fun x => ∀ y, treeLt ltA x y ∨ x = y ∨ treeLt ltA y x)
    (motive_2 := fun xs => ∀ ys, listLt ltA xs ys ∨ xs = ys ∨ listLt ltA ys xs)
    (fun a y => by
      cases y with
      | atom b =>
        rcases h.2.2 a b trivial trivial with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl (by rw [h']))
        · exact Or.inr (Or.inr h')
      | node ys => exact Or.inl trivial)
    (fun xs ih y => by
      cases y with
      | atom b => exact Or.inr (Or.inr trivial)
      | node ys =>
        rcases ih ys with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl (by rw [h']))
        · exact Or.inr (Or.inr h'))
    (fun ys => by
      cases ys with
      | nil => exact Or.inr (Or.inl rfl)
      | cons y ys => exact Or.inl trivial)
    (fun x xs ihx ihxs ys => by
      cases ys with
      | nil => exact Or.inr (Or.inr trivial)
      | cons y ys =>
        rcases ihx y with h' | h' | h'
        · exact Or.inl (Or.inl h')
        · subst h'
          rcases ihxs ys with h'' | h'' | h''
          · exact Or.inl (Or.inr ⟨rfl, h''⟩)
          · exact Or.inr (Or.inl (by rw [h'']))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, h''⟩))
        · exact Or.inr (Or.inr (Or.inl h'))) x

theorem tree_trans {A : Type} (ltA : A → A → Prop) (h : GlobalLinearOrder A ltA)
    (x : HFTree A) : ∀ y z, treeLt ltA x y → treeLt ltA y z → treeLt ltA x z :=
  HFTree.rec (motive_1 := fun x => ∀ y z, treeLt ltA x y → treeLt ltA y z → treeLt ltA x z)
    (motive_2 := fun xs => ∀ ys zs, listLt ltA xs ys → listLt ltA ys zs → listLt ltA xs zs)
    (fun a y z hxy hyz => by
      cases y with
      | atom b =>
        cases z with
        | atom c => exact h.2.1 a b c trivial trivial trivial hxy hyz
        | node zs => exact trivial
      | node ys =>
        cases z with
        | atom c => exact hyz.elim
        | node zs => exact trivial)
    (fun xs ih y z hxy hyz => by
      cases y with
      | atom b => exact hxy.elim
      | node ys =>
        cases z with
        | atom c => exact hyz.elim
        | node zs => exact ih ys zs hxy hyz)
    (fun ys zs hxy hyz => by
      cases ys with
      | nil => exact hxy.elim
      | cons y ys =>
        cases zs with
        | nil => exact hyz.elim
        | cons z zs => exact trivial)
    (fun x xs ihx ihxs ys zs hxy hyz => by
      cases ys with
      | nil => exact hxy.elim
      | cons y ys =>
        cases zs with
        | nil => exact hyz.elim
        | cons z zs =>
          rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyz with h2 | ⟨e2, h2⟩
          · exact Or.inl (ihx y z h1 h2)
          · subst e2; exact Or.inl h1
          · subst e1; exact Or.inl h2
          · subst e1; subst e2; exact Or.inr ⟨rfl, ihxs ys zs h1 h2⟩) x

theorem tree_lin {A : Type} (ltA : A → A → Prop) (h : GlobalLinearOrder A ltA) :
    GlobalLinearOrder (HFTree A) (treeLt ltA) :=
  ⟨fun x _ => tree_irrefl ltA h x,
   fun x y z _ _ _ => tree_trans ltA h x y z,
   fun x y _ _ => tree_tri ltA h x y⟩

theorem act_atom {A : Type} {ltA : A → A → Prop} (π : OrderAut A ltA) (a : A) :
    actTree π (HFTree.atom a) = HFTree.atom (π.toFun a) := by
  rw [actTree]

theorem act_node {A : Type} {ltA : A → A → Prop} (π : OrderAut A ltA) (xs : List (HFTree A)) :
    actTree π (HFTree.node xs) = HFTree.node (xs.map (actTree π)) := by
  rw [actTree]

theorem tree_sym {A : Type} (ltA : A → A → Prop) (π : OrderAut A ltA)
    (x : HFTree A) : ∀ y, treeLt ltA x y → treeLt ltA (actTree π x) (actTree π y) :=
  HFTree.rec (motive_1 := fun x => ∀ y, treeLt ltA x y → treeLt ltA (actTree π x) (actTree π y))
    (motive_2 := fun xs => ∀ ys, listLt ltA xs ys →
      listLt ltA (xs.map (actTree π)) (ys.map (actTree π)))
    (fun a y hxy => by
      cases y with
      | atom b => rw [act_atom, act_atom]; exact (π.map_lt a b).1 hxy
      | node ys => rw [act_atom, act_node]; exact trivial)
    (fun xs ih y hxy => by
      cases y with
      | atom b => exact hxy.elim
      | node ys => rw [act_node, act_node]; exact ih ys hxy)
    (fun ys hxy => by
      cases ys with
      | nil => exact hxy.elim
      | cons y ys => exact trivial)
    (fun x xs ihx ihxs ys hxy => by
      cases ys with
      | nil => exact hxy.elim
      | cons y ys =>
        rcases hxy with h1 | ⟨e1, h1⟩
        · exact Or.inl (ihx y h1)
        · subst e1; exact Or.inr ⟨rfl, ihxs ys h1⟩) x

def invAut {A : Type} {ltA : A → A → Prop} (π : OrderAut A ltA) : OrderAut A ltA where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv
  map_lt := fun a b => by
    have h := π.map_lt (π.invFun a) (π.invFun b)
    rw [π.right_inv, π.right_inv] at h
    exact h.symm

theorem desc {α : Type} (wo : α → α → Prop) (σ : α → α)
    (hs : ∀ x y, wo x y → wo (σ x) (σ y)) (a : α) (ha : wo (σ a) a)
    (wf : WellFounded wo) : False := by
  have hn : ∀ n : Nat, wo (σ^[n+1] a) (σ^[n] a) := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      have key : ∀ m, σ^[m+1] a = σ (σ^[m] a) := fun m => Function.iterate_succ_apply' σ m a
      have := hs _ _ ih
      rwa [← key (n+1), ← key n] at this
  obtain ⟨m, ⟨n, rfl⟩, hmin⟩ := wf.has_min (Set.range (fun n => σ^[n] a)) ⟨a, 0, rfl⟩
  exact hmin _ ⟨n+1, rfl⟩ (hn n)

theorem no_wo {A : Type} (ltA : A → A → Prop) (E : List A) (π : OrderAut A ltA)
    (hE : FixesList π E) (x₀ : A) (hx : π.toFun x₀ ≠ x₀)
    (wo : HFTree A → HFTree A → Prop) (hsym : IsSymTreeRel ltA E wo) :
    ¬ GlobalWellOrder (HFTree A) wo := by
  rintro ⟨⟨_, _, tri⟩, wf⟩
  have hE' : FixesList (invAut π) E := by
    intro e he
    have := π.left_inv e
    rw [hE e he] at this
    exact this
  rcases tri (HFTree.atom x₀) (HFTree.atom (π.toFun x₀)) trivial trivial with h | h | h
  · have h2 := hsym (invAut π) hE' _ _ h
    have e2 : actTree (invAut π) (HFTree.atom (π.toFun x₀)) = HFTree.atom x₀ := by
      rw [act_atom]
      show HFTree.atom (π.invFun (π.toFun x₀)) = HFTree.atom x₀
      rw [π.left_inv]
    rw [e2] at h2
    exact desc wo (actTree (invAut π)) (hsym (invAut π) hE') _ h2 wf
  · exact hx (HFTree.atom.inj h).symm
  · exact desc wo (actTree π) (hsym π hE) (HFTree.atom x₀) (by rw [act_atom]; exact h) wf

def shiftAut (c : Int) : OrderAut (Int × Int) lexLt where
  toFun := fun p => if p.1 = c then (p.1, p.2 + 1) else p
  invFun := fun p => if p.1 = c then (p.1, p.2 - 1) else p
  left_inv := fun p => by
    rcases p with ⟨a, b⟩
    by_cases h : a = c <;> simp [h]
  right_inv := fun p => by
    rcases p with ⟨a, b⟩
    by_cases h : a = c <;> simp [h]
  map_lt := fun a b => by
    unfold lexLt
    by_cases ha : a.1 = c <;> by_cases hb : b.1 = c <;> simp [ha, hb] <;> omega

theorem lex_lin : GlobalLinearOrder (Int × Int) lexLt := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _ h
    unfold lexLt at h
    omega
  · intro x y z _ _ _ h1 h2
    unfold lexLt at *
    omega
  · intro x y _ _
    unfold lexLt
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    simp only [Prod.mk.injEq]
    omega

theorem exists_big (E : List (Int × Int)) : ∃ c : Int, ∀ e ∈ E, e.1 < c := by
  induction E with
  | nil => exact ⟨0, fun e he => absurd he (List.not_mem_nil)⟩
  | cons x xs ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨max c (x.1 + 1), ?_⟩
    intro e he
    rcases List.mem_cons.1 he with h | h
    · subst h; omega
    · have := hc e h; omega

end OMA.P_mo_111370

open OMA.P_mo_111370 in
theorem OMA.solution : type_of% @OMA.S_mo_111370.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U rank
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p
      exact ⟨fun x h => h, fun x y _ _ => Iff.rfl⟩
    · intro p q r hpq hqr
      refine ⟨fun x h => hpq.1 x (hqr.1 x h), fun x y hx hy => ?_⟩
      rw [hpq.2 x y (hqr.1 x hx) (hqr.1 y hy), hqr.2 x y hx hy]
    · intro I c B hchain hB
      let p : LinOrdCond U rank :=
        { dom := fun x => ∃ i, (c i).dom x
          lt := fun x y => ∃ i, (c i).dom x ∧ (c i).dom y ∧ (c i).lt x y
          bound := B
          dom_bounded := by
            rintro x ⟨i, hi⟩
            exact Nat.lt_of_lt_of_le ((c i).dom_bounded x hi) (hB i)
          isLin := by
            refine ⟨?_, ?_, ?_⟩
            · rintro x _ ⟨i, hx, _, l⟩
              exact (c i).isLin.1 x hx l
            · rintro x y z _ _ _ ⟨i, hx, hy, l⟩ ⟨j, hy', hz, l'⟩
              rcases hchain i j with e | e
              · refine ⟨i, hx, e.1 z hz, ?_⟩
                exact (c i).isLin.2.1 x y z hx hy (e.1 z hz) l
                  ((e.2 y z hy' hz).2 l')
              · refine ⟨j, e.1 x hx, hz, ?_⟩
                exact (c j).isLin.2.1 x y z (e.1 x hx) hy' hz
                  ((e.2 x y hx hy).2 l) l'
            · rintro x y ⟨i, hx⟩ ⟨j, hy⟩
              rcases hchain i j with e | e
              · rcases (c i).isLin.2.2 x y hx (e.1 y hy) with h | h | h
                · exact Or.inl ⟨i, hx, e.1 y hy, h⟩
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨i, e.1 y hy, hx, h⟩)
              · rcases (c j).isLin.2.2 x y (e.1 x hx) hy with h | h | h
                · exact Or.inl ⟨j, e.1 x hx, hy, h⟩
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨j, hy, e.1 x hx, h⟩) }
      refine ⟨p, fun i => ⟨fun x hx => ⟨i, hx⟩, fun x y hx hy => ?_⟩⟩
      constructor
      · rintro ⟨j, hx', hy', l⟩
        rcases hchain i j with e | e
        · exact (e.2 x y hx' hy').2 l
        · exact (e.2 x y hx hy).1 l
      · intro l
        exact ⟨i, hx, hy, l⟩
    · intro p x hx
      have disj : ∀ u, p.dom u → ¬ (u = x) := fun u hu e => hx (e ▸ hu)
      have h2 : StrictLinearOrderOn (fun u : U => u = x) (fun _ _ => False) :=
        ⟨fun _ _ h => h, fun _ _ _ _ _ _ h _ => h, fun a b ha hb => Or.inr (Or.inl (ha.trans hb.symm))⟩
      let q : LinOrdCond U rank :=
        { dom := fun u => p.dom u ∨ u = x
          lt := fun a b => (p.dom a ∧ p.dom b ∧ p.lt a b) ∨ (p.dom a ∧ b = x) ∨
            (a = x ∧ b = x ∧ False)
          bound := p.bound + rank x + 1
          dom_bounded := by
            rintro u (hu | rfl)
            · have := p.dom_bounded u hu; omega
            · omega
          isLin := sum_lin _ _ _ _ p.isLin h2 disj }
      refine ⟨q, ⟨fun u hu => Or.inl hu, fun a b ha hb => sum_ext p.dom (fun u => u = x) p.lt (fun _ _ => False) disj a b ha hb⟩,
        Or.inr rfl, fun y hy => Or.inr (Or.inl ⟨hy, rfl⟩)⟩
    · intro p r ltR hr hR
      have disj : ∀ u, p.dom u → ¬ (rank u = r) := by
        intro u hu e
        have := p.dom_bounded u hu
        omega
      let q : LinOrdCond U rank :=
        { dom := fun u => p.dom u ∨ rank u = r
          lt := fun a b => (p.dom a ∧ p.dom b ∧ p.lt a b) ∨ (p.dom a ∧ rank b = r) ∨
            (rank a = r ∧ rank b = r ∧ ltR a b)
          bound := p.bound + r + 1
          dom_bounded := by
            rintro u (hu | hu)
            · have := p.dom_bounded u hu; omega
            · omega
          isLin := sum_lin _ _ _ _ p.isLin hR.1 disj }
      have key : ∀ a b, rank a = r → rank b = r → (q.lt a b ↔ ltR a b) := by
        intro a b ha hb
        constructor
        · rintro (⟨a1, _, _⟩ | ⟨a1, _⟩ | ⟨_, _, l⟩)
          · exact absurd ha (disj a a1)
          · exact absurd ha (disj a a1)
          · exact l
        · intro l
          exact Or.inr (Or.inr ⟨ha, hb, l⟩)
      refine ⟨q, ⟨fun u hu => Or.inl hu, fun a b ha hb => sum_ext p.dom (fun u => rank u = r) p.lt ltR disj a b ha hb⟩,
        fun u hu => Or.inr hu, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro x hx h
        exact hR.1.1 x hx ((key x x hx hx).1 h)
      · intro x y z hx hy hz h1 h2
        exact (key x z hx hz).2 (hR.1.2.1 x y z hx hy hz ((key x y hx hy).1 h1)
          ((key y z hy hz).1 h2))
      · intro x y hx hy
        rcases hR.1.2.2 x y hx hy with h | h | h
        · exact Or.inl ((key x y hx hy).2 h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ((key y x hy hx).2 h))
      · refine Subrelation.wf ?_ hR.2
        rintro a b ⟨ha, hb, l⟩
        exact ⟨ha, hb, (key a b ha hb).1 l⟩
  · intro U _ _ _ _ _ _ _ _
    obtain ⟨inst, hwf⟩ := exists_wellFoundedLT U
    exact ⟨(· < ·), ⟨fun x _ => lt_irrefl x, fun _ _ _ _ _ _ => lt_trans,
      fun x y _ _ => lt_trichotomy x y⟩, hwf.wf⟩
  · intro A ltA hA
    refine ⟨⟨tree_lin ltA hA, fun π _ x y => tree_sym ltA π x y⟩, ?_⟩
    intro hyp E wo hsym
    obtain ⟨S, x₀, π, hS, hE, hmove⟩ := hyp E
    exact no_wo ltA E π hE x₀ (hmove x₀ hS).2.2 wo hsym
  · refine ⟨lex_lin, tree_lin lexLt lex_lin, fun π _ x y => tree_sym lexLt π x y, ?_⟩
    intro E wo hsym
    obtain ⟨c, hc⟩ := exists_big E
    refine no_wo lexLt E (shiftAut c) ?_ (c, 0) ?_ wo hsym
    · intro e he
      have := hc e he
      show (if e.1 = c then (e.1, e.2 + 1) else e) = e
      rw [if_neg (by omega)]
    · show (if (c, (0:Int)).1 = c then ((c, (0:Int)).1, (c, (0:Int)).2 + 1) else (c, 0)) ≠ (c, 0)
      simp
