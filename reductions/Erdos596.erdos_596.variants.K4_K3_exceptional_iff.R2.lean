import FormalConjectures.ErdosProblems.«596»

/-!
# Countable domination and the exceptional pair of cliques
Credit: @bigdegenenergy. We prove the dominated case by coloring edges with
sums of class indices. The finite Ramsey half is proved independently by a
partite construction using Hales–Jewett.
-/
namespace OMA.R_Erdos596_erdos_596_variants_K4_K3_exceptional_iff_R2
open SimpleGraph

/-- Countably dominated graphs, including graphs with uncountably many vertices. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), (completeGraph (Fin 4)).Free G →
    (∃ D : Set V, D.Countable ∧ ∀ x, ∃ y ∈ D, x = y ∨ G.Adj y x) →
    ∃ d : ℕ → SimpleGraph V, G.IsEdgeColouring d ∧ ∀ i, (completeGraph (Fin 3)).Free (d i)

/-- The remaining graphs have no countable dominating set. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), (completeGraph (Fin 4)).Free G →
    (¬ ∃ D : Set V, D.Countable ∧ ∀ x, ∃ y ∈ D, x = y ∨ G.Adj y x) →
    ∃ d : ℕ → SimpleGraph V, G.IsEdgeColouring d ∧ ∀ i, (completeGraph (Fin 3)).Free (d i)

lemma contains_of_pairwise {V : Type} {G : SimpleGraph V} {n : ℕ} (f : Fin n → V)
    (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : (completeGraph (Fin n)).IsContained G := by
  have hi : Function.Injective f := fun i j he => by
    by_contra h
    exact (hf i j h).ne he
  exact ⟨⟨⟨f, fun {i j} h => hf i j h⟩, hi⟩⟩

lemma triangle {V : Type} {G : SimpleGraph V} {x y z : V}
    (h : G.Adj x y) (k : G.Adj x z) (l : G.Adj y z) :
    (completeGraph (Fin 3)).IsContained G := by
  apply contains_of_pairwise ![x,y,z]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h | exact k | exact l | exact h.symm | exact k.symm | exact l.symm | exact (hij rfl).elim

/-- No open neighborhood can contain a triangle. -/
lemma noCone {V : Type} {G : SimpleGraph V} (free : (completeGraph (Fin 4)).Free G)
    {x y z w : V} (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (wx : G.Adj w x) (wy : G.Adj w y) (wz : G.Adj w z) : False := by
  apply free
  apply contains_of_pairwise ![w,x,y,z]
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact wx | exact wy | exact wz | exact xy | exact xz | exact yz
          | exact wx.symm | exact wy.symm | exact wz.symm | exact xy.symm | exact xz.symm | exact yz.symm

/-- Equal edge sums on a triangle force all three vertex labels to coincide. -/
lemma sumEscape {V : Type} (G : SimpleGraph V) (q : V → ℕ)
    (safe : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → q x = q y → q x = q z → False) :
    ∃ d : ℕ → SimpleGraph V, G.IsEdgeColouring d ∧ ∀ i, (completeGraph (Fin 3)).Free (d i) := by
  let d (i : ℕ) : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ q x + q y = i
    symm := ⟨fun x y h => ⟨h.1.symm,(Nat.add_comm _ _).trans h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨d,⟨?_,?_⟩,?_⟩
  · ext x y
    rw [iSup_adj]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩
  · intro i j hij
    rw [disjoint_iff_inf_le]
    intro x y h
    exact (hij (h.1.2.symm.trans h.2.2)).elim
  · rintro i ⟨g⟩
    have edge (a b : Fin 3) (ne : a ≠ b) : G.Adj (g a) (g b) ∧ q (g a) + q (g b) = i :=
      g.toHom.map_adj ne
    obtain ⟨xy,hxy⟩ := edge 0 1 (by decide)
    obtain ⟨xz,hxz⟩ := edge 0 2 (by decide)
    obtain ⟨yz,hyz⟩ := edge 1 2 (by decide)
    exact safe _ _ _ xy xz yz (by omega) (by omega)

/-- Tag each center separately from its open neighborhood. -/
lemma dominatedEscape : H1 := by
  classical
  rintro V G free ⟨D,hD,dom⟩
  letI : Countable D := hD.to_subtype
  have labels (x : V) : ∃ t : D × Bool,
      (t.2 = true ∧ x = t.1.val) ∨ (t.2 = false ∧ G.Adj t.1.val x) := by
    obtain ⟨y,hy,h|h⟩ := dom x
    · exact ⟨(⟨y,hy⟩,true),Or.inl ⟨rfl,h⟩⟩
    · exact ⟨(⟨y,hy⟩,false),Or.inr ⟨rfl,h⟩⟩
  choose t ht using labels
  obtain ⟨code,inj⟩ := Countable.exists_injective_nat (D × Bool)
  apply sumEscape G (fun x => code (t x))
  intro x y z xy xz yz ex ey
  have hy := ht y
  have hz := ht z
  rw [← inj ex] at hy
  rw [← inj ey] at hz
  rcases ht x with ⟨hx,h⟩|⟨hx,h⟩
  · rw [hx] at hy
    simp only [Bool.true_eq_false, false_and, or_false, true_and] at hy
    exact xy.ne (h.trans hy.symm)
  · rw [hx] at hy hz
    simp only [Bool.false_eq_true, false_and, false_or, true_and] at hy hz
    exact noCone free xy xz yz h hy hz

/-- A finite palette bound for transitive triangles. Remove the color of a large star. -/
lemma palette (n k : ℕ) : ∃ N : ℕ, ∀ (m : ℕ) (s : Finset (Fin m)), N ≤ s.card →
    ∀ (t : Finset (Fin n)), t.card ≤ k → ∀ c : Fin m → Fin m → Fin n,
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x y ∈ t) →
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z ∧ c x y = c y z := by
  classical
  induction k with
  | zero =>
    refine ⟨2, ?_⟩
    intro m s hs t ht c hc
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hs
    have := Finset.card_pos.mpr (show t.Nonempty from ⟨_, hc x hx y hy hne⟩)
    omega
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨(k+1)*N+2, ?_⟩
    intro m s hs t ht c hc
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have bound : t.card * N < (s.erase x).card := by
      rw [Finset.card_erase_of_mem hx]
      have := Nat.mul_le_mul_right N ht
      omega
    obtain ⟨a,ha,ha'⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := c x) (fun y hy => hc x hx y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm) bound
    by_contra bad
    apply bad
    apply hN m _ ha'.le (t.erase a) (by rw [Finset.card_erase_of_mem ha]; omega) c
    intro y hy z hz hyz
    obtain ⟨hy,hxy⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz,hxz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hyx,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hzx,hz⟩ := Finset.mem_erase.mp hz
    refine Finset.mem_erase.mpr ⟨?_, hc y hy z hz hyz⟩
    intro he
    exact bad ⟨x,y,z,hyx.symm,hzx.symm,hyz,hxy.trans hxz.symm,hxy.trans he.symm⟩

/-- In the partite power, all non-full supports in a clique coincide. -/
lemma common {ι : Type} (s : Fin 4 → Set ι)
    (h : ∀ i j, i ≠ j → (s i).Nonempty ∧ (s i = Set.univ ∨ s j = Set.univ ∨ s i = s j)) :
    ∃ u, ∀ i, u ∈ s i := by
  by_cases e : ∀ i, s i = Set.univ
  · obtain ⟨u,_⟩ := (h 0 1 (by decide)).1
    exact ⟨u,fun i => by rw [e i]; exact Set.mem_univ _⟩
  push Not at e
  obtain ⟨i,hi⟩ := e
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨u,hu⟩ := (h i j hj.symm).1
  refine ⟨u, ?_⟩
  intro k
  by_cases he : i = k
  · exact he ▸ hu
  rcases (h i k he).2 with h'|h'|h'
  · exact (hi h').elim
  · rw [h']; exact Set.mem_univ _
  · rw [← h']; exact hu

/-- One partite step. A variable coordinate carries the old graph; at fixed
coordinates only the two chosen parts are active, carrying a single edge. -/
lemma focusPair {I V : Type} [Finite I] [Finite V] (n : ℕ) (G : SimpleGraph V)
    (p : V → I) (hp : ∀ x y, G.Adj x y → p x ≠ p y)
    (free : (completeGraph (Fin 4)).Free G) (a b : I) (hab : a ≠ b) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (q : W → I),
      (∀ x y, H.Adj x y → q x ≠ q y) ∧ (completeGraph (Fin 4)).Free H ∧
      ∀ c : W → W → Fin n, ∃ (f : V → W) (r : Fin n),
        (∀ x, q (f x) = p x) ∧ (∀ x y, G.Adj x y → H.Adj (f x) (f y)) ∧
        ∀ x y, G.Adj x y → p x = a → p y = b → c (f x) (f y) = r := by
  classical
  let E := {e : V × V // G.Adj e.1 e.2 ∧ p e.1 = a ∧ p e.2 = b}
  obtain ⟨ι,fi,hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension E (Fin n)
  let W := I × Set ι × (ι → V)
  let H : SimpleGraph W := {
    Adj := fun x y => x.1 ≠ y.1 ∧ x.2.1.Nonempty ∧ y.2.1.Nonempty ∧
      (x.2.1 = Set.univ ∨ y.2.1 = Set.univ ∨ x.2.1 = y.2.1) ∧
      ∀ u, u ∈ x.2.1 → u ∈ y.2.1 → G.Adj (x.2.2 u) (y.2.2 u)
    symm := by
      constructor
      intro x y h
      refine ⟨h.1.symm,h.2.2.1,h.2.1,?_,fun u hy hx => (h.2.2.2.2 u hx hy).symm⟩
      rcases h.2.2.2.1 with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    loopless := ⟨fun x h => h.1 rfl⟩ }
  refine ⟨W, inferInstance, H, Prod.fst, fun _ _ h => h.1, ?_, ?_⟩
  · rintro ⟨g⟩
    have hg (i j : Fin 4) (hne : i ≠ j) : H.Adj (g i) (g j) := g.toHom.map_adj hne
    obtain ⟨u,hu⟩ := common (fun i => (g i).2.1) (fun i j h =>
      ⟨(hg i j h).2.1, (hg i j h).2.2.2.1⟩)
    exact free (contains_of_pairwise (fun i => (g i).2.2 u)
      (fun i j h => (hg i j h).2.2.2.2 u (hu i) (hu j)))
  intro c
  let A : (ι → E) → W := fun w => (a, Set.univ, fun u => (w u).val.1)
  let B : (ι → E) → W := fun w => (b, Set.univ, fun u => (w u).val.2)
  obtain ⟨l,r,hr⟩ := hj (fun w => c (A w) (B w))
  let S : Set ι := {u | l.idxFun u = none}
  let T (x : V) := if p x = a ∨ p x = b then (Set.univ : Set ι) else S
  let v (x : V) (u : ι) := match l.idxFun u with
    | none => x
    | some e => if p x = a then e.val.1 else e.val.2
  let f (x : V) : W := (p x, T x, v x)
  have ht (x : V) : (T x).Nonempty := by
    obtain ⟨u,hu⟩ := l.proper
    exact ⟨u,by simp [T,S,hu]⟩
  refine ⟨f,r,fun _ => rfl,?_,?_⟩
  · intro x y h
    refine ⟨hp x y h, ht x, ht y, ?_, ?_⟩
    · change T x = Set.univ ∨ T y = Set.univ ∨ T x = T y
      unfold T
      split_ifs <;> simp
    intro u hx hy
    change G.Adj (v x u) (v y u)
    cases hu : l.idxFun u with
    | none => simpa [v,hu] using h
    | some e =>
      have mem (z : V) (hz : u ∈ T z) : p z = a ∨ p z = b := by
        by_contra hn
        simp [T,hn,S,hu] at hz
      have ne := hp x y h
      rcases mem x hx with hxa|hxb <;> rcases mem y hy with hya|hyb
      · exact (ne (hxa.trans hya.symm)).elim
      · simpa [v,hu,hxa,hyb,hab.symm] using e.property.1
      · simpa [v,hu,hxb,hya,hab.symm] using e.property.1.symm
      · exact (ne (hxb.trans hyb.symm)).elim
  · intro x y h hx hy
    let e : E := ⟨(x,y),h,hx,hy⟩
    have fx : f x = A (l e) := by
      refine Prod.ext hx (Prod.ext (by simp [f,T,hx,A]) ?_)
      funext u
      cases hu : l.idxFun u <;> simp [f,A,v,hu,hx,e]
    have fy : f y = B (l e) := by
      refine Prod.ext hy (Prod.ext (by simp [f,T,hy,B]) ?_)
      funext u
      cases hu : l.idxFun u <;> simp [f,B,v,hu,hy,hab.symm,e]
    rw [fx,fy]
    exact hr e

/-- Iterate the partite step until colors on the original graph depend only on parts. -/
lemma canon {I V : Type} [Finite I] [Finite V] (n : ℕ) [NeZero n] (G : SimpleGraph V)
    (p : V → I) (hp : ∀ x y, G.Adj x y → p x ≠ p y)
    (free : (completeGraph (Fin 4)).Free G) (s : Finset (I × I)) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (q : W → I),
      (∀ x y, H.Adj x y → q x ≠ q y) ∧ (completeGraph (Fin 4)).Free H ∧
      ∀ c : W → W → Fin n, ∃ (f : V → W) (d : I → I → Fin n),
        (∀ x, q (f x) = p x) ∧ (∀ x y, G.Adj x y → H.Adj (f x) (f y)) ∧
        ∀ x y, G.Adj x y → (p x,p y) ∈ s → c (f x) (f y) = d (p x) (p y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨V,inferInstance,G,p,hp,free,fun c => ⟨id,fun _ _ => 0,fun _ => rfl,fun _ _ h => h,?_⟩⟩
    simp
  | @insert e s _ ih =>
    obtain ⟨W,fw,H,q,hq,hfree,good⟩ := ih
    by_cases he : e.1 = e.2
    · refine ⟨W,fw,H,q,hq,hfree,?_⟩
      intro c
      obtain ⟨f,d,hf,hm,hd⟩ := good c
      refine ⟨f,d,hf,hm,?_⟩
      intro x y h hmem
      rcases Finset.mem_insert.mp hmem with eq|hs
      · subst e
        exact (hp x y h he).elim
      · exact hd x y h hs
    obtain ⟨U,fu,K,t,ht,hk,step⟩ := focusPair n H q hq hfree e.1 e.2 he
    refine ⟨U,fu,K,t,ht,hk,?_⟩
    intro c
    obtain ⟨g,r,hg,hgm,hr⟩ := step c
    obtain ⟨f,d,hf,hm,hd⟩ := good (fun x y => c (g x) (g y))
    refine ⟨fun x => g (f x),fun a b => if (a,b) = e then r else d a b,
      fun x => (hg _).trans (hf x),fun x y h => hgm _ _ (hm x y h),?_⟩
    intro x y h hmem
    dsimp only
    split
    next eq =>
      subst e
      exact hr _ _ (hm x y h) (hf x) (hf y)
    next ne => exact hd x y h ((Finset.mem_insert.mp hmem).resolve_left ne)

/-- Start with a separate triangle for each ordered triple of different parts. -/
lemma finitePart : HasFiniteRamseyProperty (completeGraph (Fin 4)) (completeGraph (Fin 3)) := by
  classical
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨N,hN⟩ := palette n n
  let V := (Fin 3 → Fin N) × Fin 3
  let p (x : V) := x.1 x.2
  let G : SimpleGraph V := {
    Adj := fun x y => x.1 = y.1 ∧ x.2 ≠ y.2 ∧ p x ≠ p y
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.1 rfl⟩ }
  have free : (completeGraph (Fin 4)).Free G := by
    rintro ⟨g⟩
    have inj : Function.Injective (fun i => (g i).2) := by
      intro i j he
      by_contra ne
      have a : G.Adj (g i) (g j) := g.toHom.map_adj ne
      exact a.2.1 he
    have := Fintype.card_le_of_injective _ inj
    simp at this
  obtain ⟨W,_,H,_,_,hH,good⟩ := canon n G p (fun _ _ h => h.2.2) free Finset.univ
  refine ⟨W,H,hH,?_⟩
  intro C hC
  have ex (x y : W) : ∃ i, H.Adj x y → (C i).Adj x y := by
    by_cases h : H.Adj x y
    · rw [hC.1, iSup_adj] at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun a => (h a).elim⟩
  choose c hc using ex
  obtain ⟨f,d,_,hm,hd⟩ := good c
  obtain ⟨a,b,e,hab,hae,hbe,h1,h2⟩ := hN N Finset.univ (by simp) Finset.univ (by simp) d
    (fun _ _ _ _ _ => Finset.mem_univ _)
  let t : Fin 3 → Fin N := ![a,b,e]
  let u (i : Fin 3) : V := (t,i)
  have edge (i j : Fin 3) (ne : i ≠ j) (diff : t i ≠ t j) :
      (C (d (t i) (t j))).Adj (f (u i)) (f (u j)) := by
    have h : G.Adj (u i) (u j) := ⟨rfl,ne,diff⟩
    have h' := hc _ _ (hm _ _ h)
    rw [hd _ _ h (Finset.mem_univ _)] at h'
    exact h'
  have ab : (C (d a b)).Adj (f (u 0)) (f (u 1)) := edge 0 1 (by decide) hab
  have ae : (C (d a e)).Adj (f (u 0)) (f (u 2)) := edge 0 2 (by decide) hae
  have be : (C (d b e)).Adj (f (u 1)) (f (u 2)) := edge 1 2 (by decide) hbe
  rw [← h1] at ae
  rw [← h2] at be
  exact ⟨d a b,triangle ab ae be⟩

theorem main : H1 → H2 → type_of% @Erdos596.erdos_596.variants.K4_K3_exceptional_iff := by
  intro dominated remaining
  refine ⟨finitePart, ?_⟩
  intro V G free
  by_cases h : ∃ D : Set V, D.Countable ∧ ∀ x, ∃ y ∈ D, x = y ∨ G.Adj y x
  · exact dominated V G free h
  · exact remaining V G free h

end OMA.R_Erdos596_erdos_596_variants_K4_K3_exceptional_iff_R2
