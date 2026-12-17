import OMAStatements.S_mo_508999
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Equiv.Fin.Basic

open OMA.S_mo_508999

namespace OMA.P_mo_508999

lemma pair_of_mem {α : Type} [DecidableEq α] {e : Finset α} {v : α} (hc : e.card = 2)
    (hv : v ∈ e) : ∃ a, a ≠ v ∧ e = {v, a} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨y, hxy.symm, rfl⟩
  · exact ⟨x, hxy, Finset.pair_comm _ _⟩

lemma other_mem {α : Type} {s : Finset α} (hs : s.card = 2) (x : α) :
    ∃ y ∈ s, y ≠ x := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  by_cases h : a = x
  · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
  · exact ⟨a, ha, h⟩

lemma part1 (K : SimplicialComplex1D) : 3 ≤ Fintype.card K.V ∧ 3 ≤ K.E.card := by
  obtain ⟨v⟩ := K.nonempty
  have hv := K.vertex_deg v
  obtain ⟨e1, he1, e2, he2, h12⟩ := Finset.one_lt_card.mp (by omega :
    1 < (K.E.filter (fun e => v ∈ e)).card)
  rw [Finset.mem_filter] at he1 he2
  obtain ⟨a, hav, rfl⟩ := pair_of_mem (K.edge_card _ he1.1) he1.2
  obtain ⟨b, hbv, rfl⟩ := pair_of_mem (K.edge_card _ he2.1) he2.2
  have hab : a ≠ b := by rintro rfl; exact h12 rfl
  obtain ⟨e3, he3, h31⟩ := other_mem (K.vertex_deg a) {v, a}
  rw [Finset.mem_filter] at he3
  have h32 : e3 ≠ {v, b} := by
    rintro rfl
    have := he3.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact hav h
    · exact hab h
  constructor
  · have h3 : ({v, a, b} : Finset K.V).card = 3 :=
      Finset.card_eq_three.mpr ⟨v, a, b, hav.symm, hbv.symm, hab, rfl⟩
    rw [← h3]; exact Finset.card_le_univ _
  · have h3 : ({{v, a}, {v, b}, e3} : Finset (Finset K.V)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, h12, h31.symm, h32.symm, rfl⟩
    rw [← h3]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact he1.1
    · exact he2.1
    · exact he3.1

lemma third {α : Type} [DecidableEq α] {t : Finset α} {x y : α} (hc : t.card = 3) (hxy : x ≠ y)
    (hx : x ∈ t) (hy : y ∈ t) : ∃ z, z ≠ x ∧ z ≠ y ∧ t = {x, y, z} := by
  have h2 : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
  obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x, y}) (t := t)
    (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
  refine ⟨z, hzn.1, hzn.2, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [hc, Finset.card_eq_three.mpr ⟨x, y, z, hxy, fun h => hzn.1 h.symm,
      fun h => hzn.2 h.symm, rfl⟩]

lemma another (K : SimplicialComplex2D) {t : Finset K.V} (ht : t ∈ K.F) {x y : K.V}
    (hxy : x ≠ y) (hx : x ∈ t) (hy : y ∈ t) :
    ∃ t' ∈ K.F, t' ≠ t ∧ x ∈ t' ∧ y ∈ t' := by
  have hc : ({x, y} : Finset K.V).card = 2 := Finset.card_pair hxy
  have hmem : t ∈ K.F.filter (fun s => {x, y} ⊆ s) := by
    rw [Finset.mem_filter]
    refine ⟨ht, ?_⟩
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  rcases K.edge_link _ hc with h | h
  · rw [Finset.card_eq_zero] at h; rw [h] at hmem; simp at hmem
  · obtain ⟨t', ht', hne⟩ := other_mem h t
    rw [Finset.mem_filter] at ht'
    exact ⟨t', ht'.1, hne, ht'.2 (by simp), ht'.2 (by simp)⟩

lemma part2 (K : SimplicialComplex2D) : 4 ≤ Fintype.card K.V ∧ 4 ≤ K.F.card := by
  obtain ⟨t, ht⟩ := K.nonempty
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (K.face_card _ ht)
  obtain ⟨t1, ht1, hne1, ha1, hb1⟩ := another K ht hab (by simp) (by simp)
  obtain ⟨d, hda, hdb, rfl⟩ := third (K.face_card _ ht1) hab ha1 hb1
  have hdc : d ≠ c := by rintro rfl; exact hne1 rfl
  obtain ⟨t2, ht2, hne2, ha2, hc2⟩ := another K ht hac (by simp) (by simp)
  obtain ⟨x, hxa, hxc, rfl⟩ := third (K.face_card _ ht2) hac ha2 hc2
  have hxb : x ≠ b := by
    rintro rfl; apply hne2
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨t3, ht3, hne3, hb3, hc3⟩ := another K ht hbc (by simp) (by simp)
  obtain ⟨y, hyb, hyc, rfl⟩ := third (K.face_card _ ht3) hbc hb3 hc3
  have hya : y ≠ a := by
    rintro rfl; apply hne3
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  constructor
  · have h4 : ({a, b, c, d} : Finset K.V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, hda.symm]),
        Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]), Finset.card_pair hdc.symm]
    rw [← h4]; exact Finset.card_le_univ _
  · have h12 : ({a, b, d} : Finset K.V) ≠ {a, c, x} := by
      intro h
      have : c ∈ ({a, b, d} : Finset K.V) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact hac h.symm
      · exact hbc h.symm
      · exact hdc h.symm
    have h13 : ({a, b, d} : Finset K.V) ≠ {b, c, y} := by
      intro h
      have : c ∈ ({a, b, d} : Finset K.V) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact hac h.symm
      · exact hbc h.symm
      · exact hdc h.symm
    have h23 : ({a, c, x} : Finset K.V) ≠ {b, c, y} := by
      intro h
      have : b ∈ ({a, c, x} : Finset K.V) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact hab h.symm
      · exact hbc h
      · exact hxb h.symm
    have h4 : ({{a, b, c}, {a, b, d}, {a, c, x}, {b, c, y}} : Finset (Finset K.V)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne1.symm, hne2.symm, hne3.symm⟩
    rw [← h4]
    apply Finset.card_le_card
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> assumption

/-! ## 1D cycles -/

lemma reach {X : DeltaSet1D} (f : X.V → X.V) (hf : ∀ a b, step1D X a b → b = f a)
    {u v : X.V} (h : Relation.ReflTransGen (step1D X) u v) : ∃ k, f^[k] u = v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨k, rfl⟩ := ih
    exact ⟨k + 1, by rw [Function.iterate_succ_apply', hf _ _ hbc]⟩

lemma toStd (X : DeltaSet1D) (hX : IsConnectedOriented1Manifold X) :
    ∃ m, DeltaSet1DIso (stdCycle (m + 1) (Nat.succ_pos m)) X := by
  obtain ⟨hd0, hd1, ⟨v₀⟩, hconn⟩ := hX
  let e1 : X.E ≃ X.V := Equiv.ofBijective X.d₁ hd1
  let f : X.V → X.V := fun v => X.d₀ (e1.symm v)
  have hf : ∀ a b, step1D X a b → b = f a := by
    rintro a b ⟨e, rfl, rfl⟩
    show X.d₀ e = X.d₀ (e1.symm (e1 e))
    rw [Equiv.symm_apply_apply]
  have hper : 0 < Function.minimalPeriod f v₀ := by
    obtain ⟨k, hk⟩ := reach f hf (hconn (f v₀) v₀)
    apply Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos k)
    show f^[k + 1] v₀ = v₀
    rw [Function.iterate_succ_apply]; exact hk
  obtain ⟨m, hm⟩ : ∃ m, Function.minimalPeriod f v₀ = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hper).symm⟩
  let g : Fin (m + 1) → X.V := fun k => f^[k.val] v₀
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      apply Fin.ext
      apply Function.iterate_injOn_Iio_minimalPeriod
      · show i.val < _; rw [hm]; exact i.2
      · show j.val < _; rw [hm]; exact j.2
      · exact hij
    · intro v
      obtain ⟨k, hk⟩ := reach f hf (hconn v₀ v)
      refine ⟨⟨k % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, ?_⟩
      show f^[k % (m + 1)] v₀ = v
      rw [← hm, Function.iterate_mod_minimalPeriod_eq, hk]
  let eV : Fin (m + 1) ≃ X.V := Equiv.ofBijective g hg
  have key : ∀ k : Fin (m + 1),
      f^[((k.val + 1) % (m + 1))] v₀ = X.d₀ (e1.symm (f^[k.val] v₀)) := by
    intro k
    have := Function.iterate_mod_minimalPeriod_eq (f := f) (x := v₀) (n := k.val + 1)
    rw [hm] at this
    rw [this, Function.iterate_succ_apply']
  have key2 : ∀ k : Fin (m + 1), f^[k.val] v₀ = X.d₁ (e1.symm (f^[k.val] v₀)) :=
    fun k => (e1.apply_symm_apply _).symm
  exact ⟨m, eV, eV.trans e1.symm, fun k => key k, fun k => key2 k⟩

lemma auxNone (m : ℕ) :
    (finSuccEquivLast.symm (some (⟨((Fin.last m).val + 1) % (m + 1),
      Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1))) : Fin (m + 2)) =
    ⟨((finSuccEquivLast.symm (none : Option (Fin (m + 1)))).val + 1) % (m + 2),
      Nat.mod_lt _ (by omega)⟩ := by
  apply Fin.ext
  simp

lemma auxSome (m : ℕ) (k : Fin (m + 1)) :
    (finSuccEquivLast.symm (if k = Fin.last m then none else some (⟨(k.val + 1) % (m + 1),
      Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1))) : Fin (m + 2)) =
    ⟨((finSuccEquivLast.symm (some k)).val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
  by_cases hk : k = Fin.last m
  · subst hk
    apply Fin.ext
    simp only [if_true, finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, Fin.val_last,
      Fin.val_castSucc]
    rw [Nat.mod_eq_of_lt (by omega)]
  · have hk' : k.val < m := by
      have := k.2
      have : k.val ≠ m := fun h => hk (Fin.ext h)
      omega
    apply Fin.ext
    simp only [hk, if_false, finSuccEquivLast_symm_some, Fin.val_castSucc]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

lemma subIso (m : ℕ) :
    DeltaSet1DIso (subdivide1D (stdCycle (m + 1) (Nat.succ_pos m)) (Fin.last m))
      (stdCycle (m + 2) (Nat.succ_pos (m + 1))) := by
  refine ⟨finSuccEquivLast.symm, finSuccEquivLast.symm, ?_, ?_⟩
  · intro e
    rcases e with _ | k
    · exact auxNone m
    · exact auxSome m k
  · intro e
    rcases e with _ | k
    · rfl
    · rfl

lemma stdStep (m : ℕ) :
    Pachner1DEquiv (stdCycle (m + 1) (Nat.succ_pos m)) (stdCycle (m + 2) (Nat.succ_pos (m + 1))) :=
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨Fin.last m, rfl⟩))
    (Relation.EqvGen.rel _ _ (Or.inl (subIso m)))

lemma stdChain (m : ℕ) :
    Pachner1DEquiv (stdCycle (m + 1) (Nat.succ_pos m)) (stdCycle 1 (Nat.succ_pos 0)) := by
  induction m with
  | zero => exact Relation.EqvGen.refl _
  | succ m ih => exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (stdStep m)) ih

lemma toOne (X : DeltaSet1D) (hX : IsConnectedOriented1Manifold X) :
    Pachner1DEquiv X (stdCycle 1 (Nat.succ_pos 0)) := by
  obtain ⟨m, hm⟩ := toStd X hX
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl hm))) (stdChain m)

lemma part6 (X Y : DeltaSet1D) (hX : IsConnectedOriented1Manifold X)
    (hY : IsConnectedOriented1Manifold Y) : Pachner1DEquiv X Y :=
  Relation.EqvGen.trans _ _ _ (toOne X hX) (Relation.EqvGen.symm _ _ (toOne Y hY))

lemma part5 (X : DeltaSet1D) (hX : IsConnectedOriented1Manifold X) : eulerChar1D X = 0 := by
  have := Fintype.card_congr (Equiv.ofBijective X.d₀ hX.1)
  simp [eulerChar1D, this]

lemma sd_manifold (X : DeltaSet1D) (hX : IsConnectedOriented1Manifold X) :
    IsConnectedOriented1Manifold (sd1D X) := by
  obtain ⟨hd0, hd1, ⟨v₀⟩, hconn⟩ := hX
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨Sum.inl v₀⟩, ?_⟩
  · rintro ⟨e1, b1⟩ ⟨e2, b2⟩ h
    cases b1 <;> cases b2 <;> simp [sd1D] at h ⊢
    · exact h
    · exact hd0.1 h
  · rintro (v | e)
    · obtain ⟨e, rfl⟩ := hd0.2 v
      exact ⟨(e, true), by simp [sd1D]⟩
    · exact ⟨(e, false), by simp [sd1D]⟩
  · rintro ⟨e1, b1⟩ ⟨e2, b2⟩ h
    cases b1 <;> cases b2 <;> simp [sd1D] at h ⊢
    · exact hd1.1 h
    · exact h
  · rintro (v | e)
    · obtain ⟨e, rfl⟩ := hd1.2 v
      exact ⟨(e, false), by simp [sd1D]⟩
    · exact ⟨(e, true), by simp [sd1D]⟩
  · have s1 : ∀ e : X.E, step1D (sd1D X) (Sum.inr e) (Sum.inl (X.d₀ e)) :=
      fun e => ⟨(e, true), by simp [sd1D], by simp [sd1D]⟩
    have s2 : ∀ e : X.E, step1D (sd1D X) (Sum.inl (X.d₁ e)) (Sum.inr e) :=
      fun e => ⟨(e, false), by simp [sd1D], by simp [sd1D]⟩
    have hl : ∀ u v : X.V, Relation.ReflTransGen (step1D (sd1D X)) (Sum.inl u) (Sum.inl v) := by
      intro u v
      have := Relation.ReflTransGen.lift' (r := step1D X) (p := step1D (sd1D X))
        (fun w : X.V => (Sum.inl w : (sd1D X).V)) (by
          rintro a b ⟨e, rfl, rfl⟩
          exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (s2 e)) (s1 e))
        u v (hconn u v)
      exact this
    rintro (u | e) (v | e')
    · exact hl u v
    · exact (hl u (X.d₁ e')).tail (s2 e')
    · exact Relation.ReflTransGen.head (s1 e) (hl _ v)
    · exact (Relation.ReflTransGen.head (s1 e) (hl _ (X.d₁ e'))).tail (s2 e')

lemma sd_noloop (X : DeltaSet1D) : ∀ e : (sd1D X).E, (sd1D X).d₀ e ≠ (sd1D X).d₁ e := by
  rintro ⟨e, b⟩
  cases b <;> simp [sd1D]

lemma sd_simple_of (Y : DeltaSet1D) (hn : ∀ e : Y.E, Y.d₀ e ≠ Y.d₁ e) :
    IsSimple1D (sd1D Y) := by
  refine ⟨sd_noloop _, ?_⟩
  rintro ⟨p1, b1⟩ ⟨p2, b2⟩ h
  cases b1 <;> cases b2 <;> simp [sd1D] at h ⊢
  · exact h.1
  · obtain ⟨rfl, h2⟩ := h; exact hn _ h2.symm
  · obtain ⟨h1, rfl⟩ := h; exact hn _ h1
  · exact h.2

lemma sd_simple (X : DeltaSet1D) : IsSimple1D (sd1D (sd1D X)) :=
  sd_simple_of _ (sd_noloop X)

lemma card_ne (α : Type) [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun x : α => x ≠ a)) = Finset.univ.erase a := by
    ext x; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

lemma card_ne2 (α : Type) [Fintype α] [DecidableEq α] (a b : α) (hab : a ≠ b) :
    Fintype.card {x : α // x ≠ a ∧ x ≠ b} = Fintype.card α - 2 := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun x : α => x ≠ a ∧ x ≠ b)) = (Finset.univ.erase a).erase b := by
    ext x; simp [and_comm]
  rw [this, Finset.card_erase_of_mem (by simp [hab.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

lemma part8 (X : DeltaSet2D) (t₀ : X.F) : eulerChar2D (pachner2D_1to3 X t₀) = eulerChar2D X := by
  have hV : Fintype.card (pachner2D_1to3 X t₀).V = Fintype.card X.V + 1 :=
    (Fintype.card_congr (Equiv.refl (Option X.V))).trans (Fintype.card_option)
  have hE : Fintype.card (pachner2D_1to3 X t₀).E = Fintype.card X.E + 3 :=
    (Fintype.card_congr (Equiv.refl (X.E ⊕ Fin 3))).trans (by simp)
  have hF : Fintype.card (pachner2D_1to3 X t₀).F = (Fintype.card X.F - 1) + 3 :=
    (Fintype.card_congr (Equiv.refl ({ t : X.F // t ≠ t₀ } ⊕ Fin 3))).trans
      (by rw [Fintype.card_sum, card_ne, Fintype.card_fin])
  have h1 : 1 ≤ Fintype.card X.F := Fintype.card_pos_iff.mpr ⟨t₀⟩
  unfold eulerChar2D
  rw [hV, hE, hF]
  omega

lemma part9 (X : DeltaSet2D) (e₀ : X.E) (t₁ t₂ : X.F)
      (hne : t₁ ≠ t₂)
      (ht₁ : X.d₂F t₁ = e₀) (ht₂ : X.d₂F t₂ = e₀)
      (ha₁ : X.d₀F t₁ ≠ e₀) (hb₁ : X.d₁F t₁ ≠ e₀)
      (ha₂ : X.d₀F t₂ ≠ e₀) (hb₂ : X.d₁F t₂ ≠ e₀)
      (hrest : ∀ t : X.F, t ≠ t₁ → t ≠ t₂ →
        X.d₀F t ≠ e₀ ∧ X.d₁F t ≠ e₀ ∧ X.d₂F t ≠ e₀) :
      eulerChar2D (pachner2D_2to2 X e₀ t₁ t₂ ht₁ ht₂ ha₁ hb₁ ha₂ hb₂ hrest) =
        eulerChar2D X := by
  have hV : Fintype.card (pachner2D_2to2 X e₀ t₁ t₂ ht₁ ht₂ ha₁ hb₁ ha₂ hb₂ hrest).V =
      Fintype.card X.V := Fintype.card_congr (Equiv.refl X.V)
  have hE : Fintype.card (pachner2D_2to2 X e₀ t₁ t₂ ht₁ ht₂ ha₁ hb₁ ha₂ hb₂ hrest).E =
      (Fintype.card X.E - 1) + 1 :=
    (Fintype.card_congr (Equiv.refl ({ e : X.E // e ≠ e₀ } ⊕ Unit))).trans
      (by rw [Fintype.card_sum, card_ne, Fintype.card_unit])
  have hF : Fintype.card (pachner2D_2to2 X e₀ t₁ t₂ ht₁ ht₂ ha₁ hb₁ ha₂ hb₂ hrest).F =
      (Fintype.card X.F - 2) + 2 :=
    (Fintype.card_congr (Equiv.refl ({ t : X.F // t ≠ t₁ ∧ t ≠ t₂ } ⊕ Bool))).trans
      (by rw [Fintype.card_sum, card_ne2 _ _ _ hne, Fintype.card_bool])
  have h1 : 1 ≤ Fintype.card X.E := Fintype.card_pos_iff.mpr ⟨e₀⟩
  have h2 : 2 ≤ Fintype.card X.F := by
    have := Finset.card_le_univ ({t₁, t₂} : Finset X.F)
    rw [Finset.card_pair hne] at this
    exact this
  unfold eulerChar2D
  rw [hV, hE, hF]
  omega

end OMA.P_mo_508999

open OMA.P_mo_508999

theorem OMA.solution : type_of% @OMA.S_mo_508999.main := by
  refine ⟨part1, part2, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, part5, part6,
    fun X hX => ⟨sd_manifold _ (sd_manifold _ hX), sd_simple X,
      part6 _ _ hX (sd_manifold _ (sd_manifold _ hX))⟩, part8, ?_, ?_⟩
  · refine ⟨⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b,
      fun b => ⟨b, Subsingleton.elim (α := Fin 1) _ _⟩⟩,
      ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩, ⟨(0 : Fin 1)⟩, ?_⟩
    intro u v
    obtain rfl : u = v := Subsingleton.elim (α := Fin 1) u v
    exact Relation.ReflTransGen.refl
  · rfl
  · rfl
  · intro h
    exact h.1 (0 : Fin 1) (Subsingleton.elim (α := Fin 1) _ _)
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · intro X e₀ t₁ t₂ hne ht₁ ht₂ ha₁ hb₁ ha₂ hb₂ hrest
    exact part9 X e₀ t₁ t₂ hne ht₁ ht₂ ha₁ hb₁ ha₂ hb₂ hrest
  · dsimp only
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩
