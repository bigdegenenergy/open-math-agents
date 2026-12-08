import OMAStatements.S_mo_386516

open OMA.S_mo_386516

namespace OMA.P_mo_386516

universe u

section RegOpen

variable {P : Type u} [Preorder P]

def IsDownset (s : Set P) : Prop :=
  ∀ ⦃p q : P⦄, p ∈ s → q ≤ p → q ∈ s

def IsRegOpen (s : Set P) : Prop :=
  IsDownset s ∧ ∀ p : P, (∀ q ≤ p, ∃ r ≤ q, r ∈ s) → p ∈ s

structure RegOpen (P : Type u) [Preorder P] where
  carrier : Set P
  isRegOpen : IsRegOpen carrier

lemma RegOpen.ext {U V : RegOpen P} (h : U.carrier = V.carrier) : U = V := by
  cases U
  cases V
  simpa using h

def reg (s : Set P) : RegOpen P where
  carrier := {p : P | ∀ q ≤ p, ∃ r ≤ q, r ∈ s}
  isRegOpen := by
    refine ⟨?_, ?_⟩
    · intro p q hp hqp a ha
      exact hp a (le_trans ha hqp)
    · intro p hp q hqp
      obtain ⟨r, hrq, hr⟩ := hp q hqp
      obtain ⟨t, htr, ht⟩ := hr r le_rfl
      exact ⟨t, le_trans htr hrq, ht⟩

lemma subset_reg {s : Set P} (hs : IsDownset s) : s ⊆ (reg s).carrier := by
  intro p hp q hqp
  exact ⟨q, le_rfl, hs hp hqp⟩

lemma reg_mono {s t : Set P} (h : s ⊆ t) : (reg s).carrier ⊆ (reg t).carrier := by
  intro p hp q hqp
  obtain ⟨r, hrq, hr⟩ := hp q hqp
  exact ⟨r, hrq, h hr⟩

lemma reg_eq_self (U : RegOpen P) : (reg U.carrier).carrier = U.carrier := by
  apply Set.Subset.antisymm
  · intro p hp
    exact U.isRegOpen.2 p hp
  · exact subset_reg U.isRegOpen.1

def regCompl (U : RegOpen P) : RegOpen P where
  carrier := {p : P | ∀ q ≤ p, q ∉ U.carrier}
  isRegOpen := by
    refine ⟨?_, ?_⟩
    · intro p q hp hqp a ha
      exact hp a (le_trans ha hqp)
    · intro p hp q hqp hqU
      obtain ⟨r, hrq, hr⟩ := hp q hqp
      exact hr r le_rfl (U.isRegOpen.1 hqU hrq)

def regOpenCompleteLattice : CompleteLattice (RegOpen P) where
  le U V := U.carrier ⊆ V.carrier
  lt U V := U.carrier ⊆ V.carrier ∧ ¬ V.carrier ⊆ U.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := RegOpen.ext (Set.Subset.antisymm h1 h2)
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup U V := reg (U.carrier ∪ V.carrier)
  le_sup_left U V := by
    intro p hp
    exact subset_reg (fun _ _ ha hba => ha.elim (fun h => Or.inl (U.isRegOpen.1 h hba))
      (fun h => Or.inr (V.isRegOpen.1 h hba))) (Or.inl hp)
  le_sup_right U V := by
    intro p hp
    exact subset_reg (fun _ _ ha hba => ha.elim (fun h => Or.inl (U.isRegOpen.1 h hba))
      (fun h => Or.inr (V.isRegOpen.1 h hba))) (Or.inr hp)
  sup_le U V W hUW hVW := by
    intro p hp
    apply W.isRegOpen.2 p
    intro q hqp
    obtain ⟨r, hrq, hr⟩ := hp q hqp
    exact ⟨r, hrq, hr.elim (fun h => hUW h) (fun h => hVW h)⟩
  inf U V :=
    ⟨U.carrier ∩ V.carrier,
      ⟨fun _ _ h hqp => ⟨U.isRegOpen.1 h.1 hqp, V.isRegOpen.1 h.2 hqp⟩,
       fun p hp => ⟨U.isRegOpen.2 p (fun q hqp => let ⟨r, hrq, hr⟩ := hp q hqp; ⟨r, hrq, hr.1⟩),
         V.isRegOpen.2 p (fun q hqp => let ⟨r, hrq, hr⟩ := hp q hqp; ⟨r, hrq, hr.2⟩)⟩⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 := Set.subset_inter h1 h2
  top := ⟨Set.univ, ⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩⟩
  le_top _ _ _ := trivial
  bot := ⟨∅, ⟨fun _ _ h _ => h.elim, fun p hp => let ⟨_, _, hr⟩ := hp p le_rfl; hr.elim⟩⟩
  bot_le _ := Set.empty_subset _
  sSup S := reg (⋃ U ∈ S, U.carrier)
  isLUB_sSup S :=
    ⟨fun U hU p hp q hqp => ⟨q, le_rfl, Set.mem_biUnion hU (U.isRegOpen.1 hp hqp)⟩,
     fun V hV p hp => V.isRegOpen.2 p fun q hqp => by
       obtain ⟨r, hrq, hr⟩ := hp q hqp
       rcases Set.mem_iUnion₂.1 hr with ⟨U, hUS, hrU⟩
       exact ⟨r, hrq, hV hUS hrU⟩⟩
  sInf S :=
    ⟨⋂ U ∈ S, U.carrier,
      ⟨fun _ _ h hqp => Set.mem_iInter₂.2 (fun U hU => U.isRegOpen.1 (Set.mem_iInter₂.1 h U hU) hqp),
       fun p hp => Set.mem_iInter₂.2 (fun U hU => U.isRegOpen.2 p (fun q hqp =>
         let ⟨r, hrq, hr⟩ := hp q hqp
         ⟨r, hrq, Set.mem_iInter₂.1 hr U hU⟩))⟩⟩
  isGLB_sInf S := ⟨fun U hU => Set.biInter_subset_of_mem hU, fun V hV => Set.subset_iInter₂ hV⟩

instance : CompleteBooleanAlgebra (RegOpen P) :=
  { regOpenCompleteLattice with
    compl := regCompl
    sdiff := fun U V => (regOpenCompleteLattice.inf U (regCompl V))
    himp := fun U V => (regOpenCompleteLattice.sup V (regCompl U))
    le_sup_inf := by
      letI := regOpenCompleteLattice (P := P)
      intro U V W p hp
      rcases hp with ⟨hp1, hp2⟩
      apply (U ⊔ (V ⊓ W)).isRegOpen.2 p
      intro q hqp
      obtain ⟨r, hrq, hr1⟩ := hp1 q hqp
      rcases hr1 with hrU | hrV
      · exact ⟨r, hrq, regOpenCompleteLattice.le_sup_left U (V ⊓ W) hrU⟩
      · obtain ⟨t, htr, ht2⟩ := hp2 r (le_trans hrq hqp)
        rcases ht2 with htU | htW
        · exact ⟨t, le_trans htr hrq, regOpenCompleteLattice.le_sup_left U (V ⊓ W) htU⟩
        · exact ⟨t, le_trans htr hrq, regOpenCompleteLattice.le_sup_right U (V ⊓ W) ⟨V.isRegOpen.1 hrV htr, htW⟩⟩
    inf_compl_le_bot := by
      intro U p hp
      exact hp.2 p le_rfl hp.1
    top_le_sup_compl := by
      intro U p _ q hqp
      by_cases h : q ∈ (regCompl U).carrier
      · exact ⟨q, le_rfl, Or.inr h⟩
      · have h' : ∃ r ≤ q, r ∈ U.carrier := by
          by_contra hno
          apply h
          intro r hrq hrU
          exact hno ⟨r, hrq, hrU⟩
        obtain ⟨r, hrq, hrU⟩ := h'
        exact ⟨r, hrq, Or.inl hrU⟩
    sdiff_eq := fun _ _ => rfl
    himp_eq := fun _ _ => rfl }

lemma RegOpen.le_iff {U V : RegOpen P} : U ≤ V ↔ U.carrier ⊆ V.carrier := Iff.rfl

lemma RegOpen.mem_inf {U V : RegOpen P} {p : P} :
    p ∈ (U ⊓ V).carrier ↔ p ∈ U.carrier ∧ p ∈ V.carrier := Iff.rfl

lemma RegOpen.not_mem_bot {p : P} : p ∉ (⊥ : RegOpen P).carrier := id

lemma RegOpen.mem_top {p : P} : p ∈ (⊤ : RegOpen P).carrier := trivial

lemma RegOpen.mem_compl_iff {U : RegOpen P} {p : P} :
    p ∈ Uᶜ.carrier ↔ ∀ q ≤ p, q ∉ U.carrier := Iff.rfl

lemma RegOpen.mem_sSup_iff {S : Set (RegOpen P)} {p : P} :
    p ∈ (sSup S).carrier ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ U ∈ S, r ∈ U.carrier := by
  change (∀ q ≤ p, ∃ r ≤ q, r ∈ ⋃ U ∈ S, U.carrier) ↔ _
  simp only [Set.mem_iUnion, exists_prop]

lemma RegOpen.mem_iSup_iff {ι : Sort*} {f : ι → RegOpen P} {p : P} :
    p ∈ (⨆ i, f i).carrier ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i, r ∈ (f i).carrier := by
  rw [iSup, RegOpen.mem_sSup_iff]
  constructor
  · intro h q hqp
    obtain ⟨r, hrq, _, ⟨i, rfl⟩, hr⟩ := h q hqp
    exact ⟨r, hrq, i, hr⟩
  · intro h q hqp
    obtain ⟨r, hrq, i, hr⟩ := h q hqp
    exact ⟨r, hrq, f i, ⟨i, rfl⟩, hr⟩

lemma RegOpen.eq_bot_iff {U : RegOpen P} : U = ⊥ ↔ U.carrier = ∅ := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact RegOpen.ext h

lemma RegOpen.ne_bot_iff {U : RegOpen P} : U ≠ ⊥ ↔ U.carrier.Nonempty := by
  rw [ne_eq, RegOpen.eq_bot_iff, Set.nonempty_iff_ne_empty]

end RegOpen

section CompleteSubalgebra

variable {B : Type u} [CompleteBooleanAlgebra B]

structure CompleteSubalg (B : Type u) [CompleteBooleanAlgebra B] where
  carrier : Set B
  compl_mem : ∀ ⦃a⦄, a ∈ carrier → aᶜ ∈ carrier
  sSup_mem : ∀ ⦃S : Set B⦄, S ⊆ carrier → sSup S ∈ carrier

namespace CompleteSubalg

lemma bot_mem (A : CompleteSubalg B) : (⊥ : B) ∈ A.carrier := by
  have h := A.sSup_mem (Set.empty_subset A.carrier)
  simpa using h

lemma top_mem (A : CompleteSubalg B) : (⊤ : B) ∈ A.carrier := by
  have h := A.compl_mem A.bot_mem
  simpa using h

lemma sup_mem (A : CompleteSubalg B) {a b : B} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier) :
    a ⊔ b ∈ A.carrier := by
  have hS : ({a, b} : Set B) ⊆ A.carrier := by
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  have h := A.sSup_mem hS
  simpa [sSup_pair] using h

lemma sInf_mem (A : CompleteSubalg B) {S : Set B} (hS : S ⊆ A.carrier) :
    sInf S ∈ A.carrier := by
  have hSc : (Compl.compl '' S) ⊆ A.carrier := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.compl_mem (hS ha)
  have h := A.compl_mem (A.sSup_mem hSc)
  rwa [← compl_sInf', compl_compl] at h

lemma inf_mem (A : CompleteSubalg B) {a b : B} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier) :
    a ⊓ b ∈ A.carrier := by
  have hS : ({a, b} : Set B) ⊆ A.carrier := by
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  have h := A.sInf_mem hS
  simpa [sInf_pair] using h

structure Elem (A : CompleteSubalg B) where
  val : B
  property : val ∈ A.carrier

lemma Elem.ext {A : CompleteSubalg B} {x y : A.Elem} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simpa using h

instance instCompleteBooleanAlgebra (A : CompleteSubalg B) : CompleteBooleanAlgebra A.Elem where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := Elem.ext (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨x.val ⊔ y.val, A.sup_mem x.property y.property⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf x y := ⟨x.val ⊓ y.val, A.inf_mem x.property y.property⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  top := ⟨⊤, A.top_mem⟩
  le_top _ := le_top
  bot := ⟨⊥, A.bot_mem⟩
  bot_le _ := bot_le
  sSup S := ⟨sSup (Elem.val '' S), A.sSup_mem (by rintro _ ⟨x, _, rfl⟩; exact x.property)⟩
  isLUB_sSup S := ⟨fun x hx => le_sSup ⟨x, hx, rfl⟩,
    fun x hx => sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hx hy)⟩
  sInf S := ⟨sInf (Elem.val '' S), A.sInf_mem (by rintro _ ⟨x, _, rfl⟩; exact x.property)⟩
  isGLB_sInf S := ⟨fun x hx => sInf_le ⟨x, hx, rfl⟩,
    fun x hx => le_sInf (by rintro _ ⟨y, hy, rfl⟩; exact hx hy)⟩
  compl x := ⟨x.valᶜ, A.compl_mem x.property⟩
  sdiff x y := ⟨x.val ⊓ y.valᶜ, A.inf_mem x.property (A.compl_mem y.property)⟩
  himp x y := ⟨y.val ⊔ x.valᶜ, A.sup_mem y.property (A.compl_mem x.property)⟩
  le_sup_inf x y z := le_sup_inf (x := x.val) (y := y.val) (z := z.val)
  inf_compl_le_bot x := by change x.val ⊓ x.valᶜ ≤ ⊥; simp
  top_le_sup_compl x := by change ⊤ ≤ x.val ⊔ x.valᶜ; simp
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

lemma val_sSup (A : CompleteSubalg B) (S : Set A.Elem) :
    (sSup S).val = sSup (Elem.val '' S) := rfl

lemma val_iSup (A : CompleteSubalg B) {ι : Sort*} (f : ι → A.Elem) :
    (⨆ i, f i).val = ⨆ i, (f i).val := by
  change sSup (Elem.val '' Set.range f) = sSup (Set.range (fun i => (f i).val))
  rw [← Set.range_comp]
  rfl

lemma val_bot (A : CompleteSubalg B) : (⊥ : A.Elem).val = ⊥ := rfl
lemma val_top (A : CompleteSubalg B) : (⊤ : A.Elem).val = ⊤ := rfl
lemma val_inf (A : CompleteSubalg B) (x y : A.Elem) : (x ⊓ y).val = x.val ⊓ y.val := rfl
lemma val_sup (A : CompleteSubalg B) (x y : A.Elem) : (x ⊔ y).val = x.val ⊔ y.val := rfl

def gen (G : Set B) : CompleteSubalg B where
  carrier := {x : B | ∀ A : CompleteSubalg B, G ⊆ A.carrier → x ∈ A.carrier}
  compl_mem := fun _ hx A hGA => A.compl_mem (hx A hGA)
  sSup_mem := fun _ hS A hGA => A.sSup_mem (fun _ hy => hS hy A hGA)

lemma subset_gen (G : Set B) : G ⊆ (gen G).carrier :=
  fun _ hx _ hGA => hGA hx

lemma gen_mono {G₁ G₂ : Set B} (h : G₁ ⊆ G₂) : (gen G₁).carrier ⊆ (gen G₂).carrier :=
  fun _ hx A hG₂ => hx A (Set.Subset.trans h hG₂)

lemma gen_le {G : Set B} {A : CompleteSubalg B} (h : G ⊆ A.carrier) :
    (gen G).carrier ⊆ A.carrier :=
  fun _ hx => hx A h

lemma orderIso_eq_refl_of_fix_gen (G : Set B) (e : (gen G).Elem ≃o (gen G).Elem)
    (hfix : ∀ g (hg : g ∈ G), e ⟨g, subset_gen G hg⟩ = ⟨g, subset_gen G hg⟩) :
    e = OrderIso.refl (gen G).Elem := by
  let Fix : CompleteSubalg B :=
    { carrier := {x : B | ∃ hx : x ∈ (gen G).carrier, e ⟨x, hx⟩ = ⟨x, hx⟩}
      compl_mem := by
        rintro a ⟨ha, hea⟩
        refine ⟨(gen G).compl_mem ha, ?_⟩
        have hc : (⟨aᶜ, (gen G).compl_mem ha⟩ : (gen G).Elem) = (⟨a, ha⟩ : (gen G).Elem)ᶜ := rfl
        rw [hc, map_compl, hea]
      sSup_mem := by
        intro S hS
        have hSgen : S ⊆ (gen G).carrier := fun x hx => (hS hx).1
        refine ⟨(gen G).sSup_mem hSgen, ?_⟩
        let T : Set (gen G).Elem := {y | y.val ∈ S}
        have hval : Elem.val '' T = S := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x, hSgen hx⟩, hx, rfl⟩
        have hs : (⟨sSup S, (gen G).sSup_mem hSgen⟩ : (gen G).Elem) = sSup T := by
          apply Elem.ext
          change sSup S = sSup (Elem.val '' T)
          rw [hval]
        rw [hs, map_sSup]
        congr 1
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨hz1, hz2⟩ := hS hz
          have hez : e z = z := hz2
          rw [hez]
          exact hz
        · intro hy
          obtain ⟨hy1, hy2⟩ := hS hy
          exact ⟨y, hy, hy2⟩ }
  have hGFix : G ⊆ Fix.carrier := fun g hg => ⟨subset_gen G hg, hfix g hg⟩
  ext x
  obtain ⟨_, hx⟩ := gen_le hGFix x.property
  exact hx

end CompleteSubalg

end CompleteSubalgebra

section Col

structure Col (κ : Cardinal.{0}) where
  fn : κ.out → Option (Order.succ κ).out
  dom_lt : Cardinal.mk {a : κ.out // (fn a).isSome} < κ

namespace Col

variable {κ : Cardinal.{0}}

def empty (hκ : 0 < κ) : Col κ where
  fn := fun _ => none
  dom_lt := by
    have h0 : IsEmpty {a : κ.out // ((fun _ : κ.out => (none : Option (Order.succ κ).out)) a).isSome} :=
      ⟨fun x => by simpa using x.2⟩
    simpa [Cardinal.mk_eq_zero] using hκ

instance : Preorder (Col κ) where
  le p q := ∀ a : κ.out, ∀ b : (Order.succ κ).out, q.fn a = some b → p.fn a = some b
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 a b h := h1 a b (h2 a b h)

lemma le_empty (hκ : 0 < κ) (p : Col κ) : p ≤ empty hκ := by
  intro _ _ h
  cases h

lemma exists_not_dom (p : Col κ) : ∃ a : κ.out, p.fn a = none := by
  by_contra h
  push_neg at h
  have hfull : Cardinal.mk {a : κ.out // (p.fn a).isSome} = κ := by
    have heq : {a : κ.out // (p.fn a).isSome} ≃ κ.out :=
      { toFun := Subtype.val
        invFun := fun a => ⟨a, Option.isSome_iff_ne_none.2 (h a)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr heq, Cardinal.mk_out]
  have hlt := p.dom_lt
  rw [hfull] at hlt
  exact lt_irrefl κ hlt

noncomputable def extendAt (hκ : Cardinal.aleph0 ≤ κ) (p : Col κ) (a₀ : κ.out)
    (ha₀ : p.fn a₀ = none) (b₀ : (Order.succ κ).out) : Col κ where
  fn := fun a => @ite _ (a = a₀) (Classical.propDecidable _) (some b₀) (p.fn a)
  dom_lt := by
    let S : Set κ.out := {a | (p.fn a).isSome}
    let T : Set κ.out := {a | ((@ite _ (a = a₀) (Classical.propDecidable _) (some b₀) (p.fn a))).isSome}
    have hsub : T ⊆ insert a₀ S := by
      intro a ha
      by_cases h : a = a₀
      · exact Or.inl h
      · right
        simpa [T, S, h] using ha
    have hcard : Cardinal.mk T ≤ Cardinal.mk S + 1 := by
      calc Cardinal.mk T ≤ Cardinal.mk (insert a₀ S : Set κ.out) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ Cardinal.mk S + 1 := Cardinal.mk_insert_le
    have hlt : Cardinal.mk S + 1 < κ := Cardinal.add_lt_of_lt hκ p.dom_lt (lt_of_lt_of_le (Cardinal.natCast_lt_aleph0 (n := 1)) hκ)
    exact lt_of_le_of_lt hcard hlt

lemma extendAt_le (hκ : Cardinal.aleph0 ≤ κ) (p : Col κ) (a₀ : κ.out)
    (ha₀ : p.fn a₀ = none) (b₀ : (Order.succ κ).out) :
    extendAt hκ p a₀ ha₀ b₀ ≤ p := by
  intro a b h
  by_cases ha : a = a₀
  · subst ha
    rw [ha₀] at h
    cases h
  · simp [extendAt, ha, h]

lemma extendAt_apply (hκ : Cardinal.aleph0 ≤ κ) (p : Col κ) (a₀ : κ.out)
    (ha₀ : p.fn a₀ = none) (b₀ : (Order.succ κ).out) :
    (extendAt hκ p a₀ ha₀ b₀).fn a₀ = some b₀ := by
  simp [extendAt]

lemma mk_ge (hκ : Cardinal.aleph0 ≤ κ) : κ ≤ Cardinal.mk (Col κ) := by
  have hpos : 0 < κ := lt_of_lt_of_le Cardinal.aleph0_pos hκ
  have hne : Nonempty κ.out := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]
    exact ne_of_gt hpos
  let a₀ : κ.out := Classical.arbitrary κ.out
  let f : (Order.succ κ).out → Col κ :=
    fun b => extendAt hκ (empty hpos) a₀ rfl b
  have hinj : Function.Injective f := by
    intro b₁ b₂ h
    have h1 := congrArg (fun p : Col κ => p.fn a₀) h
    have h2 : some b₁ = some b₂ :=
      (extendAt_apply hκ (empty hpos) a₀ rfl b₁).symm.trans
        (h1.trans (extendAt_apply hκ (empty hpos) a₀ rfl b₂))
    exact Option.some.inj h2
  have h1 : Order.succ κ ≤ Cardinal.mk (Col κ) := by
    rw [← Cardinal.mk_out (Order.succ κ)]
    exact Cardinal.mk_le_of_injective hinj
  exact le_trans (Order.le_succ κ) h1

lemma exists_lowerBound {ι : Type} (hκ : κ.IsRegular) (hι : Cardinal.mk ι < κ)
    (F : ι → Col κ) (q₀ : Col κ)
    (hq₀ : ∀ i, F i ≤ q₀)
    (hcomp : ∀ i j, F i ≤ F j ∨ F j ≤ F i) :
    ∃ g : Col κ, g ≤ q₀ ∧ ∀ i, g ≤ F i := by
  classical
  let domSet : Set κ.out := {a | (q₀.fn a).isSome} ∪ ⋃ i : ι, {a | ((F i).fn a).isSome}
  let gfn : κ.out → Option (Order.succ κ).out := fun a =>
    if h : ∃ i : ι, ((F i).fn a).isSome then (F (Classical.choose h)).fn a
    else q₀.fn a
  have hdom_sub : {a : κ.out | (gfn a).isSome} ⊆ domSet := by
    intro a ha
    by_cases h : ∃ i : ι, ((F i).fn a).isSome
    · right
      obtain ⟨i, hi⟩ := h
      exact Set.mem_iUnion.2 ⟨i, hi⟩
    · left
      simpa [gfn, h] using ha
  have hU_lt : Cardinal.mk (⋃ i : ι, {a : κ.out | ((F i).fn a).isSome}) < κ := by
    rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ hι]
    intro i
    exact (F i).dom_lt
  have hdomSet_lt : Cardinal.mk domSet < κ := by
    calc Cardinal.mk domSet
        ≤ Cardinal.mk {a : κ.out | (q₀.fn a).isSome} +
            Cardinal.mk (⋃ i : ι, {a : κ.out | ((F i).fn a).isSome}) := Cardinal.mk_union_le _ _
      _ < κ := Cardinal.add_lt_of_lt hκ.aleph0_le q₀.dom_lt hU_lt
  let g : Col κ := ⟨gfn, lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hdom_sub) hdomSet_lt⟩
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    change gfn a = some b
    by_cases h : ∃ i : ι, ((F i).fn a).isSome
    · simp only [gfn, h, dite_true]
      exact hq₀ (Classical.choose h) a b hab
    · simp only [gfn, h, dite_false]
      exact hab
  · intro i a b hab
    change gfn a = some b
    have h : ∃ j : ι, ((F j).fn a).isSome := ⟨i, by simp [hab]⟩
    simp only [gfn, h, dite_true]
    let j := Classical.choose h
    have hj : ((F j).fn a).isSome := Classical.choose_spec h
    rcases hcomp i j with hij | hji
    · obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hj
      have h1 := hij a b' hb'
      rw [hab] at h1
      cases h1
      exact hb'
    · exact hji a b hab

end Col

end Col

section Hierarchy

def Compat {P : Type u} [Preorder P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

lemma Compat.mono_left {P : Type u} [Preorder P] {p₁ p₂ q : P}
    (h : p₁ ≤ p₂) (hc : Compat p₁ q) : Compat p₂ q := by
  obtain ⟨r, hr1, hr2⟩ := hc
  exact ⟨r, le_trans hr1 h, hr2⟩

lemma Compat.refl_of_le {P : Type u} [Preorder P] {p q : P} (h : p ≤ q) : Compat p q :=
  ⟨p, le_rfl, h⟩

structure Stage where
  P : Type
  inst : Preorder P
  μ : Cardinal.{0}
  hμ : Cardinal.aleph0 ≤ μ

noncomputable def stageEnum (S : Stage) : S.P ≃ (Cardinal.mk S.P).ord.ToType :=
  Classical.choice (Cardinal.eq.1 (by rw [Cardinal.mk_toType, Cardinal.card_ord]))

noncomputable def stageKappaOrd (S : Stage) : (Cardinal.mk S.P).ord.ToType → Cardinal.{0} :=
  WellFounded.fix wellFounded_lt fun i rec =>
    Order.succ (max (max S.μ (Cardinal.mk S.P))
      (max (Cardinal.sum fun j : {j // j < i} => rec j.1 j.2)
           (Cardinal.mk S.P * Cardinal.prod fun j : {j // j < i} => Cardinal.mk (Col (rec j.1 j.2)))))

lemma stageKappaOrd_eq (S : Stage) (i : (Cardinal.mk S.P).ord.ToType) :
    stageKappaOrd S i =
      Order.succ (max (max S.μ (Cardinal.mk S.P))
        (max (Cardinal.sum fun j : {j // j < i} => stageKappaOrd S j.1)
             (Cardinal.mk S.P * Cardinal.prod fun j : {j // j < i} => Cardinal.mk (Col (stageKappaOrd S j.1))))) := by
  unfold stageKappaOrd
  rw [WellFounded.fix_eq]

noncomputable def stageKappa (S : Stage) (p : S.P) : Cardinal.{0} :=
  stageKappaOrd S (stageEnum S p)

lemma stageKappa_isRegular (S : Stage) (p : S.P) : (stageKappa S p).IsRegular := by
  unfold stageKappa
  rw [stageKappaOrd_eq]
  exact Cardinal.isRegular_succ (le_trans S.hμ (le_trans (le_max_left _ _) (le_max_left _ _)))

lemma stageKappa_gt_mu (S : Stage) (p : S.P) : S.μ < stageKappa S p := by
  unfold stageKappa
  rw [stageKappaOrd_eq]
  exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (Order.lt_succ _)

lemma stageKappaOrd_strictMono (S : Stage) : StrictMono (stageKappaOrd S) := by
  intro j i hji
  rw [stageKappaOrd_eq S i]
  have h1 : stageKappaOrd S j ≤ Cardinal.sum (fun k : {k // k < i} => stageKappaOrd S k.1) :=
    Cardinal.le_sum (fun k : {k // k < i} => stageKappaOrd S k.1) ⟨j, hji⟩
  exact lt_of_le_of_lt (le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))) (Order.lt_succ _)

lemma stageKappa_injective (S : Stage) : Function.Injective (stageKappa S) :=
  (stageKappaOrd_strictMono S).injective.comp (stageEnum S).injective

lemma stageKappa_lt_iff (S : Stage) {p q : S.P} :
    stageKappa S p < stageKappa S q ↔ stageEnum S p < stageEnum S q :=
  (stageKappaOrd_strictMono S).lt_iff_lt

lemma stageKappa_small_bound (S : Stage) (p₀ : S.P) :
    Cardinal.mk (S.P × (∀ p : {p : S.P // stageKappa S p < stageKappa S p₀}, Col (stageKappa S p.1)))
      < stageKappa S p₀ := by
  let i₀ := stageEnum S p₀
  have h1 :
      Cardinal.mk (∀ p : {p : S.P // stageKappa S p < stageKappa S p₀}, Col (stageKappa S p.1)) =
        Cardinal.prod (fun j : {j // j < i₀} => Cardinal.mk (Col (stageKappaOrd S j.1))) := by
    let eSub : {p : S.P // stageKappa S p < stageKappa S p₀} ≃ {j // j < i₀} :=
      { toFun := fun p => ⟨stageEnum S p.1, (stageKappa_lt_iff S).1 p.2⟩
        invFun := fun j => ⟨(stageEnum S).symm j.1, by
          rw [stageKappa_lt_iff, Equiv.apply_symm_apply]
          exact j.2⟩
        left_inv := fun p => Subtype.ext ((stageEnum S).symm_apply_apply p.1)
        right_inv := fun j => Subtype.ext ((stageEnum S).apply_symm_apply j.1) }
    let ePi : (∀ p : {p : S.P // stageKappa S p < stageKappa S p₀}, Col (stageKappa S p.1)) ≃
        (∀ j : {j // j < i₀}, Col (stageKappaOrd S j.1)) :=
      Equiv.piCongr eSub (fun _ => Equiv.refl _)
    rw [Cardinal.mk_congr ePi, Cardinal.mk_pi]
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, h1]
  change Cardinal.mk S.P * Cardinal.prod (fun j : {j // j < i₀} => Cardinal.mk (Col (stageKappaOrd S j.1))) <
    stageKappaOrd S i₀
  rw [stageKappaOrd_eq S i₀]
  exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (Order.lt_succ _)

noncomputable def nextStage (S : Stage) : Stage :=
  letI := S.inst
  let P' := S.P × (∀ p : S.P, Col (stageKappa S p))
  let inst' : Preorder P' :=
    { le := fun x y => x.1 ≤ y.1 ∧ ∀ p : S.P, Compat x.1 p → x.2 p ≤ y.2 p
      lt := fun x y =>
        (x.1 ≤ y.1 ∧ ∀ p : S.P, Compat x.1 p → x.2 p ≤ y.2 p) ∧
        ¬ (y.1 ≤ x.1 ∧ ∀ p : S.P, Compat y.1 p → y.2 p ≤ x.2 p)
      le_refl := fun _ => ⟨le_rfl, fun _ _ => le_rfl⟩
      le_trans := fun _ _ _ h1 h2 =>
        ⟨le_trans h1.1 h2.1, fun p hp => le_trans (h1.2 p hp) (h2.2 p (hp.mono_left h1.1))⟩
      lt_iff_le_not_ge := fun _ _ => Iff.rfl }
  { P := P'
    inst := inst'
    μ := Order.succ (max S.μ (Cardinal.mk P'))
    hμ := le_trans S.hμ (le_trans (le_max_left _ _) (Order.le_succ _)) }

def listRevPreorder : Preorder (List Bool) where
  le s t := t <+: s
  lt s t := t <+: s ∧ ¬ s <+: t
  le_refl s := List.prefix_refl s
  le_trans _ _ _ h1 h2 := List.IsPrefix.trans h2 h1
  lt_iff_le_not_ge _ _ := Iff.rfl

def stage0 : Stage where
  P := List Bool
  inst := listRevPreorder
  μ := Cardinal.aleph0
  hμ := le_rfl

noncomputable def stage : ℕ → Stage
  | 0 => stage0
  | n + 1 => nextStage (stage n)

noncomputable instance stagePreorder (n : ℕ) : Preorder (stage n).P := (stage n).inst

lemma stage_mu_mono {m n : ℕ} (h : m ≤ n) : (stage m).μ ≤ (stage n).μ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    exact le_trans ih (le_trans (le_max_left _ _) (Order.le_succ _))

lemma stageKappa_lt_next_mu (n : ℕ) (p₀ : (stage n).P) :
    stageKappa (stage n) p₀ < (stage (n + 1)).μ := by
  classical
  let S := stage n
  have hpos : ∀ p : S.P, 0 < stageKappa S p := fun p => (stageKappa_isRegular S p).pos
  let f : Col (stageKappa S p₀) → (stage (n + 1)).P :=
    fun c => (p₀, fun p =>
      if h : p = p₀ then h.symm ▸ c else Col.empty (hpos p))
  have hinj : Function.Injective f := by
    intro c₁ c₂ h
    have h2 := congrArg (fun x : (stage (n + 1)).P => x.2 p₀) h
    simpa [f] using h2
  have h1 : stageKappa S p₀ ≤ Cardinal.mk (stage (n + 1)).P :=
    le_trans (Col.mk_ge (stageKappa_isRegular S p₀).aleph0_le) (Cardinal.mk_le_of_injective hinj)
  exact lt_of_le_of_lt (le_trans h1 (le_max_right _ _)) (Order.lt_succ _)

lemma stageKappa_lt_later {n m : ℕ} (hnm : n < m) (p₀ : (stage n).P) (p : (stage m).P) :
    stageKappa (stage n) p₀ < stageKappa (stage m) p := by
  have h1 : stageKappa (stage n) p₀ < (stage (n + 1)).μ := stageKappa_lt_next_mu n p₀
  have h2 : (stage (n + 1)).μ ≤ (stage m).μ := stage_mu_mono hnm
  have h3 : (stage m).μ < stageKappa (stage m) p := stageKappa_gt_mu (stage m) p
  exact lt_trans (lt_of_lt_of_le h1 h2) h3

structure Pω where
  base : List Bool
  step : ∀ n : ℕ, ∀ p : (stage n).P, Col (stageKappa (stage n) p)

noncomputable def Pω.trunc : ∀ n : ℕ, Pω → (stage n).P
  | 0, x => x.base
  | n + 1, x => (x.trunc n, x.step n)

instance : Preorder Pω where
  le x y := ∀ n : ℕ, x.trunc n ≤ y.trunc n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 n := le_trans (h1 n) (h2 n)

lemma Pω.le_iff {x y : Pω} : x ≤ y ↔ ∀ n : ℕ, x.trunc n ≤ y.trunc n := Iff.rfl

noncomputable def Pω.withBase (s : List Bool) (x : Pω) : Pω where
  base := s
  step := x.step

lemma Pω.withBase_le {s : List Bool} {x : Pω} (hs : x.base <+: s) :
    x.withBase s ≤ x := by
  intro n
  induction n with
  | zero => exact hs
  | succ n ih => exact ⟨ih, fun _ _ => le_rfl⟩

noncomputable def Pω.replaceStep (x : Pω) (n₀ : ℕ) (p₀ : (stage n₀).P)
    (c : Col (stageKappa (stage n₀) p₀)) : Pω where
  base := x.base
  step := fun n =>
    if h : n = n₀ then
      h.symm ▸ (fun p : (stage n₀).P =>
        @dite _ (p = p₀) (Classical.propDecidable _) (fun hp => hp.symm ▸ c) (fun _ => x.step n₀ p))
    else
      x.step n

lemma Pω.replaceStep_trunc_le {x : Pω} {n₀ : ℕ} {p₀ : (stage n₀).P}
    {c : Col (stageKappa (stage n₀) p₀)} (hc : c ≤ x.step n₀ p₀) :
    x.replaceStep n₀ p₀ c ≤ x := by
  intro m
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    refine ⟨ih, ?_⟩
    intro p _
    change (x.replaceStep n₀ p₀ c).step m p ≤ x.step m p
    by_cases hm : m = n₀
    · subst hm
      simp only [Pω.replaceStep, dite_true]
      by_cases hp : p = p₀
      · subst hp
        simpa using hc
      · simp [hp]
    · simp [Pω.replaceStep, hm]

lemma Pω.replaceStep_trunc_eq {x : Pω} {n₀ : ℕ} {p₀ : (stage n₀).P}
    {c : Col (stageKappa (stage n₀) p₀)} {m : ℕ} (hm : m ≤ n₀) :
    (x.replaceStep n₀ p₀ c).trunc m = x.trunc m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : m < n₀ := hm
    have hne : m ≠ n₀ := ne_of_lt hlt
    change ((x.replaceStep n₀ p₀ c).trunc m, (x.replaceStep n₀ p₀ c).step m) = (x.trunc m, x.step m)
    rw [ih (le_of_lt hlt)]
    simp [Pω.replaceStep, hne]

lemma Pω.replaceStep_step_self (x : Pω) (n₀ : ℕ) (p₀ : (stage n₀).P)
    (c : Col (stageKappa (stage n₀) p₀)) :
    (x.replaceStep n₀ p₀ c).step n₀ p₀ = c := by
  simp [Pω.replaceStep]

noncomputable def Pω.liftTrunc : ∀ (n : ℕ), (stage n).P → Pω → Pω
  | 0, r, x => x.withBase r
  | n + 1, r, x =>
    let y := Pω.liftTrunc n r.1 x
    { base := y.base
      step := fun m => if h : m = n then h ▸ r.2 else y.step m }

lemma Pω.liftTrunc_trunc_self : ∀ (n : ℕ) (r : (stage n).P) (x : Pω),
    (Pω.liftTrunc n r x).trunc n = r
  | 0, _, _ => rfl
  | n + 1, r, x => by
    change ((Pω.liftTrunc (n + 1) r x).trunc n, (Pω.liftTrunc (n + 1) r x).step n) = (r.1, r.2)
    have h1 : ∀ m ≤ n, (Pω.liftTrunc (n + 1) r x).trunc m = (Pω.liftTrunc n r.1 x).trunc m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have hlt : m < n := hm
        have hne : m ≠ n := ne_of_lt hlt
        change ((Pω.liftTrunc (n + 1) r x).trunc m, (Pω.liftTrunc (n + 1) r x).step m) =
          ((Pω.liftTrunc n r.1 x).trunc m, (Pω.liftTrunc n r.1 x).step m)
        rw [ih (le_of_lt hlt)]
        simp [Pω.liftTrunc, hne]
    rw [h1 n le_rfl, Pω.liftTrunc_trunc_self n r.1 x]
    simp [Pω.liftTrunc]

lemma Pω.liftTrunc_step_ge : ∀ (n m : ℕ) (r : (stage n).P) (x : Pω),
    n ≤ m → (Pω.liftTrunc n r x).step m = x.step m
  | 0, _, _, _, _ => rfl
  | n + 1, m, r, x, hnm => by
    have hne : m ≠ n := ne_of_gt hnm
    simp only [Pω.liftTrunc, hne, dite_false]
    exact Pω.liftTrunc_step_ge n m r.1 x (le_of_lt hnm)

lemma Pω.trunc_le_of_le : ∀ {n m : ℕ} (h : m ≤ n) {r₁ r₂ : (stage n).P},
    r₁ ≤ r₂ → ∀ (x₁ x₂ : Pω), x₁.trunc n = r₁ → x₂.trunc n = r₂ → x₁.trunc m ≤ x₂.trunc m := by
  intro n m h
  induction h with
  | refl =>
    intro r₁ r₂ hr x₁ x₂ h1 h2
    rw [h1, h2]
    exact hr
  | @step k hmk ih =>
    intro r₁ r₂ hr x₁ x₂ h1 h2
    have hx1 : x₁.trunc k = r₁.1 := by
      have := congrArg Prod.fst h1
      exact this
    have hx2 : x₂.trunc k = r₂.1 := by
      have := congrArg Prod.fst h2
      exact this
    exact ih hr.1 x₁ x₂ hx1 hx2

lemma Pω.liftTrunc_le {n : ℕ} {r : (stage n).P} {x : Pω} (hr : r ≤ x.trunc n) :
    Pω.liftTrunc n r x ≤ x := by
  intro m
  by_cases hmn : m ≤ n
  · exact Pω.trunc_le_of_le hmn hr (Pω.liftTrunc n r x) x (Pω.liftTrunc_trunc_self n r x) rfl
  · push_neg at hmn
    induction m with
    | zero => omega
    | succ m ih =>
      have hmn' : n ≤ m := Nat.le_of_lt_succ hmn
      have ih' : (Pω.liftTrunc n r x).trunc m ≤ x.trunc m := by
        by_cases hlt : n < m
        · exact ih hlt
        · have heq : m = n := le_antisymm (Nat.le_of_not_lt hlt) hmn'
          subst heq
          rw [Pω.liftTrunc_trunc_self]
          exact hr
      refine ⟨ih', fun p _ => ?_⟩
      change (Pω.liftTrunc n r x).step m p ≤ x.step m p
      rw [Pω.liftTrunc_step_ge n m r x hmn']

noncomputable def U (n : ℕ) (p : (stage n).P) : RegOpen Pω :=
  reg {x : Pω | x.trunc n ≤ p}

noncomputable def Fsub : CompleteSubalg (RegOpen Pω) :=
  CompleteSubalg.gen {u : RegOpen Pω | ∃ (n : ℕ) (p : (stage n).P), u = U n p}

noncomputable def A1sub : CompleteSubalg (RegOpen Pω) :=
  CompleteSubalg.gen {u : RegOpen Pω | ∃ s : List Bool, u = U 0 s}

lemma A1sub_le_Fsub : A1sub.carrier ⊆ Fsub.carrier :=
  CompleteSubalg.gen_mono (by rintro _ ⟨s, rfl⟩; exact ⟨0, s, rfl⟩)

lemma U_mem_Fsub (n : ℕ) (p : (stage n).P) : U n p ∈ Fsub.carrier :=
  CompleteSubalg.subset_gen _ ⟨n, p, rfl⟩

lemma U0_mem_A1sub (s : List Bool) : U 0 s ∈ A1sub.carrier :=
  CompleteSubalg.subset_gen _ ⟨s, rfl⟩

lemma mem_U_of_le {n : ℕ} {p : (stage n).P} {x : Pω} (hx : x.trunc n ≤ p) :
    x ∈ (U n p).carrier := by
  intro q hqx
  exact ⟨q, le_rfl, le_trans (hqx n) hx⟩

def CollapseProp {B : Type u} [CompleteBooleanAlgebra B] (κ : Cardinal.{0}) (x : B) : Prop :=
  ∃ b : κ.out → (Order.succ κ).out → B,
    (∀ a β₁ β₂, β₁ ≠ β₂ → b a β₁ ⊓ b a β₂ = ⊥) ∧
    (∀ β, (⨆ a, b a β) = x)

lemma CollapseProp.map_iso {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{0}}
    (e : B ≃o B) {x : B} (hx : CollapseProp κ x) : CollapseProp κ (e x) := by
  obtain ⟨b, hanti, hsup⟩ := hx
  refine ⟨fun a β => e (b a β), ?_, ?_⟩
  · intro a β₁ β₂ hne
    rw [← map_inf, hanti a β₁ β₂ hne, map_bot]
  · intro β
    rw [← map_iSup, hsup β]

lemma CollapseProp.mono_of_le {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{0}}
    {x y : B} (hyx : y ≤ x) (hx : CollapseProp κ x) : CollapseProp κ y := by
  obtain ⟨b, hanti, hsup⟩ := hx
  refine ⟨fun a β => b a β ⊓ y, ?_, ?_⟩
  · intro a β₁ β₂ hne
    have hle : (b a β₁ ⊓ y) ⊓ (b a β₂ ⊓ y) ≤ ⊥ :=
      calc (b a β₁ ⊓ y) ⊓ (b a β₂ ⊓ y)
          ≤ b a β₁ ⊓ b a β₂ := inf_le_inf inf_le_left inf_le_left
        _ = ⊥ := hanti a β₁ β₂ hne
    exact le_bot_iff.1 hle
  · intro β
    rw [← iSup_inf_eq, hsup β, inf_eq_right.2 hyx]

lemma CollapseProp.of_subalg {B : Type u} [CompleteBooleanAlgebra B]
    (A : CompleteSubalg B) {κ : Cardinal.{0}} {x : A.Elem}
    (hx : CollapseProp κ x) : CollapseProp κ x.val := by
  obtain ⟨b, hanti, hsup⟩ := hx
  refine ⟨fun a β => (b a β).val, ?_, ?_⟩
  · intro a β₁ β₂ hne
    have h := congrArg CompleteSubalg.Elem.val (hanti a β₁ β₂ hne)
    rwa [CompleteSubalg.val_inf, CompleteSubalg.val_bot] at h
  · intro β
    have h := congrArg CompleteSubalg.Elem.val (hsup β)
    rw [CompleteSubalg.val_iSup] at h
    exact h

lemma collapse_U_in_Fsub (n : ℕ) (p₀ : (stage n).P) :
    CollapseProp (stageKappa (stage n) p₀) (⟨U n p₀, U_mem_Fsub n p₀⟩ : Fsub.Elem) := by
  let κ := stageKappa (stage n) p₀
  have hκ : κ.IsRegular := stageKappa_isRegular (stage n) p₀
  let D : κ.out → (Order.succ κ).out → Set Pω :=
    fun a β => {x : Pω | x.trunc n ≤ p₀ ∧ (x.step n p₀).fn a = some β}
  have hD_down : ∀ a β, IsDownset (D a β) := by
    intro a β x y ⟨hx1, hx2⟩ hyx
    have hy1 : y.trunc n ≤ p₀ := le_trans (hyx n) hx1
    have hcompat : Compat (y.trunc n) p₀ := Compat.refl_of_le hy1
    have hstep : y.step n p₀ ≤ x.step n p₀ := (hyx (n + 1)).2 p₀ hcompat
    exact ⟨hy1, hstep a β hx2⟩
  let b : κ.out → (Order.succ κ).out → RegOpen Pω := fun a β => reg (D a β)
  have hb_mem : ∀ a β, b a β ∈ Fsub.carrier := by
    intro a β
    let S : Set (RegOpen Pω) :=
      {u | ∃ q : (stage (n + 1)).P, (q.1 ≤ p₀ ∧ (q.2 p₀).fn a = some β) ∧ u = U (n + 1) q}
    have hS_sub : S ⊆ Fsub.carrier := by
      rintro _ ⟨q, _, rfl⟩
      exact U_mem_Fsub (n + 1) q
    have heq : b a β = sSup S := by
      apply RegOpen.ext
      apply Set.Subset.antisymm
      · intro x hx
        rw [RegOpen.mem_sSup_iff]
        intro q hqx
        obtain ⟨r, hrq, hrD⟩ := hx q hqx
        exact ⟨r, hrq, U (n + 1) (r.trunc (n + 1)), ⟨r.trunc (n + 1), hrD, rfl⟩, mem_U_of_le le_rfl⟩
      · intro x hx q hqx
        obtain ⟨r, hrq, u, ⟨s, hs, rfl⟩, hru⟩ := RegOpen.mem_sSup_iff.1 hx q hqx
        obtain ⟨t, htr, hts⟩ := hru r le_rfl
        have ht1 : t.trunc n ≤ p₀ := le_trans hts.1 hs.1
        have ht2 : (t.step n p₀).fn a = some β :=
          hts.2 p₀ (Compat.refl_of_le ht1) a β hs.2
        exact ⟨t, le_trans htr hrq, ⟨ht1, ht2⟩⟩
    rw [heq]
    exact Fsub.sSup_mem hS_sub
  refine ⟨fun a β => ⟨b a β, hb_mem a β⟩, ?_, ?_⟩
  · intro a β₁ β₂ hne
    apply CompleteSubalg.Elem.ext
    rw [CompleteSubalg.val_inf, CompleteSubalg.val_bot]
    apply RegOpen.ext
    ext x
    rw [RegOpen.mem_inf]
    simp only [RegOpen.not_mem_bot, iff_false]
    rintro ⟨hx1, hx2⟩
    obtain ⟨x₁, hx₁x, hx₁D⟩ := hx1 x le_rfl
    obtain ⟨x₂, hx₂x₁, hx₂D⟩ := hx2 x₁ hx₁x
    have h1 := hD_down a β₁ hx₁D hx₂x₁
    have hEq : some β₁ = some β₂ := h1.2.symm.trans hx₂D.2
    exact hne (Option.some.inj hEq)
  · intro β
    apply CompleteSubalg.Elem.ext
    rw [CompleteSubalg.val_iSup]
    apply le_antisymm
    · refine iSup_le fun a => ?_
      rw [RegOpen.le_iff]
      intro x hx q hqx
      obtain ⟨r, hrq, hrD⟩ := hx q hqx
      exact ⟨r, hrq, hrD.1⟩
    · rw [RegOpen.le_iff]
      intro x hx
      rw [RegOpen.mem_iSup_iff]
      intro q hqx
      obtain ⟨r, hrq, hrp⟩ := hx q hqx
      obtain ⟨a, ha⟩ := Col.exists_not_dom (r.step n p₀)
      let c := Col.extendAt hκ.aleph0_le (r.step n p₀) a ha β
      let t := r.replaceStep n p₀ c
      have htr : t ≤ r := Pω.replaceStep_trunc_le (Col.extendAt_le hκ.aleph0_le _ a ha β)
      have ht1 : t.trunc n ≤ p₀ := by
        rw [Pω.replaceStep_trunc_eq le_rfl]
        exact hrp
      have ht2 : (t.step n p₀).fn a = some β := by
        rw [Pω.replaceStep_step_self]
        exact Col.extendAt_apply hκ.aleph0_le _ a ha β
      have ht_mem : t ∈ (b a β).carrier := subset_reg (hD_down a β) ⟨ht1, ht2⟩
      exact ⟨t, le_trans htr hrq, a, ht_mem⟩

section NotCollapse

variable (n : ℕ) (p₀ : (stage n).P)

abbrev SmallIdx := {p : (stage n).P // stageKappa (stage n) p < stageKappa (stage n) p₀}
abbrev BigIdx := {p : (stage n).P // stageKappa (stage n) p₀ < stageKappa (stage n) p}

abbrev PSmall := (stage n).P × (∀ p : SmallIdx n p₀, Col (stageKappa (stage n) p.1))

structure PBig where
  cur : ∀ p : BigIdx n p₀, Col (stageKappa (stage n) p.1)
  later : ∀ m : ℕ, ∀ p : (stage (n + 1 + m)).P, Col (stageKappa (stage (n + 1 + m)) p)

instance : Preorder (PBig n p₀) where
  le q₁ q₂ := (∀ p, q₁.cur p ≤ q₂.cur p) ∧ (∀ m p, q₁.later m p ≤ q₂.later m p)
  le_refl _ := ⟨fun _ => le_rfl, fun _ _ => le_rfl⟩
  le_trans _ _ _ h1 h2 :=
    ⟨fun p => le_trans (h1.1 p) (h2.1 p), fun m p => le_trans (h1.2 m p) (h2.2 m p)⟩

lemma PBig.exists_lowerBound {ι : Type}
    (hι : Cardinal.mk ι ≤ stageKappa (stage n) p₀)
    (G : ι → PBig n p₀) (q₀ : PBig n p₀)
    (hq₀ : ∀ i, G i ≤ q₀)
    (hcomp : ∀ i j, G i ≤ G j ∨ G j ≤ G i) :
    ∃ g : PBig n p₀, g ≤ q₀ ∧ ∀ i, g ≤ G i := by
  have hcur : ∀ p : BigIdx n p₀,
      ∃ c : Col (stageKappa (stage n) p.1), c ≤ q₀.cur p ∧ ∀ i, c ≤ (G i).cur p := by
    intro p
    exact Col.exists_lowerBound (stageKappa_isRegular (stage n) p.1)
      (lt_of_le_of_lt hι p.2) (fun i => (G i).cur p) (q₀.cur p)
      (fun i => (hq₀ i).1 p)
      (fun i j => (hcomp i j).elim (fun h => Or.inl (h.1 p)) (fun h => Or.inr (h.1 p)))
  have hlater : ∀ m : ℕ, ∀ p : (stage (n + 1 + m)).P,
      ∃ c : Col (stageKappa (stage (n + 1 + m)) p), c ≤ q₀.later m p ∧ ∀ i, c ≤ (G i).later m p := by
    intro m p
    have hlt : stageKappa (stage n) p₀ < stageKappa (stage (n + 1 + m)) p :=
      stageKappa_lt_later (by omega) p₀ p
    exact Col.exists_lowerBound (stageKappa_isRegular (stage (n + 1 + m)) p)
      (lt_of_le_of_lt hι hlt) (fun i => (G i).later m p) (q₀.later m p)
      (fun i => (hq₀ i).2 m p)
      (fun i j => (hcomp i j).elim (fun h => Or.inl (h.2 m p)) (fun h => Or.inr (h.2 m p)))
  refine ⟨⟨fun p => Classical.choose (hcur p), fun m p => Classical.choose (hlater m p)⟩, ?_, ?_⟩
  · exact ⟨fun p => (Classical.choose_spec (hcur p)).1,
           fun m p => (Classical.choose_spec (hlater m p)).1⟩
  · intro i
    exact ⟨fun p => (Classical.choose_spec (hcur p)).2 i,
           fun m p => (Classical.choose_spec (hlater m p)).2 i⟩

noncomputable def smallOf (x : Pω) : PSmall n p₀ :=
  (x.trunc n, fun p => x.step n p.1)

noncomputable def bigOf (x : Pω) : PBig n p₀ :=
  ⟨fun p => x.step n p.1, fun m p => x.step (n + 1 + m) p⟩

noncomputable def combine (s : PSmall n p₀) (q : PBig n p₀) : Pω :=
  let y := Pω.liftTrunc n s.1 ⟨[], fun m p => Col.empty (stageKappa_isRegular (stage m) p).pos⟩
  { base := y.base
    step := fun m =>
      if hlt : m < n then
        y.step m
      else if heq : m = n then
        heq ▸ fun p =>
          if h1 : stageKappa (stage n) p < stageKappa (stage n) p₀ then
            s.2 ⟨p, h1⟩
          else if h2 : stageKappa (stage n) p₀ < stageKappa (stage n) p then
            q.cur ⟨p, h2⟩
          else
            Col.empty (stageKappa_isRegular (stage n) p).pos
      else
        have hgt : n + 1 + (m - (n + 1)) = m := by omega
        hgt ▸ q.later (m - (n + 1)) }

lemma combine_trunc_le_n (s : PSmall n p₀) (q : PBig n p₀) :
    ∀ k ≤ n, (combine n p₀ s q).trunc k =
      (Pω.liftTrunc n s.1 ⟨[], fun m p => Col.empty (stageKappa_isRegular (stage m) p).pos⟩).trunc k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < n := hk
    change ((combine n p₀ s q).trunc k, (combine n p₀ s q).step k) = _
    rw [ih (le_of_lt hlt)]
    simp [combine, hlt]
    rfl

lemma combine_trunc_n (s : PSmall n p₀) (q : PBig n p₀) :
    (combine n p₀ s q).trunc n = s.1 := by
  rw [combine_trunc_le_n n p₀ s q n le_rfl, Pω.liftTrunc_trunc_self]

lemma combine_step_n_small (s : PSmall n p₀) (q : PBig n p₀) (p : SmallIdx n p₀) :
    (combine n p₀ s q).step n p.1 = s.2 p := by
  simp [combine, p.2]

lemma combine_step_n_big (s : PSmall n p₀) (q : PBig n p₀) (p : BigIdx n p₀) :
    (combine n p₀ s q).step n p.1 = q.cur p := by
  have hnot : ¬ stageKappa (stage n) p.1 < stageKappa (stage n) p₀ := not_lt.2 (le_of_lt p.2)
  simp [combine, hnot, p.2]

lemma combine_step_later (s : PSmall n p₀) (q : PBig n p₀) (m : ℕ) :
    (combine n p₀ s q).step (n + 1 + m) = q.later m := by
  have h1 : ¬ (n + 1 + m < n) := by omega
  have h2 : n + 1 + m ≠ n := by omega
  simp only [combine, h1, h2, dite_false]
  have hrec : ∀ (k : ℕ) (_ : k = m) (hgt : n + 1 + k = n + 1 + m),
      (hgt ▸ q.later k : ∀ p : (stage (n + 1 + m)).P, Col (stageKappa (stage (n + 1 + m)) p)) =
        q.later m := by
    rintro _ rfl _
    rfl
  exact hrec (n + 1 + m - (n + 1)) (by omega) _

lemma combine_mono (s : PSmall n p₀) {q₁ q₂ : PBig n p₀} (hq : q₁ ≤ q₂) :
    combine n p₀ s q₁ ≤ combine n p₀ s q₂ := by
  intro k
  by_cases hkn : k ≤ n
  · rw [combine_trunc_le_n n p₀ s q₁ k hkn, combine_trunc_le_n n p₀ s q₂ k hkn]
  · push_neg at hkn
    induction k with
    | zero => omega
    | succ k ih =>
      have hkn' : n ≤ k := Nat.le_of_lt_succ hkn
      have ih' : (combine n p₀ s q₁).trunc k ≤ (combine n p₀ s q₂).trunc k := by
        by_cases hlt : n < k
        · exact ih hlt
        · have heq : k = n := le_antisymm (Nat.le_of_not_lt hlt) hkn'
          subst k
          rw [combine_trunc_n, combine_trunc_n]
      refine ⟨ih', fun p _ => ?_⟩
      by_cases heq : k = n
      · subst k
        change (combine n p₀ s q₁).step n p ≤ (combine n p₀ s q₂).step n p
        by_cases h1 : stageKappa (stage n) p < stageKappa (stage n) p₀
        · rw [combine_step_n_small n p₀ s q₁ ⟨p, h1⟩, combine_step_n_small n p₀ s q₂ ⟨p, h1⟩]
        · by_cases h2 : stageKappa (stage n) p₀ < stageKappa (stage n) p
          · rw [combine_step_n_big n p₀ s q₁ ⟨p, h2⟩, combine_step_n_big n p₀ s q₂ ⟨p, h2⟩]
            exact hq.1 ⟨p, h2⟩
          · simp [combine, h1, h2]
      · obtain ⟨m, hm⟩ : ∃ m, k = n + 1 + m := ⟨k - (n + 1), by omega⟩
        subst k
        change (combine n p₀ s q₁).step (n + 1 + m) p ≤ (combine n p₀ s q₂).step (n + 1 + m) p
        rw [combine_step_later, combine_step_later]
        exact hq.2 m p

lemma combine_self_le {x : Pω} (hperp : ¬ Compat (x.trunc n) p₀) :
    combine n p₀ (smallOf n p₀ x) (bigOf n p₀ x) ≤ x := by
  intro k
  by_cases hkn : k ≤ n
  · exact Pω.trunc_le_of_le hkn (by rw [combine_trunc_n]; exact le_rfl)
      (combine n p₀ (smallOf n p₀ x) (bigOf n p₀ x)) x rfl rfl
  · push_neg at hkn
    induction k with
    | zero => omega
    | succ k ih =>
      have hkn' : n ≤ k := Nat.le_of_lt_succ hkn
      have ih' : (combine n p₀ (smallOf n p₀ x) (bigOf n p₀ x)).trunc k ≤ x.trunc k := by
        by_cases hlt : n < k
        · exact ih hlt
        · have heq : k = n := le_antisymm (Nat.le_of_not_lt hlt) hkn'
          subst k
          rw [combine_trunc_n]
          exact le_rfl
      refine ⟨ih', fun p hp => ?_⟩
      by_cases heq : k = n
      · subst k
        change (combine n p₀ (smallOf n p₀ x) (bigOf n p₀ x)).step n p ≤ x.step n p
        by_cases h1 : stageKappa (stage n) p < stageKappa (stage n) p₀
        · rw [combine_step_n_small n p₀ _ _ ⟨p, h1⟩]
          exact le_rfl
        · by_cases h2 : stageKappa (stage n) p₀ < stageKappa (stage n) p
          · rw [combine_step_n_big n p₀ _ _ ⟨p, h2⟩]
            exact le_rfl
          · have heqp : p = p₀ := stageKappa_injective (stage n) (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
            subst p
            change Compat ((combine n p₀ (smallOf n p₀ x) (bigOf n p₀ x)).trunc n) p₀ at hp
            rw [combine_trunc_n] at hp
            exact (hperp hp).elim
      · obtain ⟨m, hm⟩ : ∃ m, k = n + 1 + m := ⟨k - (n + 1), by omega⟩
        subst k
        change (combine n p₀ (smallOf n p₀ x) (bigOf n p₀ x)).step (n + 1 + m) p ≤ x.step (n + 1 + m) p
        rw [combine_step_later]
        exact le_rfl

lemma combine_replace_le {x₀ x' : Pω} {qstar : PBig n p₀}
    (hperp : ¬ Compat (x₀.trunc n) p₀)
    (hle : x' ≤ combine n p₀ (smallOf n p₀ x₀) qstar) :
    ∃ q'' : PBig n p₀, q'' ≤ qstar ∧ combine n p₀ (smallOf n p₀ x') q'' ≤ x' := by
  classical
  let q'' : PBig n p₀ :=
    { cur := fun p => if Compat (x'.trunc n) p.1 then x'.step n p.1 else qstar.cur p
      later := fun m p =>
        if Compat (x'.trunc (n + 1 + m)) p then x'.step (n + 1 + m) p else qstar.later m p }
  have hq'' : q'' ≤ qstar := by
    refine ⟨fun p => ?_, fun m p => ?_⟩
    · dsimp [q'']
      split_ifs with hc
      · have hstep : x'.step n p.1 ≤ (combine n p₀ (smallOf n p₀ x₀) qstar).step n p.1 :=
          (hle (n + 1)).2 p.1 hc
        rwa [combine_step_n_big] at hstep
      · exact le_rfl
    · dsimp [q'']
      split_ifs with hc
      · have hstep : x'.step (n + 1 + m) p ≤ (combine n p₀ (smallOf n p₀ x₀) qstar).step (n + 1 + m) p :=
          (hle (n + 1 + m + 1)).2 p hc
        rwa [combine_step_later] at hstep
      · exact le_rfl
  have hcomb : combine n p₀ (smallOf n p₀ x') q'' ≤ x' := by
    intro k
    by_cases hkn : k ≤ n
    · exact Pω.trunc_le_of_le hkn (by rw [combine_trunc_n]; exact le_rfl)
        (combine n p₀ (smallOf n p₀ x') q'') x' rfl rfl
    · push_neg at hkn
      induction k with
      | zero => omega
      | succ k ih =>
        have hkn' : n ≤ k := Nat.le_of_lt_succ hkn
        have ih' : (combine n p₀ (smallOf n p₀ x') q'').trunc k ≤ x'.trunc k := by
          by_cases hlt : n < k
          · exact ih hlt
          · have heq : k = n := le_antisymm (Nat.le_of_not_lt hlt) hkn'
            subst k
            rw [combine_trunc_n]
            exact le_rfl
        refine ⟨ih', fun p hp => ?_⟩
        have hpx' : Compat (x'.trunc k) p := hp.mono_left ih'
        by_cases heq : k = n
        · subst k
          change (combine n p₀ (smallOf n p₀ x') q'').step n p ≤ x'.step n p
          by_cases h1 : stageKappa (stage n) p < stageKappa (stage n) p₀
          · rw [combine_step_n_small n p₀ _ _ ⟨p, h1⟩]
            exact le_rfl
          · by_cases h2 : stageKappa (stage n) p₀ < stageKappa (stage n) p
            · rw [combine_step_n_big n p₀ _ _ ⟨p, h2⟩]
              simp [q'', hpx']
            · have heqp : p = p₀ := stageKappa_injective (stage n) (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
              subst heqp
              have hx'0 : x'.trunc n ≤ x₀.trunc n := by
                have := hle n
                rwa [combine_trunc_n] at this
              exact (hperp (hpx'.mono_left hx'0)).elim
        · obtain ⟨m, hm⟩ : ∃ m, k = n + 1 + m := ⟨k - (n + 1), by omega⟩
          subst k
          change (combine n p₀ (smallOf n p₀ x') q'').step (n + 1 + m) p ≤ x'.step (n + 1 + m) p
          rw [combine_step_later]
          simp [q'', hpx']
  exact ⟨q'', hq'', hcomb⟩

lemma not_collapse_disjoint (y : RegOpen Pω) (hyne : y ≠ ⊥) (hdisj : y ⊓ U n p₀ = ⊥) :
    ¬ CollapseProp (stageKappa (stage n) p₀) y := by
  intro hcol
  obtain ⟨b, hanti, hsup⟩ := hcol
  obtain ⟨x_init, hx_init⟩ := RegOpen.ne_bot_iff.1 hyne
  have hnotU : x_init ∉ (U n p₀).carrier := by
    intro hmem
    have hmem' : x_init ∈ (y ⊓ U n p₀).carrier := RegOpen.mem_inf.2 ⟨hx_init, hmem⟩
    rw [hdisj] at hmem'
    exact RegOpen.not_mem_bot hmem'
  have hex_perp : ∃ x₀ ≤ x_init, ¬ Compat (x₀.trunc n) p₀ := by
    have h1 : ∃ x₀ ≤ x_init, ∀ r ≤ x₀, ¬ r.trunc n ≤ p₀ := by
      by_contra hno
      push_neg at hno
      exact hnotU hno
    obtain ⟨x₀, hx₀, hno⟩ := h1
    refine ⟨x₀, hx₀, ?_⟩
    rintro ⟨r, hr1, hr2⟩
    have hlift := Pω.liftTrunc_le hr1
    have htr := Pω.liftTrunc_trunc_self n r x₀
    exact hno (Pω.liftTrunc n r x₀) hlift (by rw [htr]; exact hr2)
  obtain ⟨x₀, hx₀_le, hperp⟩ := hex_perp
  have hx₀y : x₀ ∈ y.carrier := y.isRegOpen.1 hx_init hx₀_le
  let κ := stageKappa (stage n) p₀
  have hκ_inf : Cardinal.aleph0 ≤ κ := (stageKappa_isRegular (stage n) p₀).aleph0_le
  let IdxType := PSmall n p₀ × κ.out
  have hIdx_le : Cardinal.mk IdxType ≤ κ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_out]
    exact Cardinal.mul_le_of_le hκ_inf (le_of_lt (stageKappa_small_bound (stage n) p₀)) le_rfl
  let I := (Cardinal.mk IdxType).ord.ToType
  have hI_le : Cardinal.mk I ≤ κ := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact hIdx_le
  let enumI : I ≃ IdxType :=
    Classical.choice (Cardinal.eq.1 (by rw [Cardinal.mk_toType, Cardinal.card_ord]))
  let q₀ : PBig n p₀ := bigOf n p₀ x₀
  classical
  let qStep : I → PBig n p₀ :=
    WellFounded.fix wellFounded_lt fun i rec =>
      if h : (∀ j (hj : j < i), rec j hj ≤ q₀) ∧
          (∀ j₁ j₂ (h1 : j₁ < i) (h2 : j₂ < i), rec j₁ h1 ≤ rec j₂ h2 ∨ rec j₂ h2 ≤ rec j₁ h1) then
        have hsub_le : Cardinal.mk {j : I // j < i} ≤ κ :=
          le_trans (Cardinal.mk_subtype_le _) hI_le
        let qlb := Classical.choose (PBig.exists_lowerBound n p₀ hsub_le
          (fun j : {j : I // j < i} => rec j.1 j.2) q₀
          (fun j => h.1 j.1 j.2)
          (fun j₁ j₂ => h.2 j₁.1 j₂.1 j₁.2 j₂.2))
        let sa := enumI i
        if hex : ∃ q' : PBig n p₀, q' ≤ qlb ∧ ∃ β : (Order.succ κ).out,
            combine n p₀ sa.1 q' ∈ (b sa.2 β).carrier then
          Classical.choose hex
        else
          qlb
      else
        q₀
  have hqStep_prop : ∀ i : I, qStep i ≤ q₀ ∧ ∀ j < i, qStep i ≤ qStep j := by
    intro i
    refine wellFounded_lt.induction (C := fun i => qStep i ≤ q₀ ∧ ∀ j < i, qStep i ≤ qStep j) i ?_
    intro i ih
    have hcond : (∀ j (hj : j < i), qStep j ≤ q₀) ∧
        (∀ j₁ j₂ (h1 : j₁ < i) (h2 : j₂ < i), qStep j₁ ≤ qStep j₂ ∨ qStep j₂ ≤ qStep j₁) := by
      refine ⟨fun j hj => (ih j hj).1, fun j₁ j₂ h1 h2 => ?_⟩
      rcases le_total j₁ j₂ with hle | hle
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl le_rfl
        · exact Or.inr ((ih j₂ h2).2 j₁ hlt)
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl le_rfl
        · exact Or.inl ((ih j₁ h1).2 j₂ hlt)
    have hsub_le : Cardinal.mk {j : I // j < i} ≤ κ :=
      le_trans (Cardinal.mk_subtype_le _) hI_le
    have hEq : qStep i =
        let qlb := Classical.choose (PBig.exists_lowerBound n p₀ hsub_le
          (fun j : {j : I // j < i} => qStep j.1) q₀
          (fun j => hcond.1 j.1 j.2)
          (fun j₁ j₂ => hcond.2 j₁.1 j₂.1 j₁.2 j₂.2))
        let sa := enumI i
        if hex : ∃ q' : PBig n p₀, q' ≤ qlb ∧ ∃ β : (Order.succ κ).out,
            combine n p₀ sa.1 q' ∈ (b sa.2 β).carrier then
          Classical.choose hex
        else
          qlb := by
      change WellFounded.fix wellFounded_lt _ i = _
      rw [WellFounded.fix_eq]
      split_ifs
      all_goals first | rfl | exact absurd hcond ‹_› | exact absurd ‹_› ‹_›
    rw [hEq]
    dsimp only
    set qlb := Classical.choose (PBig.exists_lowerBound n p₀ hsub_le
      (fun j : {j : I // j < i} => qStep j.1) q₀
      (fun j => hcond.1 j.1 j.2)
      (fun j₁ j₂ => hcond.2 j₁.1 j₂.1 j₁.2 j₂.2))
    have hqlb : qlb ≤ q₀ ∧ ∀ j : {j : I // j < i}, qlb ≤ qStep j.1 :=
      Classical.choose_spec (PBig.exists_lowerBound n p₀ hsub_le
        (fun j : {j : I // j < i} => qStep j.1) q₀
        (fun j => hcond.1 j.1 j.2)
        (fun j₁ j₂ => hcond.2 j₁.1 j₂.1 j₁.2 j₂.2))
    split_ifs with hex
    · have hch : Classical.choose hex ≤ qlb := (Classical.choose_spec hex).1
      exact ⟨le_trans hch hqlb.1, fun j hj => le_trans hch (hqlb.2 ⟨j, hj⟩)⟩
    · exact ⟨hqlb.1, fun j hj => hqlb.2 ⟨j, hj⟩⟩
  have hqStep_comp : ∀ i j : I, qStep i ≤ qStep j ∨ qStep j ≤ qStep i := by
    intro i j
    rcases le_total i j with hle | hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl le_rfl
      · exact Or.inr ((hqStep_prop j).2 i hlt)
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl le_rfl
      · exact Or.inl ((hqStep_prop i).2 j hlt)
  obtain ⟨qstar, hqstar_q0, hqstar_le⟩ :=
    PBig.exists_lowerBound n p₀ hI_le qStep q₀ (fun i => (hqStep_prop i).1) hqStep_comp
  let chosenBeta : I → Option (Order.succ κ).out := fun i =>
    if h : ∃ β : (Order.succ κ).out,
        combine n p₀ (enumI i).1 (qStep i) ∈ (b (enumI i).2 β).carrier then
      some (Classical.choose h)
    else
      none
  let S : Set (Order.succ κ).out := {β | ∃ i : I, chosenBeta i = some β}
  have hS_lt : Cardinal.mk S < Order.succ κ := by
    have hsurj : Cardinal.mk S ≤ Cardinal.mk I := by
      have hf : ∀ β : S, ∃ i : I, chosenBeta i = some β.1 := fun β => β.2
      let g : S → I := fun β => Classical.choose (hf β)
      have hginj : Function.Injective g := by
        intro β₁ β₂ h
        have h1 := Classical.choose_spec (hf β₁)
        have h2 := Classical.choose_spec (hf β₂)
        change chosenBeta (g β₁) = some β₁.1 at h1
        change chosenBeta (g β₂) = some β₂.1 at h2
        rw [h] at h1
        rw [h1] at h2
        exact Subtype.ext (Option.some.inj h2)
      exact Cardinal.mk_le_of_injective hginj
    exact lt_of_le_of_lt (le_trans hsurj hI_le) (Order.lt_succ κ)
  have hex_beta0 : ∃ β₀ : (Order.succ κ).out, β₀ ∉ S := by
    by_contra hno
    push_neg at hno
    have hfull : S = Set.univ := Set.eq_univ_of_forall hno
    have hmk : Cardinal.mk S = Order.succ κ := by
      rw [hfull, Cardinal.mk_univ, Cardinal.mk_out]
    exact lt_irrefl _ (hmk ▸ hS_lt)
  obtain ⟨β₀, hβ₀_notS⟩ := hex_beta0
  have hcomb_mem_y : combine n p₀ (smallOf n p₀ x₀) qstar ∈ y.carrier := by
    have h1 : combine n p₀ (smallOf n p₀ x₀) qstar ≤ combine n p₀ (smallOf n p₀ x₀) q₀ :=
      combine_mono n p₀ (smallOf n p₀ x₀) hqstar_q0
    have h2 : combine n p₀ (smallOf n p₀ x₀) q₀ ≤ x₀ :=
      combine_self_le n p₀ hperp
    exact y.isRegOpen.1 hx₀y (le_trans h1 h2)
  have hcomb_mem_sup : combine n p₀ (smallOf n p₀ x₀) qstar ∈ (⨆ a, b a β₀).carrier := by
    rw [hsup β₀]
    exact hcomb_mem_y
  obtain ⟨x', hx'_le, a, hx'_mem⟩ :=
    (RegOpen.mem_iSup_iff.1 hcomb_mem_sup) (combine n p₀ (smallOf n p₀ x₀) qstar) le_rfl
  obtain ⟨q'', hq''_le, hcomb_le_x'⟩ := combine_replace_le n p₀ hperp hx'_le
  have hcomb_mem_b : combine n p₀ (smallOf n p₀ x') q'' ∈ (b a β₀).carrier :=
    (b a β₀).isRegOpen.1 hx'_mem hcomb_le_x'
  let i := enumI.symm (smallOf n p₀ x', a)
  have henum_i : enumI i = (smallOf n p₀ x', a) := enumI.apply_symm_apply _
  have hcond_i : (∀ j (hj : j < i), qStep j ≤ q₀) ∧
      (∀ j₁ j₂ (h1 : j₁ < i) (h2 : j₂ < i), qStep j₁ ≤ qStep j₂ ∨ qStep j₂ ≤ qStep j₁) :=
    ⟨fun j _ => (hqStep_prop j).1, fun j₁ j₂ _ _ => hqStep_comp j₁ j₂⟩
  have hsub_le_i : Cardinal.mk {j : I // j < i} ≤ κ :=
    le_trans (Cardinal.mk_subtype_le _) hI_le
  set qlb_i := Classical.choose (PBig.exists_lowerBound n p₀ hsub_le_i
    (fun j : {j : I // j < i} => qStep j.1) q₀
    (fun j => hcond_i.1 j.1 j.2)
    (fun j₁ j₂ => hcond_i.2 j₁.1 j₂.1 j₁.2 j₂.2))
  have hEq_i : qStep i =
      if hex : ∃ q' : PBig n p₀, q' ≤ qlb_i ∧ ∃ β : (Order.succ κ).out,
          combine n p₀ (enumI i).1 q' ∈ (b (enumI i).2 β).carrier then
        Classical.choose hex
      else
        qlb_i := by
    change WellFounded.fix wellFounded_lt _ i = _
    rw [WellFounded.fix_eq]
    dsimp only
    split_ifs
    all_goals first | rfl | exact absurd hcond_i ‹_› | contradiction
  have hqStep_le_qlb : qStep i ≤ qlb_i := by
    rw [hEq_i]
    split_ifs with hex
    · exact (Classical.choose_spec hex).1
    · exact le_rfl
  have hq''_le_qlb : q'' ≤ qlb_i :=
    le_trans hq''_le (le_trans (hqstar_le i) hqStep_le_qlb)
  have hex_i : ∃ q' : PBig n p₀, q' ≤ qlb_i ∧ ∃ β : (Order.succ κ).out,
      combine n p₀ (enumI i).1 q' ∈ (b (enumI i).2 β).carrier := by
    refine ⟨q'', hq''_le_qlb, β₀, ?_⟩
    rw [henum_i]
    exact hcomb_mem_b
  have hqStep_i_mem : ∃ β : (Order.succ κ).out,
      combine n p₀ (enumI i).1 (qStep i) ∈ (b (enumI i).2 β).carrier := by
    rw [hEq_i, dif_pos hex_i]
    exact (Classical.choose_spec hex_i).2
  let β₁ : (Order.succ κ).out := Classical.choose hqStep_i_mem
  have hβ₁_mem_S : β₁ ∈ S := ⟨i, by simp [chosenBeta, hqStep_i_mem, β₁]⟩
  have hβ₁_comb : combine n p₀ (smallOf n p₀ x') (qStep i) ∈ (b a β₁).carrier :=
    (show ∀ sa : IdxType, sa = (smallOf n p₀ x', a) →
        combine n p₀ sa.1 (qStep i) ∈ (b sa.2 β₁).carrier →
        combine n p₀ (smallOf n p₀ x') (qStep i) ∈ (b a β₁).carrier by
      rintro _ rfl h; exact h) (enumI i) henum_i (Classical.choose_spec hqStep_i_mem)
  have hcomb_mem_b1 : combine n p₀ (smallOf n p₀ x') q'' ∈ (b a β₁).carrier :=
    (b a β₁).isRegOpen.1 hβ₁_comb
      (combine_mono n p₀ (smallOf n p₀ x') (le_trans hq''_le (hqstar_le i)))
  have hne : β₁ ≠ β₀ := fun h => hβ₀_notS (h ▸ hβ₁_mem_S)
  have hbot : combine n p₀ (smallOf n p₀ x') q'' ∈ (b a β₁ ⊓ b a β₀).carrier :=
    RegOpen.mem_inf.2 ⟨hcomb_mem_b1, hcomb_mem_b⟩
  rw [hanti a β₁ β₀ hne] at hbot
  exact RegOpen.not_mem_bot hbot

end NotCollapse

lemma Fsub_rigid (e : Fsub.Elem ≃o Fsub.Elem) : e = OrderIso.refl Fsub.Elem := by
  have hle_gen : ∀ (e' : Fsub.Elem ≃o Fsub.Elem) (n : ℕ) (p₀ : (stage n).P),
      e' ⟨U n p₀, U_mem_Fsub n p₀⟩ ≤ ⟨U n p₀, U_mem_Fsub n p₀⟩ := by
    intro e' n p₀
    let u : Fsub.Elem := ⟨U n p₀, U_mem_Fsub n p₀⟩
    let z : Fsub.Elem := e' u ⊓ uᶜ
    have hz : z = ⊥ := by
      by_contra hzne
      have hcol_u : CollapseProp (stageKappa (stage n) p₀) u := collapse_U_in_Fsub n p₀
      have hcol_eu : CollapseProp (stageKappa (stage n) p₀) (e' u) := hcol_u.map_iso e'
      have hcol_z : CollapseProp (stageKappa (stage n) p₀) z := hcol_eu.mono_of_le inf_le_left
      have hcol_z1 : CollapseProp (stageKappa (stage n) p₀) z.val := hcol_z.of_subalg Fsub
      have hz1ne : z.val ≠ ⊥ := fun h => hzne (CompleteSubalg.Elem.ext (by rw [CompleteSubalg.val_bot]; exact h))
      have hz1disj : z.val ⊓ U n p₀ = ⊥ := by
        have h : z ⊓ u = ⊥ := by
          calc z ⊓ u = (e' u ⊓ uᶜ) ⊓ u := rfl
            _ = e' u ⊓ (uᶜ ⊓ u) := inf_assoc _ _ _
            _ = e' u ⊓ ⊥ := by rw [inf_comm uᶜ u, inf_compl_eq_bot]
            _ = ⊥ := inf_bot_eq _
        have h' := congrArg CompleteSubalg.Elem.val h
        rwa [CompleteSubalg.val_inf, CompleteSubalg.val_bot] at h'
      exact not_collapse_disjoint n p₀ z.val hz1ne hz1disj hcol_z1
    calc e' u = e' u ⊓ (u ⊔ uᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (e' u ⊓ u) ⊔ (e' u ⊓ uᶜ) := inf_sup_left _ _ _
      _ = (e' u ⊓ u) ⊔ ⊥ := by rw [show e' u ⊓ uᶜ = ⊥ from hz]
      _ = e' u ⊓ u := sup_bot_eq _
      _ ≤ u := inf_le_right
  refine CompleteSubalg.orderIso_eq_refl_of_fix_gen _ e ?_
  rintro g ⟨n, p₀, rfl⟩
  apply le_antisymm
  · exact hle_gen e n p₀
  · have hsymm := hle_gen e.symm n p₀
    have hmap : e (e.symm ⟨U n p₀, U_mem_Fsub n p₀⟩) ≤ e ⟨U n p₀, U_mem_Fsub n p₀⟩ :=
      e.monotone hsymm
    rw [e.apply_symm_apply] at hmap
    exact hmap

lemma list_split_not_prefix (s : List Bool) (t : List Bool)
    (h1 : s ++ [true] <+: t) (h2 : s ++ [false] <+: t) : False := by
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := h2
  have hEq : (s ++ [true]) ++ r1 = (s ++ [false]) ++ r2 := hr1.trans hr2.symm
  rw [List.append_assoc, List.append_assoc] at hEq
  have htail := List.append_cancel_left hEq
  cases htail

lemma atomless_of_contains_U0 (A : CompleteSubalg (RegOpen Pω))
    (hU0 : ∀ s : List Bool, U 0 s ∈ A.carrier) :
    ∀ a : A.Elem, ¬ IsAtom a := by
  intro a ha
  have hane : a.val ≠ ⊥ := fun h => ha.1 (CompleteSubalg.Elem.ext (by rw [CompleteSubalg.val_bot]; exact h))
  obtain ⟨x₀, hx₀⟩ := RegOpen.ne_bot_iff.1 hane
  let s₀ := x₀.base
  let uF : A.Elem := ⟨U 0 (s₀ ++ [false]), hU0 (s₀ ++ [false])⟩
  let b : A.Elem := a ⊓ uF
  have hb_le : b ≤ a := inf_le_left
  have hb_ne_bot : b ≠ ⊥ := by
    intro hbot
    let xF := x₀.withBase (s₀ ++ [false])
    have hxF_le : xF ≤ x₀ := Pω.withBase_le (List.prefix_append s₀ [false])
    have hxF_a : xF ∈ a.val.carrier := a.val.isRegOpen.1 hx₀ hxF_le
    have hxF_u : xF ∈ (U 0 (s₀ ++ [false])).carrier := mem_U_of_le (List.prefix_refl _)
    have hxF_b : xF ∈ b.val.carrier := by
      rw [CompleteSubalg.val_inf]
      exact RegOpen.mem_inf.2 ⟨hxF_a, hxF_u⟩
    have hbot1 : b.val = ⊥ := by
      have := congrArg CompleteSubalg.Elem.val hbot
      rwa [CompleteSubalg.val_bot] at this
    rw [hbot1] at hxF_b
    exact RegOpen.not_mem_bot hxF_b
  have hb_ne_a : b ≠ a := by
    intro hba
    let xT := x₀.withBase (s₀ ++ [true])
    have hxT_le : xT ≤ x₀ := Pω.withBase_le (List.prefix_append s₀ [true])
    have hxT_a : xT ∈ a.val.carrier := a.val.isRegOpen.1 hx₀ hxT_le
    have hxT_b : xT ∈ (a.val ⊓ U 0 (s₀ ++ [false])).carrier := by
      have h1 : xT ∈ b.val.carrier := by rwa [hba]
      rwa [CompleteSubalg.val_inf] at h1
    have hxT_u : xT ∈ (U 0 (s₀ ++ [false])).carrier := (RegOpen.mem_inf.1 hxT_b).2
    obtain ⟨r, hrxT, hrF⟩ := hxT_u xT le_rfl
    have hrT : s₀ ++ [true] <+: r.base := hrxT 0
    exact list_split_not_prefix s₀ r.base hrT hrF
  have hb_lt : b < a := lt_of_le_of_ne hb_le hb_ne_a
  exact hb_ne_bot (ha.2 b hb_lt)

lemma Fsub_atomless : ∀ a : Fsub.Elem, ¬ IsAtom a :=
  atomless_of_contains_U0 Fsub (fun s => U_mem_Fsub 0 s)

lemma A1sub_atomless : ∀ a : A1sub.Elem, ¬ IsAtom a :=
  atomless_of_contains_U0 A1sub U0_mem_A1sub

lemma exists_Fsub_not_mem_A1sub : ∃ w : Fsub.Elem, w.val ∉ A1sub.carrier := by
  let BaseInv : CompleteSubalg (RegOpen Pω) :=
    { carrier := {u : RegOpen Pω | ∀ x y : Pω, x.base = y.base → (x ∈ u.carrier ↔ y ∈ u.carrier)}
      compl_mem := by
        intro u hu x y hxy
        constructor
        · intro hx
          rw [RegOpen.mem_compl_iff] at hx ⊢
          intro y' hy' hy'u
          let x' := x.withBase y'.base
          have hx'le : x' ≤ x := Pω.withBase_le (hxy ▸ hy' 0)
          have hx'u : x' ∈ u.carrier := (hu x' y' rfl).2 hy'u
          exact hx x' hx'le hx'u
        · intro hy
          rw [RegOpen.mem_compl_iff] at hy ⊢
          intro x' hx' hx'u
          let y' := y.withBase x'.base
          have hy'le : y' ≤ y := Pω.withBase_le (hxy.symm ▸ hx' 0)
          have hy'u : y' ∈ u.carrier := (hu x' y' rfl).1 hx'u
          exact hy y' hy'le hy'u
      sSup_mem := by
        intro S hS x y hxy
        constructor
        · intro hx
          rw [RegOpen.mem_sSup_iff] at hx ⊢
          intro y' hy'
          let x' := x.withBase y'.base
          have hx'le : x' ≤ x := Pω.withBase_le (hxy ▸ hy' 0)
          obtain ⟨x'', hx''le, u, huS, hx''u⟩ := hx x' hx'le
          let y'' := y'.withBase x''.base
          have hy''le : y'' ≤ y' := Pω.withBase_le (hx''le 0)
          have hy''u : y'' ∈ u.carrier := (hS huS x'' y'' rfl).1 hx''u
          exact ⟨y'', hy''le, u, huS, hy''u⟩
        · intro hy
          rw [RegOpen.mem_sSup_iff] at hy ⊢
          intro x' hx'
          let y' := y.withBase x'.base
          have hy'le : y' ≤ y := Pω.withBase_le (hxy.symm ▸ hx' 0)
          obtain ⟨y'', hy''le, u, huS, hy''u⟩ := hy y' hy'le
          let x'' := x'.withBase y''.base
          have hx''le : x'' ≤ x' := Pω.withBase_le (hy''le 0)
          have hx''u : x'' ∈ u.carrier := (hS huS x'' y'' rfl).2 hy''u
          exact ⟨x'', hx''le, u, huS, hx''u⟩ }
  have hA1_sub : A1sub.carrier ⊆ BaseInv.carrier := by
    apply CompleteSubalg.gen_le
    rintro _ ⟨s, rfl⟩ x y hxy
    constructor
    · intro hx y' hy'
      let x' := x.withBase y'.base
      have hx'le : x' ≤ x := Pω.withBase_le (hxy ▸ hy' 0)
      obtain ⟨x'', hx''le, hx''s⟩ := hx x' hx'le
      let y'' := y'.withBase x''.base
      exact ⟨y'', Pω.withBase_le (hx''le 0), hx''s⟩
    · intro hy x' hx'
      let y' := y.withBase x'.base
      have hy'le : y' ≤ y := Pω.withBase_le (hxy.symm ▸ hx' 0)
      obtain ⟨y'', hy''le, hy''s⟩ := hy y' hy'le
      let x'' := x'.withBase y''.base
      exact ⟨x'', Pω.withBase_le (hy''le 0), hy''s⟩
  let p₀ : (stage 0).P := ([] : List Bool)
  let κ0 := stageKappa (stage 0) p₀
  have hκ0 : κ0.IsRegular := stageKappa_isRegular (stage 0) p₀
  have ha0_ne : Nonempty κ0.out := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]
    exact hκ0.ne_zero
  let a₀ : κ0.out := Classical.arbitrary κ0.out
  have htwo : (2 : Cardinal.{0}) ≤ Cardinal.mk (Order.succ κ0).out := by
    rw [Cardinal.mk_out]
    exact le_trans (le_of_lt (Cardinal.nat_lt_aleph0 2)) (le_trans hκ0.aleph0_le (Order.le_succ κ0))
  have hnt : Nontrivial (Order.succ κ0).out := Cardinal.one_lt_iff_nontrivial.1
    (lt_of_lt_of_le (by norm_num) htwo)
  obtain ⟨b₀, b₁, hbne⟩ := exists_pair_ne (Order.succ κ0).out
  let c₀ : Col κ0 := Col.extendAt hκ0.aleph0_le (Col.empty hκ0.pos) a₀ rfl b₀
  let c₁ : Col κ0 := Col.extendAt hκ0.aleph0_le (Col.empty hκ0.pos) a₀ rfl b₁
  let xEmpty : Pω := ⟨[], fun m p => Col.empty (stageKappa_isRegular (stage m) p).pos⟩
  let x₀ : Pω := xEmpty.replaceStep 0 p₀ c₀
  let x₁ : Pω := xEmpty.replaceStep 0 p₀ c₁
  let p₁ : (stage 1).P := x₀.trunc 1
  refine ⟨⟨U 1 p₁, U_mem_Fsub 1 p₁⟩, ?_⟩
  intro hmem
  have hinv := hA1_sub hmem x₀ x₁ rfl
  have hx0_mem : x₀ ∈ (U 1 p₁).carrier := mem_U_of_le le_rfl
  have hx1_mem : x₁ ∈ (U 1 p₁).carrier := hinv.1 hx0_mem
  obtain ⟨r, hrx1, hrp1⟩ := hx1_mem x₁ le_rfl
  have hcompat : Compat (r.trunc 0) p₀ :=
    Compat.refl_of_le (List.nil_prefix)
  have hstep1 : r.step 0 p₀ ≤ x₁.step 0 p₀ := (hrx1 1).2 p₀ hcompat
  have hstep0 : r.step 0 p₀ ≤ x₀.step 0 p₀ := hrp1.2 p₀ hcompat
  have hr_b1 : (r.step 0 p₀).fn a₀ = some b₁ := by
    apply hstep1
    have hEq := Pω.replaceStep_step_self xEmpty 0 p₀ c₁
    rw [show x₁.step 0 p₀ = c₁ from hEq]
    exact Col.extendAt_apply hκ0.aleph0_le _ a₀ rfl b₁
  have hr_b0 : (r.step 0 p₀).fn a₀ = some b₀ := by
    apply hstep0
    have hEq := Pω.replaceStep_step_self xEmpty 0 p₀ c₀
    rw [show x₀.step 0 p₀ = c₀ from hEq]
    exact Col.extendAt_apply hκ0.aleph0_le _ a₀ rfl b₀
  exact hbne (Option.some.inj (hr_b0.symm.trans hr_b1))

lemma A1sub_nontrivial : (⊥ : A1sub.Elem) ≠ ⊤ := by
  intro h
  have h1 : (⊥ : RegOpen Pω) = ⊤ := by
    have := congrArg CompleteSubalg.Elem.val h
    rwa [CompleteSubalg.val_bot, CompleteSubalg.val_top] at this
  let xEmpty : Pω := ⟨[], fun m p => Col.empty (stageKappa_isRegular (stage m) p).pos⟩
  have hmem : xEmpty ∈ (⊤ : RegOpen Pω).carrier := RegOpen.mem_top
  rw [← h1] at hmem
  exact RegOpen.not_mem_bot hmem

lemma Fsub_nontrivial : (⊥ : Fsub.Elem) ≠ ⊤ := by
  intro h
  have h1 : (⊥ : RegOpen Pω) = ⊤ := by
    have := congrArg CompleteSubalg.Elem.val h
    rwa [CompleteSubalg.val_bot, CompleteSubalg.val_top] at this
  let xEmpty : Pω := ⟨[], fun m p => Col.empty (stageKappa_isRegular (stage m) p).pos⟩
  have hmem : xEmpty ∈ (⊤ : RegOpen Pω).carrier := RegOpen.mem_top
  rw [← h1] at hmem
  exact RegOpen.not_mem_bot hmem

def prodSwapIso (α : Type u) [Preorder α] : (α × α) ≃o (α × α) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro p q
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

lemma prodSwapIso_ne_refl {α : Type u} [Preorder α] [BoundedOrder α] (h : (⊥ : α) ≠ ⊤) :
    prodSwapIso α ≠ OrderIso.refl (α × α) := by
  intro heq
  have h1 := congrArg (fun e : (α × α) ≃o (α × α) => (e (⊤, ⊥)).1) heq
  exact h h1

lemma prod_atomless {α : Type u} [PartialOrder α] [OrderBot α]
    (hat : ∀ a : α, ¬ IsAtom a) : ∀ p : α × α, ¬ IsAtom p := by
  intro p hp
  rcases p with ⟨a, b⟩
  by_cases ha : a = ⊥
  · subst ha
    have hbne : b ≠ ⊥ := fun hb => hp.1 (by rw [hb]; rfl)
    have hbat : IsAtom b := by
      refine ⟨hbne, fun c hc => ?_⟩
      have hlt : ((⊥ : α), c) < (⊥, b) := Prod.mk_lt_mk_iff_right.2 hc
      have hbot := hp.2 (⊥, c) hlt
      exact congrArg Prod.snd hbot
    exact hat b hbat
  · by_cases hb : b = ⊥
    · subst hb
      have haat : IsAtom a := by
        refine ⟨ha, fun c hc => ?_⟩
        have hlt : (c, (⊥ : α)) < (a, ⊥) := Prod.mk_lt_mk_iff_left.2 hc
        have hbot := hp.2 (c, ⊥) hlt
        exact congrArg Prod.fst hbot
      exact hat a haat
    · have hlt : (a, (⊥ : α)) < (a, b) :=
        Prod.mk_lt_mk_iff_right.2 (bot_lt_iff_ne_bot.2 hb)
      have hbot := hp.2 (a, ⊥) hlt
      exact ha (congrArg Prod.fst hbot)

lemma prod_rigid_of_fix_axes {R : Type u} [CompleteBooleanAlgebra R]
    (hrigid : ∀ e : R ≃o R, e = OrderIso.refl R)
    (e : (R × R) ≃o (R × R))
    (h1 : e (⊤, ⊥) = (⊤, ⊥))
    (h2 : e (⊥, ⊤) = (⊥, ⊤)) :
    e = OrderIso.refl (R × R) := by
  have h1_snd : ∀ x : R, (e (x, ⊥)).2 = ⊥ := by
    intro x
    have hle : e (x, ⊥) ≤ e (⊤, ⊥) := e.monotone ⟨le_top, le_rfl⟩
    rw [h1] at hle
    exact le_bot_iff.1 hle.2
  have h2_fst : ∀ y : R, (e (⊥, y)).1 = ⊥ := by
    intro y
    have hle : e (⊥, y) ≤ e (⊥, ⊤) := e.monotone ⟨le_rfl, le_top⟩
    rw [h2] at hle
    exact le_bot_iff.1 hle.1
  have h1_symm : e.symm (⊤, ⊥) = (⊤, ⊥) := by
    apply e.injective
    simp [h1]
  have h2_symm : e.symm (⊥, ⊤) = (⊥, ⊤) := by
    apply e.injective
    simp [h2]
  have h1s_snd : ∀ x : R, (e.symm (x, ⊥)).2 = ⊥ := by
    intro x
    have hle : e.symm (x, ⊥) ≤ e.symm (⊤, ⊥) := e.symm.monotone ⟨le_top, le_rfl⟩
    rw [h1_symm] at hle
    exact le_bot_iff.1 hle.2
  have h2s_fst : ∀ y : R, (e.symm (⊥, y)).1 = ⊥ := by
    intro y
    have hle : e.symm (⊥, y) ≤ e.symm (⊥, ⊤) := e.symm.monotone ⟨le_rfl, le_top⟩
    rw [h2_symm] at hle
    exact le_bot_iff.1 hle.1
  let e1 : R ≃o R :=
    { toFun := fun x => (e (x, ⊥)).1
      invFun := fun x => (e.symm (x, ⊥)).1
      left_inv := fun x => by
        dsimp only
        have h : ((e (x, ⊥)).1, (⊥ : R)) = e (x, ⊥) := Prod.ext rfl (h1_snd x).symm
        rw [h, e.symm_apply_apply]
      right_inv := fun x => by
        dsimp only
        have h : ((e.symm (x, ⊥)).1, (⊥ : R)) = e.symm (x, ⊥) := Prod.ext rfl (h1s_snd x).symm
        rw [h, e.apply_symm_apply]
      map_rel_iff' := by
        intro x y
        constructor
        · intro h
          have h' : e (x, ⊥) ≤ e (y, ⊥) := ⟨h, by rw [h1_snd x, h1_snd y]⟩
          exact (e.map_rel_iff.1 h').1
        · intro h
          exact (e.monotone (show (x, (⊥ : R)) ≤ (y, ⊥) from ⟨h, le_rfl⟩)).1 }
  let e2 : R ≃o R :=
    { toFun := fun y => (e (⊥, y)).2
      invFun := fun y => (e.symm (⊥, y)).2
      left_inv := fun y => by
        dsimp only
        have h : ((⊥ : R), (e (⊥, y)).2) = e (⊥, y) := Prod.ext (h2_fst y).symm rfl
        rw [h, e.symm_apply_apply]
      right_inv := fun y => by
        dsimp only
        have h : ((⊥ : R), (e.symm (⊥, y)).2) = e.symm (⊥, y) := Prod.ext (h2s_fst y).symm rfl
        rw [h, e.apply_symm_apply]
      map_rel_iff' := by
        intro x y
        constructor
        · intro h
          have h' : e (⊥, x) ≤ e (⊥, y) := ⟨by rw [h2_fst x, h2_fst y], h⟩
          exact (e.map_rel_iff.1 h').2
        · intro h
          exact (e.monotone (show ((⊥ : R), x) ≤ (⊥, y) from ⟨le_rfl, h⟩)).2 }
  have he1 : e1 = OrderIso.refl R := hrigid e1
  have he2 : e2 = OrderIso.refl R := hrigid e2
  ext p
  · rcases p with ⟨x, y⟩
    have hsplit : (x, y) = (x, (⊥ : R)) ⊔ ((⊥ : R), y) := by
      ext <;> simp
    rw [hsplit, map_sup]
    have hx : (e (x, ⊥)).1 = x := congrArg (fun f : R ≃o R => f x) he1
    simp [hx, h2_fst y]
  · rcases p with ⟨x, y⟩
    have hsplit : (x, y) = (x, (⊥ : R)) ⊔ ((⊥ : R), y) := by
      ext <;> simp
    rw [hsplit, map_sup]
    have hy : (e (⊥, y)).2 = y := congrArg (fun f : R ≃o R => f y) he2
    simp [hy, h1_snd x]

structure LiftAlg (α : Type 0) : Type u where
  down : α

lemma LiftAlg.ext {α : Type 0} {x y : LiftAlg.{u} α} (h : x.down = y.down) : x = y := by
  cases x
  cases y
  simpa using h

def liftCompleteLattice {α : Type 0} [CompleteLattice α] : CompleteLattice (LiftAlg.{u} α) where
  le x y := x.down ≤ y.down
  lt x y := x.down < y.down
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := LiftAlg.ext (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨x.down ⊔ y.down⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf x y := ⟨x.down ⊓ y.down⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  top := ⟨⊤⟩
  le_top _ := le_top
  bot := ⟨⊥⟩
  bot_le _ := bot_le
  sSup S := ⟨sSup (LiftAlg.down '' S)⟩
  isLUB_sSup S := ⟨fun x hx => le_sSup ⟨x, hx, rfl⟩,
    fun x hx => sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hx hy)⟩
  sInf S := ⟨sInf (LiftAlg.down '' S)⟩
  isGLB_sInf S := ⟨fun x hx => sInf_le ⟨x, hx, rfl⟩,
    fun x hx => le_sInf (by rintro _ ⟨y, hy, rfl⟩; exact hx hy)⟩

instance liftCompleteBooleanAlgebra {α : Type 0} [CompleteBooleanAlgebra α] :
    CompleteBooleanAlgebra (LiftAlg.{u} α) :=
  { liftCompleteLattice with
    compl := fun x => ⟨x.downᶜ⟩
    sdiff := fun x y => ⟨x.down \ y.down⟩
    himp := fun x y => ⟨x.down ⇨ y.down⟩
    le_sup_inf := fun x y z => le_sup_inf (x := x.down) (y := y.down) (z := z.down)
    inf_compl_le_bot := fun x => by change x.down ⊓ x.downᶜ ≤ ⊥; simp
    top_le_sup_compl := fun x => by change ⊤ ≤ x.down ⊔ x.downᶜ; simp
    sdiff_eq := fun x y => LiftAlg.ext (sdiff_eq (x := x.down) (y := y.down))
    himp_eq := fun x y => LiftAlg.ext (himp_eq (x := x.down) (y := y.down)) }

def liftOrderIso {α : Type 0} [CompleteBooleanAlgebra α] :
    LiftAlg.{u} α ≃o α where
  toFun := LiftAlg.down
  invFun := LiftAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Hierarchy

end OMA.P_mo_386516

theorem OMA.solution : type_of% @OMA.S_mo_386516.main := by
  open OMA.P_mo_386516 in
  refine ⟨LiftAlg (A1sub.Elem × A1sub.Elem), LiftAlg (Fsub.Elem × Fsub.Elem),
    inferInstance, inferInstance, ?_⟩
  let incl : A1sub.Elem → Fsub.Elem := fun x => ⟨x.val, A1sub_le_Fsub x.property⟩
  have hincl_sup : ∀ x y : A1sub.Elem, incl (x ⊔ y) = incl x ⊔ incl y :=
    fun x y => CompleteSubalg.Elem.ext (by simp [incl, CompleteSubalg.val_sup])
  have hincl_inf : ∀ x y : A1sub.Elem, incl (x ⊓ y) = incl x ⊓ incl y :=
    fun x y => CompleteSubalg.Elem.ext (by simp [incl, CompleteSubalg.val_inf])
  have hincl_top : incl ⊤ = ⊤ :=
    CompleteSubalg.Elem.ext (by simp [incl, CompleteSubalg.val_top])
  have hincl_bot : incl ⊥ = ⊥ :=
    CompleteSubalg.Elem.ext (by simp [incl, CompleteSubalg.val_bot])
  let f : BoundedLatticeHom (LiftAlg (A1sub.Elem × A1sub.Elem)) (LiftAlg (Fsub.Elem × Fsub.Elem)) :=
    { toFun := fun p => ⟨(incl p.down.1, incl p.down.2)⟩
      map_sup' := fun x y => by
        apply LiftAlg.ext
        apply Prod.ext
        · exact hincl_sup x.down.1 y.down.1
        · exact hincl_sup x.down.2 y.down.2
      map_inf' := fun x y => by
        apply LiftAlg.ext
        apply Prod.ext
        · exact hincl_inf x.down.1 y.down.1
        · exact hincl_inf x.down.2 y.down.2
      map_top' := by
        apply LiftAlg.ext
        apply Prod.ext <;> exact hincl_top
      map_bot' := by
        apply LiftAlg.ext
        apply Prod.ext <;> exact hincl_bot }
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h
    apply LiftAlg.ext
    apply Prod.ext
    · exact CompleteSubalg.Elem.ext (congrArg (fun r : LiftAlg (Fsub.Elem × Fsub.Elem) => r.down.1.val) h)
    · exact CompleteSubalg.Elem.ext (congrArg (fun r : LiftAlg (Fsub.Elem × Fsub.Elem) => r.down.2.val) h)
  · intro hsurj
    obtain ⟨w, hw⟩ := exists_Fsub_not_mem_A1sub
    obtain ⟨p, hp⟩ := hsurj ⟨(w, ⊥)⟩
    have h1 : p.down.1.val = w.val := congrArg (fun r : LiftAlg (Fsub.Elem × Fsub.Elem) => r.down.1.val) hp
    exact hw (h1 ▸ p.down.1.property)
  · intro s
    apply LiftAlg.ext
    apply Prod.ext
    · apply CompleteSubalg.Elem.ext
      have hL : (f (sSup s)).down.1.val = sSup (CompleteSubalg.Elem.val '' (Prod.fst '' (LiftAlg.down '' s))) := by
        dsimp only [f, incl]
        change (sSup (Prod.fst '' (LiftAlg.down '' s))).val = _
        exact CompleteSubalg.val_sSup A1sub _
      have hR : (sSup (f '' s)).down.1.val = sSup (CompleteSubalg.Elem.val '' (Prod.fst '' (LiftAlg.down '' (f '' s)))) := by
        change (sSup (Prod.fst '' (LiftAlg.down '' (f '' s)))).val = _
        exact CompleteSubalg.val_sSup Fsub _
      rw [hL, hR]
      congr 1
      ext u
      simp [f, incl]
    · apply CompleteSubalg.Elem.ext
      have hL : (f (sSup s)).down.2.val = sSup (CompleteSubalg.Elem.val '' (Prod.snd '' (LiftAlg.down '' s))) := by
        dsimp only [f, incl]
        change (sSup (Prod.snd '' (LiftAlg.down '' s))).val = _
        exact CompleteSubalg.val_sSup A1sub _
      have hR : (sSup (f '' s)).down.2.val = sSup (CompleteSubalg.Elem.val '' (Prod.snd '' (LiftAlg.down '' (f '' s)))) := by
        change (sSup (Prod.snd '' (LiftAlg.down '' (f '' s)))).val = _
        exact CompleteSubalg.val_sSup Fsub _
      rw [hL, hR]
      congr 1
      ext u
      simp [f, incl]
  · intro a ha
    have hat : IsAtom a.down := by
      refine ⟨fun h => ha.1 (LiftAlg.ext h), fun b hb => ?_⟩
      have hlt : (⟨b⟩ : LiftAlg (A1sub.Elem × A1sub.Elem)) < a := hb
      have hbot := ha.2 ⟨b⟩ hlt
      exact congrArg LiftAlg.down hbot
    exact prod_atomless A1sub_atomless a.down hat
  · intro b hb
    have hat : IsAtom b.down := by
      refine ⟨fun h => hb.1 (LiftAlg.ext h), fun c hc => ?_⟩
      have hlt : (⟨c⟩ : LiftAlg (Fsub.Elem × Fsub.Elem)) < b := hc
      have hbot := hb.2 ⟨c⟩ hlt
      exact congrArg LiftAlg.down hbot
    exact prod_atomless Fsub_atomless b.down hat
  · let e0 := liftOrderIso (α := A1sub.Elem × A1sub.Elem)
    let eA : LiftAlg (A1sub.Elem × A1sub.Elem) ≃o LiftAlg (A1sub.Elem × A1sub.Elem) :=
      (e0.trans (prodSwapIso A1sub.Elem)).trans e0.symm
    refine ⟨eA, fun heq => prodSwapIso_ne_refl A1sub_nontrivial ?_⟩
    ext p
    · have h := congrArg (fun e : LiftAlg (A1sub.Elem × A1sub.Elem) ≃o LiftAlg (A1sub.Elem × A1sub.Elem) =>
        (e ⟨p⟩).down.1) heq
      exact h
    · have h := congrArg (fun e : LiftAlg (A1sub.Elem × A1sub.Elem) ≃o LiftAlg (A1sub.Elem × A1sub.Elem) =>
        (e ⟨p⟩).down.2) heq
      exact h
  · let e0 := liftOrderIso (α := Fsub.Elem × Fsub.Elem)
    let eB : LiftAlg (Fsub.Elem × Fsub.Elem) ≃o LiftAlg (Fsub.Elem × Fsub.Elem) :=
      (e0.trans (prodSwapIso Fsub.Elem)).trans e0.symm
    refine ⟨eB, fun heq => prodSwapIso_ne_refl Fsub_nontrivial ?_⟩
    ext p
    · have h := congrArg (fun e : LiftAlg (Fsub.Elem × Fsub.Elem) ≃o LiftAlg (Fsub.Elem × Fsub.Elem) =>
        (e ⟨p⟩).down.1) heq
      exact h
    · have h := congrArg (fun e : LiftAlg (Fsub.Elem × Fsub.Elem) ≃o LiftAlg (Fsub.Elem × Fsub.Elem) =>
        (e ⟨p⟩).down.2) heq
      exact h
  · intro e hfix
    let e0 := liftOrderIso (α := Fsub.Elem × Fsub.Elem)
    let e' : (Fsub.Elem × Fsub.Elem) ≃o (Fsub.Elem × Fsub.Elem) :=
      (e0.symm.trans e).trans e0
    have hf1 : f ⟨(⊤, ⊥)⟩ = ⟨(⊤, ⊥)⟩ :=
      LiftAlg.ext (Prod.ext hincl_top hincl_bot)
    have hf2 : f ⟨(⊥, ⊤)⟩ = ⟨(⊥, ⊤)⟩ :=
      LiftAlg.ext (Prod.ext hincl_bot hincl_top)
    have h1 : e' (⊤, ⊥) = (⊤, ⊥) := by
      have h := hfix ⟨(⊤, ⊥)⟩
      rw [hf1] at h
      exact congrArg LiftAlg.down h
    have h2 : e' (⊥, ⊤) = (⊥, ⊤) := by
      have h := hfix ⟨(⊥, ⊤)⟩
      rw [hf2] at h
      exact congrArg LiftAlg.down h
    have he' : e' = OrderIso.refl (Fsub.Elem × Fsub.Elem) :=
      prod_rigid_of_fix_axes Fsub_rigid e' h1 h2
    ext p
    exact LiftAlg.ext (congrArg (fun g : (Fsub.Elem × Fsub.Elem) ≃o (Fsub.Elem × Fsub.Elem) => g p.down) he')
