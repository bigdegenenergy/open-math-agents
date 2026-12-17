import OMAStatements.S_mo_136745

open OMA.S_mo_136745

open FirstOrder FirstOrder.Language Cardinal

namespace OMA.P_mo_136745

universe u

def eqS {L : FirstOrder.Language.{u, u}} (c d : L.Constants) : L.Sentence :=
  Term.equal (Constants.term c) (Constants.term d)

theorem realize_eqS {L : FirstOrder.Language.{u, u}} {K : Type*} [L.Structure K] (c d : L.Constants) :
    K ⊨ eqS c d ↔ (c : K) = d := by
  simp [eqS, Sentence.Realize, Formula.Realize, Term.equal]

theorem iso_of_pattern {L : FirstOrder.Language.{u, u}} (hF : ∀ n, IsEmpty (L.Functions (n + 1)))
    (hR : ∀ n, IsEmpty (L.Relations n)) {K1 K2 : Type u} [L.Structure K1] [L.Structure K2]
    [Infinite K1] [Infinite K2] (hc : #K1 = #K2) (hs : #L.Constants < #K1)
    (hp : ∀ c d : L.Constants, (c : K1) = d ↔ (c : K2) = d) : Nonempty (K1 ≃[L] K2) := by
  classical
  let C1 : Set K1 := Set.range (fun c : L.Constants => (c : K1))
  let C2 : Set K2 := Set.range (fun c : L.Constants => (c : K2))
  have hs2 : #L.Constants < #K2 := hc ▸ hs
  let φ' : C1 → C2 := fun y => ⟨((Classical.choose y.2 : L.Constants) : K2), Set.mem_range_self _⟩
  have key : ∀ y : C1, ∀ c : L.Constants, y.1 = (c : K1) → (φ' y).1 = (c : K2) := by
    intro y c h
    exact (hp _ _).1 ((Classical.choose_spec y.2).trans h)
  have inj : Function.Injective φ' := by
    intro y y' h
    obtain ⟨c, hc⟩ := y.2
    obtain ⟨c', hc'⟩ := y'.2
    apply Subtype.ext
    have e1 := key y c hc.symm
    have e2 := key y' c' hc'.symm
    rw [← hc, ← hc']
    exact (hp c c').2 (by rw [← e1, ← e2, h])
  have surj : Function.Surjective φ' := by
    intro z
    obtain ⟨d, hd⟩ := z.2
    refine ⟨⟨(d : K1), d, rfl⟩, Subtype.ext ?_⟩
    rw [key _ d rfl]
    exact hd
  let φ := Equiv.ofBijective φ' ⟨inj, surj⟩
  have hC1s : #C1 < #K1 := mk_range_le.trans_lt hs
  have hC2s : #C2 < #K2 := mk_range_le.trans_lt hs2
  have hcc : #(C1ᶜ : Set K1) = #(C2ᶜ : Set K2) := by
    rw [mk_compl_of_infinite _ hC1s, mk_compl_of_infinite _ hC2s, hc]
  obtain ⟨ψ⟩ := Cardinal.eq.1 hcc
  let e : K1 ≃ K2 := (Equiv.Set.sumCompl C1).symm.trans
    ((Equiv.sumCongr φ ψ).trans (Equiv.Set.sumCompl C2))
  have he : ∀ c : L.Constants, e (c : K1) = (c : K2) := by
    intro c
    have hm : (c : K1) ∈ C1 := ⟨c, rfl⟩
    simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hm,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
    exact key _ c rfl
  refine ⟨⟨e, ?_, ?_⟩⟩
  · intro n f x
    cases n with
    | zero =>
      rw [funMap_eq_coe_constants, funMap_eq_coe_constants]
      exact he f
    | succ n => exact (hF n).elim f
  · intro n r x
    exact (hR n).elim r

abbrev L0 : FirstOrder.Language.{u, u} := ⟨fun _ => PEmpty, fun _ => PEmpty⟩

theorem L0_card : L0.{u}.card = 0 := by
  have : IsEmpty L0.{u}.Symbols :=
    ⟨fun s => by rcases s with ⟨_, f⟩ | ⟨_, f⟩ <;> exact PEmpty.elim f⟩
  exact mk_eq_zero _

theorem con_transfer (A : Type u) (M : Type u) [L0.{u}[[A]].Structure M]
    (N1 N2 : Theory.ModelType.{u, u, u} (L0.{u}[[A]].completeTheory M)) (a b : A) :
    (L0.con a : N1) = L0.con b ↔ (L0.con a : N2) = L0.con b := by
  rw [← realize_eqS, ← realize_eqS, realize_iff_of_model_completeTheory M N1,
    realize_iff_of_model_completeTheory M N2]

theorem infinite_of_model (A : Type u) (M : Type u) [L0.{u}[[A]].Structure M] [Infinite M]
    (N : Theory.ModelType.{u, u, u} (L0.{u}[[A]].completeTheory M)) : Infinite N := by
  have : N ⊨ L0.{u}[[A]].infiniteTheory := by
    rw [Theory.model_iff]
    intro φ hφ
    rw [realize_iff_of_model_completeTheory M N]
    exact Theory.realize_sentence_of_mem _ hφ
  exact (model_infiniteTheory_iff _).1 this

theorem core (A : Type u) (M : Type u) [L0.{u}[[A]].Structure M] [Infinite M]
    (N1 N2 : Theory.ModelType.{u, u, u} (L0.{u}[[A]].completeTheory M))
    (v1 : Unit → N1) (v2 : Unit → N2)
    (hx : ∀ a : A, v1 () = (L0.con a : N1) ↔ v2 () = (L0.con a : N2)) :
    (L0.{u}[[A]].completeTheory M).typeOf v1 = (L0.{u}[[A]].completeTheory M).typeOf v2 := by
  classical
  let : (constantsOn Unit).Structure N1 := constantsOn.structure v1
  let : (constantsOn Unit).Structure N2 := constantsOn.structure v2
  have := infinite_of_model A M N1
  have := infinite_of_model A M N2
  apply SetLike.coe_injective
  change (L0.{u}[[A]][[Unit]]).completeTheory N1 = (L0.{u}[[A]][[Unit]]).completeTheory N2
  have hp : ∀ c d : (L0.{u}[[A]][[Unit]]).Constants, (c : N1) = d ↔ (c : N2) = d := by
    intro c d
    rcases c with ((c | a) | ⟨⟩) <;> rcases d with ((d | b) | ⟨⟩)
    all_goals first | exact PEmpty.elim c | exact PEmpty.elim d | skip
    · exact con_transfer A M N1 N2 a b
    · change (L0.con (α := A) a : N1) = v1 () ↔ (L0.con (α := A) a : N2) = v2 ()
      rw [eq_comm, eq_comm (a := (L0.con (α := A) a : N2))]
      exact hx a
    · change v1 () = L0.con (α := A) b ↔ v2 () = L0.con (α := A) b
      exact hx b
    · change v1 () = v1 () ↔ v2 () = v2 ()
      simp
  let S : (L0.{u}[[A]][[Unit]]).Theory :=
    (L0.{u}[[A]][[Unit]]).completeTheory N1 ∩ (L0.{u}[[A]][[Unit]]).completeTheory N2
  have hK : ∀ (K : Type u) [L0.{u}[[A]][[Unit]].Structure K] [K ⊨ S]
      (c d : (L0.{u}[[A]][[Unit]]).Constants), (c : K) = d ↔ (c : N1) = d := by
    intro K _ _ c d
    by_cases h : (c : N1) = d
    · have hm : eqS c d ∈ S := ⟨(realize_eqS c d).2 h, (realize_eqS c d).2 ((hp c d).1 h)⟩
      simp only [h, iff_true]
      exact (realize_eqS c d).1 (Theory.realize_sentence_of_mem S hm)
    · have hm : (eqS c d).not ∈ S :=
        ⟨(Sentence.realize_not _).2 (fun h' => h ((realize_eqS c d).1 h')),
         (Sentence.realize_not _).2 (fun h' => h ((hp c d).2 ((realize_eqS c d).1 h')))⟩
      simp only [h, iff_false]
      intro h'
      exact (Sentence.realize_not _).1 (Theory.realize_sentence_of_mem S hm) ((realize_eqS c d).2 h')
  have hinf : (L0.{u}[[A]][[Unit]]).infiniteTheory ⊆ S := by
    intro φ hφ
    exact ⟨Theory.realize_sentence_of_mem _ hφ, Theory.realize_sentence_of_mem _ hφ⟩
  have hN1S : N1 ⊨ S := (Theory.model_iff _).2 (fun φ hφ => hφ.1)
  have hN2S : N2 ⊨ S := (Theory.model_iff _).2 (fun φ hφ => hφ.2)
  have hcardC : #(L0.{u}[[A]][[Unit]]).Constants ≤ (L0.{u}[[A]][[Unit]]).card := by
    refine mk_le_of_injective (f := fun c => (Sum.inl ⟨0, c⟩ : (L0.{u}[[A]][[Unit]]).Symbols)) ?_
    intro a b h
    simpa using h
  let lam : Cardinal.{u} := Order.succ (max ℵ₀ (L0.{u}[[A]][[Unit]]).card)
  have hlam : ℵ₀ ≤ lam := (le_max_left _ _).trans (Order.le_succ _)
  have hcat : lam.Categorical S := by
    intro K1 K2 h1 h2
    have : Infinite K1 := (model_infiniteTheory_iff _).1 (Theory.Model.mono K1.is_model hinf)
    have : Infinite K2 := (model_infiniteTheory_iff _).1 (Theory.Model.mono K2.is_model hinf)
    refine iso_of_pattern ?_ ?_ (h1.trans h2.symm) ?_ ?_
    · intro n
      constructor
      rintro ((f | f) | f)
      · exact PEmpty.elim f
      · exact isEmptyElim f
      · exact isEmptyElim f
    · intro n
      constructor
      rintro ((f | f) | f)
      · exact PEmpty.elim f
      · exact Empty.elim f
      · exact Empty.elim f
    · rw [h1]
      exact hcardC.trans_lt ((le_max_right _ _).trans_lt (Order.lt_succ_of_not_isMax (not_isMax _)))
    · intro c d
      rw [hK K1, hK K2]
  have hcomp : S.IsComplete := by
    refine hcat.isComplete lam S hlam ?_ (Theory.Model.isSatisfiable N1) ?_
    · rw [lift_id, lift_id]
      exact (le_max_right _ _).trans (Order.le_succ _)
    · intro K
      exact (model_infiniteTheory_iff _).1 (Theory.Model.mono K.is_model hinf)
  rw [← hcomp.eq_complete_theory N1, hcomp.eq_complete_theory N2]

theorem stab (A : Type u) (M : Type u) [L0.{u}[[A]].Structure M] [Infinite M] :
    #((L0.{u}[[A]].completeTheory M).CompleteType Unit) ≤ #(Option A) := by
  classical
  have hreal : ∀ p : (L0.{u}[[A]].completeTheory M).CompleteType Unit,
      ∃ N : Theory.ModelType.{u, u, u} (L0.{u}[[A]].completeTheory M), ∃ v : Unit → N,
        (L0.{u}[[A]].completeTheory M).typeOf v = p := by
    intro p
    obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in (p := p)
    exact ⟨N, v, hv⟩
  choose N v hv using hreal
  let g : (L0.{u}[[A]].completeTheory M).CompleteType Unit → Option A := fun p =>
    if h : ∃ a : A, v p () = (L0.con a : N p) then some h.choose else none
  refine mk_le_of_injective (f := g) ?_
  intro p q hpq
  rw [← hv p, ← hv q]
  apply core A M
  by_cases h1 : ∃ a : A, v p () = (L0.con a : N p)
  · have hgp : g p = some h1.choose := dif_pos h1
    have h2 : ∃ a : A, v q () = (L0.con a : N q) := by
      by_contra h2
      have hgq : g q = none := dif_neg h2
      rw [hgp, hgq] at hpq
      exact absurd hpq (by simp)
    have hgq : g q = some h2.choose := dif_pos h2
    rw [hgp, hgq, Option.some_inj] at hpq
    have e1 := h1.choose_spec
    have e2 := h2.choose_spec
    rw [hpq] at e1
    intro a
    rw [e1, con_transfer A M (N p) (N q), ← e2]
  · have hgp : g p = none := dif_neg h1
    have h2 : ¬ ∃ a : A, v q () = (L0.con a : N q) := by
      intro h2
      have hgq : g q = some h2.choose := dif_pos h2
      rw [hgp, hgq] at hpq
      exact absurd hpq (by simp)
    intro a
    exact iff_of_false (fun h => h1 ⟨a, h⟩) (fun h => h2 ⟨a, h⟩)

theorem not_sat (M : Type u) [L0.{u}.Structure M] [Nonempty M] [Infinite M] (κ : Cardinal.{u})
    (hM : #M < κ) : ¬ SaturatedAt L0.{u} M κ := by
  intro hsat
  classical
  have hA : #(Set.univ : Set M) < κ := by rwa [mk_univ]
  let : (constantsOn (Set.univ : Set M)).Structure M := constantsOn.structure (Subtype.val)
  have h : (L0.{u}[[(Set.univ : Set M)]].completeTheory M).realizedTypes M Unit = Set.univ :=
    hsat Set.univ hA
  obtain ⟨N, hN⟩ := Theory.exists_large_model_of_infinite_model
    (L0.{u}[[(Set.univ : Set M)]].completeTheory M) (Order.succ #M) M
  have hlt : #(Set.range (fun a : (Set.univ : Set M) => (L0.con a : N))) < #N := by
    calc _ ≤ #(Set.univ : Set M) := mk_range_le
      _ = #M := mk_univ
      _ < Order.succ #M := Order.lt_succ_of_not_isMax (not_isMax _)
      _ ≤ #N := by simpa using hN
  obtain ⟨b, hb⟩ : ∃ b : N, b ∉ Set.range (fun a : (Set.univ : Set M) => (L0.con a : N)) := by
    by_contra hcon
    push Not at hcon
    have : Set.range (fun a : (Set.univ : Set M) => (L0.con a : N)) = Set.univ :=
      Set.eq_univ_of_forall hcon
    rw [this, mk_univ] at hlt
    exact lt_irrefl _ hlt
  have hmem : (L0.{u}[[(Set.univ : Set M)]].completeTheory M).typeOf (fun _ : Unit => b) ∈
      (L0.{u}[[(Set.univ : Set M)]].completeTheory M).realizedTypes M Unit := by
    rw [h]; trivial
  obtain ⟨w, hw⟩ := hmem
  let a0 : (Set.univ : Set M) := ⟨w (), trivial⟩
  have key : (eqS (L := L0.{u}[[(Set.univ : Set M)]][[Unit]]) (Sum.inr ()) (Sum.inl (Sum.inr a0)))
      ∈ (L0.{u}[[(Set.univ : Set M)]].completeTheory M).typeOf w := by
    let : (constantsOn Unit).Structure M := constantsOn.structure w
    have : M ⊨ (eqS (L := L0.{u}[[(Set.univ : Set M)]][[Unit]]) (Sum.inr ()) (Sum.inl (Sum.inr a0))) :=
      (realize_eqS _ _).2 rfl
    exact this
  rw [hw] at key
  let : (constantsOn Unit).Structure N := constantsOn.structure (fun _ => b)
  have key2 : N ⊨ (eqS (L := L0.{u}[[(Set.univ : Set M)]][[Unit]]) (Sum.inr ()) (Sum.inl (Sum.inr a0))) :=
    key
  exact hb ⟨a0, ((realize_eqS _ _).1 key2).symm⟩

def skL : FirstOrder.Language.{u, u} := ⟨fun n => L0.{u}.Formula (Option (Fin n)), fun _ => PEmpty⟩

theorem card_hull (M : Type u) [L0.{u}.Structure M] (s : Set M)
    (hh : GeneratesSkolemHull L0.{u} s) : #M ≤ max ℵ₀ (#s + ℵ₀) := by
  obtain ⟨f, -, hf⟩ := hh
  let : skL.{u}.Structure M := ⟨fun {n} φ v => f n φ v, fun r => PEmpty.elim r⟩
  let C := Substructure.closure skL.{u} s
  let S : L0.{u}.Substructure M := ⟨(C : Set M), fun {n} g => PEmpty.elim g⟩
  have hS := hf S Substructure.subset_closure (fun n φ v hv => C.fun_mem φ v hv)
  have hall : ∀ m : M, m ∈ C := fun m => by
    have : m ∈ S := by rw [hS]; trivial
    exact this
  have h1 : #M ≤ #C := mk_le_of_injective (f := fun m => (⟨m, hall m⟩ : C))
    (fun a b h => congrArg Subtype.val h)
  have h2 := Substructure.lift_card_closure_le (L := skL.{u}) (s := s)
  simp only [lift_id] at h2
  have hfib : ∀ i, #(L0.{u}.Formula (Option (Fin i))) ≤ ℵ₀ := fun i => by
    refine (mk_le_of_injective (f := fun φ =>
      (⟨0, φ⟩ : Σ n, L0.{u}.BoundedFormula (Option (Fin i)) n)) sigma_mk_injective).trans ?_
    refine (BoundedFormula.card_le).trans ?_
    simp [L0_card]
  have : ∀ i, Countable (skL.{u}.Functions i) := fun i => mk_le_aleph0_iff.1 (hfib i)
  have h3 : #(Σ i, skL.{u}.Functions i) ≤ ℵ₀ := mk_le_aleph0
  calc #M ≤ #C := h1
    _ ≤ max ℵ₀ (#s + #(Σ i, skL.{u}.Functions i)) := h2
    _ ≤ max ℵ₀ (#s + ℵ₀) := by gcongr

theorem L0_complete : (L0.{u}).infiniteTheory.IsComplete := by
  have hS : (L0.{u}).infiniteTheory.IsSatisfiable := by
    let : L0.{u}.Structure (ULift.{u} ℕ) := ⟨fun f => PEmpty.elim f, fun r => PEmpty.elim r⟩
    exact Theory.Model.isSatisfiable (ULift.{u} ℕ)
  refine Cardinal.Categorical.isComplete (ℵ₀ : Cardinal.{u}) _ ?_ le_rfl ?_ hS ?_
  · intro K1 K2 h1 h2
    have : Infinite K1 := (model_infiniteTheory_iff _).1 K1.is_model
    have : Infinite K2 := (model_infiniteTheory_iff _).1 K2.is_model
    refine iso_of_pattern (fun n => ⟨fun f => PEmpty.elim f⟩) (fun n => ⟨fun r => PEmpty.elim r⟩)
      (h1.trans h2.symm) ?_ ?_
    · have : IsEmpty L0.{u}.Constants := ⟨fun c => PEmpty.elim c⟩
      rw [mk_eq_zero]
      exact (aleph0_pos).trans_le (aleph0_le_mk _)
    · intro c
      exact PEmpty.elim c
  · simp [L0_card]
  · intro K
    exact (model_infiniteTheory_iff _).1 K.is_model

end OMA.P_mo_136745

open Ordinal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136745.main) := by
  intro h
  have hT := OMA.P_mo_136745.L0_complete
  have hκ : ℵ₀ ≤ ℵ_ ω := aleph0_le_aleph _
  have hlt0 : ℵ₀ < ℵ_ ω := aleph0_lt_aleph.2 omega0_pos
  have hcof : (ℵ_ ω).ord.cof < ℵ_ ω := Cardinal.isSingular_aleph_omega0.cof_ord_lt
  obtain ⟨M, γ, a, hsat, hγ, -, hhull⟩ := h OMA.P_mo_136745.L0 _ (ℵ_ ω) hT hκ hcof (by
    intro M A hA
    let : (constantsOn A).Structure M := constantsOn.structure (Subtype.val : A → M)
    have : Infinite M := (model_infiniteTheory_iff _).1 M.is_model
    refine (OMA.P_mo_136745.stab A M).trans ?_
    rw [mk_option]
    exact add_le_of_le hκ hA (one_le_aleph0.trans hκ))
  have : Infinite M := (model_infiniteTheory_iff _).1 M.is_model
  have hM : #M < ℵ_ ω := by
    refine (OMA.P_mo_136745.card_hull M _ hhull).trans_lt ?_
    refine max_lt hlt0 (add_lt_of_lt hκ ?_ hlt0)
    exact mk_range_le.trans_lt (by rwa [mk_toType])
  exact OMA.P_mo_136745.not_sat M _ hM hsat
