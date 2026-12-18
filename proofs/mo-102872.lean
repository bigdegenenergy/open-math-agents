import OMAStatements.S_mo_102872

namespace OMA.P_mo_102872

open FirstOrder OMA.S_mo_102872

private abbrev Request (L : Language) (ι : Type*) :=
  Σ p : ℕ, Σ q : ℕ, L.Formula (Fin p ⊕ Fin q) × (Fin q → Set ι)

private def Fits {L : Language} {M ι : Type*} [L.Structure M]
    (F : ι → Set M) (r : Request L ι) (a : Fin r.1 → M)
    (b : Fin r.2.1 → M) : Prop :=
  r.2.2.1.Realize (Sum.elim a b) ∧ ∀ j i, i ∈ r.2.2.2 j → b j ∈ F i

private noncomputable def witnesses {L : Language} {M ι : Type*} [L.Structure M]
    (F : ι → Set M) (r : Request L ι) (a : Fin r.1 → M) : Set M := by
  classical
  exact if h : ∃ b, Fits F r a b then Set.range (Classical.choose h) else ∅

private theorem witnesses_countable {L : Language} {M ι : Type*} [L.Structure M]
    (F : ι → Set M) (r : Request L ι) (a : Fin r.1 → M) :
    (witnesses F r a).Countable := by
  classical
  unfold witnesses
  split
  · exact Set.countable_range _
  · exact Set.countable_empty

private noncomputable def grow {L : Language} {M ι : Type*} [L.Structure M]
    (F : ι → Set M) (S : Set M) : Set M :=
  S ∪ ⋃ r : Request L ι, ⋃ a : Fin r.1 → S, witnesses F r (fun j => (a j : M))

private theorem grow_countable {L : Language} {M ι : Type*} [L.Structure M]
    [Countable L.Symbols] [Finite ι] (F : ι → Set M) {S : Set M} (hS : S.Countable) :
    (grow (L := L) F S).Countable := by
  let _ : Countable S := hS
  exact hS.union (Set.countable_iUnion fun r =>
    Set.countable_iUnion fun a => witnesses_countable F r (fun j => (a j : M)))

private theorem countable_trace {L : Language} {M ι : Type*} [L.Structure M]
    [Countable L.Symbols] [Finite ι] (F : ι → Set M) (D : Set M) (hD : D.Countable) :
    ∃ C : Set M, D ⊆ C ∧ C.Countable ∧ TupleTV (L := L) (trace F C) F := by
  classical
  let stages : ℕ → Set M := Nat.rec D (fun _ S => grow (L := L) F S)
  let C := ⋃ k, stages k
  have hMono : Monotone stages :=
    monotone_nat_of_le_succ fun _ _ hx => Or.inl hx
  have hCountable (k : ℕ) : (stages k).Countable := by
    induction k with
    | zero => exact hD
    | succ k hk => exact grow_countable F hk
  refine ⟨C, Set.subset_iUnion stages 0, Set.countable_iUnion hCountable, ?_⟩
  refine ⟨fun _ _ hx => hx.1, ?_⟩
  intro p q φ a b ha _ hb
  have hMem (j : Fin p) : ∃ k, a j ∈ stages k := by
    obtain ⟨i, hi⟩ := ha j
    exact Set.mem_iUnion.mp hi.2
  choose stage hStage using hMem
  let k := Finset.univ.sup stage
  let aSmall : Fin p → stages k := fun j =>
    ⟨a j, hMono (Finset.le_sup (Finset.mem_univ j)) (hStage j)⟩
  let r : Request L ι := ⟨p, q, φ, fun j => {i | b j ∈ F i}⟩
  have h : ∃ c, Fits F r a c := ⟨b, hb, fun _ _ hi => hi⟩
  let c := Classical.choose h
  have hc : Fits F r a c := Classical.choose_spec h
  refine ⟨c, hc.1, fun j i hi => ⟨hc.2 j i hi, ?_⟩⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k + 1, Or.inr ?_⟩
  refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨aSmall, ?_⟩⟩
  change c j ∈ witnesses F r a
  rw [witnesses, dif_pos h]
  exact ⟨j, rfl⟩

private theorem reindex {L : Language} {M ι κ : Type*} [L.Structure M]
    {A B : ι → Set M} (h : TupleTV (L := L) A B) (f : κ → ι) :
    TupleTV (L := L) (A ∘ f) (B ∘ f) := by
  refine ⟨fun i => h.1 (f i), ?_⟩
  intro p q φ a b ha hb hφ
  have ha' (j : Fin p) : ∃ i, a j ∈ A i := by
    obtain ⟨i, hi⟩ := ha j
    exact ⟨f i, hi⟩
  have hb' (j : Fin q) : ∃ i, b j ∈ B i := by
    obtain ⟨i, hi⟩ := hb j
    exact ⟨f i, hi⟩
  obtain ⟨c, hc, hMem⟩ := h.2 p q φ a b ha' hb' hφ
  exact ⟨c, hc, fun j i => hMem j (f i)⟩

private theorem trace_extension {L : Language} {M ι : Type*} [L.Structure M]
    {A B : ι → Set M} {C : Set M} (hAB : TupleTV (L := L) A B)
    (hA : TupleTV (L := L) (trace A C) A) :
    TupleTV (L := L) (trace A C) (trace B C) := by
  refine ⟨fun i _ hx => ⟨hAB.1 i hx.1, hx.2⟩, ?_⟩
  intro p q φ a b ha hb hφ
  have ha' (j : Fin p) : ∃ i, a j ∈ A i := by
    obtain ⟨i, hi⟩ := ha j
    exact ⟨i, hi.1⟩
  have hb' (j : Fin q) : ∃ i, b j ∈ B i := by
    obtain ⟨i, hi⟩ := hb j
    exact ⟨i, hi.1⟩
  obtain ⟨c, hc, hcMem⟩ := hAB.2 p q φ a b ha' hb' hφ
  have hc' (j : Fin q) : ∃ i, c j ∈ A i := by
    obtain ⟨i, hi⟩ := hb' j
    exact ⟨i, hcMem j i hi⟩
  obtain ⟨d, hd, hdMem⟩ := hA.2 p q φ a c ha hc' hc
  exact ⟨d, hd, fun j i hi => hdMem j i (hcMem j i hi.1)⟩

end OMA.P_mo_102872

theorem OMA.solution : type_of% @OMA.S_mo_102872.main := by
  intro L M inst hL n A B hAB D hD
  let _ := hL
  let F : Fin n ⊕ Fin n → Set M := Sum.elim A B
  obtain ⟨C, hDC, hC, hF⟩ := OMA.P_mo_102872.countable_trace (L := L) F D hD
  have hA : OMA.S_mo_102872.TupleTV (L := L) (OMA.S_mo_102872.trace A C) A :=
    OMA.P_mo_102872.reindex hF Sum.inl
  have hB : OMA.S_mo_102872.TupleTV (L := L) (OMA.S_mo_102872.trace B C) B :=
    OMA.P_mo_102872.reindex hF Sum.inr
  exact ⟨C, hDC, hC, hA, hB, OMA.P_mo_102872.trace_extension hAB hA⟩
