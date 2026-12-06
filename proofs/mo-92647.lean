import OMAStatements.S_mo_92647

open OMA.S_mo_92647

namespace OMA.P_mo_92647

section Reflection

open Classical in
noncomputable def formulaBound {C : Type 1} (r : C → C → Prop) (emb : ZFSet.{0} → C)
    {n : ℕ} (p : MemFormula (n + 1)) (a : Fin n → ZFSet.{0}) : Ordinal.{0} :=
  if h : ∃ o : Ordinal.{0}, ∀ x : ZFSet.{0},
      p.realize r (Fin.cons (emb x) (fun i => emb (a i))) → x ∈ ZFSet.vonNeumann o
  then Classical.choose h
  else 0

lemma formulaBound_spec {C : Type 1} (r : C → C → Prop) (emb : ZFSet.{0} → C)
    {n : ℕ} (p : MemFormula (n + 1)) (a : Fin n → ZFSet.{0})
    (h : ∃ o : Ordinal.{0}, ∀ x : ZFSet.{0},
      p.realize r (Fin.cons (emb x) (fun i => emb (a i))) → x ∈ ZFSet.vonNeumann o) :
    ∀ x : ZFSet.{0}, p.realize r (Fin.cons (emb x) (fun i => emb (a i))) →
      x ∈ ZFSet.vonNeumann (formulaBound r emb p a) := by
  classical
  unfold formulaBound
  rw [dif_pos h]
  exact Classical.choose_spec h

noncomputable def nextStage {C : Type 1} (r : C → C → Prop) (emb : ZFSet.{0} → C)
    (o : Ordinal.{0}) : Ordinal.{0} :=
  max (o + 1)
    (⨆ t : Σ n : ℕ, MemFormula (n + 1) × (Fin n → Shrink.{0} (ZFSet.vonNeumann o)),
      formulaBound r emb t.2.1 (fun i => ((equivShrink (ZFSet.vonNeumann o)).symm (t.2.2 i)).1) + 1)

noncomputable def stageSeq {C : Type 1} (r : C → C → Prop) (emb : ZFSet.{0} → C) :
    ℕ → Ordinal.{0}
  | 0 => 0
  | k + 1 => nextStage r emb (stageSeq r emb k)

noncomputable def limitStage {C : Type 1} (r : C → C → Prop) (emb : ZFSet.{0} → C) :
    Ordinal.{0} :=
  ⨆ k : ℕ, stageSeq r emb k

lemma stageSeq_lt_succ {C : Type 1} (r : C → C → Prop) (emb : ZFSet.{0} → C) (k : ℕ) :
    stageSeq r emb k < stageSeq r emb (k + 1) := by
  change stageSeq r emb k < max (stageSeq r emb k + 1) _
  exact lt_of_lt_of_le (Order.lt_succ (stageSeq r emb k)) (le_max_left _ _)

lemma stageSeq_strictMono {C : Type 1} (r : C → C → Prop) (emb : ZFSet.{0} → C) :
    StrictMono (stageSeq r emb) :=
  strictMono_nat_of_lt_succ (stageSeq_lt_succ r emb)

lemma stageSeq_lt_limitStage {C : Type 1} (r : C → C → Prop) (emb : ZFSet.{0} → C) (k : ℕ) :
    stageSeq r emb k < limitStage r emb :=
  lt_of_lt_of_le (stageSeq_lt_succ r emb k) (le_ciSup Ordinal.bddAbove_of_small (k + 1))

lemma exists_stage_of_fin_mem {C : Type 1} (r : C → C → Prop) (emb : ZFSet.{0} → C)
    {n : ℕ} (a : Fin n → ZFSet.{0})
    (ha : ∀ i, a i ∈ ZFSet.vonNeumann (limitStage r emb)) :
    ∃ k : ℕ, ∀ i, a i ∈ ZFSet.vonNeumann (stageSeq r emb k) := by
  have h1 : ∀ i : Fin n, ∃ k : ℕ, a i ∈ ZFSet.vonNeumann (stageSeq r emb k) := by
    intro i
    have hlt : ZFSet.rank (a i) < ⨆ k : ℕ, stageSeq r emb k :=
      ZFSet.mem_vonNeumann.1 (ha i)
    rcases (lt_ciSup_iff Ordinal.bddAbove_of_small).1 hlt with ⟨k, hk⟩
    exact ⟨k, ZFSet.mem_vonNeumann.2 hk⟩
  choose f hf using h1
  refine ⟨Finset.univ.sup f, fun i => ?_⟩
  have hle : f i ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ i)
  exact ZFSet.vonNeumann_subset_of_le ((stageSeq_strictMono r emb).monotone hle) (hf i)

lemma reflection_sep {C : Type 1} (r : C → C → Prop) (emb : ZFSet.{0} → C)
    {n : ℕ} (p : MemFormula (n + 1)) (a : Fin n → ZFSet.{0})
    (ha : ∀ i, a i ∈ ZFSet.vonNeumann (limitStage r emb))
    (hb : ∀ x : ZFSet.{0}, p.realize r (Fin.cons (emb x) (fun i => emb (a i))) →
      x ∈ ZFSet.vonNeumann (limitStage r emb)) :
    ∃ y ∈ ZFSet.vonNeumann (limitStage r emb),
      ∀ x : ZFSet.{0}, x ∈ y ↔ p.realize r (Fin.cons (emb x) (fun i => emb (a i))) := by
  rcases exists_stage_of_fin_mem r emb a ha with ⟨k, hk⟩
  let α := limitStage r emb
  let y : ZFSet.{0} :=
    (ZFSet.vonNeumann α).sep (fun x => p.realize r (Fin.cons (emb x) (fun i => emb (a i))))
  have hy_mem : ∀ x : ZFSet.{0}, x ∈ y ↔ p.realize r (Fin.cons (emb x) (fun i => emb (a i))) := by
    intro x
    simp only [y, ZFSet.mem_sep]
    exact ⟨fun h => h.2, fun h => ⟨hb x h, h⟩⟩
  have hex : ∃ o : Ordinal.{0}, ∀ x : ZFSet.{0},
      p.realize r (Fin.cons (emb x) (fun i => emb (a i))) → x ∈ ZFSet.vonNeumann o :=
    ⟨α, hb⟩
  have hsub : y ⊆ ZFSet.vonNeumann (formulaBound r emb p a) := by
    intro x hx
    exact formulaBound_spec r emb p a hex x ((hy_mem x).1 hx)
  let t : Σ m : ℕ, MemFormula (m + 1) × (Fin m → Shrink.{0} (ZFSet.vonNeumann (stageSeq r emb k))) :=
    ⟨n, p, fun i => equivShrink (ZFSet.vonNeumann (stageSeq r emb k)) ⟨a i, hk i⟩⟩
  have ht_eq : (fun i => ((equivShrink (ZFSet.vonNeumann (stageSeq r emb k))).symm (t.2.2 i)).1) = a := by
    funext i
    simp [t]
  have hbound : formulaBound r emb p a + 1 ≤ stageSeq r emb (k + 1) := by
    have hle : formulaBound r emb t.2.1
          (fun i => ((equivShrink (ZFSet.vonNeumann (stageSeq r emb k))).symm (t.2.2 i)).1) + 1 ≤
        ⨆ s : Σ m : ℕ, MemFormula (m + 1) ×
            (Fin m → Shrink.{0} (ZFSet.vonNeumann (stageSeq r emb k))),
          formulaBound r emb s.2.1
            (fun i => ((equivShrink (ZFSet.vonNeumann (stageSeq r emb k))).symm (s.2.2 i)).1) + 1 :=
      le_ciSup Ordinal.bddAbove_of_small t
    rw [ht_eq] at hle
    exact le_trans hle (le_max_right _ _)
  have hyV : y ∈ ZFSet.vonNeumann α := by
    rw [ZFSet.mem_vonNeumann]
    have hrank : ZFSet.rank y ≤ formulaBound r emb p a := ZFSet.subset_vonNeumann.1 hsub
    exact lt_of_le_of_lt hrank
      (lt_of_lt_of_le (Order.lt_succ _) (le_trans hbound (stageSeq_lt_limitStage r emb (k + 1)).le))
  exact ⟨y, hyV, hy_mem⟩

end Reflection

lemma model_all_power :
    ∃ (C : Type 1) (r : C → C → Prop) (V : C),
      Ackermann r V ∧ ∀ x, HasPower r x := by
  let α : Ordinal.{0} := limitStage (C := ZFSet.{0}) (· ∈ ·) id
  refine ⟨ZFSet.{0}, (· ∈ ·), ZFSet.vonNeumann α, ?_, ?_⟩
  · refine
      { extensionality := fun x y h => ZFSet.ext h
        completeness := ?_
        classComprehension := ?_
        setComprehension := ?_
        foundation := ZFSet.mem_wf }
    · intro x hx y hy
      rcases hy with hyx | hsub
      · exact ZFSet.isTransitive_vonNeumann α x hx hyx
      · exact ZFSet.mem_vonNeumann_of_subset hsub hx
    · intro n p a
      refine ⟨(ZFSet.vonNeumann α).sep (fun x =>
        p.realize (· ∈ ·) (Fin.cons x (Fin.cons (ZFSet.vonNeumann α) a))), ?_⟩
      intro x
      simp [ZFSet.mem_sep]
    · intro n p a ha hb
      exact reflection_sep (C := ZFSet.{0}) (· ∈ ·) id p a ha hb
  · intro x
    refine ⟨x.powerset, fun z => ?_⟩
    change z ∈ x.powerset ↔ Subclass (· ∈ ·) z x
    rw [ZFSet.mem_powerset]
    rfl

def toClass (a : ZFSet.{0}) : Set ZFSet.{0} := {z | z ∈ a}

lemma toClass_injective : Function.Injective toClass := by
  intro a b h
  apply ZFSet.ext
  intro z
  have hz := congr_fun h z
  exact eq_iff_iff.1 hz

def classMem (A B : Set ZFSet.{0}) : Prop :=
  ∃ a : ZFSet.{0}, A = toClass a ∧ a ∈ B

lemma classMem_toClass_left (a : ZFSet.{0}) (B : Set ZFSet.{0}) :
    classMem (toClass a) B ↔ a ∈ B := by
  constructor
  · rintro ⟨a', ha', hmem⟩
    cases toClass_injective ha'
    exact hmem
  · intro h
    exact ⟨a, rfl, h⟩

lemma acc_classMem_toClass (a : ZFSet.{0}) : Acc classMem (toClass a) := by
  induction a using ZFSet.mem_wf.induction with
  | h a ih =>
    refine Acc.intro (toClass a) ?_
    rintro B ⟨b, rfl, hb⟩
    exact ih b hb

lemma wf_classMem : WellFounded classMem := by
  refine ⟨fun B => Acc.intro B ?_⟩
  rintro A ⟨a, rfl, _⟩
  exact acc_classMem_toClass a

lemma model_some_no_power :
    ∃ (C : Type 1) (r : C → C → Prop) (V : C),
      Ackermann r V ∧ HasPower r V ∧ ∃ x, ¬ r x V ∧ ¬ HasPower r x := by
  let α : Ordinal.{0} := limitStage (C := Set ZFSet.{0}) classMem toClass
  let Vset : ZFSet.{0} := ZFSet.vonNeumann α
  let V : Set ZFSet.{0} := toClass Vset
  refine ⟨Set ZFSet.{0}, classMem, V, ?_, ?_, ?_⟩
  · refine
      { extensionality := ?_
        completeness := ?_
        classComprehension := ?_
        setComprehension := ?_
        foundation := wf_classMem }
    · intro A B h
      ext z
      simpa [classMem_toClass_left] using h (toClass z)
    · rintro X ⟨x, rfl, hx⟩ Y hY
      rcases hY with ⟨y, rfl, hyx⟩ | hsub
      · exact ⟨y, rfl, ZFSet.isTransitive_vonNeumann α x hx hyx⟩
      · let y : ZFSet.{0} := x.sep (fun z => z ∈ Y)
        have hYeq : Y = toClass y := by
          ext z
          simp only [toClass, Set.mem_setOf_eq, y, ZFSet.mem_sep]
          constructor
          · intro hz
            have hz' : classMem (toClass z) (toClass x) :=
              hsub (toClass z) ((classMem_toClass_left z Y).2 hz)
            exact ⟨(classMem_toClass_left z (toClass x)).1 hz', hz⟩
          · exact fun h => h.2
        have hysub : y ⊆ x := fun z hz => (ZFSet.mem_sep.1 hz).1
        refine ⟨y, hYeq, ZFSet.mem_vonNeumann_of_subset hysub hx⟩
    · intro n p a
      refine ⟨{x : ZFSet.{0} | x ∈ Vset ∧
        p.realize classMem (Fin.cons (toClass x) (Fin.cons V a))}, ?_⟩
      intro X
      constructor
      · rintro ⟨x, rfl, hxV, hp⟩
        exact ⟨⟨x, rfl, hxV⟩, hp⟩
      · rintro ⟨⟨x, rfl, hxV⟩, hp⟩
        exact ⟨x, rfl, hxV, hp⟩
    · intro n p a ha hb
      have ha' : ∀ i : Fin n, ∃ ai : ZFSet.{0}, a i = toClass ai ∧ ai ∈ Vset := ha
      choose a' ha'eq ha'mem using ha'
      have hfun : (fun i => toClass (a' i)) = a := funext fun i => (ha'eq i).symm
      have hb' : ∀ x : ZFSet.{0},
          p.realize classMem (Fin.cons (toClass x) (fun i => toClass (a' i))) →
          x ∈ ZFSet.vonNeumann α := by
        intro x hx
        rw [hfun] at hx
        exact (classMem_toClass_left x V).1 (hb (toClass x) hx)
      rcases reflection_sep (C := Set ZFSet.{0}) classMem toClass p a' ha'mem hb' with
        ⟨y, hyV, hy_iff⟩
      refine ⟨toClass y, (classMem_toClass_left y V).2 hyV, ?_⟩
      intro X
      constructor
      · rintro ⟨x, rfl, hxy⟩
        rw [← hfun]
        exact (hy_iff x).1 hxy
      · intro hp
        rcases hb X hp with ⟨x, rfl, _⟩
        rw [← hfun] at hp
        exact (classMem_toClass_left x (toClass y)).2 ((hy_iff x).2 hp)
  · refine ⟨toClass Vset.powerset, fun Z => ?_⟩
    constructor
    · rintro ⟨z, rfl, hz⟩ W ⟨w, rfl, hwz⟩
      exact ⟨w, rfl, ZFSet.mem_powerset.1 hz hwz⟩
    · intro hsub
      let z : ZFSet.{0} := Vset.sep (fun w => w ∈ Z)
      have hZeq : Z = toClass z := by
        ext w
        simp only [toClass, Set.mem_setOf_eq, z, ZFSet.mem_sep]
        constructor
        · intro hw
          have hw' : classMem (toClass w) V :=
            hsub (toClass w) ((classMem_toClass_left w Z).2 hw)
          exact ⟨(classMem_toClass_left w V).1 hw', hw⟩
        · exact fun h => h.2
      have hzsub : z ⊆ Vset := fun w hw => (ZFSet.mem_sep.1 hw).1
      exact ⟨z, hZeq, ZFSet.mem_powerset.2 hzsub⟩
  · refine ⟨Set.univ, ?_, ?_⟩
    · rintro ⟨x, hx, _⟩
      have hmem : x ∈ x := by
        have : x ∈ toClass x := by
          rw [← hx]
          exact Set.mem_univ x
        exact this
      exact (ZFSet.mem_wf.irrefl).irrefl x hmem
    · rintro ⟨Y, hY⟩
      have hsub : Subclass classMem Y Set.univ := by
        rintro Z ⟨z, rfl, _⟩
        exact ⟨z, rfl, Set.mem_univ z⟩
      have hYY : classMem Y Y := (hY Y).2 hsub
      exact (wf_classMem.irrefl).irrefl Y hYY

end OMA.P_mo_92647

theorem OMA.solution : type_of% @OMA.S_mo_92647.main :=
  ⟨OMA.P_mo_92647.model_all_power, OMA.P_mo_92647.model_some_no_power⟩
