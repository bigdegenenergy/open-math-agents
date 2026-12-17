import OMAStatements.S_mo_425073
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_425073

namespace OMA.P_mo_425073

theorem fields (M : Type) [TopologicalSpace M] [CompactSpace M] [LocallyConnectedSpace M] :
    Finite (FieldOn M) ∧ Nat.card (FieldOn M) = 2 ^ Nat.card (ConnectedComponents M) := by
  let e : FieldOn M ≃ (ConnectedComponents M → Bool) :=
    { toFun := fun f => f.continuous.connectedComponentsLift
      invFun := fun g => ⟨g ∘ ((↑) : M → ConnectedComponents M),
        continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe⟩
      left_inv := fun f => ContinuousMap.ext fun _ => rfl
      right_inv := fun g => ((continuous_of_discreteTopology (f := g)).comp
        ConnectedComponents.continuous_coe).connectedComponentsLift_unique g rfl |>.symm }
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]⟩

variable {M N A B D E : Type} [TopologicalSpace M] [TopologicalSpace N]

theorem homeEntry (e : M ≃ₜ N) (i : A → M) (j : B → M) (a : A → Bool) (b : B → Bool) :
    entry (e ∘ i) (e ∘ j) a b = entry i j a b := by
  apply Nat.card_congr
  refine ⟨fun f => ⟨⟨f.1 ∘ e, f.1.continuous.comp e.continuous⟩, f.2⟩,
    fun f => ⟨⟨f.1 ∘ e.symm, f.1.continuous.comp e.symm.continuous⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    change f.1 (e.symm (e (i x))) = a x
    rw [e.symm_apply_apply, f.2.1]
  · intro y
    change f.1 (e.symm (e (j y))) = b y
    rw [e.symm_apply_apply, f.2.2]
  · intro f
    apply Subtype.ext
    exact ContinuousMap.ext fun x => congrArg f.1 (e.apply_symm_apply x)
  · intro f
    apply Subtype.ext
    exact ContinuousMap.ext fun x => congrArg f.1 (e.symm_apply_apply x)

theorem cylinderEntry (A T : Type) [TopologicalSpace A] [TopologicalSpace T] [PreconnectedSpace T]
    (s t : T) (a b : FieldOn A) :
    (a = b → entry (fun x => (x,s)) (fun x => (x,t)) a b = 1) ∧
    (a ≠ b → entry (fun x => (x,s)) (fun x => (x,t)) a b = 0) := by
  have constant (f : FieldOn (A × T)) (x : A) (u v : T) : f (x,u) = f (x,v) :=
    TotallyDisconnectedSpace.eq_of_continuous _ (f.continuous.comp
      (continuous_const.prodMk continuous_id)) u v
  constructor
  · rintro rfl
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨⟨a ∘ Prod.fst, a.continuous.comp continuous_fst⟩, by simp, by simp⟩, ?_⟩
    intro f
    exact Subtype.ext (ContinuousMap.ext fun (x,u) => (constant f.1 x u s).trans (f.2.1 x))
  · intro hab
    letI : IsEmpty (Extends (fun x => (x,s)) (fun x => (x,t)) a b) :=
      ⟨fun f => hab (ContinuousMap.ext fun x =>
        (f.2.1 x).symm.trans ((constant f.1 x s t).trans (f.2.2 x)))⟩
    exact Nat.card_of_isEmpty

def split : FieldOn (M ⊕ N) ≃ FieldOn M × FieldOn N where
  toFun f := (⟨fun x => f (.inl x), f.continuous.comp continuous_inl⟩,
    ⟨fun y => f (.inr y), f.continuous.comp continuous_inr⟩)
  invFun p := ⟨Sum.elim p.1 p.2, p.1.continuous.sumElim p.2.continuous⟩
  left_inv f := ContinuousMap.ext fun x => by cases x <;> rfl
  right_inv p := Prod.ext (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl)

theorem sumEntry (i : A → M) (j : B → M) (k : D → N) (l : E → N)
    (a : A → Bool) (b : B → Bool) (d : D → Bool) (e : E → Bool) :
    entry (Sum.map i k) (Sum.map j l) (Sum.elim a d) (Sum.elim b e) =
      entry i j a b * entry k l d e := by
  unfold entry
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine ⟨fun f => (⟨(split f.1).1, fun x => f.2.1 (.inl x), fun x => f.2.2 (.inl x)⟩,
    ⟨(split f.1).2, fun x => f.2.1 (.inr x), fun x => f.2.2 (.inr x)⟩),
    fun p => ⟨split.symm (p.1.1, p.2.1), ?_, ?_⟩, ?_, ?_⟩
  · rintro (x | x)
    · exact p.1.2.1 x
    · exact p.2.2.1 x
  · rintro (x | x)
    · exact p.1.2.2 x
    · exact p.2.2.2 x
  · exact fun f => Subtype.ext (split.symm_apply_apply f.1)
  · intro p
    have h := split.apply_symm_apply (p.1.1, p.2.1)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

variable [TopologicalSpace B]

def restrictGlue (i : A → M) (j : C(B,M)) (k : C(B,N)) (l : D → N)
    (a : A → Bool) (d : D → Bool) (f : Extends (left j k ∘ i) (right j k ∘ l) a d) :
    Σ b : FieldOn B, Extends i j a b × Extends k l b d :=
  let fm : FieldOn M := ⟨f.1 ∘ left j k, f.1.continuous.comp
    (continuous_quot_mk.comp continuous_inl)⟩
  let fn : FieldOn N := ⟨f.1 ∘ right j k, f.1.continuous.comp
    (continuous_quot_mk.comp continuous_inr)⟩
  ⟨fm.comp j, ⟨fm, f.2.1, fun _ => rfl⟩, ⟨fn, fun y =>
    congrArg f.1 (Quot.sound ⟨y, rfl, rfl⟩ : left j k (j y) = right j k (k y)).symm, f.2.2⟩⟩

theorem glueEntry [CompactSpace M] [LocallyConnectedSpace M]
    [CompactSpace N] [LocallyConnectedSpace N] [Fintype (FieldOn B)]
    (i : A → M) (j : C(B,M)) (k : C(B,N)) (l : D → N) (a : A → Bool) (d : D → Bool) :
    entry (left j k ∘ i) (right j k ∘ l) a d =
      ∑ b : FieldOn B, entry i j a b * entry k l b d := by
  classical
  have eqData (p q : Σ b : FieldOn B, Extends i j a b × Extends k l b d)
      (hb : p.1 = q.1) (hm : p.2.1.1 = q.2.1.1) (hn : p.2.2.1 = q.2.2.1) : p = q := by
    obtain ⟨b, f, g⟩ := p
    obtain ⟨c, u, v⟩ := q
    change b = c at hb
    subst c
    exact congrArg (Sigma.mk b) (Prod.ext (Subtype.ext hm) (Subtype.ext hn))
  let equiv := Equiv.ofBijective (restrictGlue i j k l a d) (by
    constructor
    · intro f g h
      have hm := congrArg (fun p => p.2.1.1) h
      have hn := congrArg (fun p => p.2.2.1) h
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      refine Quot.inductionOn x ?_
      rintro (m | n)
      · exact DFunLike.congr_fun hm m
      · exact DFunLike.congr_fun hn n
    · rintro ⟨b, f, g⟩
      have h : ∀ u v, seam j k u v → Sum.elim f.1 g.1 u = Sum.elim f.1 g.1 v := by
        rintro _ _ ⟨y, rfl, rfl⟩
        exact (f.2.2 y).trans (g.2.1 y).symm
      let F : FieldOn (Quot (seam j k)) :=
        ⟨Quot.lift _ h, continuous_quot_lift h (f.1.continuous.sumElim g.1.continuous)⟩
      refine ⟨⟨F, f.2.1, g.2.2⟩, eqData _ _ ?_ ?_ ?_⟩
      · exact ContinuousMap.ext f.2.2
      · exact ContinuousMap.ext fun _ => rfl
      · exact ContinuousMap.ext fun _ => rfl)
  letI : Finite (FieldOn M) := (fields M).1
  letI : Finite (FieldOn N) := (fields N).1
  letI (b : FieldOn B) : Finite (Extends i j a b × Extends k l b d) := by
    unfold Extends
    infer_instance
  unfold entry
  rw [Nat.card_congr equiv, Nat.card_sigma]
  simp only [Nat.card_prod]

end OMA.P_mo_425073

open OMA.P_mo_425073

theorem OMA.solution : type_of% @OMA.S_mo_425073.main := by
  refine ⟨fields, ?_, ?_, cylinderEntry, ?_, ?_, ?_⟩
  · intro M N _ _ _ _ _ _
    rw [(fields M).2, (fields N).2]
    exact (Nat.pow_right_injective (by decide : 1 < 2)).eq_iff
  · intros
    apply homeEntry
  · intros
    exact split.bijective
  · intros
    apply sumEntry
  · intros
    apply glueEntry
