import OMAReductions.R_mo_423749_R1

-- Credit: @bigdegenenergy.

open OMA.S_mo_423749 (IsQSpace q0Card q1Card q2Card)
open Cardinal Set
open scoped Cardinal Topology

private theorem reals_not_q : ¬ IsQSpace ℝ := by
  intro h
  let f : ℚ → ℝ := fun r => r
  have hd : Dense (range f) := Rat.denseRange_cast
  have hm : IsMeagre (range f) := by
    rw [← iUnion_singleton_eq_range]
    apply isMeagre_iUnion
    intro r
    apply IsNowhereDense.isMeagre
    change interior (closure ({f r} : Set ℝ)) = ∅
    rw [isClosed_singleton.closure_eq, interior_singleton]
  exact not_isMeagre_of_isGδ_of_dense (h (range f)) hd hm

private theorem witness_bound (X : Type) [TopologicalSpace X] [T1Space X]
    (h : ¬ IsQSpace X) : ℵ₁ ≤ Cardinal.mk X := by
  by_contra! hc
  have : Countable X := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hc)
  apply h
  intro s
  simpa only [compl_compl] using (to_countable (sᶜ)).isGδ_compl

private theorem inf_eq_of_ch (hc : Cardinal.continuum.{0} = ℵ₁)
    (P : (X : Type) → TopologicalSpace X → Prop)
    (ht : ∀ X t, P X t → @T1Space X t)
    (hr : P ℝ inferInstance) :
    sInf {c : Cardinal | ∃ (X : Type) (t : TopologicalSpace X),
      P X t ∧ ¬ @IsQSpace X t ∧ Cardinal.mk X = c} = 𝔠 := by
  let S : Set Cardinal := {c | ∃ (X : Type) (t : TopologicalSpace X),
    P X t ∧ ¬ @IsQSpace X t ∧ Cardinal.mk X = c}
  have hmem : 𝔠 ∈ S := ⟨ℝ, inferInstance, hr, reals_not_q, mk_real⟩
  change sInf S = 𝔠
  apply le_antisymm (csInf_le' hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro c ⟨X, t, hp, hn, rfl⟩
  rw [hc]
  letI : TopologicalSpace X := t
  have : T1Space X := ht X t hp
  exact witness_bound X hn

theorem OMA.solution : OMA.R_mo_423749_R1.H1 := by
  intro hc
  refine ⟨?_, ?_, ?_⟩
  · simpa only [q0Card, and_assoc] using
      (inf_eq_of_ch hc
        (fun X t => @TopologicalSpace.MetrizableSpace X t ∧ @TopologicalSpace.SeparableSpace X t)
        (fun X t h => by
          letI : TopologicalSpace X := t
          have : TopologicalSpace.MetrizableSpace X := h.1
          infer_instance)
        ⟨inferInstance, inferInstance⟩)
  · simpa only [q1Card, and_assoc] using
      (inf_eq_of_ch hc
        (fun X t => @SecondCountableTopology X t ∧ @T1Space X t)
        (fun _ _ h => h.2) ⟨inferInstance, inferInstance⟩)
  · simpa only [q2Card, and_assoc] using
      (inf_eq_of_ch hc
        (fun X t => @SecondCountableTopology X t ∧ @T2Space X t)
        (fun X t h => by
          letI : TopologicalSpace X := t
          have : T2Space X := h.2
          infer_instance)
        ⟨inferInstance, inferInstance⟩)
