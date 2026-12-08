import OMAStatements.S_mo_343634

open OMA.S_mo_343634
open scoped Topology ContDiff

namespace OMA.P_mo_343634

def pointDomain : ConvexDomain 0 :=
  ⟨Set.univ, convex_univ, by rw [interior_univ]; exact Set.univ_nonempty⟩

def point {X : Type*} (S : ChenStructure X) (x : X) : PlotPoints S :=
  ⟨⟨0, pointDomain, fun _ => x, S.constant pointDomain x⟩, ⟨0, Set.mem_univ _⟩⟩

lemma pointRel {X : Type*} (S : ChenStructure X) (a : PlotPoints S) :
    PlotRelation (point S (evaluate a)) a := by
  refine ⟨fun _ => a.2, ⟨fun _ => a.2.val, contDiffOn_const, fun _ => rfl⟩, ?_, rfl⟩
  rfl

lemma evalRespects {X : Type*} {S : ChenStructure X} (a b : PlotPoints S)
    (h : PlotRelation a b) : evaluate a = evaluate b := by
  obtain ⟨f, _, hc, hp⟩ := h
  exact (congrFun hc a.2).symm.trans (congrArg b.1.map hp)

def qeval {X : Type*} (S : ChenStructure X) : PlotColimit S → PlotTopology S :=
  Quot.lift evaluate evalRespects

lemma qeval_bij {X : Type*} (S : ChenStructure X) : Function.Bijective (qeval S) := by
  constructor
  · intro q r h
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    obtain ⟨b, rfl⟩ := Quot.exists_rep r
    change evaluate a = evaluate b at h
    exact (Quot.sound (pointRel S a)).symm.trans (by
      rw [h]
      exact Quot.sound (pointRel S b))
  · intro x
    exact ⟨Quot.mk _ (point S x), rfl⟩

lemma qeval_homeo {X : Type*} (S : ChenStructure X) : IsHomeomorph (qeval S) := by
  apply isHomeomorph_iff_isQuotientMap_injective.mpr
  refine ⟨⟨⟨?_⟩, (qeval_bij S).2⟩, (qeval_bij S).1⟩
  change TopologicalSpace.coinduced evaluate inferInstance =
    TopologicalSpace.coinduced (qeval S)
      (TopologicalSpace.coinduced (Quot.mk (PlotRelation (S := S))) inferInstance)
  rw [coinduced_compose] <;> rfl

lemma components_homeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : Function.Bijective (mapComponents (⟨e, e.continuous⟩ : C(A, B))) := by
  let f : C(A, B) := ⟨e, e.continuous⟩
  let g : C(B, A) := ⟨e.symm, e.symm.continuous⟩
  change Function.Bijective (mapComponents f)
  have hl : Function.LeftInverse (mapComponents g) (mapComponents f) := by
    intro q
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective q
    change ZerothHomotopy.mk (e.symm (e a)) = ZerothHomotopy.mk a
    rw [e.symm_apply_apply]
  have hr : Function.RightInverse (mapComponents g) (mapComponents f) := by
    intro q
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective q
    change ZerothHomotopy.mk (e (e.symm b)) = ZerothHomotopy.mk b
    rw [e.apply_symm_apply]
  exact ⟨hl.injective, hr.surjective⟩

lemma loops_homeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (n : ℕ) (a : A) :
    Function.Bijective (mapHomotopyGroup (⟨e, e.continuous⟩ : C(A, B)) n a) := by
  let f : C(A, B) := ⟨e, e.continuous⟩
  let g : C(B, A) := ⟨e.symm, e.symm.continuous⟩
  change Function.Bijective (mapHomotopyGroup f n a)
  constructor
  · intro p q h
    obtain ⟨p, rfl⟩ := Quotient.exists_rep p
    obtain ⟨q, rfl⟩ := Quotient.exists_rep q
    change Quotient.mk _ (mapGenLoop f n a p) = Quotient.mk _ (mapGenLoop f n a q) at h
    obtain ⟨H⟩ := Quotient.exact h
    apply Quotient.sound
    refine ⟨(H.compContinuousMap g).cast ?_ ?_⟩ <;>
      ext t <;> exact e.symm_apply_apply _
  · intro q
    obtain ⟨q, rfl⟩ := Quotient.exists_rep q
    let p : GenLoop (Fin n) A a :=
      ⟨g.comp q.1, fun t ht => by
        change e.symm (q.1 t) = a
        rw [q.2 t ht]
        exact e.symm_apply_apply a⟩
    refine ⟨Quotient.mk _ p, ?_⟩
    change Quotient.mk _ (mapGenLoop f n a p) = Quotient.mk _ q
    congr 1
    apply Subtype.ext
    ext t
    exact e.apply_symm_apply _

lemma weak_comp_homeo {A B D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] (e : A ≃ₜ B) (f : C(B, D))
    (h : IsWeakHomotopyEquivalence f) :
    IsWeakHomotopyEquivalence (f.comp (⟨e, e.continuous⟩ : C(A, B))) := by
  let g : C(A, B) := ⟨e, e.continuous⟩
  constructor
  · have he : mapComponents (f.comp g) = mapComponents f ∘ mapComponents g := by
      funext q
      obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective q
      rfl
    change Function.Bijective (mapComponents (f.comp g))
    rw [he]
    exact h.1.comp (components_homeo e)
  · intro a n hn
    have he : mapHomotopyGroup (f.comp g) n a =
        mapHomotopyGroup f n (g a) ∘ mapHomotopyGroup g n a := by
      funext q
      obtain ⟨p, rfl⟩ := Quotient.exists_rep q
      rfl
    change Function.Bijective (mapHomotopyGroup (f.comp g) n a)
    rw [he]
    exact (h.2 (g a) n hn).comp (loops_homeo e n a)

end OMA.P_mo_343634

open OMA.P_mo_343634

theorem OMA.solution : type_of% @OMA.S_mo_343634.main := by
  intro X _ S h hw
  let e := (qeval_homeo S).homeomorph (qeval S)
  have he : colimitComparison S h =
      (topologyComparison S h).comp (⟨e, e.continuous⟩ : C(PlotColimit S, PlotTopology S)) := by
    ext q
    obtain ⟨p, rfl⟩ := Quot.exists_rep q
    rfl
  rw [he]
  exact weak_comp_homeo e _ hw
