import OMAStatements.S_mo_333949

open OMA.S_mo_333949
open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite HomotopicalAlgebra

namespace OMA.P_mo_333949
universe u

abbrev T := (monomorphisms SSet.{u}).rlp
abbrev F := SSet.modelCategoryQuillen.J.{u}.rlp

lemma trivial_of_weak {A B : SSet.{u}} (k : A ⟶ B) (hk : F k)
    (hw : IsWeakEquivalence k) : T k := by
  obtain ⟨d⟩ := hw
  have sq : CommSq (𝟙 A) d.i k d.p := ⟨by simp⟩
  letI := d.hi k hk
  obtain ⟨⟨r, hr, hr'⟩⟩ := (inferInstance : sq.HasLift).exists_lift
  intro U V i hi
  constructor
  intro a b s
  letI := d.hp i hi
  have s' : CommSq (a ≫ d.i) i d.p b := ⟨by simpa using s.w⟩
  obtain ⟨⟨l, hl, hl'⟩⟩ := (inferInstance : s'.HasLift).exists_lift
  exact ⟨⟨l ≫ r, by rw [← Category.assoc, hl, Category.assoc, hr, Category.comp_id],
    by rw [Category.assoc, hr', hl']⟩⟩

lemma endpoint (j : Fin 2) : SSet.anodyneExtensions (stdSimplex.{u}.δ j) := by
  let k := j.rev
  have h : SSet.horn.{u} 1 k = stdSimplex.face ({j}ᶜ) := by
    have hj : ∀ j : Fin 2, j ≠ j.rev := by decide
    have hv : ∀ j v : Fin 2, v ≠ j.rev → v = j := by decide
    apply le_antisymm
    · rw [SSet.horn_eq_iSup]
      apply iSup_le
      intro v
      have he : v.val = j := hv j v.val v.property
      rw [he]
    · exact SSet.face_le_horn j k (hj j)
  have ha : SSet.anodyneExtensions (stdSimplex.face.{u} ({j}ᶜ)).ι := by
    rw [← h]
    exact .horn_ι k
  rw [← stdSimplex.faceSingletonComplIso_hom_ι]
  exact comp_mem _ _ _ (SSet.anodyneExtensions.of_isIso _) ha

noncomputable def contract (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app m := ↾fun z => stdSimplex.objMk
    { toFun := fun i => if (stdSimplex.objEquiv z.2).toOrderHom i = 0 then
        (stdSimplex.objEquiv z.1).toOrderHom i else Fin.last n
      monotone' := by
        intro i j hij
        have h := (stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        dsimp only
        split_ifs <;> simp_all [Fin.le_last] <;>
          exact (stdSimplex.objEquiv z.1).toOrderHom.monotone hij }
  naturality := by
    intro m m' f
    ext z
    apply stdSimplex.objEquiv.injective
    ext i
    rfl

lemma contract_zero (n : ℕ) : SSet.ι₀ ≫ contract.{u} n = 𝟙 _ := by
  ext ⟨⟨m⟩⟩ : 3
  funext z
  apply SSet.stdSimplex.ext
  intro i
  change (if (SSet.ι₀.app _ z).2 i = 0 then z i else Fin.last n) = z i
  simp

lemma contract_one (n : ℕ) : SSet.ι₁ ≫ contract.{u} n =
    stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  ext ⟨⟨m⟩⟩ : 3
  funext z
  apply SSet.stdSimplex.ext
  intro i
  change (if (SSet.ι₁.app _ z).2 i = 0 then z i else Fin.last n) = Fin.last n
  simp

lemma cylinder_end {A : SSet.{u}} (j : Fin 2) :
    A ◁ stdSimplex.δ j = fst A Δ[0] ≫
      (if j = 0 then SSet.ι₁ else SSet.ι₀) := by
  have hj : j = 0 ∨ j = 1 := by
    fin_cases j <;> decide
  rcases hj with rfl | rfl
  · simp only [if_pos rfl]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [stdSimplex.δ_zero_eq_const]
  · simp only [if_neg (by decide : (1 : Fin 2) ≠ 0)]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [stdSimplex.δ_one_eq_const]

lemma extend_zero {A E B : SSet.{u}} (k : E ⟶ B) (hk : F k)
    (a : A ⟶ E) (b : A ⊗ Δ[1] ⟶ B) (w : a ≫ k = SSet.ι₀ ≫ b) :
    ∃ c : A ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ c = a ∧ c ≫ k = b := by
  have he := (endpoint.{u} 1).whiskerLeft A
  letI := he k hk
  have sq : CommSq (fst A Δ[0] ≫ a) (A ◁ stdSimplex.δ 1) k b :=
    ⟨by simp [cylinder_end, w]⟩
  obtain ⟨⟨c, hh, hright⟩⟩ := (inferInstance : sq.HasLift).exists_lift
  refine ⟨c, ?_, hright⟩
  rw [cylinder_end] at hh
  simp only [if_neg (by decide : (1 : Fin 2) ≠ 0), Category.assoc] at hh
  let v : A ⟶ A ⊗ Δ[0] := CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hv : v ≫ fst A Δ[0] = 𝟙 _ := by simp [v]
  simpa [← Category.assoc, hv] using congrArg (fun t => v ≫ t) hh

lemma test {E B : SSet.{u}} (k : E ⟶ B) (hk : F k)
    (hv : ∀ (x : Δ[0] ⟶ B) {A D : SSet.{u}} (i : A ⟶ D), Mono i →
       ∀ (a : A ⟶ E) (b : D ⟶ Δ[0]), a ≫ k = i ≫ b ≫ x →
       ∃ c : D ⟶ E, i ≫ c = a ∧ c ≫ k = b ≫ x) : T k := by
  change (monomorphisms SSet.{u}).rlp k
  rw [SSet.rlp_monomorphisms]
  rintro A D i ⟨n⟩
  let i := (SSet.boundary.{u} n).ι
  constructor
  intro a b sq
  change CommSq a i k b at sq
  let H := contract.{u} n ≫ b
  have hz : SSet.ι₀ ≫ H = b := by
    change SSet.ι₀ ≫ (contract n ≫ b) = b
    rw [← Category.assoc, contract_zero, Category.id_comp]
  obtain ⟨c, hc, hck⟩ := extend_zero k hk a (i ▷ Δ[1] ≫ H)
    (by rw [SSet.ι₀_comp_assoc, hz]; exact sq.w)
  let v : Δ[0] ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  let t := stdSimplex.isTerminalObj₀.from Δ[n]
  obtain ⟨d, hd, hdk⟩ := hv (v ≫ b) i inferInstance (SSet.ι₁ ≫ c) t
    (by rw [Category.assoc, hck, SSet.ι₁_comp_assoc]
        simp [H, ← Category.assoc, contract_one, v, t])
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i (stdSimplex.δ (0 : Fin 2))
  let l := Q.isPushout.desc (fst Δ[n] Δ[0] ≫ d) c (by
    change (i ▷ Δ[0]) ≫ fst _ _ ≫ d = ((∂Δ[n] : SSet.{u}) ◁ stdSimplex.δ 0) ≫ c
    simp [cylinder_end, Category.assoc, hd])
  have hh : CommSq l Q.ι k H := ⟨by
    apply Q.hom_ext
    · have he : SSet.ι₁ ≫ H = t ≫ v ≫ b := by
        change SSet.ι₁ ≫ (contract n ≫ b) = _
        rw [← Category.assoc, contract_one]
        exact Category.assoc _ _ _
      simp only [Category.assoc, l, IsPushout.inl_desc_assoc, Q.inl_ι_assoc]
      change fst Δ[n] Δ[0] ≫ d ≫ k = (Δ[n] ◁ stdSimplex.δ 0) ≫ H
      rw [hdk, cylinder_end, if_pos rfl, Category.assoc, he]
    · simpa [l] using hck⟩
  letI := SSet.anodyneExtensions_pushoutObjObjι Q (endpoint 0) k hk
  obtain ⟨⟨L, hleft, hright⟩⟩ := (inferInstance : hh.HasLift).exists_lift
  have hside : (i ▷ Δ[1]) ≫ L = c := calc
    _ = (Q.inr ≫ Q.ι) ≫ L := by rw [Q.inr_ι]; rfl
    _ = Q.inr ≫ l := by rw [Category.assoc, hleft]
    _ = c := Q.isPushout.inr_desc _ _ _
  refine ⟨⟨SSet.ι₀ ≫ L, ?_, ?_⟩⟩
  · rw [← SSet.ι₀_comp_assoc, hside, hc]
  · rw [Category.assoc, hright, hz]

end OMA.P_mo_333949

open OMA.P_mo_333949

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_333949.main := by
  intro P X Y Z p q f g h hw
  let d := fibrationReplacement (comparison h)
  let B := pullback p (fibrationReplacement q).p
  let r : B ⟶ X := pullback.fst _ _
  let s : B ⟶ (fibrationReplacement q).Z := pullback.snd _ _
  let k := d.p
  have hk : F k := d.hp
  have hf (x : Δ[0] ⟶ X) :
      IsPullback (pullback.fst _ _) (homotopyFiberMap h x) k
        (pullback.lift (pullback.snd _ _ ≫ x) (pullback.fst _ _) (by simp [pullback.condition])) := by
    let m : pullback (fibrationReplacement q).p (x ≫ p) ⟶ B :=
      pullback.lift (pullback.snd _ _ ≫ x) (pullback.fst _ _) (by simp [pullback.condition])
    have hm : IsPullback m (pullback.snd _ _) r x := by
      apply IsPullback.of_right (h₁₂ := s) (v₁₃ := (fibrationReplacement q).p) (h₂₂ := p)
      · rw [show m ≫ s = pullback.fst _ _ from pullback.lift_snd _ _ _]
        exact IsPullback.of_hasPullback (fibrationReplacement q).p (x ≫ p)
      · exact pullback.lift_fst _ _ _
      · exact (IsPullback.of_hasPullback p (fibrationReplacement q).p).flip
    have hsnd : homotopyFiberMap h x ≫ pullback.snd _ _ = pullback.snd (k ≫ r) x := by
      unfold homotopyFiberMap pullback.map
      rw [pullback.lift_snd, Category.comp_id]
    have hfst : homotopyFiberMap h x ≫ pullback.fst _ _ = pullback.fst (k ≫ r) x ≫ k ≫ s := by
      unfold homotopyFiberMap pullback.map
      rw [pullback.lift_fst]
    apply IsPullback.of_bot (v₂₁ := pullback.snd _ _) (v₂₂ := r)
    · rw [hsnd]
      exact IsPullback.of_hasPullback (k ≫ r) x
    · change pullback.fst (k ≫ r) x ≫ k = homotopyFiberMap h x ≫ m
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc]
        change pullback.fst (k ≫ r) x ≫ k ≫ r = homotopyFiberMap h x ≫ m ≫ pullback.fst _ _
        rw [show m ≫ pullback.fst _ _ = pullback.snd _ _ ≫ x from pullback.lift_fst _ _ _]
        exact (pullback.condition (f := k ≫ r) (g := x)).trans
          (by rw [← Category.assoc, hsnd])
      · rw [Category.assoc, Category.assoc]
        change pullback.fst (k ≫ r) x ≫ k ≫ s = homotopyFiberMap h x ≫ m ≫ pullback.snd _ _
        rw [show m ≫ pullback.snd _ _ = pullback.fst _ _ from pullback.lift_snd _ _ _, hfst]
    · exact hm
  refine ⟨{ Z := d.Z, i := d.i, p := k, fac := d.fac, hi := d.hi, hp := ?_ }⟩
  apply test k hk
  intro x A D i hi a b w
  let v : pullback (fibrationReplacement q).p ((x ≫ r) ≫ p) ⟶ B :=
    pullback.lift (pullback.snd _ _ ≫ x ≫ r) (pullback.fst _ _) (by simp [pullback.condition, Category.assoc])
  have hp := hf (x ≫ r)
  have hF : F (homotopyFiberMap h (x ≫ r)) :=
    IsStableUnderBaseChange.of_isPullback hp hk
  have hT := trivial_of_weak _ hF (hw (x ≫ r))
  let u : D ⟶ pullback (fibrationReplacement q).p ((x ≫ r) ≫ p) :=
    pullback.lift (b ≫ x ≫ s) b (by simp [s, r, Category.assoc, pullback.condition])
  have hu : u ≫ v = b ≫ x := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      simp only [v, pullback.lift_fst]
      rw [← Category.assoc, show u ≫ pullback.snd _ _ = b from pullback.lift_snd _ _ _]
      rfl
    · rw [Category.assoc]
      simp only [v, pullback.lift_snd]
      exact pullback.lift_fst _ _ _
  let a' := hp.lift a (i ≫ u) (by
    change a ≫ k = (i ≫ u) ≫ v
    rw [Category.assoc, hu, w])
  have sq : CommSq a' i (homotopyFiberMap h (x ≫ r)) u := ⟨by simp [a']⟩
  letI := hT i hi
  refine ⟨sq.lift ≫ pullback.fst _ _, ?_, ?_⟩
  · simp [← Category.assoc, a']
  · rw [Category.assoc, hp.w, ← Category.assoc, sq.fac_right, hu]
