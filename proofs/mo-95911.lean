import OMAStatements.S_mo_95911

open OMA.S_mo_95911
open Set

namespace OMA.P_mo_95911

private lemma point_eq {G : Type} [Group G] {x y : MilnorBG G}
    (hw : x.weight = y.weight) (hr : x.ratio = y.ratio) : x = y := by
  cases x
  cases y
  cases hw
  cases hr
  rfl

section Coordinates

variable {G K : Type} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]

private lemma open_weightSet (i : ℕ) {U : Set ℝ} (hU : IsOpen U) :
    IsOpen (MilnorBG.weightSet (G := G) i U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨i, U, hU, rfl⟩)

private lemma open_ratioSet (i j : ℕ) {U : Set G} (hU : IsOpen U) :
    IsOpen (MilnorBG.ratioSet i j U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨i, j, U, hU, rfl⟩)

private lemma continuous_weight (i : ℕ) :
    Continuous (fun x : MilnorBG G => x.weight i) :=
  continuous_def.2 (fun _ hU => open_weightSet i hU)

private lemma continuous_ratio (i j : ℕ) :
    Continuous (fun x : {x : MilnorBG G // 0 < x.weight i ∧ 0 < x.weight j} =>
      x.val.ratio i j) := by
  refine continuous_def.2 fun U hU => ?_
  have heq : (fun x : {x : MilnorBG G // 0 < x.weight i ∧ 0 < x.weight j} =>
      x.val.ratio i j) ⁻¹' U = Subtype.val ⁻¹' MilnorBG.ratioSet i j U := by
    ext x
    exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
  rw [heq]
  exact (open_ratioSet i j hU).preimage continuous_subtype_val

private lemma continuous_map (f : G →* K) (hf : Continuous f) :
    Continuous (MilnorBG.map f) := by
  apply continuous_generateFrom_iff.2
  rintro _ (⟨i, U, hU, rfl⟩ | ⟨i, j, U, hU, rfl⟩)
  · exact open_weightSet i hU
  · exact open_ratioSet i j (hU.preimage hf)

end Coordinates

section Limits

variable {I : Type} [Preorder I] {H : I → Type} [∀ i, Group (H i)]
variable {bond : BondingMaps H}

private def compare (bond : BondingMaps H) (x : MilnorBG (groupLimit bond)) :
    SpaceLimit bond :=
  ⟨fun a => x.map (limitProj bond a), fun a b hab =>
    point_eq rfl (funext fun i => funext fun j => (x.ratio i j).property a b hab)⟩

private lemma stage_weight_le (x : SpaceLimit bond) {a b : I} (hab : a ≤ b) :
    (x.val b).weight = (x.val a).weight :=
  congrArg MilnorBG.weight (x.property a b hab)

private lemma stage_weight (d : ∀ a b : I, ∃ c, a ≤ c ∧ b ≤ c)
    (x : SpaceLimit bond) (a b : I) :
    (x.val a).weight = (x.val b).weight := by
  obtain ⟨c, hac, hbc⟩ := d a b
  exact (stage_weight_le x hac).symm.trans (stage_weight_le x hbc)

private def limitRatio (x : SpaceLimit bond) (i j : ℕ) : groupLimit bond :=
  ⟨fun a => (x.val a).ratio i j, fun a b hab =>
    congrArg (fun y : MilnorBG (H a) => y.ratio i j) (x.property a b hab)⟩

private def assemble (a : I) (d : ∀ b c : I, ∃ k, b ≤ k ∧ c ≤ k)
    (x : SpaceLimit bond) : MilnorBG (groupLimit bond) where
  weight := (x.val a).weight
  nonneg := (x.val a).nonneg
  finite_support := (x.val a).finite_support
  total := (x.val a).total
  ratio := limitRatio x
  inactive i j h := by
    apply Subtype.ext
    funext b
    change (x.val b).ratio i j = 1
    apply (x.val b).inactive
    rw [stage_weight d x b a]
    exact h
  cocycle i j k hi hj hk := by
    apply Subtype.ext
    funext b
    change (x.val b).ratio i j * (x.val b).ratio j k = (x.val b).ratio i k
    apply (x.val b).cocycle <;> rw [stage_weight d x b a] <;> assumption

private lemma assemble_compare (a : I) (d : ∀ b c : I, ∃ k, b ≤ k ∧ c ≤ k)
    (x : MilnorBG (groupLimit bond)) :
    assemble a d (compare bond x) = x := by
  apply point_eq rfl
  funext i j
  apply Subtype.ext
  rfl

private lemma compare_assemble (a : I) (d : ∀ b c : I, ∃ k, b ≤ k ∧ c ≤ k)
    (x : SpaceLimit bond) : compare bond (assemble a d x) = x := by
  apply Subtype.ext
  funext b
  exact point_eq (stage_weight d x a b) rfl

variable [∀ i, TopologicalSpace (H i)]

private lemma continuous_stage (a : I) :
    Continuous (fun x : SpaceLimit bond => x.val a) :=
  (continuous_apply a).comp continuous_subtype_val

private lemma continuous_compare [∀ i, DiscreteTopology (H i)] :
    Continuous (compare bond) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro a
  exact continuous_map (limitProj bond a)
    ((continuous_apply a).comp continuous_subtype_val)

private lemma continuous_assemble (a : I) (d : ∀ b c : I, ∃ k, b ≤ k ∧ c ≤ k) :
    Continuous (assemble (bond := bond) a d) := by
  apply continuous_generateFrom_iff.2
  rintro _ (⟨i, U, hU, rfl⟩ | ⟨i, j, U, hU, rfl⟩)
  · exact (open_weightSet i hU).preimage (continuous_stage a)
  · let P : Set (SpaceLimit bond) :=
      {x | 0 < (x.val a).weight i ∧ 0 < (x.val a).weight j}
    have hP : IsOpen P := by
      exact (isOpen_lt continuous_const ((continuous_weight i).comp
        (continuous_stage a))).inter
        (isOpen_lt continuous_const ((continuous_weight j).comp (continuous_stage a)))
    have hr : ContinuousOn (fun x : SpaceLimit bond => limitRatio x i j) P := by
      apply continuousOn_iff_continuous_domRestrict.2
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro b
      let f : P → {y : MilnorBG (H b) // 0 < y.weight i ∧ 0 < y.weight j} :=
        fun x => ⟨x.val.val b, by
          rw [stage_weight d x.val b a]
          exact x.property⟩
      have hf : Continuous f :=
        ((continuous_stage b).comp continuous_subtype_val).subtype_mk _
      exact (continuous_ratio i j).comp hf
    exact hr.isOpen_inter_preimage hP hU

end Limits

end OMA.P_mo_95911

open OMA.P_mo_95911 in
theorem OMA.solution : type_of% @OMA.S_mo_95911.main := by
  intro I order ne H groups topology discrete finite directed bond refl_law comp_law
  let a : I := Classical.choice ne
  exact ⟨{ toFun := compare bond
           invFun := assemble a directed
           left_inv := assemble_compare a directed
           right_inv := compare_assemble a directed
           continuous_toFun := continuous_compare
           continuous_invFun := continuous_assemble a directed },
         fun _ _ => rfl⟩
