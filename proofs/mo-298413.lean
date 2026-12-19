import OMAStatements.S_mo_298413

open CategoryTheory Limits Opposite Simplicial
open OMA.S_mo_298413

namespace OMA.P_mo_298413

universe u

noncomputable def free : SSet.{u} ⥤ SCR.{u} :=
  (Functor.whiskeringRight _ _ _).obj CommRingCat.free

noncomputable def freeAdj : free.{u} ⊣ underlying :=
  CommRingCat.adj.whiskerRight _

noncomputable def generators : MorphismProperty SCR.{u} :=
  .ofHoms (fun n : ℕ ↦ free.map (SSet.boundary.{u} n).ι)

lemma generators_rlp : generators.{u}.rlp = IsTrivialFibration := by
  ext X Y p
  constructor
  · intro hp A B i hi
    obtain ⟨n⟩ := hi
    exact (freeAdj.hasLiftingProperty_iff _ _).1 (hp _ ⟨n⟩)
  · intro hp A B i hi
    obtain ⟨n⟩ := hi
    exact (freeAdj.hasLiftingProperty_iff _ _).2 (hp _ ⟨n⟩)

lemma underlying_finitelyAccessible : underlying.{u}.IsFinitelyAccessible.{u} := by
  apply Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr
  constructor
  intro J _ _
  apply preservesColimitsOfShape_of_evaluation
  intro k
  change PreservesColimitsOfShape J
    (((evaluation _ CommRingCat.{u}).obj k) ⋙ forget CommRingCat.{u})
  infer_instance

noncomputable def initialArrow : SCR.{u} ⥤ Arrow SCR.{u} where
  obj A := Arrow.mk (initial.to A)
  map f := Arrow.homMk (𝟙 _) f (by
    apply initialIsInitial.hom_ext)

lemma cofibrantReplacement :
    ∃ (Q : SCR.{u} ⥤ SCR.{u}) (q : Q ⟶ 𝟭 SCR.{u}),
        ∀ A : SCR.{u}, IsCofibrant (Q.obj A) ∧ IsTrivialFibration (q.app A) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : OrderBot Cardinal.aleph0.{u}.ord.ToType := Cardinal.orderBotAleph0OrdToType
  let : underlying.{u}.IsFinitelyAccessible.{u} := underlying_finitelyAccessible
  let : generators.{u}.IsCardinalForSmallObjectArgument Cardinal.aleph0.{u} :=
    { isSmall := MorphismProperty.isSmall_ofHoms.{u}
        (fun n : ℕ ↦ free.map (SSet.boundary.{u} n).ι)
      preservesColimit := by
        intro A B X Y i hi f hf
        obtain ⟨n⟩ := hi
        have := freeAdj.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{u}
          (SSet.boundary.{u} n : SSet.{u})
        infer_instance }
  let data := SmallObject.functorialFactorizationData generators.{u} Cardinal.aleph0.{u}
  let Q := initialArrow.{u} ⋙ data.Z
  let q : Q ⟶ 𝟭 SCR.{u} :=
    { app := fun A ↦ data.p.app (initialArrow.obj A)
      naturality := fun A B f ↦ data.p.naturality (initialArrow.map f) }
  refine ⟨Q, q, fun A ↦ ⟨?_, ?_⟩⟩
  · change IsTrivialFibration.llp (initial.to (Q.obj A))
    intro X Y p hp
    have hp' : generators.rlp p :=
      Eq.mpr (congrArg (fun W : MorphismProperty SCR.{u} ↦ W p) generators_rlp) hp
    have h : initial.to (Q.obj A) = data.i.app (initialArrow.obj A) :=
      initialIsInitial.hom_ext _ _
    exact h.symm ▸ data.hi (initialArrow.obj A) p hp'
  · exact Eq.mp
      (congrArg (fun W : MorphismProperty SCR.{u} ↦ W (q.app A)) generators_rlp)
      (data.hp (initialArrow.obj A))

section Horns

variable (A : SCR.{u})

abbrev R (n : ℕ) := ↥(A.obj (op ⦋n⦌))

private lemma d_sub {n : ℕ} (j : Fin (n + 2)) (x y : R A (n + 1)) :
    A.δ j (x - y) = A.δ j x - A.δ j y :=
  map_sub (A.δ j).hom x y

private lemma d_add {n : ℕ} (j : Fin (n + 2)) (x y : R A (n + 1)) :
    A.δ j (x + y) = A.δ j x + A.δ j y :=
  map_add (A.δ j).hom x y

private lemma s_zero {n : ℕ} (j : Fin (n + 1)) :
    A.σ j (0 : R A n) = 0 :=
  map_zero (A.σ j).hom

private lemma d_d {n : ℕ} {j k : Fin (n + 3)} (h : j < k)
    (x : R A (n + 2)) :
    A.δ (k.pred (Fin.ne_zero_of_lt h)) (A.δ j x) =
      A.δ (j.castPred (Fin.ne_last_of_lt h)) (A.δ k x) := by
  have hj : (j.castPred (Fin.ne_last_of_lt h)).castSucc = j := by
    apply Fin.ext
    rfl
  have h' : (j.castPred (Fin.ne_last_of_lt h)).castSucc < k := by rwa [hj]
  have eq := A.δ_comp_δ' h'
  simpa only [CommRingCat.comp_apply, hj] using
    (congrArg (fun f : A.obj (op ⦋n + 2⦌) ⟶ A.obj (op ⦋n⦌) ↦ f x) eq).symm

private lemma ds_before {n : ℕ} {j : Fin (n + 3)} {b : Fin (n + 2)}
    (h : j.val < b.val) (x : R A (n + 1)) :
    ∃ c : Fin (n + 1),
      A.δ j (A.σ b x) = A.σ c (A.δ (j.castLT (lt_trans h b.isLt)) x) := by
  have hb : b ≠ 0 := by
    intro e
    have hz : b.val = 0 := congrArg Fin.val e
    omega
  let c := b.pred hb
  let a := j.castLT (lt_trans h b.isLt)
  have hc : c.succ = b := Fin.succ_pred b hb
  have ha : a.castSucc = j := Fin.ext rfl
  have hac : a ≤ c.castSucc := by
    have hv : c.val + 1 = b.val := congrArg Fin.val hc
    change j.val ≤ c.val
    omega
  have eq := A.δ_comp_σ_of_le hac
  rw [ha, hc] at eq
  refine ⟨c, ?_⟩
  simpa only [CommRingCat.comp_apply] using
    congrArg (fun f : A.obj (op ⦋n + 1⦌) ⟶ A.obj (op ⦋n + 1⦌) ↦ f x) eq

private lemma ds_after {n : ℕ} {j : Fin (n + 3)} {b : Fin (n + 2)}
    (h : b.succ < j) (x : R A (n + 1)) :
    ∃ c : Fin (n + 1),
      A.δ j (A.σ b x) = A.σ c (A.δ (j.pred (Fin.ne_zero_of_lt h)) x) := by
  have eq := A.δ_comp_σ_of_gt' h
  refine ⟨b.castLT (by have hv := j.isLt; change b.val + 1 < j.val at h; omega), ?_⟩
  simpa only [CommRingCat.comp_apply] using
    congrArg (fun f : A.obj (op ⦋n + 1⦌) ⟶ A.obj (op ⦋n + 1⦌) ↦ f x) eq

private lemma fillHigherHorn {n : ℕ} (i : Fin (n + 3))
    (v : ∀ j : Fin (n + 3), j ≠ i → R A (n + 1))
    (hv : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (h : j < k),
      A.δ (k.pred (Fin.ne_zero_of_lt h)) (v j hj) =
        A.δ (j.castPred (Fin.ne_last_of_lt h)) (v k hk)) :
    ∃ x : R A (n + 2), ∀ j (hj : j ≠ i), A.δ j x = v j hj := by
  have errorLeft (x : R A (n + 2)) (j k : Fin (n + 3)) (hj : j ≠ i)
      (hk : k ≠ i) (h : j < k) (hx : A.δ j x = v j hj) :
      A.δ (j.castPred (Fin.ne_last_of_lt h)) (v k hk - A.δ k x) = 0 := by
    rw [d_sub A, ← hv j k hj hk h, ← d_d A h, hx, sub_self]
  have errorRight (x : R A (n + 2)) (j k : Fin (n + 3)) (hj : j ≠ i)
      (hk : k ≠ i) (h : k < j) (hx : A.δ j x = v j hj) :
      A.δ (j.pred (Fin.ne_zero_of_lt h)) (v k hk - A.δ k x) = 0 := by
    rw [d_sub A, hv k j hk hj h, d_d A h, hx, sub_self]
  -- Correct the faces below the missing face in increasing order.
  have low (m : ℕ) (hm : m ≤ i.val) :
      ∃ x : R A (n + 2), ∀ j (hj : j ≠ i), j.val < m → A.δ j x = v j hj := by
    induction m with
    | zero => exact ⟨0, fun j _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ m ih =>
      obtain ⟨x, hx⟩ := ih (by omega)
      let k : Fin (n + 3) := ⟨m, by have := i.isLt; omega⟩
      have hki : k ≠ i := by
        intro e
        have h := congrArg Fin.val e
        change m = i.val at h
        omega
      have hkl : k ≠ Fin.last (n + 2) := by
        intro e
        have h := congrArg Fin.val e
        change m = n + 2 at h
        have := i.isLt
        omega
      let e := v k hki - A.δ k x
      refine ⟨x + A.σ (k.castPred hkl) e, fun j hj hjm ↦ ?_⟩
      rw [d_add A]
      by_cases hjk : j = k
      · subst j
        have eq := A.δ_comp_σ_self' (n := n + 1)
          (show k = (k.castPred hkl).castSucc from Fin.ext rfl)
        have he : A.δ k (A.σ (k.castPred hkl) e) = e :=
          by simpa only [CommRingCat.comp_apply, CommRingCat.id_apply] using
            congrArg (fun f : A.obj (op ⦋n + 1⦌) ⟶ A.obj (op ⦋n + 1⦌) ↦ f e) eq
        rw [he]
        dsimp only [e]
        abel
      · have hlt : j < k := by
          have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
          change j.val < k.val
          change j.val ≠ m at hne
          change j.val < m
          omega
        obtain ⟨c, hc⟩ := ds_before A
          (b := k.castPred hkl) (show j.val < (k.castPred hkl).val from hlt) e
        rw [hc]
        have he : A.δ (j.castPred (Fin.ne_last_of_lt hlt)) e = 0 :=
          errorLeft x j k hj hki hlt (hx j hj hlt)
        rw [show j.castLT _ = j.castPred (Fin.ne_last_of_lt hlt) from Fin.ext rfl,
          he, s_zero A, add_zero, hx j hj hlt]
  -- Correct the faces above the missing face in decreasing order.
  have high (m : ℕ) (hm : m ≤ n + 2 - i.val) :
      ∃ x : R A (n + 2), ∀ j (hj : j ≠ i),
        j < i ∨ n + 3 - m ≤ j.val → A.δ j x = v j hj := by
    induction m with
    | zero =>
      obtain ⟨x, hx⟩ := low i.val le_rfl
      exact ⟨x, fun j hj h ↦ h.elim (hx j hj) (fun h ↦ (Nat.not_le_of_lt j.isLt h).elim)⟩
    | succ m ih =>
      obtain ⟨x, hx⟩ := ih (by omega)
      let k : Fin (n + 3) := ⟨n + 3 - (m + 1), by omega⟩
      have hkval : k.val = n + 3 - (m + 1) := rfl
      have hki : i < k := by
        change i.val < k.val
        omega
      have hk0 : k ≠ 0 := Fin.ne_zero_of_lt hki
      let e := v k (ne_of_gt hki) - A.δ k x
      refine ⟨x + A.σ (k.pred hk0) e, fun j hj h ↦ ?_⟩
      rw [d_add A]
      by_cases hjk : j = k
      · subst j
        have eq := A.δ_comp_σ_succ' (n := n + 1) (Fin.succ_pred k hk0).symm
        have he : A.δ k (A.σ (k.pred hk0) e) = e :=
          by simpa only [CommRingCat.comp_apply, CommRingCat.id_apply] using
            congrArg (fun f : A.obj (op ⦋n + 1⦌) ⟶ A.obj (op ⦋n + 1⦌) ↦ f e) eq
        rw [he]
        dsimp only [e]
        abel
      · rcases h with h | h
        · have hlt := h.trans hki
          have hp : (k.pred hk0).val + 1 = k.val := congrArg Fin.val (Fin.succ_pred k hk0)
          have hb : j.val < (k.pred hk0).val := by
            change j.val < i.val at h
            change i.val < k.val at hki
            omega
          obtain ⟨c, hc⟩ := ds_before A hb e
          rw [hc]
          have he : A.δ (j.castPred (Fin.ne_last_of_lt hlt)) e = 0 :=
            errorLeft x j k hj (ne_of_gt hki) hlt (hx j hj (Or.inl h))
          rw [show j.castLT _ = j.castPred (Fin.ne_last_of_lt hlt) from Fin.ext rfl,
            he, s_zero A, add_zero, hx j hj (Or.inl h)]
        · have hgt : k < j := by
            have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
            change k.val < j.val
            omega
          have hjm : n + 3 - m ≤ j.val := by
            change k.val < j.val at hgt
            omega
          have hs : (k.pred hk0).succ < j := by rwa [Fin.succ_pred]
          obtain ⟨c, hc⟩ := ds_after A hs e
          rw [hc, errorRight x j k hj (ne_of_gt hki) hgt
            (hx j hj (Or.inr hjm)), s_zero A, add_zero, hx j hj (Or.inr hjm)]
  obtain ⟨x, hx⟩ := high (n + 2 - i.val) le_rfl
  refine ⟨x, fun j hj ↦ hx j hj ?_⟩
  by_cases h : j < i
  · exact Or.inl h
  · right
    have hi := i.isLt
    have hne : j.val ≠ i.val := fun he ↦ hj (Fin.ext he)
    change ¬ j.val < i.val at h
    omega

lemma allKan : SSet.KanComplex (underlying.obj A) := by
  apply SSet.KanComplex.iff.mpr
  intro n i f hf
  let v (j : Fin (n + 2)) (hj : j ≠ i) : R A n := SSet.yonedaEquiv (f j hj)
  suffices ∃ x : R A (n + 1), ∀ j (hj : j ≠ i), A.δ j x = v j hj by
    obtain ⟨x, hx⟩ := this
    refine ⟨SSet.yonedaEquiv.symm x, fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    have hxe := (SSet.yonedaEquiv (X := underlying.obj A) (n := ⦋n + 1⦌)).apply_symm_apply
      (show (underlying.obj A).obj (op ⦋n + 1⦌) from x)
    rw [hxe]
    exact hx j hj
  cases n with
  | zero =>
    let j := i.rev
    have hji : j ≠ i := by
      intro h
      have hval := congrArg Fin.val h
      change 2 - (i.val + 1) = i.val at hval
      have := i.isLt
      omega
    refine ⟨A.σ (0 : Fin 1) (v j hji), fun k hk ↦ ?_⟩
    have hkj : k = j := by
      by_contra h
      have hki : k.val ≠ i.val := fun e ↦ hk (Fin.ext e)
      have hv : k.val ≠ j.val := fun e ↦ h (Fin.ext e)
      have hvi : j.val ≠ i.val := fun e ↦ hji (Fin.ext e)
      have := k.isLt
      have := j.isLt
      have := i.isLt
      omega
    subst k
    have eq : A.σ (0 : Fin 1) ≫ A.δ j = 𝟙 _ := by
      fin_cases i
      · exact A.δ_comp_σ_succ (i := (0 : Fin 1))
      · exact A.δ_comp_σ_self (i := (0 : Fin 1))
    simpa only [CommRingCat.comp_apply, CommRingCat.id_apply] using
      congrArg (fun f : A.obj (op ⦋0⦌) ⟶ A.obj (op ⦋0⦌) ↦ f (v j hji)) eq
  | succ n =>
    refine fillHigherHorn A i v ?_
    intro j k hj hk h
    have eq := ((SSet.horn.isCompatible_iff f).mp hf) j k hj hk h
    have eq' := congrArg SSet.yonedaEquiv eq
    simp only [SSet.stdSimplex.yonedaEquiv_δ_comp] at eq'
    exact eq'

end Horns

end OMA.P_mo_298413

theorem OMA.solution : type_of% @OMA.S_mo_298413.main :=
  ⟨OMA.P_mo_298413.allKan, OMA.P_mo_298413.cofibrantReplacement⟩
