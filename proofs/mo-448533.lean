import OMAStatements.S_mo_448533

open OMA.S_mo_448533
open CategoryTheory Opposite Simplicial Set unitInterval

namespace OMA.P_mo_448533

universe u

lemma nondiscrete :
    ¬ ∀ X : TopCat.{0}, ∃ (D : Type u) (_ : SmallCategory D),
      Nonempty (ContinuousMap.HomotopyEquiv X (SSet.toTop.obj (nerve D))) := by
  intro h
  obtain ⟨D, inst, ⟨e⟩⟩ := h (TopCat.of ℚ)
  let Y := TopCat.of (ULift.{u} ℚ)
  let Z := TopCat.discrete.obj (ULift.{u} ℚ)
  let i : Z ⟶ Y := @TopCat.ofHom Z Y Z.str Y.str ⟨fun x ↦ x, continuous_of_discreteTopology⟩
  let f : SSet.toTop.obj (nerve D) ⟶ Y :=
    TopCat.ofHom ⟨fun x ↦ ULift.up (e.invFun x), Homeomorph.ulift.symm.continuous.comp e.invFun.continuous⟩
  let A : SSet.{u} := (Functor.const _).obj (ULift.{u} ℚ)
  let a : TopCat.toSSet.obj Y ≅ A := TopCat.toSSetIsoConst Y
  let b : TopCat.toSSet.obj Z ≅ A := TopCat.toSSetIsoConst Z
  have w : b.inv ≫ TopCat.toSSet.map i = a.inv := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply (Y.toSSetObjEquiv n).injective
    ext t
    rfl
  let g := (sSetTopAdj.homEquiv (nerve D) Z).symm
    (sSetTopAdj.homEquiv (nerve D) Y f ≫ a.hom ≫ b.inv)
  have hg : g ≫ i = f := by
    dsimp only [g]
    rw [← Adjunction.homEquiv_naturality_right_symm]
    simp only [Category.assoc, w, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply]
  have he (x : ℚ) : e.invFun (e x) = x := by
    obtain ⟨H⟩ := e.left_inv
    simpa using TotallyDisconnectedSpace.eq_of_continuous
      (fun t : I ↦ H (t, x)) (H.continuous.comp (continuous_id.prodMk continuous_const)) 0 1
  apply not_isOpen_singleton (0 : ℚ)
  convert (isOpen_discrete ({ULift.up 0} : Set Z)).preimage (g.hom.continuous.comp e.continuous) using 1
  ext x
  have hx := ConcreteCategory.congr_hom hg (e x)
  change (g (e x) : ULift ℚ) = ULift.up (e.invFun (e x)) at hx
  change x ∈ ({0} : Set ℚ) ↔ g (e x) ∈ ({ULift.up 0} : Set Z)
  rw [hx, he]
  change x = 0 ↔ ULift.up x = ULift.up (0 : ℚ)
  simp

lemma zigzag_path {D : Type u} [SmallCategory D] (x y : D) :
    Nonempty (Path (vertex x) (vertex y)) ↔ Zigzag x y := by
  constructor
  · let Q := Quotient (Zigzag.setoid D)
    let Z := TopCat.discrete.obj Q
    let l : nerve D ⟶ (Functor.const _).obj Q :=
      { app := fun n ↦ ↾fun s ↦ Quotient.mk _ (s.obj 0)
        naturality := by
          intro n m f
          ext s
          change Quotient.mk (Zigzag.setoid D) (s.obj (f.unop.toOrderHom 0)) =
            Quotient.mk (Zigzag.setoid D) (s.obj 0)
          exact Quotient.sound (Zigzag.of_inv (s.map (homOfLE (Fin.zero_le _)))) }
    let a := l ≫ (TopCat.toSSetIsoConst Z).inv
    let g := (sSetTopAdj.homEquiv (nerve D) Z).symm a
    have hg (z : D) : g (vertex z) = Quotient.mk (Zigzag.setoid D) z := by
      have h := (sSetTopAdj.homEquiv (nerve D) Z).apply_symm_apply a
      rw [Adjunction.homEquiv_unit] at h
      have h' := congrArg (fun η : nerve D ⟶ TopCat.toSSet.obj Z ↦
        TopCat.toSSetObj₀Equiv (η.app (op ⦋0⦌) (nerveEquiv.symm z))) h
      exact h'
    rintro ⟨p⟩
    apply @Quotient.exact _ (Zigzag.setoid D) x y
    have hz : g (vertex x) = g (vertex y) := by
      simpa using TotallyDisconnectedSpace.eq_of_continuous
        (fun t : I ↦ g (p t)) (g.hom.continuous.comp p.continuous) 0 1
    exact (hg x).symm.trans (hz.trans (hg y))
  · have edge {x y : D} (f : x ⟶ y) : Path (vertex x) (vertex y) := by
      let a := sSetTopAdj.unit.app (nerve D)
      let d := nerve.edgeMk f
      let s := a.app (op ⦋1⦌) d.edge
      let k := (SSet.toTop.obj (nerve D)).toSSetObjEquiv _ s
      refine ⟨k.comp ⟨_, stdSimplexHomeomorphUnitInterval.symm.continuous⟩, ?_, ?_⟩
      · have h := ConcreteCategory.congr_hom (a.naturality (SimplexCategory.δ 1).op) d.edge
        change a.app _ ((nerve D).δ 1 d.edge) = (TopCat.toSSet.obj _).δ 1 s at h
        rw [d.src_eq] at h
        change k (stdSimplexHomeomorphUnitInterval.symm 0) = vertex x
        rw [vertex, ← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply, h]
        rw [TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObjEquiv_δ_apply]
        congr 1
        rw [Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0), stdSimplex.map_vertex]
        rfl
      · have h := ConcreteCategory.congr_hom (a.naturality (SimplexCategory.δ 0).op) d.edge
        change a.app _ ((nerve D).δ 0 d.edge) = (TopCat.toSSet.obj _).δ 0 s at h
        rw [d.tgt_eq] at h
        change k (stdSimplexHomeomorphUnitInterval.symm 1) = vertex y
        rw [vertex, ← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply, h]
        rw [TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObjEquiv_δ_apply]
        congr 1
        rw [Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0), stdSimplex.map_vertex]
        rfl
    intro h
    induction h with
    | refl => exact ⟨Path.refl _⟩
    | tail _ hz ih =>
      obtain ⟨p⟩ := ih
      exact hz.elim (fun ⟨f⟩ ↦ ⟨p.trans (edge f)⟩) (fun ⟨f⟩ ↦ ⟨p.trans (edge f).symm⟩)

lemma no_pathFunctor : ¬ PathFunctorExists := by
  rintro ⟨one, mul, _, _, hl, hr, _, _, ho, hm⟩
  let X := TopCat.of ℝ
  let p : C(I, X) := ⟨fun t ↦ (t : ℝ) - 1, by fun_prop⟩
  let q : C(I, X) := ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩
  let l : C(X, X) := ⟨fun x ↦ min x 0, by fun_prop⟩
  let r : C(X, X) := ⟨fun x ↦ max x 0, by fun_prop⟩
  have hc : ContinuousMap.const I (0 : X) = one X 0 := by
    obtain ⟨e, _, _, _, _, _, _, _, _, _, h⟩ := ho X X (ContinuousMap.const X (0 : X)) 0
    ext t
    exact h (e.symm t) |>.trans (congrArg (one X 0) (e.apply_symm_apply t))
  have hpq : p 1 = q 0 := by change (1 : ℝ) - 1 = 0; ring
  have lp : l.comp p = p := ContinuousMap.ext fun t ↦ min_eq_left (sub_nonpos.mpr t.2.2)
  have lq : l.comp q = one X (p 1) := by
    rw [hpq, show q 0 = 0 from rfl, ← hc]
    exact ContinuousMap.ext fun t ↦ min_eq_right t.2.1
  have rq : r.comp q = q := ContinuousMap.ext fun t ↦ max_eq_left t.2.1
  have rp : r.comp p = one X (q 0) := by
    rw [show q 0 = 0 from rfl, ← hc]
    exact ContinuousMap.ext fun t ↦ max_eq_right (sub_nonpos.mpr t.2.2)
  have h₁ := hm X X l p q hpq
  have h₂ := hm X X r p q hpq
  rw [lp, lq] at h₁
  rw [rp, rq] at h₂
  obtain ⟨a, _, _, _, a1, am, _, _, _, _, ha⟩ := h₁
  obtain ⟨b, _, _, b0, _, bm, _, _, _, _, hb⟩ := h₂
  obtain ⟨c, _, _, _, c1, cm, _, _, _, _, hc'⟩ := hr X p
  obtain ⟨d, _, _, d0, _, dm, _, _, _, _, hd⟩ := hl X q
  let t : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have t0 : 0 < t := by change (0 : ℝ) < 1 / 2; norm_num
  have t1 : t < 1 := by change (1 : ℝ) / 2 < 1; norm_num
  have hneg : min (mul X p q t : ℝ) 0 < 0 := by
    change l.comp (mul X p q) t < 0
    rw [ha, hc']
    have hh := cm (am t1)
    rw [a1, c1] at hh
    change (c (a t) : ℝ) < 1 at hh
    exact sub_neg.mpr hh
  have hpos : 0 < max (mul X p q t : ℝ) 0 := by
    change 0 < r.comp (mul X p q) t
    rw [hb, hd]
    have hh := dm (bm t0)
    rwa [b0, d0] at hh
  have hn : (mul X p q t : ℝ) < 0 := by simpa using hneg
  rw [max_eq_right hn.le] at hpos
  exact (lt_irrefl _ hpos)

end OMA.P_mo_448533

open OMA.P_mo_448533

theorem OMA.solution : type_of% @OMA.S_mo_448533.main := by
  refine ⟨nondiscrete, fun D inst x y ↦ @zigzag_path D inst x y, ?_, no_pathFunctor⟩
  rintro X ⟨f, hf⟩
  obtain ⟨p⟩ := (hf 0 1).mp (by decide)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) ((hf 1 0).mpr ⟨p.symm⟩)
