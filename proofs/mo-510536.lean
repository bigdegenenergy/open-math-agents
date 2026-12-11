import OMAStatements.S_mo_510536

open OMA.S_mo_510536
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

namespace OMA.P_mo_510536

theorem counterexample : ¬ (type_of% @OMA.S_mo_510536.main.{u}) := by
  intro h
  let Y : SSet.{u} := Δ[0]
  let X : SSet.{u} := Y ⨿ Y
  let i : Y ⟶ X := coprod.inl
  let j : Y ⟶ X := coprod.inr
  let f : X ⟶ Y := coprod.desc (𝟙 Y) (𝟙 Y)
  have hi : i ≫ f = 𝟙 Y := coprod.inl_desc _ _
  have hj : j ≫ f = 𝟙 Y := coprod.inr_desc _ _
  let P := PUnit.{u + 1}
  have hw := h X Y f (by
    intro n
    refine ⟨0, fun b => ?_⟩
    refine ⟨b ≫ i, 0, fun _ => b, le_rfl, ?_, rfl, ?_⟩
    · simp [Category.assoc, hi]
    · intro k
      exact Fin.elim0 k) P
  let l : Y ⟶ ∏ᶜ (fun _ : P => X) := Limits.Pi.lift (fun _ => i)
  let r : Y ⟶ ∏ᶜ (fun _ : P => X) := Limits.Pi.lift (fun _ => j)
  let g : (∏ᶜ (fun _ : P => X)) ⟶ ∏ᶜ (fun _ : P => Y) := Limits.Pi.map (fun _ : P => f)
  have he : l ≫ g = r ≫ g := by
    apply Limits.Pi.hom_ext
    intro p
    simp [l, r, g, hi, hj]
  let z : SSet.toTop.obj Y := SSet.toTopSimplex.inv.app ⦋0⦌ default
  let x := SSet.toTop.map l z
  let y := SSet.toTop.map r z
  have hxy : SSet.toTop.map g x = SSet.toTop.map g y := by
    simpa only [Functor.map_comp, TopCat.comp_app, x, y] using
      congrArg (fun k => SSet.toTop.map k z) he
  have hp : Joined x y := hw.2.1 x y (by rw [hxy])
  let B : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  let c (b : Bool) : SSet.toTop.obj Y ⟶ B :=
    TopCat.ofHom (ContinuousMap.const _ (ULift.up b))
  let a (b : Bool) : Y ⟶ TopCat.toSSet.obj B := (sSetTopAdj.homEquiv _ _) (c b)
  let d : X ⟶ TopCat.toSSet.obj B := coprod.desc (a false) (a true)
  let e : (∏ᶜ (fun _ : P => X)) ⟶ TopCat.toSSet.obj B :=
    Limits.Pi.π (fun _ : P => X) PUnit.unit ≫ d
  let q : SSet.toTop.obj (∏ᶜ (fun _ : P => X)) ⟶ B :=
    (sSetTopAdj.homEquiv _ _).symm e
  have hl : l ≫ e = a false := by simp [l, e, d, i, coprod.inl_desc]
  have hr : r ≫ e = a true := by simp [r, e, d, j, coprod.inr_desc]
  have hq₀ : SSet.toTop.map l ≫ q = c false := by
    dsimp only [q]
    rw [← sSetTopAdj.homEquiv_naturality_left_symm, hl]
    exact (sSetTopAdj.homEquiv _ _).symm_apply_apply _
  have hq₁ : SSet.toTop.map r ≫ q = c true := by
    dsimp only [q]
    rw [← sSetTopAdj.homEquiv_naturality_left_symm, hr]
    exact (sSetTopAdj.homEquiv _ _).symm_apply_apply _
  have hx : q x = (ULift.up false : B) :=
    congrArg (fun k : SSet.toTop.obj Y ⟶ B => k z) hq₀
  have hy : q y = (ULift.up true : B) :=
    congrArg (fun k : SSet.toTop.obj Y ⟶ B => k z) hq₁
  obtain ⟨p⟩ := hp.map q.hom.continuous
  have hs : (Set.range p).Subsingleton :=
    (isPreconnected_range p.continuous).subsingleton
  have hends := hs (Set.mem_range_self (0 : unitInterval)) (Set.mem_range_self 1)
  rw [p.source, p.target, hx, hy] at hends
  cases hends

end OMA.P_mo_510536

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510536.main) :=
  OMA.P_mo_510536.counterexample
