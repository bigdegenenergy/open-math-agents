import OMAStatements.S_mo_349235

-- Credit: @bigdegenenergy

open OMA.S_mo_349235

namespace QuotientLimitProof

private theorem cancelPre {C : Cat} {W U V : C.Obj} {a : C.Hom W U}
    (ia : Inv a) {f g : C.Hom U V} (h : C.comp a f = C.comp a g) : f = g := by
  have h' := congrArg (fun b => C.comp ia.inv b) h
  simpa only [← C.assoc, ia.inv_hom, C.id_comp] using h'

private def reverseIso {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {S : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    {P Q : GTorsor S} (a : TorsorIso P Q) : TorsorIso Q P where
  hom := a.inv.inv
  inv := ⟨a.hom, a.inv.inv_hom, a.inv.hom_inv⟩
  over := by rw [← a.over, ← C.assoc, a.inv.inv_hom, C.id_comp]
  equiv := by
    intro U g x
    have h := a.equiv g (C.comp x a.inv.inv)
    rw [C.assoc x, a.inv.inv_hom, C.comp_id] at h
    rw [← h, C.assoc, a.inv.hom_inv, C.comp_id]

private def composeIso {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {S : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    {P Q R : GTorsor S} (a : TorsorIso P Q) (b : TorsorIso Q R) : TorsorIso P R where
  hom := C.comp a.hom b.hom
  inv := {
    inv := C.comp b.inv.inv a.inv.inv
    hom_inv := by rw [C.assoc, ← C.assoc b.hom, b.inv.hom_inv, C.id_comp, a.inv.hom_inv]
    inv_hom := by rw [C.assoc, ← C.assoc a.inv.inv, a.inv.inv_hom, C.id_comp, b.inv.inv_hom]
  }
  over := by rw [C.assoc, b.over, a.over]
  equiv := by
    intro U g x
    rw [← C.assoc, a.equiv g x, b.equiv, C.assoc]

private def identityIso {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
    {S : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
    (P : GTorsor S) : TorsorIso P P where
  hom := C.id _
  inv := ⟨C.id _, C.id_comp _, C.id_comp _⟩
  over := C.id_comp _
  equiv := fun _ _ => by rw [C.comp_id, C.comp_id]

section Action
variable {I C : Cat} {G : GroupPresheaf C} {D : GDiagram I C G} (L : LimitCone D)

private def actOn {U : C.Obj} (g : G.val U) (x : C.Hom U L.pt) : C.Hom U L.pt :=
  L.lift (fun i => (D.act i).act g (C.comp x (L.proj i))) (by
    intro i j u
    rw [D.map_equiv u, C.assoc, L.comm u])

private theorem actOn_proj {U : C.Obj} (g : G.val U) (x : C.Hom U L.pt) (i : I.Obj) :
    C.comp (actOn L g x) (L.proj i) = (D.act i).act g (C.comp x (L.proj i)) :=
  by
    unfold actOn
    apply L.lift_proj
    intro i j u
    rw [D.map_equiv u, C.assoc, L.comm u]

private def limitAction : GAction C G L.pt where
  act := actOn L
  act_one := by
    intro U x
    apply L.lift_unique
    intro i
    rw [actOn_proj, (D.act i).act_one]
  act_mul := by
    intro U g h x
    apply L.lift_unique
    intro i
    rw [actOn_proj, actOn_proj, actOn_proj, (D.act i).act_mul]
  act_nat := by
    intro V U u g x
    apply L.lift_unique
    intro i
    rw [C.assoc, actOn_proj, actOn_proj, (D.act i).act_nat, C.assoc]

private theorem equivProj (i : I.Obj) : IsEquivariant (limitAction L) (D.act i) (L.proj i) :=
  fun g x => actOn_proj L g x i
end Action

section Coherence
variable {I C : Cat} {G : GroupPresheaf C} {T : C.Obj} {D : GDiagram I C G}
variable {S : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
variable (hI : IsCofiltered I) (Y : TwoLimObj S D)
include hI

private theorem parallelTorsor {i j : I.Obj} (u v : I.Hom i j) :
    (Y.trans u).hom = (Y.trans v).hom := by
  obtain ⟨k, w, hw⟩ := hI.equalize u v
  apply cancelPre (Y.trans w).inv
  rw [← Y.trans_comp, ← Y.trans_comp, hw]

private theorem forkAgreement {o j k l : I.Obj}
    (a : I.Hom k o) (b : I.Hom k j) (c : I.Hom l o) (d : I.Hom l j)
    {e f : C.Hom (Y.obj o).torsor.P (Y.obj j).torsor.P}
    (he : C.comp (Y.trans a).hom e = (Y.trans b).hom)
    (hf : C.comp (Y.trans c).hom f = (Y.trans d).hom) : e = f := by
  obtain ⟨m, ⟨r⟩, ⟨s⟩⟩ := hI.span k l
  apply cancelPre (Y.trans (I.comp r a)).inv
  calc
    C.comp (Y.trans (I.comp r a)).hom e = (Y.trans (I.comp r b)).hom := by
      rw [Y.trans_comp, C.assoc, he, ← Y.trans_comp]
    _ = (Y.trans (I.comp s d)).hom := parallelTorsor hI Y _ _
    _ = C.comp (Y.trans (I.comp s c)).hom f := by
      rw [Y.trans_comp s c, C.assoc, hf, ← Y.trans_comp]
    _ = C.comp (Y.trans (I.comp r a)).hom f := by
      rw [parallelTorsor hI Y (I.comp s c) (I.comp r a)]

private theorem existsFork (o j : I.Obj) :
    ∃ e : TorsorIso (Y.obj o).torsor (Y.obj j).torsor,
      ∃ (k : I.Obj) (a : I.Hom k o) (b : I.Hom k j),
        C.comp (Y.trans a).hom e.hom = (Y.trans b).hom := by
  obtain ⟨k, ⟨a⟩, ⟨b⟩⟩ := hI.span o j
  refine ⟨composeIso (reverseIso (Y.trans a)) (Y.trans b), k, a, b, ?_⟩
  change C.comp (Y.trans a).hom (C.comp (Y.trans a).inv.inv (Y.trans b).hom) = _
  rw [← C.assoc, (Y.trans a).inv.hom_inv, C.id_comp]

private noncomputable def bridge (o j : I.Obj) : TorsorIso (Y.obj o).torsor (Y.obj j).torsor :=
  Classical.choose (existsFork hI Y o j)

private theorem bridge_fork {o j k : I.Obj} (a : I.Hom k o) (b : I.Hom k j) :
    C.comp (Y.trans a).hom (bridge hI Y o j).hom = (Y.trans b).hom := by
  obtain ⟨l, c, d, h⟩ := Classical.choose_spec (existsFork hI Y o j)
  have he : C.comp (Y.trans a).hom
      (composeIso (reverseIso (Y.trans a)) (Y.trans b)).hom = (Y.trans b).hom := by
    change C.comp (Y.trans a).hom (C.comp (Y.trans a).inv.inv (Y.trans b).hom) = _
    rw [← C.assoc, (Y.trans a).inv.hom_inv, C.id_comp]
  have eq := forkAgreement hI Y c d a b h he
  change (bridge hI Y o j).hom = _ at eq
  rwa [eq]

private theorem bridge_comp (o : I.Obj) {i j : I.Obj} (u : I.Hom i j) :
    C.comp (bridge hI Y o i).hom (Y.trans u).hom = (bridge hI Y o j).hom := by
  obtain ⟨k, ⟨a⟩, ⟨b⟩⟩ := hI.span o i
  apply cancelPre (Y.trans a).inv
  rw [← C.assoc, bridge_fork hI Y a b, ← Y.trans_comp, bridge_fork hI Y a (I.comp b u)]
end Coherence

section Gluing
variable {I C : Cat} {G : GroupPresheaf C} {T : C.Obj} {D : GDiagram I C G}
variable {S : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop}
variable (L : LimitCone D) (hI : IsCofiltered I)
include hI

private theorem glueObj (Y : TwoLimObj S D) :
    ∃ A : QuotObj S (limitAction L),
      Nonempty (TwoLimHom (phiObj L (limitAction L) (equivProj L) A) Y) := by
  obtain ⟨o⟩ := hI.nonempty
  let e := bridge hI Y o
  let f := fun i => C.comp (e i).hom (Y.obj i).map
  have hf : ∀ {i j : I.Obj} (u : I.Hom i j), C.comp (f i) (D.map u) = f j := by
    intro i j u
    change C.comp (C.comp (e i).hom (Y.obj i).map) (D.map u) = f j
    rw [C.assoc, ← Y.trans_map u, ← C.assoc, bridge_comp hI Y o u]
  let A : QuotObj S (limitAction L) := {
    torsor := (Y.obj o).torsor
    map := L.lift f hf
    map_equiv := by
      intro U g x
      apply L.lift_unique
      intro i
      rw [C.assoc, L.lift_proj f hf i, equivProj L i, C.assoc, L.lift_proj f hf i]
      change C.comp ((Y.obj o).torsor.act.act g x) (C.comp (e i).hom (Y.obj i).map) = _
      rw [← C.assoc, (e i).equiv, (Y.obj i).map_equiv, C.assoc]
  }
  refine ⟨A, ⟨{ comp := fun i => { iso := e i, comm := L.lift_proj f hf i |>.symm },
                 compat := ?_ }⟩⟩
  intro i j u
  change C.comp (e i).hom (Y.trans u).hom = C.comp (C.id _) (e j).hom
  rw [C.id_comp]
  exact bridge_comp hI Y o u

private theorem componentsEqual {A B : QuotObj S (limitAction L)}
    (β : TwoLimHom (phiObj L (limitAction L) (equivProj L) A)
                   (phiObj L (limitAction L) (equivProj L) B))
    (i j : I.Obj) : (β.comp i).iso.hom = (β.comp j).iso.hom := by
  have step : ∀ {p q : I.Obj}, I.Hom p q → (β.comp p).iso.hom = (β.comp q).iso.hom := by
    intro p q u
    have h := β.compat u
    change C.comp (β.comp p).iso.hom (C.id _) = C.comp (C.id _) (β.comp q).iso.hom at h
    simpa only [C.comp_id, C.id_comp] using h
  obtain ⟨k, ⟨a⟩, ⟨b⟩⟩ := hI.span i j
  exact (step a).symm.trans (step b)
end Gluing

private theorem discreteFailure (C : Cat) (G : GroupPresheaf C) (D : GDiagram boolCat C G)
    (L : LimitCone D) (actX : GAction C G L.pt)
    (hproj : ∀ i : Bool, IsEquivariant actX (D.act i) (L.proj i))
    (T : C.Obj) (S : ∀ (P : C.Obj), GAction C G P → C.Hom P T → Prop)
    (A₀ : QuotObj S (D.act false)) (A₁ : QuotObj S (D.act true))
    (h : ¬ Nonempty (TorsorIso A₀.torsor A₁.torsor)) :
    ∃ Y : TwoLimObj S D,
      ∀ A : QuotObj S actX, ¬ Nonempty (TwoLimHom (phiObj L actX hproj A) Y) := by
  let objs : ∀ i : Bool, QuotObj S (D.act i) := fun i =>
    match i with
    | false => A₀
    | true => A₁
  let tr : ∀ {i j : Bool}, boolCat.Hom i j → TorsorIso (objs i).torsor (objs j).torsor := by
    intro i j u
    obtain ⟨p⟩ := u
    cases p
    exact identityIso (objs i).torsor
  let Y : TwoLimObj S D := {
    obj := objs
    trans := tr
    trans_map := by
      intro i j u
      obtain ⟨p⟩ := u
      cases p
      change C.comp (C.id _) (objs i).map = C.comp (objs i).map (D.map (boolCat.id i))
      rw [D.map_id, C.id_comp, C.comp_id]
    trans_id := fun _ => rfl
    trans_comp := by
      intro i j k u v
      obtain ⟨p⟩ := u
      cases p
      obtain ⟨q⟩ := v
      cases q
      exact (C.id_comp _).symm
  }
  refine ⟨Y, ?_⟩
  intro A hA
  obtain ⟨α⟩ := hA
  exact h ⟨composeIso (reverseIso (α.comp false).iso) (α.comp true).iso⟩

end QuotientLimitProof

open QuotientLimitProof in
theorem OMA.solution : type_of% @OMA.S_mo_349235.main := by
  constructor
  · intro I C G D L hI
    refine ⟨limitAction L, equivProj L, ?_, ?_⟩
    · intro actX' h' U g x
      apply L.lift_unique
      intro i
      rw [equivProj L i, h' i]
    · intro T S
      refine ⟨?_, ?_, glueObj L hI⟩
      · intro A B α β h
        obtain ⟨o⟩ := hI.nonempty
        exact h o
      · intro A B β
        obtain ⟨o⟩ := hI.nonempty
        let α : QuotHom A B := {
          iso := (β.comp o).iso
          comm := by
            apply L.lift_unique
            intro i
            rw [C.assoc, componentsEqual L hI β o i]
            exact (β.comp i).comm
        }
        exact ⟨α, fun i => componentsEqual L hI β o i⟩
  · exact discreteFailure
