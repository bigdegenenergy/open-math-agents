import OMAStatements.S_mo_512862
import Mathlib.Order.Filter.Ultrafilter.Defs

open OMA.S_mo_512862

namespace OMA.P_mo_512862

universe u

theorem colim_unique_hom {C : Cat.{u}} {I : DirectedPoset} {Y : DirectedDiagram C I}
    {L : DirectedCocone Y} (hL : IsDirectedColimit L) (d : DirectedCocone Y)
    (m1 m2 : C.Hom L.pt d.pt) (h1 : ∀ i, C.comp m1 (L.leg i) = d.leg i)
    (h2 : ∀ i, C.comp m2 (L.leg i) = d.leg i) : m1 = m2 := by
  obtain ⟨m, -, hu⟩ := hL d
  rw [hu m1 h1, hu m2 h2]

theorem iso_of_colims {C : Cat.{u}} {I : DirectedPoset} {Y : DirectedDiagram C I}
    {L E : DirectedCocone Y} (hL : IsDirectedColimit L) (hE : IsDirectedColimit E)
    (φ : C.Hom L.pt E.pt) (hφ : ∀ i, C.comp φ (L.leg i) = E.leg i) : IsIso C φ := by
  obtain ⟨ψ, hψ, -⟩ := hE L
  refine ⟨ψ, ?_, ?_⟩
  · exact colim_unique_hom hL L _ _ (fun i => by rw [C.assoc, hφ i, hψ i])
      (fun i => C.id_comp _)
  · exact colim_unique_hom hE E _ _ (fun i => by rw [C.assoc, hψ i, hφ i])
      (fun i => C.id_comp _)

theorem colim_of_iso {C : Cat.{u}} {I : DirectedPoset} {Y : DirectedDiagram C I}
    {L : DirectedCocone Y} (hL : IsDirectedColimit L) (E : DirectedCocone Y)
    (φ : C.Hom L.pt E.pt) (hφ : ∀ i, C.comp φ (L.leg i) = E.leg i) (hiso : IsIso C φ) :
    IsDirectedColimit E := by
  obtain ⟨ψ, hψφ, hφψ⟩ := hiso
  intro d
  obtain ⟨m, hm, hu⟩ := hL d
  refine ⟨C.comp m ψ, fun i => ?_, fun m' hm' => ?_⟩
  · rw [← hφ i, C.assoc, ← C.assoc ψ φ, hψφ, C.id_comp, hm i]
  · have h : C.comp m' φ = m := hu _ (fun i => by rw [C.assoc, hφ i, hm' i])
    rw [← h, C.assoc, hφψ, C.comp_id]

theorem colim_transport {C : Cat.{u}} {I : DirectedPoset} (Y Y' : DirectedDiagram C I)
    (α : ∀ i, C.Hom (Y.obj i) (Y'.obj i)) (β : ∀ i, C.Hom (Y'.obj i) (Y.obj i))
    (hβα : ∀ i, C.comp (β i) (α i) = C.id _) (hαβ : ∀ i, C.comp (α i) (β i) = C.id _)
    (nat : ∀ {i j : I.Carrier} (h : I.le i j), C.comp (Y'.map h) (α i) = C.comp (α j) (Y.map h))
    (E : DirectedCocone Y) (E' : DirectedCocone Y') (hE' : IsDirectedColimit E')
    (δ : C.Hom E.pt E'.pt) (δ' : C.Hom E'.pt E.pt)
    (hδ'δ : C.comp δ' δ = C.id _)
    (hδ : ∀ i, C.comp (E'.leg i) (α i) = C.comp δ (E.leg i)) :
    IsDirectedColimit E := by
  intro d
  have hβnat : ∀ {i j : I.Carrier} (h : I.le i j),
      C.comp (β j) (Y'.map h) = C.comp (Y.map h) (β i) := by
    intro i j h
    calc C.comp (β j) (Y'.map h)
        = C.comp (β j) (C.comp (C.comp (Y'.map h) (α i)) (β i)) := by
          rw [C.assoc, hαβ, C.comp_id]
      _ = C.comp (C.comp (β j) (α j)) (C.comp (Y.map h) (β i)) := by
          rw [nat h, C.assoc, C.assoc]
      _ = C.comp (Y.map h) (β i) := by rw [hβα, C.id_comp]
  let d' : DirectedCocone Y' :=
    { pt := d.pt
      leg := fun i => C.comp (d.leg i) (β i)
      comm := fun {i j} h => by
        rw [C.assoc, hβnat h, ← C.assoc, d.comm h] }
  obtain ⟨m, hm, hu⟩ := hE' d'
  have hm' : ∀ i, C.comp m (E'.leg i) = C.comp (d.leg i) (β i) := hm
  have hE'leg : ∀ i, E'.leg i = C.comp δ (C.comp (E.leg i) (β i)) := by
    intro i
    rw [← C.assoc, ← hδ i, C.assoc, hαβ, C.comp_id]
  refine ⟨C.comp m δ, fun i => ?_, fun m₂ hm₂ => ?_⟩
  · rw [C.assoc, ← hδ i, ← C.assoc, hm' i, C.assoc, hβα, C.comp_id]
  · have h : C.comp m₂ δ' = m := hu _ (fun i => by
      show C.comp (C.comp m₂ δ') (E'.leg i) = C.comp (d.leg i) (β i)
      rw [hE'leg i, C.assoc, ← C.assoc δ', hδ'δ, C.id_comp, ← C.assoc, hm₂ i])
    rw [← h, C.assoc, hδ'δ, C.comp_id]


theorem part1 : ∀ (M_S M_pt S_cat Target : Cat.{1}) (P : Type)
       (stalk : P → Functor S_cat Target) (pull : P → Functor M_S M_pt)
       (G_S : Functor M_S S_cat) (G_pt : Functor M_pt Target),
       HasDirectedColimits S_cat →
       JointlyConservative stalk →
       (∀ x : P, PreservesDirectedColimits (stalk x)) →
       (∀ x : P, PreservesDirectedColimits (pull x)) →
       (∀ x : P, Nonempty (NatIso (Functor.comp (stalk x) G_S) (Functor.comp G_pt (pull x)))) →
       PreservesDirectedColimits G_pt →
       PreservesDirectedColimits G_S := by
  intro M_S M_pt S_cat Target P stalk pull G_S G_pt hS hcons hstalk hpull hiso hG I X c hc
  obtain ⟨L, hL⟩ := hS I (mapDirectedDiagram G_S X)
  obtain ⟨φ, hφ, -⟩ := hL (mapDirectedCocone G_S c)
  apply colim_of_iso hL (mapDirectedCocone G_S c) φ hφ
  apply hcons φ
  intro x
  obtain ⟨N⟩ := hiso x
  have hE' := hG I _ _ (hpull x I X c hc)
  have hE : IsDirectedColimit (mapDirectedCocone (stalk x) (mapDirectedCocone G_S c)) :=
    colim_transport (mapDirectedDiagram (stalk x) (mapDirectedDiagram G_S X))
      (mapDirectedDiagram G_pt (mapDirectedDiagram (pull x) X))
      (fun i => N.hom (X.obj i)) (fun i => N.inv (X.obj i))
      (fun i => N.left_inv (X.obj i)) (fun i => N.right_inv (X.obj i))
      (fun h => N.naturality (X.map h))
      (mapDirectedCocone (stalk x) (mapDirectedCocone G_S c))
      (mapDirectedCocone G_pt (mapDirectedCocone (pull x) c)) hE'
      (N.hom c.pt) (N.inv c.pt) (N.left_inv c.pt)
      (fun i => N.naturality (c.leg i))
  have hL' := hstalk x I _ L hL
  exact iso_of_colims hL' hE ((stalk x).map φ) (fun i => by
    show Target.comp ((stalk x).map φ) ((stalk x).map (L.leg i)) =
      (stalk x).map (G_S.map (c.leg i))
    rw [← (stalk x).map_comp, hφ i]
    rfl)

def coneFilter (I : DirectedPoset) : Filter I.Carrier where
  sets := {S | ∃ i, ∀ j, I.le i j → j ∈ S}
  univ_sets := ⟨Classical.choice I.nonempty, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨i, hi⟩ hST => ⟨i, fun j hj => hST (hi j hj)⟩
  inter_sets := fun ⟨i, hi⟩ ⟨i', hi'⟩ =>
    let ⟨k, hk, hk'⟩ := I.directed i i'
    ⟨k, fun j hj => ⟨hi j (I.le_trans hk hj), hi' j (I.le_trans hk' hj)⟩⟩

theorem cofinal_exists (I : DirectedPoset) :
    ∃ μ : MyUltrafilter I.Carrier, CofinalUltrafilter I μ := by
  haveI : Filter.NeBot (coneFilter I) :=
    Filter.forall_mem_nonempty_iff_neBot.mp (fun t ⟨i, hi⟩ => ⟨i, hi i (I.le_refl i)⟩)
  let U := Ultrafilter.of (coneFilter I)
  refine ⟨{ sets := fun A => ∀ᶠ x in (U : Filter I.Carrier), A x
            univ_mem := Filter.Eventually.of_forall (fun _ => trivial)
            empty_not_mem := fun h => by
              obtain ⟨x, hx⟩ := h.exists
              exact hx
            upward := fun h hAB => h.mono hAB
            inter_mem := fun h1 h2 => h1.and h2
            compl_or := fun A => U.em A }, ?_⟩
  intro i
  exact Ultrafilter.of_le (coneFilter I) ⟨i, fun j hj => hj⟩

theorem my_nonempty {X : Type} (μ : MyUltrafilter X) {A : X → Prop} (h : μ.sets A) :
    ∃ x, A x := by
  by_contra hne
  exact μ.empty_not_mem (μ.upward h (fun x hx => hne ⟨x, hx⟩))

theorem set_colim {I : DirectedPoset} {Y : DirectedDiagram setCat I} (E : DirectedCocone Y)
    (surj : ∀ z : E.pt, ∃ i, ∃ a : Y.obj i, E.leg i a = z)
    (inj : ∀ i (a a' : Y.obj i), E.leg i a = E.leg i a' →
      ∃ j, ∃ h : I.le i j, Y.map h a = Y.map h a') :
    IsDirectedColimit E := by
  intro d
  have dc : ∀ {i j : I.Carrier} (h : I.le i j) (a : Y.obj i), d.leg j (Y.map h a) = d.leg i a :=
    fun h a => congrFun (d.comm h) a
  have ec : ∀ {i j : I.Carrier} (h : I.le i j) (a : Y.obj i), E.leg j (Y.map h a) = E.leg i a :=
    fun h a => congrFun (E.comm h) a
  have wd : ∀ i i' (a : Y.obj i) (a' : Y.obj i'), E.leg i a = E.leg i' a' →
      d.leg i a = d.leg i' a' := by
    intro i i' a a' he
    obtain ⟨k, hik, hi'k⟩ := I.directed i i'
    have he2 : E.leg k (Y.map hik a) = E.leg k (Y.map hi'k a') := by
      rw [ec, ec]; exact he
    obtain ⟨l, hkl, hl⟩ := inj k _ _ he2
    rw [← dc hik a, ← dc hi'k a', ← dc hkl, ← dc hkl, hl]
  let m : E.pt → d.pt := fun z =>
    d.leg (Classical.choose (surj z)) (Classical.choose (Classical.choose_spec (surj z)))
  have hmspec : ∀ z, E.leg (Classical.choose (surj z))
      (Classical.choose (Classical.choose_spec (surj z))) = z :=
    fun z => Classical.choose_spec (Classical.choose_spec (surj z))
  have hm : ∀ i (a : Y.obj i), m (E.leg i a) = d.leg i a := fun i a =>
    wd _ _ _ _ (hmspec (E.leg i a))
  refine ⟨m, fun i => funext (fun a => hm i a), fun m' hm' => funext (fun z => ?_)⟩
  obtain ⟨i, a, rfl⟩ := surj z
  have h1 : m' (E.leg i a) = d.leg i a := congrFun (hm' i) a
  rw [h1, hm i a]

theorem ultra_pres (M : Cat.{1}) (UM : LeftUltracategory M) (F : Functor M setCat)
    (hF : LeftUltrafunctor UM F) : PreservesDirectedColimits F := by
  intro I X c hc
  obtain ⟨μ, hμ⟩ := cofinal_exists I
  obtain ⟨m, hm, -⟩ := hc ⟨UM.uprod μ X.obj, UM.coconeMap μ hμ X,
    fun h => UM.coconeMap_comm μ hμ X h⟩
  have hm' : ∀ i, M.comp m (c.leg i) = UM.coconeMap μ hμ X i := hm
  have hum : M.comp (UM.umap μ c.leg) m = UM.diag μ c.pt := by
    obtain ⟨m2, -, huniq⟩ := hc ⟨UM.uprod μ (fun _ => c.pt),
      fun i => M.comp (UM.diag μ c.pt) (c.leg i),
      fun {i j} h => by rw [M.assoc, c.comm h]⟩
    have k1 := huniq (M.comp (UM.umap μ c.leg) m)
      (fun i => by rw [M.assoc, hm' i, UM.umap_coconeMap μ hμ X c i])
    have k2 := huniq (UM.diag μ c.pt) (fun i => rfl)
    rw [k1, k2]
  have Fc : ∀ {A B C' : M.Obj} (g : M.Hom B C') (f : M.Hom A B) (z : F.obj A),
      F.map (M.comp g f) z = F.map g (F.map f z) := fun g f z => congrFun (F.map_comp g f) z
  refine set_colim _ ?_ ?_
  · show ∀ z : F.obj c.pt, ∃ i, ∃ a : F.obj (X.obj i), F.map (c.leg i) a = z
    intro z
    have e1 : setUltraDiag μ z =
        setUltraMap μ (fun x => F.map (c.leg x)) (hF.sigma μ X.obj (F.map m z)) := by
      rw [← hF.sigma_diag μ c.pt z, ← hF.sigma_nat μ c.leg (F.map m z)]
      congr 1
      rw [← hum]
      exact Fc _ _ _
    obtain ⟨g, hg⟩ := Quotient.exists_rep (hF.sigma μ X.obj (F.map m z))
    rw [← hg] at e1
    have e2 : ultraGermRel μ (fun _ => F.obj c.pt)
        { dom := fun _ => True, dom_mem := μ.univ_mem, val := fun _ _ => z }
        { dom := g.dom, dom_mem := g.dom_mem, val := fun x hx => F.map (c.leg x) (g.val x hx) } :=
      Quotient.exact e1
    have e3 : μ.sets (fun x => ∃ (_ : True) (h₂ : g.dom x),
        z = F.map (c.leg x) (g.val x h₂)) := e2
    obtain ⟨x, hx⟩ := my_nonempty μ e3
    obtain ⟨-, hx2, hxe⟩ := hx
    exact ⟨x, g.val x hx2, hxe.symm⟩
  · show ∀ i (a a' : F.obj (X.obj i)), F.map (c.leg i) a = F.map (c.leg i) a' →
      ∃ j, ∃ h : I.le i j, F.map (X.map h) a = F.map (X.map h) a'
    intro i a a' he
    have e1 := hF.sigma_coconeMap μ hμ X i a
    have e1' := hF.sigma_coconeMap μ hμ X i a'
    have ha : F.map (UM.coconeMap μ hμ X i) a = F.map (UM.coconeMap μ hμ X i) a' := by
      have he' : F.map (c.leg i) a = F.map (c.leg i) a' := he
      rw [← hm' i]
      exact (Fc m (c.leg i) a).trans ((congrArg (F.map m) he').trans (Fc m (c.leg i) a').symm)
    rw [ha, e1'] at e1
    have e2 := Quotient.exact e1
    have e3 : μ.sets (fun j => ∃ (h₁ : I.le i j) (_ : I.le i j),
        F.map (X.map h₁) a' = F.map (X.map h₁) a) := e2
    obtain ⟨j, hj⟩ := my_nonempty μ e3
    obtain ⟨h1, -, hj2⟩ := hj
    exact ⟨j, h1, hj2.symm⟩

def natPoset : DirectedPoset where
  Carrier := Nat
  le := fun a b => a ≤ b
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  nonempty := ⟨0⟩
  directed := fun i j => ⟨i + j, Nat.le_add_right i j, Nat.le_add_left j i⟩

def natDiag : DirectedDiagram setCat natPoset where
  obj k := {n : Nat // n < k}
  map h x := ⟨x.1, Nat.lt_of_lt_of_le x.2 h⟩
  map_refl _ := rfl
  map_trans _ _ := rfl

def natCocone : DirectedCocone natDiag where
  pt := Nat
  leg _ x := x.1
  comm _ := rfl

theorem natCocone_colim : IsDirectedColimit natCocone := by
  intro d
  refine ⟨fun (n : Nat) => d.leg (n + 1) ⟨n, Nat.lt_add_one n⟩, fun k => funext (fun x => ?_),
    fun m' hm' => funext (fun (n : Nat) => congrFun (hm' (n + 1)) ⟨n, Nat.lt_add_one n⟩)⟩
  have hle : natPoset.le ((x.1 : Nat) + 1) k := x.2
  exact (congrFun (d.comm hle) ⟨x.1, Nat.lt_add_one x.1⟩).symm

theorem natHom_not : ¬ PreservesDirectedColimits natHomFunctor := by
  intro hP
  have h := hP natPoset natDiag natCocone natCocone_colim
  obtain ⟨m, -, huniq⟩ := h ⟨Prop, fun _ _ => True, fun _ => rfl⟩
  have e1 := huniq (fun _ => True) (fun _ => rfl)
  have e2 := huniq (fun s : Nat → Nat => ∃ k, ∀ n, s n < k) (fun i => funext (fun s =>
    propext ⟨fun _ => trivial, fun _ => ⟨i, fun n => (s n).2⟩⟩))
  have e3 := congrFun (e2.trans e1.symm) (fun n => n)
  have : ∃ k, ∀ n : Nat, n < k := by
    have t : True := trivial
    exact (cast e3.symm t : ∃ k, ∀ n : Nat, n < k)
  obtain ⟨k, hk⟩ := this
  exact Nat.lt_irrefl k (hk k)

def idUltra : LeftUltrafunctor setUltracategory (Functor.id setCat) where
  sigma := fun {_} _ _ z => z
  sigma_nat := fun {_} _ {_ _} _ _ => rfl
  sigma_diag := fun {_} _ _ _ => rfl
  sigma_coconeMap := fun {_} _ _ _ _ _ => rfl

end OMA.P_mo_512862

theorem OMA.solution : type_of% @OMA.S_mo_512862.main := by
  refine ⟨OMA.P_mo_512862.part1, ⟨OMA.P_mo_512862.cofinal_exists,
    fun M UM F ⟨hF⟩ => OMA.P_mo_512862.ultra_pres M UM F hF⟩, ?_,
    ⟨OMA.P_mo_512862.idUltra⟩, OMA.P_mo_512862.natHom_not,
    fun ⟨hF⟩ => OMA.P_mo_512862.natHom_not (OMA.P_mo_512862.ultra_pres _ _ _ hF)⟩
  intro M_S M_pt S_cat P UM stalk pull G_S G_pt hS hcons hstalk hpull hiso ⟨hG⟩
  exact OMA.P_mo_512862.part1 M_S M_pt S_cat setCat P stalk pull G_S G_pt hS hcons hstalk
    hpull hiso (OMA.P_mo_512862.ultra_pres M_pt UM G_pt hG)
