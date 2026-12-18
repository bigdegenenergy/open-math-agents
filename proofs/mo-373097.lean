import OMAStatements.S_mo_373097
import Mathlib.Tactic

open OMA.S_mo_373097

namespace OMA.P_mo_373097

universe u
variable {A B C D X Y Z : MarkedSSet.{u}}

abbrev ev {A B : MarkedSSet.{u}} (f : MarkedHom A B) := f.hom.app

theorem hom_ext {f g : MarkedHom A B} (h : ∀ n x, ev f n x = ev g n x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      cases f
      cases g
      cases funext fun n => funext (h n)
      rfl

theorem id_left (f : MarkedHom A B) : MarkedHom.comp (MarkedHom.id B) f = f := rfl

theorem id_right (f : MarkedHom A B) : MarkedHom.comp f (MarkedHom.id A) = f := rfl

theorem reassoc (h : MarkedHom C D) (g : MarkedHom B C) (f : MarkedHom A B) :
    MarkedHom.comp (MarkedHom.comp h g) f = MarkedHom.comp h (MarkedHom.comp g f) := rfl

theorem prod_comp {A' B' : MarkedSSet.{u}} (f : MarkedHom A B) (g : MarkedHom C D)
    (f' : MarkedHom B A') (g' : MarkedHom D B') :
    markedProdMap (MarkedHom.comp f' f) (MarkedHom.comp g' g) = MarkedHom.comp (markedProdMap f' g') (markedProdMap f g) := rfl

theorem assoc_nat {X' Y' Z' : MarkedSSet.{u}} (f : MarkedHom X X') (g : MarkedHom Y Y')
    (h : MarkedHom Z Z') :
    MarkedHom.comp (markedAssoc X' Y' Z') (markedProdMap (markedProdMap f g) h) = MarkedHom.comp (markedProdMap f (markedProdMap g h)) (markedAssoc X Y Z) := rfl

theorem agree (R : PointedEndofunctor.{u}) (L : LaxMonoidalStruct R)
    (ht : MarkedIso (markedTerm (R.obj markedUnit))) (X Y : MarkedSSet.{u}) :
    MarkedHom.comp (prodComparison R X Y) (L.mu X Y) = MarkedHom.id _ := by
  obtain ⟨s, hs, _⟩ := ht
  have atUnit (n) (x y : (R.obj markedUnit).base.obj n) : x = y := by
    have hx := congrArg (fun k => ev k n x) hs
    have hy := congrArg (fun k => ev k n y) hs
    exact hx.symm.trans hy
  have fst := L.mu_nat (MarkedHom.id X) (markedTerm Y)
  have snd := L.mu_nat (markedTerm X) (MarkedHom.id Y)
  rw [R.map_id] at fst snd
  apply hom_ext
  intro n v
  have hf := congrArg (fun k => ev (MarkedHom.comp (R.map (markedRightUnitor X)) k) n v) fst
  have hg := congrArg (fun k => ev (MarkedHom.comp (R.map (markedLeftUnitor Y)) k) n v) snd
  simp only [← reassoc, ← R.map_comp] at hf hg
  have hr := congrArg (fun k => ev k n (v.1, PUnit.unit)) (L.right_unit X)
  have hl := congrArg (fun k => ev k n (PUnit.unit, v.2)) (L.left_unit Y)
  apply Prod.ext
  · exact hf.trans ((congrArg (fun t => ev (R.map (markedRightUnitor X)) n
      (ev (L.mu X markedUnit) n (v.1, t)))
      (atUnit n (ev (R.map (markedTerm Y)) n v.2) (ev L.eps n PUnit.unit))).trans hr)
  · exact hg.trans ((congrArg (fun t => ev (R.map (markedLeftUnitor Y)) n
      (ev (L.mu markedUnit Y) n (t, v.2)))
      (atUnit n (ev (R.map (markedTerm X)) n v.1) (ev L.eps n PUnit.unit))).trans hl)

theorem map_ev (R : PointedEndofunctor.{u}) (g : MarkedHom B C) (f : MarkedHom A B)
    (n) (x : (R.obj A).base.obj n) :
    ev (R.map g) n (ev (R.map f) n x) = ev (R.map (MarkedHom.comp g f)) n x :=
  congrArg (fun k => ev k n x) (R.map_comp g f).symm

theorem build (R : PointedEndofunctor.{u})
    (ht : MarkedIso (markedTerm (R.obj markedUnit)))
    (hi : ∀ X Y, MarkedIso (prodComparison R X Y)) :
    ∃ L : LaxMonoidalStruct R, ∀ L' : LaxMonoidalStruct R,
      L'.eps = L.eps ∧ ∀ X Y, L'.mu X Y = L.mu X Y := by
  classical
  choose m hm using hi
  have test (X Y : MarkedSSet.{u}) (n) (x y : (R.obj (markedProd X Y)).base.obj n)
      (h₁ : ev (R.map (markedFst X Y)) n x = ev (R.map (markedFst X Y)) n y)
      (h₂ : ev (R.map (markedSnd X Y)) n x = ev (R.map (markedSnd X Y)) n y) : x = y :=
    (congrArg (fun k => ev k n x) (hm X Y).1).symm.trans
      ((congrArg (ev (m X Y) n) (Prod.ext h₁ h₂)).trans
        (congrArg (fun k => ev k n y) (hm X Y).1))
  have fst (X Y : MarkedSSet.{u}) n (v : (R.obj X).base.obj n × (R.obj Y).base.obj n) :
      ev (R.map (markedFst X Y)) n (ev (m X Y) n v) = v.1 :=
    congrArg (fun k : MarkedHom (markedProd (R.obj X) (R.obj Y)) (markedProd (R.obj X) (R.obj Y)) => (ev k n v).1) (hm X Y).2
  have snd (X Y : MarkedSSet.{u}) n (v : (R.obj X).base.obj n × (R.obj Y).base.obj n) :
      ev (R.map (markedSnd X Y)) n (ev (m X Y) n v) = v.2 :=
    congrArg (fun k : MarkedHom (markedProd (R.obj X) (R.obj Y)) (markedProd (R.obj X) (R.obj Y)) => (ev k n v).2) (hm X Y).2
  refine ⟨⟨R.eta _, m, ?_, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro X X' Y Y' f g
    apply hom_ext
    intro n v
    apply test
    · change ev (R.map (markedFst _ _)) n (ev (R.map (markedProdMap f g)) n (ev (m X Y) n v)) =
        ev (R.map (markedFst _ _)) n (ev (m X' Y') n (ev (markedProdMap (R.map f) (R.map g)) n v))
      erw [fst, map_ev]
      change ev (R.map (MarkedHom.comp f (markedFst X Y))) n (ev (m X Y) n v) = _
      erw [← map_ev, fst]
      rfl
    · change ev (R.map (markedSnd _ _)) n (ev (R.map (markedProdMap f g)) n (ev (m X Y) n v)) =
        ev (R.map (markedSnd _ _)) n (ev (m X' Y') n (ev (markedProdMap (R.map f) (R.map g)) n v))
      erw [snd, map_ev]
      change ev (R.map (MarkedHom.comp g (markedSnd X Y))) n (ev (m X Y) n v) = _
      erw [← map_ev, snd]
      rfl
  · intro X Y
    apply hom_ext
    intro n v
    apply test
    · change ev (R.map (markedFst X Y)) n (ev (m X Y) n (ev (markedProdMap (R.eta X) (R.eta Y)) n v)) = _
      erw [fst]
      exact (congrArg (fun k => ev k n v) (R.eta_nat (markedFst X Y))).symm
    · change ev (R.map (markedSnd X Y)) n (ev (m X Y) n (ev (markedProdMap (R.eta X) (R.eta Y)) n v)) = _
      erw [snd]
      exact (congrArg (fun k => ev k n v) (R.eta_nat (markedSnd X Y))).symm
  · intro X Y Z
    apply hom_ext
    intro n v
    apply test
    · change ev (R.map (markedFst X (markedProd Y Z))) n (ev (R.map (markedAssoc X Y Z)) n
        (ev (m (markedProd X Y) Z) n (ev (markedProdMap (m X Y) (MarkedHom.id _)) n v))) =
        ev (R.map (markedFst X (markedProd Y Z))) n (ev (m X (markedProd Y Z)) n
          (ev (markedProdMap (MarkedHom.id _) (m Y Z)) n (ev (markedAssoc _ _ _) n v)))
      erw [fst, map_ev]
      change ev (R.map (MarkedHom.comp (markedFst X Y) (markedFst (markedProd X Y) Z))) n
        (ev (m (markedProd X Y) Z) n (ev (markedProdMap (m X Y) (MarkedHom.id _)) n v)) = _
      erw [← map_ev, fst]
      exact fst X Y n v.1
    · change ev (R.map (markedSnd X (markedProd Y Z))) n (ev (R.map (markedAssoc X Y Z)) n
        (ev (m (markedProd X Y) Z) n (ev (markedProdMap (m X Y) (MarkedHom.id _)) n v))) =
        ev (R.map (markedSnd X (markedProd Y Z))) n (ev (m X (markedProd Y Z)) n
          (ev (markedProdMap (MarkedHom.id _) (m Y Z)) n (ev (markedAssoc _ _ _) n v)))
      erw [snd]
      apply test
      · erw [map_ev, map_ev]
        change ev (R.map (MarkedHom.comp (markedSnd X Y) (markedFst (markedProd X Y) Z))) n
          (ev (m (markedProd X Y) Z) n (ev (markedProdMap (m X Y) (MarkedHom.id _)) n v)) =
          ev (R.map (markedFst Y Z)) n (ev (m Y Z) n (v.1.2, v.2))
        erw [← map_ev, fst, snd]
        exact (fst Y Z n (v.1.2, v.2)).symm
      · erw [map_ev, map_ev]
        change ev (R.map (markedSnd (markedProd X Y) Z)) n
          (ev (m (markedProd X Y) Z) n (ev (markedProdMap (m X Y) (MarkedHom.id _)) n v)) =
          ev (R.map (markedSnd Y Z)) n (ev (m Y Z) n (v.1.2, v.2))
        erw [snd, snd]
        rfl
  · intro X
    apply hom_ext
    intro n v
    exact snd _ _ n (ev (R.eta _) n v.1, v.2)
  · intro X
    apply hom_ext
    intro n v
    exact fst _ _ n (v.1, ev (R.eta _) n v.2)
  · intro L
    refine ⟨L.eps_eta, fun X Y => ?_⟩
    have h := congrArg (MarkedHom.comp (m X Y)) (agree R L ht X Y)
    simpa only [← reassoc, (hm X Y).1, id_left, id_right] using h

theorem combine (R : PointedEndofunctor.{u}) (f : MarkedHom B C)
    (g : MarkedHom A B) (h : MarkedHom D (R.obj A)) :
    MarkedHom.comp (R.map f) (MarkedHom.comp (R.map g) h) = MarkedHom.comp (R.map (MarkedHom.comp f g)) h := by
  rw [← reassoc, R.map_comp]

theorem fuse (R : PointedEndofunctor.{u}) (L : LaxMonoidalStruct R)
    (f : MarkedHom A B) (g : MarkedHom C D)
    (l : MarkedHom X (R.obj A)) (r : MarkedHom Y (R.obj C)) :
    MarkedHom.comp (L.mu B D) (markedProdMap (MarkedHom.comp (R.map f) l) (MarkedHom.comp (R.map g) r)) =
      MarkedHom.comp (R.map (markedProdMap f g)) (MarkedHom.comp (L.mu A C) (markedProdMap l r)) := by
  rw [prod_comp, ← reassoc, ← L.mu_nat, reassoc]

theorem fuse_left (R : PointedEndofunctor.{u}) (L : LaxMonoidalStruct R)
    (f : MarkedHom A B) (l : MarkedHom X (R.obj A)) (C : MarkedSSet.{u}) :
    MarkedHom.comp (L.mu B C) (markedProdMap (MarkedHom.comp (R.map f) l) (MarkedHom.id (R.obj C))) =
      MarkedHom.comp (R.map (markedProdMap f (MarkedHom.id C))) (MarkedHom.comp (L.mu A C) (markedProdMap l (MarkedHom.id (R.obj C)))) := by
  simpa only [R.map_id, id_left] using fuse R L f (MarkedHom.id C) l (MarkedHom.id (R.obj C))

theorem fuse_right (R : PointedEndofunctor.{u}) (L : LaxMonoidalStruct R)
    (g : MarkedHom C D) (r : MarkedHom Y (R.obj C)) (A : MarkedSSet.{u}) :
    MarkedHom.comp (L.mu A D) (markedProdMap (MarkedHom.id (R.obj A)) (MarkedHom.comp (R.map g) r)) =
      MarkedHom.comp (R.map (markedProdMap (MarkedHom.id A) g)) (MarkedHom.comp (L.mu A C) (markedProdMap (MarkedHom.id (R.obj A)) r)) := by
  simpa only [R.map_id, id_left] using fuse R L (MarkedHom.id A) g (MarkedHom.id (R.obj A)) r

theorem compose (S R : PointedEndofunctor.{u}) (K : LaxMonoidalStruct S) (L : LaxMonoidalStruct R) :
    Nonempty (LaxMonoidalStruct (compPointed S R)) := by
  refine ⟨⟨MarkedHom.comp (S.map L.eps) K.eps, fun X Y => MarkedHom.comp (S.map (L.mu X Y)) (K.mu _ _),
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro X X' Y Y' f g
    change MarkedHom.comp (S.map (R.map (markedProdMap f g))) (MarkedHom.comp (S.map (L.mu X Y)) (K.mu _ _)) =
      MarkedHom.comp (MarkedHom.comp (S.map (L.mu X' Y')) (K.mu _ _)) (markedProdMap (S.map (R.map f)) (S.map (R.map g)))
    rw [combine, L.mu_nat, ← combine, reassoc, K.mu_nat]
  · exact (congrArg (fun f => MarkedHom.comp (S.map f) K.eps) L.eps_eta).trans
      ((congrArg (MarkedHom.comp (S.map (R.eta markedUnit))) K.eps_eta).trans
        (S.eta_nat (R.eta markedUnit)))
  · intro X Y
    change MarkedHom.comp (MarkedHom.comp (S.map (L.mu X Y)) (K.mu _ _))
      (markedProdMap (MarkedHom.comp (S.eta _) (R.eta X)) (MarkedHom.comp (S.eta _) (R.eta Y))) =
      MarkedHom.comp (S.eta _) (R.eta (markedProd X Y))
    rw [reassoc, prod_comp, ← reassoc (K.mu _ _), K.mu_eta, ← reassoc,
      S.eta_nat, reassoc, L.mu_eta]
  · intro X Y Z
    change MarkedHom.comp (S.map (R.map (markedAssoc X Y Z))) (MarkedHom.comp (MarkedHom.comp (S.map (L.mu (markedProd X Y) Z)) (K.mu _ _))
      (markedProdMap (MarkedHom.comp (S.map (L.mu X Y)) (K.mu _ _)) (MarkedHom.id _))) =
      MarkedHom.comp (MarkedHom.comp (S.map (L.mu X (markedProd Y Z))) (K.mu _ _))
        (MarkedHom.comp (markedProdMap (MarkedHom.id _) (MarkedHom.comp (S.map (L.mu Y Z)) (K.mu _ _))) (markedAssoc _ _ _))
    rw [reassoc (S.map (L.mu (markedProd X Y) Z)), fuse_left, combine, combine,
      reassoc (S.map (L.mu X (markedProd Y Z))),
      ← reassoc (K.mu _ _), fuse_right, reassoc (S.map (markedProdMap (MarkedHom.id (R.obj X)) (L.mu Y Z))),
      combine]
    rw [reassoc (R.map (markedAssoc X Y Z)), L.assoc, ← reassoc (L.mu X (markedProd Y Z)),
      ← combine, K.assoc]
    rfl
  · intro X
    change MarkedHom.comp (S.map (R.map (markedLeftUnitor X))) (MarkedHom.comp (MarkedHom.comp (S.map (L.mu markedUnit X)) (K.mu _ _))
      (markedProdMap (MarkedHom.comp (S.map L.eps) K.eps) (MarkedHom.id _))) = markedLeftUnitor (S.obj (R.obj X))
    rw [reassoc, fuse_left, combine, combine, reassoc (R.map (markedLeftUnitor X)), L.left_unit]
    exact K.left_unit (R.obj X)
  · intro X
    change MarkedHom.comp (S.map (R.map (markedRightUnitor X))) (MarkedHom.comp (MarkedHom.comp (S.map (L.mu X markedUnit)) (K.mu _ _))
      (markedProdMap (MarkedHom.id _) (MarkedHom.comp (S.map L.eps) K.eps))) = markedRightUnitor (S.obj (R.obj X))
    rw [reassoc, fuse_right, combine, combine, reassoc (R.map (markedRightUnitor X)), L.right_unit]
    exact K.right_unit (R.obj X)

theorem liftMonoid (R : PointedEndofunctor.{u}) (L : LaxMonoidalStruct R) (M : MarkedMonoid.{u}) :
    ∃ N : MarkedMonoid.{u}, N.carrier = R.obj M.carrier ∧
      ∃ h : N.carrier = R.obj M.carrier, IsMarkedMonoidHom (N := N) (h ▸ R.eta M.carrier) := by
  refine ⟨⟨R.obj M.carrier, MarkedHom.comp (R.map M.mul) (L.mu _ _), MarkedHom.comp (R.map M.one) L.eps,
    ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · rw [reassoc, fuse_left, combine, M.mul_assoc, ← combine, ← combine, L.assoc,
      ← reassoc (L.mu _ _), ← reassoc (R.map (markedProdMap (MarkedHom.id _) M.mul)),
      ← fuse_right]
    simp only [reassoc]
  · rw [reassoc, fuse_left, combine, M.one_mul]
    exact L.left_unit M.carrier
  · rw [reassoc, fuse_right, combine, M.mul_one]
    exact L.right_unit M.carrier
  · constructor
    · change MarkedHom.comp (R.eta _) M.mul = MarkedHom.comp (MarkedHom.comp (R.map M.mul) (L.mu _ _)) (markedProdMap (R.eta _) (R.eta _))
      rw [reassoc, L.mu_eta, R.eta_nat]
    · exact (R.eta_nat M.one).symm.trans (congrArg (MarkedHom.comp (R.map M.one)) L.eps_eta.symm)

end OMA.P_mo_373097

open OMA.P_mo_373097

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_373097.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨agree, build, compose⟩, ⟨?_, liftMonoid⟩, ⟨?_, ?_⟩⟩
  · intro X Y
    refine ⟨MarkedHom.hom, fun f => ⟨f, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    rintro _ ⟨x, rfl⟩
    exact (f.natural degen0 x).symm ▸ Y.degen_marked (f.app 0 x)
  · exact fun X Y => ⟨MarkedHom.hom, fun f => ⟨f, fun _ _ => trivial⟩, fun _ => rfl, fun _ => rfl⟩
  · intro X Y
    refine ⟨⟨⟨fun _ x => x, fun _ _ => rfl⟩, ?_⟩, rfl, rfl⟩
    rintro _ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), Prod.ext hx hy⟩
  · exact fun X Y => ⟨⟨⟨fun _ x => x, fun _ _ => rfl⟩, fun _ _ => trivial⟩, rfl, rfl⟩
  · intro H R L h
    have hm (X Y) : H.W (L.mu X Y) :=
      H.w_two_of_three_left (H.w_prod (h.2 X) (h.2 Y)) (by rw [L.mu_eta]; exact h.2 _)
    exact ⟨hm, fun ht X Y => H.w_two_of_three_left (hm X Y)
      (by rw [agree R L ht]; exact H.w_id _)⟩
  · let L : LaxMonoidalStruct sharpReplacement :=
      ⟨sharpReplacement.eta _, fun _ _ => ⟨⟨fun _ x => x, fun _ _ => rfl⟩, fun _ _ => trivial⟩,
        fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    exact ⟨L, fun X Y => ⟨⟨⟨fun _ x => x, fun _ _ => rfl⟩, fun _ _ => ⟨trivial, trivial⟩⟩,
      rfl, rfl⟩, fun _ _ => trivial, fun X => ⟨MarkedHom.id _, rfl, rfl⟩⟩
  · rintro ⟨g, _, hg⟩
    have h := congrArg (fun k => ev k 0 ((PUnit.unit, ULift.up true), (PUnit.unit, ULift.up false))) hg
    exact Bool.noConfusion ((congrArg (fun v => v.1.2.down) h).symm.trans
      (congrArg (fun v => v.2.2.down) h))
