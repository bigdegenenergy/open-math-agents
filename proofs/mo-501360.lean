import OMAStatements.S_mo_501360
import Mathlib.Tactic

open OMA.S_mo_501360

namespace OMA.P_mo_501360

variable {C : SiteData} {F G H K : PSh C}

theorem sep {f : PShHom F G} : IsSeparated f ↔
    ∀ (T : C.Obj) (x y : F.sec T), f.app x = f.app y →
      ∃ (S : C.Obj) (p : C.Hom S T), C.IsClosedImm p ∧ F.res p x = F.res p y ∧
        ∀ (U : C.Obj) (u : C.Hom U T), F.res u x = F.res u y →
          ∃ a : C.Hom U S, C.comp a p = u ∧
            ∀ a' : C.Hom U S, C.comp a' p = u → a' = a := by
  constructor
  · intro h T x y e
    obtain ⟨S, p, hp, l, hl, fac⟩ := h T ⟨(x, y), e⟩
    have h₁ : l = F.res p x := congrArg (fun z : (fiberProd f f).sec S => z.val.1) hl
    have h₂ : l = F.res p y := congrArg (fun z : (fiberProd f f).sec S => z.val.2) hl
    refine ⟨S, p, hp, h₁.symm.trans h₂, ?_⟩
    intro U u he
    have eq : (diagonal f).app (F.res u x) = (fiberProd f f).res u ⟨(x, y), e⟩ :=
      Subtype.ext (Prod.ext rfl he)
    obtain ⟨a, ha, uniq⟩ := fac U u _ eq
    exact ⟨a, ha.1, fun a' ha' => uniq a' ha' (by rw [h₁, ← F.res_comp, ha'])⟩
  · intro h T s
    obtain ⟨S, p, hp, he, fac⟩ := h T s.val.1 s.val.2 s.property
    refine ⟨S, p, hp, F.res p s.val.1, Subtype.ext (Prod.ext rfl he), ?_⟩
    intro U u z hz
    have h₁ : z = F.res u s.val.1 := congrArg (fun w : (fiberProd f f).sec U => w.val.1) hz
    have h₂ : z = F.res u s.val.2 := congrArg (fun w : (fiberProd f f).sec U => w.val.2) hz
    obtain ⟨a, ha, uniq⟩ := fac U u (h₁.symm.trans h₂)
    exact ⟨a, ⟨ha, by rw [← F.res_comp, ha, h₁]⟩, fun a' ha' _ => uniq a' ha'⟩

theorem cancel (f : PShHom F G) (g : PShHom G H)
    (h : IsSeparated (pshComp f g)) : IsSeparated f :=
  sep.mpr fun T x y e => sep.mp h T x y (congrArg (fun z => g.app z) e)

theorem base (f : PShHom F G) (g : PShHom K G) (h : IsSeparated f) :
    IsSeparated (fiberProdSnd f g) := by
  apply sep.mpr
  intro T x y e
  change x.val.2 = y.val.2 at e
  obtain ⟨S, p, hp, he, fac⟩ := sep.mp h T x.val.1 y.val.1
    (x.property.trans ((congrArg (fun z => g.app z) e).trans y.property.symm))
  refine ⟨S, p, hp, Subtype.ext (Prod.ext he (congrArg (K.res p) e)), ?_⟩
  exact fun U u hu => fac U u (congrArg (fun z : (fiberProd f g).sec U => z.val.1) hu)

theorem composition (f : PShHom F G) (g : PShHom G H)
    (hf : IsSeparated f) (hg : IsSeparated g) : IsSeparated (pshComp f g) := by
  apply sep.mpr
  intro T x y e
  obtain ⟨S, p, hp, he, fac⟩ := sep.mp hg T (f.app x) (f.app y) e
  obtain ⟨R, q, hq, eq, fac'⟩ := sep.mp hf S (F.res p x) (F.res p y)
    (by rw [f.nat, f.nat, he])
  refine ⟨R, C.comp q p, C.closed_comp hq hp, by rw [F.res_comp, F.res_comp, eq], ?_⟩
  intro U u hu
  obtain ⟨a, ha, ua⟩ := fac U u (by rw [← f.nat, ← f.nat, hu])
  obtain ⟨b, hb, ub⟩ := fac' U a (by rw [← F.res_comp, ← F.res_comp, ha, hu])
  refine ⟨b, by rw [← C.comp_assoc, hb, ha], fun b' hb' => ub b' (ua _ ?_)⟩
  rwa [C.comp_assoc]

def identityCover (F : PSh C) : OpenCover F where
  Idx := Unit
  U _ := F
  map _ := ⟨fun x => x, fun _ _ => rfl⟩
  rep_open _ T s := ⟨T, C.id T, C.open_id T, s, (F.res_id s).symm, fun _ u _ hu =>
    ⟨u, ⟨C.comp_id u, hu.symm⟩, fun a ha _ => (C.comp_id a).symm.trans ha⟩⟩
  covers T s := ⟨Unit, fun _ => ⟨T, C.id T⟩, C.cover_id T,
    fun _ => ⟨(), F.res (C.id T) s, rfl⟩⟩

def chart (f : PShHom F G) (g : PShHom K G) {V : PSh C} (j : PShHom V F) :
    PShHom (fiberProd (pshComp j f) g) (fiberProd f g) where
  app s := ⟨(j.app s.val.1, s.val.2), s.property⟩
  nat u s := Subtype.ext (Prod.ext (j.nat u s.val.1) rfl)

def baseCover (f : PShHom F G) (g : PShHom K G) (cov : OpenCover F) :
    OpenCover (fiberProd f g) where
  Idx := cov.Idx
  U i := fiberProd (pshComp (cov.map i) f) g
  map i := chart f g (cov.map i)
  rep_open i T s := by
    let j := cov.map i
    obtain ⟨S, p, hp, l, hl, fac⟩ := cov.rep_open i T s.val.1
    refine ⟨S, p, hp, ⟨(l, K.res p s.val.2), ?_⟩, Subtype.ext (Prod.ext hl rfl), ?_⟩
    · change f.app (j.app l) = g.app (K.res p s.val.2)
      rw [hl, f.nat, g.nat, s.property]
    · intro U u z hz
      have h₁ : j.app z.val.1 = F.res u s.val.1 :=
        congrArg (fun w : (fiberProd f g).sec U => w.val.1) hz
      have h₂ : z.val.2 = K.res u s.val.2 :=
        congrArg (fun w : (fiberProd f g).sec U => w.val.2) hz
      obtain ⟨a, ha, uniq⟩ := fac U u z.val.1 h₁
      exact ⟨a, ⟨ha.1, Subtype.ext (Prod.ext ha.2 (by
        change K.res a (K.res p s.val.2) = z.val.2
        rw [← K.res_comp, ha.1, h₂]))⟩,
        fun a' ha' h' => uniq a' ha' (congrArg (fun w : (fiberProd (pshComp j f) g).sec U => w.val.1) h')⟩
  covers T s := by
    obtain ⟨ι, c, hc, fac⟩ := cov.covers T s.val.1
    refine ⟨ι, c, hc, fun a => ?_⟩
    obtain ⟨i, w, hw⟩ := fac a
    refine ⟨i, ⟨(w, K.res (c a).2 s.val.2), ?_⟩, Subtype.ext (Prod.ext hw rfl)⟩
    change f.app ((cov.map i).app w) = g.app (K.res (c a).2 s.val.2)
    rw [hw, f.nat, g.nat, s.property]

def exampleSite : SiteData where
  Obj := Bool
  Hom X Y := PLift (X = true → Y = true)
  id _ := ⟨id⟩
  comp f g := ⟨g.down ∘ f.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := Subsingleton.elim _ _
  IsOpenImm _ := True
  IsClosedImm {X Y} _ := X = Y
  open_id _ := trivial
  closed_comp := Eq.trans
  IsCover {T} {_} cov := ∃ i, (cov i).1 = T
  cover_id _ := ⟨(), rfl⟩

instance (X Y : exampleSite.Obj) : Subsingleton (exampleSite.Hom X Y) :=
  inferInstanceAs (Subsingleton (PLift (X = true → Y = true)))

def examplePSh : PSh exampleSite where
  sec X := X = true → Bool
  res f s := s ∘ f.down
  res_id _ := rfl
  res_comp _ _ _ := rfl

def exampleCover : OpenCover examplePSh where
  Idx := Bool
  U _ := terminalPSh exampleSite
  map b := ⟨fun _ _ => b, fun _ _ => rfl⟩
  rep_open b T s := by
    classical
    by_cases h : ∀ t : T = true, s t = b
    · refine ⟨T, exampleSite.id T, trivial, (), funext (fun t => (h t).symm), ?_⟩
      exact fun _ u _ _ => ⟨u, ⟨Subsingleton.elim _ _, rfl⟩, fun _ _ _ => Subsingleton.elim _ _⟩
    · refine ⟨false, ⟨fun t => Bool.noConfusion t⟩, trivial, (), funext (fun t => Bool.noConfusion t), ?_⟩
      intro U u x hx
      have l (e : U = true) : False := h fun t => by
        have hh := congrFun hx e
        change b = s (u.down e) at hh
        exact hh.symm
      exact ⟨⟨fun e => (l e).elim⟩, ⟨Subsingleton.elim _ _, rfl⟩, fun _ _ _ =>
        Subsingleton.elim (α := PLift (U = true → false = true)) _ _⟩
  covers T s := by
    classical
    refine ⟨Unit, fun _ => ⟨T, exampleSite.id T⟩, ⟨(), rfl⟩, fun _ => ?_⟩
    by_cases h : T = true
    · exact ⟨s h, (), funext (fun t => by rfl)⟩
    · exact ⟨false, (), funext (fun t => (h t).elim)⟩

end OMA.P_mo_501360

open OMA.P_mo_501360

theorem OMA.solution : type_of% @OMA.S_mo_501360.main := by
  refine ⟨fun _ _ _ _ => cancel, fun C F G f h => cancel f (toTerminal G) h, ?_, ?_,
    fun _ _ _ _ => base, ?_, fun _ _ _ _ => composition, ?_, ?_⟩
  · rintro C F G f ⟨cov, h⟩
    exact ⟨cov, fun i => cancel _ (toTerminal G) (h i)⟩
  · exact fun C F G f h => ⟨identityCover F, fun _ => h⟩
  · rintro C F G K f g ⟨cov, h⟩
    exact ⟨baseCover f g cov, fun i => base _ g (h i)⟩
  · rintro C F G H f g ⟨cov, h⟩
    exact ⟨cov, fun i => cancel _ g (h i)⟩
  · refine ⟨exampleSite, examplePSh, ⟨exampleCover, fun i => sep.mpr ?_⟩, ?_⟩
    · intro T x y _
      exact ⟨T, exampleSite.id T, rfl, Subsingleton.elim (α := Unit) x y, fun U u _ =>
        ⟨u, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩
    · intro h
      obtain ⟨S, p, hp, he, _⟩ := sep.mp h true (fun _ => false) (fun _ => true) rfl
      exact Bool.noConfusion (congrFun he hp)
