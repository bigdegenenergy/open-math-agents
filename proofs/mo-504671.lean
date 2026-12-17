import OMAStatements.S_mo_504671

open OMA.S_mo_504671

namespace OMA.P_mo_504671

universe u u₁ u₂ u₃ w w₁ w₂ w₃

section basics

def eqH (C : SmallCat.{w}) {X Y : C.Obj} (h : X = Y) : C.Hom X Y := h ▸ C.id X

theorem eqH_self (C : SmallCat.{w}) {X : C.Obj} (h : X = X) : eqH C h = C.id X := rfl

theorem comp_eqH (C : SmallCat.{w}) {X Y Z : C.Obj} (h₁ : X = Y) (h₂ : Y = Z) :
    C.comp (eqH C h₂) (eqH C h₁) = eqH C (h₁.trans h₂) := by
  cases h₁; cases h₂; exact C.id_comp _

theorem comp_eqH_assoc (C : SmallCat.{w}) {W X Y Z : C.Obj} (h₁ : X = Y) (h₂ : Y = Z)
    (f : C.Hom W X) :
    C.comp (eqH C h₂) (C.comp (eqH C h₁) f) = C.comp (eqH C (h₁.trans h₂)) f := by
  rw [← C.assoc, comp_eqH]

theorem reidx_rfl_right (C : SmallCat.{w}) {X X' Y : C.Obj} (hX : X = X') (f : C.Hom X Y) :
    C.reidx hX rfl f = C.comp f (eqH C hX.symm) := by
  cases hX; exact (C.comp_id f).symm

theorem reidx_rfl_left (C : SmallCat.{w}) {X Y Y' : C.Obj} (hY : Y = Y') (f : C.Hom X Y) :
    C.reidx rfl hY f = C.comp (eqH C hY) f := by
  cases hY; exact (C.id_comp f).symm

theorem map_eqH {C : SmallCat.{w₁}} {D : SmallCat.{w₂}} (G : CatFunctor C D) {X Y : C.Obj}
    (h : X = Y) : G.map (eqH C h) = eqH D (congrArg G.obj h) := by
  cases h; exact G.map_id X

theorem map_of_eq {C : SmallCat.{w₁}} {D : SmallCat.{w₂}} {G G' : CatFunctor C D}
    (hG : G = G') {X Y : C.Obj} (f : C.Hom X Y) :
    G.map f = D.comp (eqH D (congrArg (fun H => H.obj Y) hG).symm)
      (D.comp (G'.map f) (eqH D (congrArg (fun H => H.obj X) hG))) := by
  subst hG
  show G.map f = D.comp (D.id _) (D.comp (G.map f) (D.id _))
  rw [D.id_comp, D.comp_id]

theorem id_isIso (C : SmallCat.{w}) (X : C.Obj) : C.IsIso (C.id X) :=
  ⟨C.id X, C.id_comp _, C.id_comp _⟩

theorem eqH_isIso (C : SmallCat.{w}) {X Y : C.Obj} (h : X = Y) : C.IsIso (eqH C h) :=
  ⟨eqH C h.symm, by rw [comp_eqH]; rfl, by rw [comp_eqH]; rfl⟩

theorem isIso_comp (C : SmallCat.{w}) {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : C.IsIso f) (hg : C.IsIso g) : C.IsIso (C.comp g f) := by
  obtain ⟨f', hf1, hf2⟩ := hf
  obtain ⟨g', hg1, hg2⟩ := hg
  refine ⟨C.comp f' g', ?_, ?_⟩
  · rw [C.assoc, ← C.assoc g' g f, hg1, C.id_comp, hf1]
  · rw [C.assoc, ← C.assoc f f' g', hf2, C.id_comp, hg2]

theorem isIso_of_comp_eqH (C : SmallCat.{w}) {X X' Y : C.Obj} (f : C.Hom X Y) (h : X' = X) :
    C.IsIso (C.comp f (eqH C h)) ↔ C.IsIso f := by
  cases h
  show C.IsIso (C.comp f (C.id _)) ↔ _
  rw [C.comp_id]

theorem map_isIso {C : SmallCat.{w₁}} {D : SmallCat.{w₂}} (G : CatFunctor C D) {X Y : C.Obj}
    {f : C.Hom X Y} (hf : C.IsIso f) : D.IsIso (G.map f) := by
  obtain ⟨f', h1, h2⟩ := hf
  exact ⟨G.map f', by rw [← G.map_comp, h1, G.map_id], by rw [← G.map_comp, h2, G.map_id]⟩

end basics

section cocart

variable {E : SmallCat.{w₁}} {B : SmallCat.{w₂}}

theorem cocart_of_iso (p : CatFunctor E B) {x y : E.Obj} (f : E.Hom x y) (hf : E.IsIso f) :
    IsCoCartesian p f := by
  obtain ⟨f', h1, h2⟩ := hf
  intro z g v hv
  refine ⟨⟨E.comp g f', ?_, ?_⟩, ?_⟩
  · rw [E.assoc, h1, E.comp_id]
  · rw [p.map_comp, ← hv, B.assoc, ← p.map_comp, h2, p.map_id, B.comp_id]
  · intro h₁ h₂ e₁ _ e₂ _
    calc h₁ = E.comp h₁ (E.comp f f') := by rw [h2, E.comp_id]
      _ = E.comp h₂ (E.comp f f') := by rw [← E.assoc, e₁, ← e₂, E.assoc]
      _ = h₂ := by rw [h2, E.comp_id]

theorem cocart_comp (p : CatFunctor E B) {x y z : E.Obj} {f : E.Hom x y} {g : E.Hom y z}
    (hf : IsCoCartesian p f) (hg : IsCoCartesian p g) : IsCoCartesian p (E.comp g f) := by
  intro w k v hv
  rw [p.map_comp, ← B.assoc] at hv
  obtain ⟨⟨h₁, h₁f, ph₁⟩, _⟩ := hf w k (B.comp v (p.map g)) hv
  obtain ⟨⟨h, hg', ph⟩, hu⟩ := hg w h₁ v ph₁.symm
  refine ⟨⟨h, by rw [← E.assoc, hg', h₁f], ph⟩, ?_⟩
  intro a b ea pa eb pb
  have hfu := (hf w k (B.comp v (p.map g)) hv).2
  apply hu a b ?_ pa ?_ pb
  · exact hfu _ _ (by rw [E.assoc, ea]) (by rw [p.map_comp, pa]) h₁f ph₁
  · exact hfu _ _ (by rw [E.assoc, eb]) (by rw [p.map_comp, pb]) h₁f ph₁

theorem iso_of_cocart (p : CatFunctor E B) {x y : E.Obj} (f : E.Hom x y)
    (hf : IsCoCartesian p f) (hpf : B.IsIso (p.map f)) : E.IsIso f := by
  obtain ⟨u', h1, h2⟩ := hpf
  obtain ⟨⟨h, hh, ph⟩, _⟩ := hf x (E.id x) u' (by rw [h1, p.map_id])
  refine ⟨h, hh, ?_⟩
  apply (hf y f (B.id _) (B.id_comp _)).2
  · rw [E.assoc, hh, E.comp_id]
  · rw [p.map_comp, ph, h2]
  · exact E.id_comp f
  · exact p.map_id y

theorem cocart_unique_iso (p : CatFunctor E B) {x y y' : E.Obj} (f : E.Hom x y)
    (g : E.Hom x y') (hf : IsCoCartesian p f) (hg : IsCoCartesian p g)
    (v : B.Hom (p.obj y) (p.obj y')) (hv : B.IsIso v) (hvf : B.comp v (p.map f) = p.map g) :
    ∃ θ : E.Hom y y', E.comp θ f = g ∧ E.IsIso θ := by
  obtain ⟨v', hv1, hv2⟩ := hv
  obtain ⟨⟨θ, hθ, pθ⟩, _⟩ := hf y' g v hvf
  have hvg : B.comp v' (p.map g) = p.map f := by rw [← hvf, ← B.assoc, hv1, B.id_comp]
  obtain ⟨⟨ψ, hψ, pψ⟩, _⟩ := hg y f v' hvg
  refine ⟨θ, hθ, ψ, ?_, ?_⟩
  · apply (hf y f (B.id _) (B.id_comp _)).2
    · rw [E.assoc, hθ, hψ]
    · rw [p.map_comp, pθ, pψ, hv1]
    · exact E.id_comp f
    · exact p.map_id y
  · apply (hg y' g (B.id _) (B.id_comp _)).2
    · rw [E.assoc, hψ, hθ]
    · rw [p.map_comp, pθ, pψ, hv2]
    · exact E.id_comp g
    · exact p.map_id y'

theorem fib_lift (p : CatFunctor E B) (hp : IsCoCartesianFibration p) (x : E.Obj) {b : B.Obj}
    (u : B.Hom (p.obj x) b) :
    ∃ (y : E.Obj) (hy : p.obj y = b) (f : E.Hom x y),
      B.comp (eqH B hy) (p.map f) = u ∧ IsCoCartesian p f := by
  obtain ⟨y, hy, f, h1, h2⟩ := hp x b u
  exact ⟨y, hy, f, by rw [← h1, reidx_rfl_left], h2⟩

variable {D : SmallCat.{w₃}}

theorem cocart_comp_of (p : CatFunctor E D) (q : CatFunctor D B) {x y : E.Obj} (f : E.Hom x y)
    (hf : IsCoCartesian p f) (hpf : IsCoCartesian q (p.map f)) :
    IsCoCartesian (CatFunctor.comp q p) f := by
  intro z g v hv
  change B.comp v (q.map (p.map f)) = q.map (p.map g) at hv
  obtain ⟨⟨w, hw1, hw2⟩, hwu⟩ := hpf (p.obj z) (p.map g) v hv
  obtain ⟨⟨h, hh1, hh2⟩, _⟩ := hf z g w hw1
  refine ⟨⟨h, hh1, show q.map (p.map h) = v by rw [hh2, hw2]⟩, ?_⟩
  intro h₁ h₂ e1 p1 e2 p2
  change q.map (p.map h₁) = v at p1
  change q.map (p.map h₂) = v at p2
  have hpe : p.map h₁ = p.map h₂ :=
    hwu _ _ (by rw [← p.map_comp, e1]) p1 (by rw [← p.map_comp, e2]) p2
  exact (hf z g (p.map h₁) (by rw [← p.map_comp, e1])).2 h₁ h₂ e1 rfl e2 hpe.symm

theorem fib_comp (p : CatFunctor E D) (q : CatFunctor D B) (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) : IsCoCartesianFibration (CatFunctor.comp q p) := by
  intro x b u
  obtain ⟨d, hd, f, hf1, hf2⟩ := hq (p.obj x) b u
  obtain ⟨y, hy, g, hg1, hg2⟩ := hp x d f
  subst hy
  subst hg1
  exact ⟨y, hd, g, hf1, cocart_comp_of p q g hg2 hf2⟩

theorem cocart_of_comp (p : CatFunctor E D) (q : CatFunctor D B) (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) {x y : E.Obj} (α : E.Hom x y)
    (h : IsCoCartesian (CatFunctor.comp q p) α) :
    IsCoCartesian p α ∧ IsCoCartesian q (p.map α) := by
  obtain ⟨d, hd, β, hβ1, hβ2⟩ := fib_lift q hq (p.obj x) (q.map (p.map α))
  obtain ⟨y', hy', γ, hγ1, hγ2⟩ := fib_lift p hp x β
  have hpγ : p.map γ = D.comp (eqH D hy'.symm) β := by
    rw [← hγ1, comp_eqH_assoc]; exact (D.id_comp _).symm
  have hpγc : IsCoCartesian q (p.map γ) := by
    rw [hpγ]; exact cocart_comp q hβ2 (cocart_of_iso q _ (eqH_isIso D _))
  have hγc : IsCoCartesian (CatFunctor.comp q p) γ := cocart_comp_of p q γ hγ2 hpγc
  have hvf : B.comp (eqH B ((congrArg q.obj hy').trans hd).symm)
      ((CatFunctor.comp q p).map α) = (CatFunctor.comp q p).map γ := by
    change B.comp _ (q.map (p.map α)) = q.map (p.map γ)
    rw [← hβ1, ← hγ1, q.map_comp, map_eqH, comp_eqH_assoc, comp_eqH_assoc]
    exact B.id_comp _
  obtain ⟨θ, hθ, hθi⟩ := cocart_unique_iso (CatFunctor.comp q p) α γ h hγc _
    (eqH_isIso B _) hvf
  obtain ⟨θ', hθ1, hθ2⟩ := hθi
  have hαeq : α = E.comp θ' γ := by
    rw [← hθ, ← E.assoc, hθ1, E.id_comp]
  have hθ'i : E.IsIso θ' := ⟨θ, hθ2, hθ1⟩
  refine ⟨?_, ?_⟩
  · rw [hαeq]; exact cocart_comp p hγ2 (cocart_of_iso p _ hθ'i)
  · rw [hαeq, p.map_comp, hpγ]
    exact cocart_comp q (cocart_comp q hβ2 (cocart_of_iso q _ (eqH_isIso D _)))
      (cocart_of_iso q _ (map_isIso p hθ'i))

end cocart

section prod

variable (A : SmallCat.{w₁}) (K : SmallCat.{w₂})

theorem fst_cocart_iff {x y : (ProdCat A K).Obj} (f : (ProdCat A K).Hom x y) :
    IsCoCartesian (ProdCat.fst A K) f ↔ K.IsIso f.2 := by
  constructor
  · intro hcc
    obtain ⟨⟨h, he, _⟩, _⟩ := hcc (y.1, x.2) (f.1, K.id x.2) (A.id y.1) (A.id_comp f.1)
    have he2 : K.comp h.2 f.2 = K.id x.2 := congrArg Prod.snd he
    refine ⟨h.2, he2, ?_⟩
    have := (hcc y f (A.id y.1) (A.id_comp f.1)).2 (A.id y.1, K.comp f.2 h.2) ((ProdCat A K).id y)
      (Prod.ext (A.id_comp f.1) (by change K.comp (K.comp f.2 h.2) f.2 = f.2; rw [K.assoc, he2, K.comp_id]))
      rfl ((ProdCat A K).id_comp f) rfl
    exact congrArg Prod.snd this
  · rintro ⟨u', h1, h2⟩
    intro z g v hv
    change A.comp v f.1 = g.1 at hv
    refine ⟨⟨(v, K.comp g.2 u'), Prod.ext hv ?_, rfl⟩, ?_⟩
    · show K.comp (K.comp g.2 u') f.2 = g.2
      rw [K.assoc, h1, K.comp_id]
    · intro h₁ h₂ e1 p1 e2 p2
      have q1 : K.comp h₁.2 f.2 = g.2 := congrArg Prod.snd e1
      have q2 : K.comp h₂.2 f.2 = g.2 := congrArg Prod.snd e2
      apply Prod.ext (p1.trans p2.symm)
      calc h₁.2 = K.comp (K.comp h₁.2 f.2) u' := by rw [K.assoc, h2, K.comp_id]
        _ = K.comp (K.comp h₂.2 f.2) u' := by rw [q1, q2]
        _ = h₂.2 := by rw [K.assoc, h2, K.comp_id]

theorem fst_fib : IsCoCartesianFibration (ProdCat.fst A K) := by
  intro x b u
  refine ⟨(b, x.2), rfl, (u, K.id x.2), rfl, ?_⟩
  rw [fst_cocart_iff]
  exact id_isIso K _

end prod


section groth

theorem solve_eqH (C : SmallCat.{w}) {X X' Y : C.Obj} {a : C.Hom X Y} {h : X' = X} {h' : X' = Y}
    (H : C.comp a (eqH C h) = eqH C h') : a = eqH C (h.symm.trans h') := by
  subst h; subst h'; exact (C.comp_id a).symm.trans H

variable {B : SmallCat.{w₁}} (F : CatFunctor B (CatCat.{w}))

theorem G_comp' {b b' b'' : B.Obj} {x : (F.obj b).Obj} {y : (F.obj b').Obj}
    {z : (F.obj b'').Obj} (f : B.Hom b b') (φ : (F.obj b').Hom ((F.map f).down.obj x) y)
    (g : B.Hom b' b'') (ψ : (F.obj b'').Hom ((F.map g).down.obj y) z) :
    (Grothendieck F).comp (⟨g, ψ⟩ : (Grothendieck F).Hom ⟨b', y⟩ ⟨b'', z⟩)
      (⟨f, φ⟩ : (Grothendieck F).Hom ⟨b, x⟩ ⟨b', y⟩) =
    ⟨B.comp g f, (F.obj b'').comp ψ ((F.obj b'').comp ((F.map g).down.map φ)
      (eqH (F.obj b'') (congrArg (fun G => G.down.obj x) (F.map_comp g f) :
        (F.map (B.comp g f)).down.obj x = (F.map g).down.obj ((F.map f).down.obj x))))⟩ :=
  congrArg (Sigma.mk _) (congrArg ((F.obj b'').comp ψ) (reidx_rfl_right _ _ _))

theorem G_id' {b : B.Obj} (x : (F.obj b).Obj) :
    (Grothendieck F).id ⟨b, x⟩ = ⟨B.id b, eqH (F.obj b)
      (congrArg (fun G => G.down.obj x) (F.map_id b) : (F.map (B.id b)).down.obj x = x)⟩ :=
  congrArg (Sigma.mk _) ((reidx_rfl_right _ _ _).trans ((F.obj b).id_comp _))

theorem G_ext' {b b' : B.Obj} {x : (F.obj b).Obj} {y : (F.obj b').Obj} {f g : B.Hom b b'}
    {φ : (F.obj b').Hom ((F.map f).down.obj x) y} {ψ : (F.obj b').Hom ((F.map g).down.obj x) y}
    (h1 : f = g) (h2 : φ = (F.obj b').comp ψ
      (eqH _ (congrArg (fun k => (F.map k).down.obj x) h1))) :
    (⟨f, φ⟩ : (Grothendieck F).Hom ⟨b, x⟩ ⟨b', y⟩) = ⟨g, ψ⟩ := by
  subst h1
  rw [h2]; exact congrArg _ ((F.obj b').comp_id ψ)

theorem G_inj {b b' : B.Obj} {x : (F.obj b).Obj} {y : (F.obj b').Obj} {f g : B.Hom b b'}
    {φ : (F.obj b').Hom ((F.map f).down.obj x) y} {ψ : (F.obj b').Hom ((F.map g).down.obj x) y}
    (h : (⟨f, φ⟩ : (Grothendieck F).Hom ⟨b, x⟩ ⟨b', y⟩) = ⟨g, ψ⟩) :
    ∃ h1 : f = g, φ = (F.obj b').comp ψ (eqH _ (congrArg (fun k => (F.map k).down.obj x) h1)) := by
  have h1 : f = g := congrArg Sigma.fst h
  subst h1
  refine ⟨rfl, ?_⟩
  have := eq_of_heq (Sigma.mk.inj h).2
  rw [this]; exact ((F.obj b').comp_id ψ).symm

theorem G_destr {b b' : B.Obj} {x : (F.obj b).Obj} {y : (F.obj b').Obj}
    (h : (Grothendieck F).Hom ⟨b, x⟩ ⟨b', y⟩) :
    ∃ (f : B.Hom b b') (φ : (F.obj b').Hom ((F.map f).down.obj x) y), h = ⟨f, φ⟩ :=
  ⟨h.1, h.2, rfl⟩

theorem G_cocart_iff_aux {b b' : B.Obj} {x : (F.obj b).Obj} {y : (F.obj b').Obj}
    (f : B.Hom b b') (φ : (F.obj b').Hom ((F.map f).down.obj x) y) :
    IsCoCartesian (Grothendieck.proj F) (⟨f, φ⟩ : (Grothendieck F).Hom ⟨b, x⟩ ⟨b', y⟩) ↔
      (F.obj b').IsIso φ := by
  constructor
  · intro hcc
    obtain ⟨⟨h, he, hp⟩, _⟩ := hcc ⟨b', (F.map f).down.obj x⟩ ⟨f, (F.obj b').id _⟩ (B.id b')
      (B.id_comp f)
    obtain ⟨h1, χ, rfl⟩ := G_destr F h
    change h1 = B.id b' at hp
    subst hp
    have hG : (F.map (B.id b')).down = CatFunctor.id (F.obj b') :=
      congrArg ULift.down (F.map_id b')
    have ey : (F.map (B.id b')).down.obj y = y := congrArg (fun H => H.obj y) hG
    have ex : (F.map (B.id b')).down.obj ((F.map f).down.obj x) = (F.map f).down.obj x :=
      congrArg (fun H => H.obj ((F.map f).down.obj x)) hG
    have hmφ : (F.map (B.id b')).down.map φ =
        (F.obj b').comp (eqH _ ey.symm) ((F.obj b').comp φ (eqH _ ex)) := map_of_eq hG φ
    rw [G_comp'] at he
    obtain ⟨_, h2⟩ := G_inj F he
    have h3 : (F.obj b').comp ((F.obj b').comp χ ((F.obj b').comp (eqH _ ey.symm) φ))
        (eqH _ ((congrArg (fun G => G.down.obj x) (F.map_comp (B.id b') f)).trans ex)) =
        eqH _ ((congrArg (fun G => G.down.obj x) (F.map_comp (B.id b') f)).trans ex) := by
      refine Eq.trans ?_ (h2.trans (SmallCat.id_comp _ _))
      simp only [hmφ, SmallCat.assoc]
      erw [comp_eqH]
    have hψφ' : ∀ {W : (F.obj b').Obj} (m : (F.obj b').Hom W ((F.map f).down.obj x)),
        (F.obj b').comp χ ((F.obj b').comp (eqH _ ey.symm) ((F.obj b').comp φ m)) = m := by
      intro W m
      have h5 := solve_eqH _ h3
      calc (F.obj b').comp χ ((F.obj b').comp (eqH _ ey.symm) ((F.obj b').comp φ m))
          = (F.obj b').comp ((F.obj b').comp χ ((F.obj b').comp (eqH _ ey.symm) φ)) m := by
            simp only [SmallCat.assoc]
        _ = m := by rw [h5]; exact SmallCat.id_comp _ m
    have hψφ : (F.obj b').comp ((F.obj b').comp χ (eqH _ ey.symm)) φ = (F.obj b').id _ := by
      have := hψφ' ((F.obj b').id _)
      simp only [SmallCat.assoc, SmallCat.comp_id] at this ⊢
      exact this
    refine ⟨(F.obj b').comp χ (eqH _ ey.symm), hψφ, ?_⟩
    have e_h' : (Grothendieck F).comp
        (⟨B.id b', (F.obj b').comp ((F.obj b').comp φ ((F.obj b').comp χ (eqH _ ey.symm)))
          (eqH _ ey)⟩ : (Grothendieck F).Hom ⟨b', y⟩ ⟨b', y⟩)
          (⟨f, φ⟩ : (Grothendieck F).Hom ⟨b, x⟩ ⟨b', y⟩) = ⟨f, φ⟩ := by
      rw [G_comp']
      apply G_ext' F (B.id_comp f)
      rw [hmφ]
      simp only [SmallCat.assoc, comp_eqH_assoc, hψφ']
      erw [comp_eqH]
    have hu := (hcc ⟨b', y⟩ ⟨f, φ⟩ (B.id b') (B.id_comp f)).2 _ ((Grothendieck F).id ⟨b', y⟩)
      e_h' rfl ((Grothendieck F).id_comp _) rfl
    rw [G_id'] at hu
    obtain ⟨_, h4⟩ := G_inj F hu
    erw [comp_eqH] at h4
    exact solve_eqH _ h4
  · rintro ⟨φ', hφ1, hφ2⟩
    intro z g
    obtain ⟨b'', zz⟩ := z
    obtain ⟨g1, ψ, rfl⟩ := G_destr F g
    intro (v : B.Hom b' b'') (hv : B.comp v f = g1)
    subst hv
    have hφ1' : ∀ {W : (F.obj b'').Obj}
        (m : (F.obj b'').Hom W ((F.map v).down.obj ((F.map f).down.obj x))),
        (F.obj b'').comp ((F.map v).down.map φ') ((F.obj b'').comp ((F.map v).down.map φ) m)
          = m := by
      intro W m
      rw [← SmallCat.assoc, ← CatFunctor.map_comp, hφ1, CatFunctor.map_id, SmallCat.id_comp]
    have hφ2' : (F.obj b'').comp ((F.map v).down.map φ) ((F.map v).down.map φ') =
        (F.obj b'').id _ := by
      rw [← CatFunctor.map_comp, hφ2, CatFunctor.map_id]
    have ec : (F.map (B.comp v f)).down.obj x = (F.map v).down.obj ((F.map f).down.obj x) :=
      congrArg (fun G => G.down.obj x) (F.map_comp v f)
    refine ⟨⟨⟨v, (F.obj b'').comp ψ ((F.obj b'').comp (eqH _ ec.symm)
      ((F.map v).down.map φ'))⟩, ?_, rfl⟩, ?_⟩
    · rw [G_comp']
      apply G_ext' F rfl
      simp only [SmallCat.assoc, hφ1']
      erw [comp_eqH]
    · intro h₁ h₂ e1 p1 e2 p2
      obtain ⟨v1, χ1, rfl⟩ := G_destr F h₁
      obtain ⟨v2, χ2, rfl⟩ := G_destr F h₂
      change v1 = v at p1
      change v2 = v at p2
      subst p1
      subst p2
      rw [G_comp'] at e1 e2
      obtain ⟨_, q1⟩ := G_inj F e1
      obtain ⟨_, q2⟩ := G_inj F e2
      have q : (F.obj b'').comp χ1 ((F.obj b'').comp ((F.map v2).down.map φ) (eqH _ ec)) =
          (F.obj b'').comp χ2 ((F.obj b'').comp ((F.map v2).down.map φ) (eqH _ ec)) :=
        q1.trans q2.symm
      apply congrArg (Sigma.mk v2)
      calc χ1 = (F.obj b'').comp ((F.obj b'').comp χ1 ((F.obj b'').comp
              ((F.map v2).down.map φ) (eqH _ ec))) ((F.obj b'').comp (eqH _ ec.symm)
              ((F.map v2).down.map φ')) := by
            simp only [SmallCat.assoc, comp_eqH_assoc, eqH_self, SmallCat.id_comp, hφ2',
              SmallCat.comp_id]
        _ = (F.obj b'').comp ((F.obj b'').comp χ2 ((F.obj b'').comp
              ((F.map v2).down.map φ) (eqH _ ec))) ((F.obj b'').comp (eqH _ ec.symm)
              ((F.map v2).down.map φ')) := by rw [q]
        _ = χ2 := by
            simp only [SmallCat.assoc, comp_eqH_assoc, eqH_self, SmallCat.id_comp, hφ2',
              SmallCat.comp_id]

theorem G_cocart_iff {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q) :
    IsCoCartesian (Grothendieck.proj F) α ↔ (F.obj q.1).IsIso α.2 := by
  obtain ⟨b, x⟩ := p
  obtain ⟨b', y⟩ := q
  obtain ⟨f, φ, rfl⟩ := G_destr F α
  exact G_cocart_iff_aux F f φ

theorem G_fib : IsCoCartesianFibration (Grothendieck.proj F) := by
  intro x b u
  refine ⟨⟨b, (F.map u).down.obj x.2⟩, rfl, ⟨u, (F.obj b).id _⟩, rfl, ?_⟩
  rw [G_cocart_iff]
  exact id_isIso _ _

theorem G_iso_iff {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q) :
    (Grothendieck F).IsIso α ↔ B.IsIso α.1 ∧ (F.obj q.1).IsIso α.2 :=
  ⟨fun h => ⟨map_isIso (Grothendieck.proj F) h, (G_cocart_iff F α).1 (cocart_of_iso _ α h)⟩,
    fun h => iso_of_cocart (Grothendieck.proj F) α ((G_cocart_iff F α).2 h.2) h.1⟩

end groth


section gm

theorem chain0 (C : SmallCat.{w}) {X Y Y' Z : C.Obj} (h1 : Y = Z) (h2 : X = Y) (h3 : Y' = Z)
    (h4 : X = Y') : C.comp (eqH C h1) (eqH C h2) = C.comp (eqH C h3) (eqH C h4) := by
  simp only [comp_eqH]

theorem cancel1 (C : SmallCat.{w}) {X Y Z : C.Obj} (φ : C.Hom Y Z) (h : X = Y) (h' : Y = X) :
    C.comp (C.comp φ (eqH C h)) (eqH C h') = φ := by
  simp only [SmallCat.assoc, comp_eqH, eqH_self, SmallCat.comp_id]

theorem comp_map' {C : SmallCat.{w₁}} {C' : SmallCat.{w₂}} {C'' : SmallCat.{w₃}}
    (G : CatFunctor C' C) (T : CatFunctor C'' C') {X Y : C''.Obj} (f : C''.Hom X Y) :
    (CatFunctor.comp G T).map f = G.map (T.map f) := rfl

theorem chain2 {C : SmallCat.{w₁}} {C' : SmallCat.{w₂}} {C'' : SmallCat.{w₃}}
    (G : CatFunctor C' C) (T : CatFunctor C'' C') (H : CatFunctor C'' C)
    (hH : H = CatFunctor.comp G T) {P Q X0 : C''.Obj} {R V W W' : C.Obj}
    (φ : C''.Hom P Q) (ψ : C.Hom (G.obj (T.obj Q)) R)
    (h1 : V = G.obj (T.obj P)) (h2 : W' = V) (h3 : H.obj Q = G.obj (T.obj Q)) (h4 : X0 = P)
    (h5 : W = H.obj X0) (h6 : W' = W) :
    C.comp (C.comp ψ (C.comp (G.map (T.map φ)) (eqH C h1))) (eqH C h2) =
    C.comp (C.comp (C.comp ψ (eqH C h3)) (C.comp (H.map (C''.comp φ (eqH C'' h4)))
      (eqH C h5))) (eqH C h6) := by
  subst hH
  dsimp only [CatFunctor.comp] at h3 h5 ⊢
  simp only [CatFunctor.map_comp, map_eqH, SmallCat.assoc, comp_eqH, eqH_self,
    SmallCat.id_comp]

theorem chain1 {C'' : SmallCat.{w₃}} {C' : SmallCat.{w₂}} {C : SmallCat.{w₁}}
    (G : CatFunctor C' C) (G2 : CatFunctor C'' C')
    {P Q : C'.Obj} {R : C.Obj} (ψ : C.Hom (G.obj Q) R) (m : C'.Hom P Q) {Z0 Z1 : C''.Obj}
    (h1 : G2.obj Z1 = P) (h2 : Z0 = Z1) {X0 : C'.Obj} (h3 : X0 = G2.obj Z0) {W V : C.Obj}
    (h4 : W = G.obj X0) (h5 : V = G.obj P) (h6 : W = V) :
    C.comp ψ (C.comp (G.map (C'.comp (C'.comp m (eqH C' h1))
      (C'.comp (G2.map (eqH C'' h2)) (eqH C' h3)))) (eqH C h4)) =
    C.comp (C.comp ψ (C.comp (G.map m) (eqH C h5))) (eqH C h6) := by
  simp only [CatFunctor.map_comp, map_eqH, SmallCat.assoc, comp_eqH]

theorem GM' {K : SmallCat.{w₁}} {F G : CatFunctor K (CatCat.{w})} (η : CatNatTrans F G)
    {k k' : K.Obj} {x : (F.obj k).Obj} {y : (F.obj k').Obj} (u : K.Hom k k')
    (φ : (F.obj k').Hom ((F.map u).down.obj x) y) :
    (Grothendieck.map η).map (⟨u, φ⟩ : (Grothendieck F).Hom ⟨k, x⟩ ⟨k', y⟩) =
      ⟨u, (G.obj k').comp ((η.app k').down.map φ) (eqH _
        ((congrArg (fun H => H.down.obj x) (η.naturality u)).symm :
          (G.map u).down.obj ((η.app k).down.obj x) =
            (η.app k').down.obj ((F.map u).down.obj x)))⟩ :=
  congrArg (Sigma.mk u) (reidx_rfl_right _ _ _)

theorem G_eqH {B : SmallCat.{w₁}} (F : CatFunctor B (CatCat.{w})) {b : B.Obj}
    {x1 x2 : (F.obj b).Obj} (h : (⟨b, x1⟩ : (Grothendieck F).Obj) = ⟨b, x2⟩) :
    eqH (Grothendieck F) h = ⟨B.id b, eqH (F.obj b)
      ((congrArg (fun G => G.down.obj x1) (F.map_id b)).trans (eq_of_heq (Sigma.mk.inj h).2) :
        (F.map (B.id b)).down.obj x1 = x2)⟩ := by
  obtain rfl := eq_of_heq (Sigma.mk.inj h).2
  exact G_id' F x1

end gm

section fubini

variable {A : SmallCat.{w₁}} {K : SmallCat.{w₂}} (E : CatFunctor (ProdCat A K) (CatCat.{w}))

def mkP (τ : ∀ {a a' : A.Obj}, A.Hom a a' → CatNatTrans (sliceFunctor E a) (sliceFunctor E a'))
    (hid : ∀ a : A.Obj, (ULift.up (Grothendieck.map (τ (A.id a))) :
      (CatCat.{max w₂ w}).Hom (Grothendieck (sliceFunctor E a)) (Grothendieck (sliceFunctor E a)))
        = (CatCat.{max w₂ w}).id (Grothendieck (sliceFunctor E a)))
    (hcomp : ∀ {a₀ a₁ a₂ : A.Obj} (g : A.Hom a₁ a₂) (f : A.Hom a₀ a₁),
      (ULift.up (Grothendieck.map (τ (A.comp g f))) :
        (CatCat.{max w₂ w}).Hom (Grothendieck (sliceFunctor E a₀))
          (Grothendieck (sliceFunctor E a₂))) =
      (CatCat.{max w₂ w}).comp (ULift.up (Grothendieck.map (τ g)))
        (ULift.up (Grothendieck.map (τ f)))) :
    CatFunctor A (CatCat.{max w₂ w}) where
  obj a := Grothendieck (sliceFunctor E a)
  map f := ULift.up (Grothendieck.map (τ f))
  map_id := hid
  map_comp := hcomp

structure FubData where
  τ : ∀ {a a' : A.Obj}, A.Hom a a' → CatNatTrans (sliceFunctor E a) (sliceFunctor E a')
  hτ : ∀ {a a' : A.Obj} (f : A.Hom a a') (k : K.Obj),
    (τ f).app k = E.map (X := (a, k)) (Y := (a', k)) (f, K.id k)
  hid : ∀ a : A.Obj, (ULift.up (Grothendieck.map (τ (A.id a))) :
      (CatCat.{max w₂ w}).Hom (Grothendieck (sliceFunctor E a)) (Grothendieck (sliceFunctor E a)))
        = (CatCat.{max w₂ w}).id (Grothendieck (sliceFunctor E a))
  hcomp : ∀ {a₀ a₁ a₂ : A.Obj} (g : A.Hom a₁ a₂) (f : A.Hom a₀ a₁),
      (ULift.up (Grothendieck.map (τ (A.comp g f))) :
        (CatCat.{max w₂ w}).Hom (Grothendieck (sliceFunctor E a₀))
          (Grothendieck (sliceFunctor E a₂))) =
      (CatCat.{max w₂ w}).comp (ULift.up (Grothendieck.map (τ g)))
        (ULift.up (Grothendieck.map (τ f)))

abbrev PP (D : FubData E) : CatFunctor A (CatCat.{max w₂ w}) := mkP E D.τ D.hid D.hcomp

theorem prod_comp_fst {p q r : (ProdCat A K).Obj} (g : (ProdCat A K).Hom q r)
    (f : (ProdCat A K).Hom p q) : ((ProdCat A K).comp g f).1 = A.comp g.1 f.1 := rfl
theorem prod_comp_snd {p q r : (ProdCat A K).Obj} (g : (ProdCat A K).Hom q r)
    (f : (ProdCat A K).Hom p q) : ((ProdCat A K).comp g f).2 = K.comp g.2 f.2 := rfl

theorem Eo {p q r : (ProdCat A K).Obj} (m2 : (ProdCat A K).Hom q r)
    (m1 : (ProdCat A K).Hom p q) (x : (E.obj p).Obj) :
    (E.map m2).down.obj ((E.map m1).down.obj x) = (E.map ((ProdCat A K).comp m2 m1)).down.obj x :=
  (congrArg (fun G => G.down.obj x) (E.map_comp m2 m1)).symm

theorem Pobj (D : FubData E) {a a' a'' : A.Obj} {k k' k'' : K.Obj} (f : A.Hom a a')
    (u : K.Hom k k') (g : A.Hom a' a'') (u' : K.Hom k' k'') (x : (E.obj (a, k)).Obj) :
    (E.map (X := (a'', k)) (Y := (a'', k'')) (A.id a'', K.comp u' u)).down.obj
        (((D.τ (A.comp g f)).app k).down.obj x) =
      (E.map (X := (a'', k')) (Y := (a'', k'')) (A.id a'', u')).down.obj
        (((D.τ g).app k').down.obj
          ((E.map (X := (a', k)) (Y := (a', k')) (A.id a', u)).down.obj
            (((D.τ f).app k).down.obj x))) := by
  simp only [D.hτ, Eo]
  exact congrArg (fun m => (E.map m).down.obj x)
    (Prod.ext (by simp only [SmallCat.id_comp])
      (by simp only [SmallCat.id_comp, SmallCat.comp_id]))

theorem Pcomp (D : FubData E) {a a' a'' : A.Obj} {k k' k'' : K.Obj} {x : (E.obj (a, k)).Obj}
    {y : (E.obj (a', k')).Obj} {z : (E.obj (a'', k'')).Obj} (f : A.Hom a a') (u : K.Hom k k')
    (φ : (E.obj (a', k')).Hom ((E.map (X := (a', k)) (Y := (a', k')) (A.id a', u)).down.obj
      (((D.τ f).app k).down.obj x)) y)
    (g : A.Hom a' a'') (u' : K.Hom k' k'')
    (ψ : (E.obj (a'', k'')).Hom ((E.map (X := (a'', k')) (Y := (a'', k'')) (A.id a'', u')).down.obj
      (((D.τ g).app k').down.obj y)) z) :
    (Grothendieck (PP E D)).comp
      (⟨g, ⟨u', ψ⟩⟩ : (Grothendieck (PP E D)).Hom ⟨a', ⟨k', y⟩⟩ ⟨a'', ⟨k'', z⟩⟩)
      (⟨f, ⟨u, φ⟩⟩ : (Grothendieck (PP E D)).Hom ⟨a, ⟨k, x⟩⟩ ⟨a', ⟨k', y⟩⟩) =
    ⟨A.comp g f, ⟨K.comp u' u, (E.obj (a'', k'')).comp ψ ((E.obj (a'', k'')).comp
      ((E.map (X := (a'', k')) (Y := (a'', k'')) (A.id a'', u')).down.map
        (((D.τ g).app k').down.map φ)) (eqH _ (Pobj E D f u g u' x)))⟩⟩ := by
  refine (G_comp' (PP E D) (x := (⟨k, x⟩ : (Grothendieck (sliceFunctor E a)).Obj))
    (y := (⟨k', y⟩ : (Grothendieck (sliceFunctor E a')).Obj))
    (z := (⟨k'', z⟩ : (Grothendieck (sliceFunctor E a'')).Obj)) f ⟨u, φ⟩ g ⟨u', ψ⟩).trans ?_
  apply congrArg (Sigma.mk _)
  erw [GM' (D.τ g), G_eqH (sliceFunctor E a'')]
  refine Eq.trans (congrArg ((Grothendieck (sliceFunctor E a'')).comp _)
    (G_comp' (sliceFunctor E a'') _ _ _ _)) ?_
  refine (G_comp' (sliceFunctor E a'') _ _ _ _).trans ?_
  apply G_ext' (sliceFunctor E a'') (congrArg (K.comp u') (K.comp_id u))
  exact chain1 ((sliceFunctor E a'').map u').down ((sliceFunctor E a'').map u).down ψ
    (((D.τ g).app k').down.map φ) _ _ _ _ _ _


theorem eobj (D : FubData E) {a a' : A.Obj} {k k' : K.Obj} (f : A.Hom a a') (u : K.Hom k k')
    (x : (E.obj (a, k)).Obj) :
    (E.map (X := (a, k)) (Y := (a', k')) (f, u)).down.obj x =
      (E.map (X := (a', k)) (Y := (a', k')) (A.id a', u)).down.obj
        (((D.τ f).app k).down.obj x) := by
  rw [D.hτ, Eo]
  exact congrArg (fun m => (E.map m).down.obj x) (Prod.ext (A.id_comp f).symm (K.comp_id u).symm)

def Φobj (D : FubData E) (p : (Grothendieck (PP E D)).Obj) : (Grothendieck E).Obj :=
  ⟨(p.1, p.2.1), p.2.2⟩

def Φmap (D : FubData E) {p q : (Grothendieck (PP E D)).Obj}
    (α : (Grothendieck (PP E D)).Hom p q) : (Grothendieck E).Hom (Φobj E D p) (Φobj E D q) :=
  ⟨(α.1, α.2.1), (E.obj (q.1, q.2.1)).comp α.2.2 (eqH _ (eobj E D α.1 α.2.1 p.2.2))⟩

theorem P_destr (D : FubData E) {a a' : A.Obj} {k k' : K.Obj} {x : (E.obj (a, k)).Obj}
    {y : (E.obj (a', k')).Obj}
    (α : (Grothendieck (PP E D)).Hom ⟨a, ⟨k, x⟩⟩ ⟨a', ⟨k', y⟩⟩) :
    ∃ (f : A.Hom a a') (u : K.Hom k k')
      (φ : (E.obj (a', k')).Hom ((E.map (X := (a', k)) (Y := (a', k')) (A.id a', u)).down.obj
        (((D.τ f).app k).down.obj x)) y), α = ⟨f, ⟨u, φ⟩⟩ :=
  ⟨α.1, α.2.1, α.2.2, rfl⟩

theorem Φmap_id (D : FubData E) (p : (Grothendieck (PP E D)).Obj) :
    Φmap E D ((Grothendieck (PP E D)).id p) = (Grothendieck E).id (Φobj E D p) := by
  obtain ⟨a, ⟨k, x⟩⟩ := p
  have h : (Grothendieck (PP E D)).id ⟨a, ⟨k, x⟩⟩ = ⟨A.id a, ⟨K.id k, eqH _ _⟩⟩ :=
    (G_id' (PP E D) (⟨k, x⟩ : (Grothendieck (sliceFunctor E a)).Obj)).trans
      (congrArg (Sigma.mk _) (G_eqH (sliceFunctor E a) _))
  refine (congrArg (Φmap E D) h).trans ?_
  refine Eq.trans ?_ (G_id' E (b := (a, k)) x).symm
  apply G_ext' E rfl
  exact chain0 _ _ _ _ _

theorem hHlem (D : FubData E) {a' a'' : A.Obj} {k' k'' : K.Obj} (g : A.Hom a' a'')
    (u' : K.Hom k' k'') :
    (E.map (X := (a', k')) (Y := (a'', k'')) (g, u')).down =
      CatFunctor.comp (E.map (X := (a'', k')) (Y := (a'', k'')) (A.id a'', u')).down
        ((D.τ g).app k').down := by
  rw [D.hτ]
  exact congrArg ULift.down ((congrArg E.map (Prod.ext (A.id_comp g).symm
    (K.comp_id u').symm)).trans (E.map_comp _ _))

theorem Φmap_comp (D : FubData E) {p q r : (Grothendieck (PP E D)).Obj}
    (β : (Grothendieck (PP E D)).Hom q r) (α : (Grothendieck (PP E D)).Hom p q) :
    Φmap E D ((Grothendieck (PP E D)).comp β α) =
      (Grothendieck E).comp (Φmap E D β) (Φmap E D α) := by
  obtain ⟨a, ⟨k, x⟩⟩ := p
  obtain ⟨a', ⟨k', y⟩⟩ := q
  obtain ⟨a'', ⟨k'', z⟩⟩ := r
  obtain ⟨f, u, φ, rfl⟩ := P_destr E D α
  obtain ⟨g, u', ψ, rfl⟩ := P_destr E D β
  refine (congrArg (Φmap E D) (Pcomp E D f u φ g u' ψ)).trans ?_
  refine Eq.trans ?_ (G_comp' E (b := (a, k)) (b' := (a', k')) (b'' := (a'', k''))
    (f, u) _ (g, u') _).symm
  apply G_ext' E rfl
  exact chain2 _ _ _ (hHlem E D g u') φ ψ _ _ _ _ _ _

def Φto (D : FubData E) : CatFunctor (Grothendieck (PP E D)) (Grothendieck E) where
  obj := Φobj E D
  map := Φmap E D
  map_id := Φmap_id E D
  map_comp := Φmap_comp E D

def Φinvobj (D : FubData E) (p : (Grothendieck E).Obj) : (Grothendieck (PP E D)).Obj :=
  ⟨p.1.1, ⟨p.1.2, p.2⟩⟩

def Φinvmap (D : FubData E) {p q : (Grothendieck E).Obj} (α : (Grothendieck E).Hom p q) :
    (Grothendieck (PP E D)).Hom (Φinvobj E D p) (Φinvobj E D q) :=
  ⟨α.1.1, ⟨α.1.2, (E.obj q.1).comp α.2 (eqH _ (eobj E D α.1.1 α.1.2 p.2).symm)⟩⟩

theorem inv_to (D : FubData E) {p q : (Grothendieck (PP E D)).Obj}
    (α : (Grothendieck (PP E D)).Hom p q) : Φinvmap E D (Φmap E D α) = α := by
  obtain ⟨a, ⟨k, x⟩⟩ := p
  obtain ⟨a', ⟨k', y⟩⟩ := q
  obtain ⟨f, u, φ, rfl⟩ := P_destr E D α
  exact congrArg (Sigma.mk f) (congrArg (Sigma.mk u) (cancel1 _ _ _ _))

theorem to_inv (D : FubData E) {p q : (Grothendieck E).Obj}
    (α : (Grothendieck E).Hom p q) : Φmap E D (Φinvmap E D α) = α := by
  obtain ⟨⟨a, k⟩, x⟩ := p
  obtain ⟨⟨a', k'⟩, y⟩ := q
  obtain ⟨⟨f, u⟩, φ, rfl⟩ := G_destr E α
  exact congrArg (Sigma.mk (f, u)) (cancel1 _ _ _ _)

def Φinv (D : FubData E) : CatFunctor (Grothendieck E) (Grothendieck (PP E D)) where
  obj := Φinvobj E D
  map := Φinvmap E D
  map_id p := by
    have h := inv_to E D ((Grothendieck (PP E D)).id (Φinvobj E D p))
    rw [Φmap_id] at h
    exact h
  map_comp g f := by
    have h := inv_to E D ((Grothendieck (PP E D)).comp (Φinvmap E D g) (Φinvmap E D f))
    rw [Φmap_comp, to_inv, to_inv] at h
    exact h

theorem fext {C : SmallCat.{w₁}} {D : SmallCat.{w₂}} {F G : CatFunctor C D}
    (hobj : F.obj = G.obj) (hmap : ∀ {X Y} (f : C.Hom X Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G; dsimp at hobj hmap; subst hobj
  congr; funext X Y f; exact eq_of_heq (hmap f)

theorem qE_cocart_iff {p q : (Grothendieck E).Obj} (α : (Grothendieck E).Hom p q) :
    IsCoCartesian (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) α ↔
      K.IsIso α.1.2 ∧ (E.obj q.1).IsIso α.2 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := cocart_of_comp (Grothendieck.proj E) (ProdCat.fst A K) (G_fib E)
      (fst_fib A K) α h
    exact ⟨(fst_cocart_iff A K _).1 h2, (G_cocart_iff E α).1 h1⟩
  · rintro ⟨h1, h2⟩
    exact cocart_comp_of _ _ α ((G_cocart_iff E α).2 h2) ((fst_cocart_iff A K _).2 h1)

theorem Φ_cocart_iff (D : FubData E) {p q : (Grothendieck (PP E D)).Obj}
    (α : (Grothendieck (PP E D)).Hom p q) :
    IsCoCartesian (Grothendieck.proj (PP E D)) α ↔
      IsCoCartesian (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) (Φmap E D α) := by
  rw [G_cocart_iff, qE_cocart_iff]
  exact (G_iso_iff (sliceFunctor E q.1) α.2).trans
    (and_congr Iff.rfl (isIso_of_comp_eqH _ _ _).symm)

def ΦIso (D : FubData E) : CoCartIso (Grothendieck.proj (PP E D))
    (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) where
  toFun := Φto E D
  invFun := Φinv E D
  left_inv := fext rfl (fun f => heq_of_eq (inv_to E D f))
  right_inv := fext rfl (fun f => heq_of_eq (to_inv E D f))
  comm_to := rfl
  comm_inv := rfl
  preserves_cocart f h := (Φ_cocart_iff E D f).1 h
  reflects_cocart f h := (Φ_cocart_iff E D f).2 h

end fubini

section isos

def CatIso.symm' {C : SmallCat.{w₁}} {D : SmallCat.{w₂}} (I : CatIso C D) : CatIso D C :=
  ⟨I.invFun, I.toFun, I.right_inv, I.left_inv⟩

def CatIso.trans' {C : SmallCat.{w₁}} {D : SmallCat.{w₂}} {E : SmallCat.{w₃}} (I : CatIso C D)
    (J : CatIso D E) : CatIso C E where
  toFun := CatFunctor.comp J.toFun I.toFun
  invFun := CatFunctor.comp I.invFun J.invFun
  left_inv := by
    show CatFunctor.comp I.invFun (CatFunctor.comp (CatFunctor.comp J.invFun J.toFun) I.toFun) = _
    rw [J.left_inv]; exact I.left_inv
  right_inv := by
    show CatFunctor.comp J.toFun (CatFunctor.comp (CatFunctor.comp I.toFun I.invFun) J.invFun) = _
    rw [I.right_inv]; exact J.right_inv

theorem reidx_map_eq {E : SmallCat.{w₁}} {B : SmallCat.{w₂}} {G G' : CatFunctor E B}
    (h : G = G') {x y : E.Obj} (f : E.Hom x y) {b : B.Obj} (hx : G'.obj x = b)
    (hy : G'.obj y = b) :
    B.reidx ((congrArg (fun H => H.obj x) h).trans hx) ((congrArg (fun H => H.obj y) h).trans hy)
      (G.map f) = B.reidx hx hy (G'.map f) := by
  subst h; rfl

def fibTo {E₁ : SmallCat.{w₁}} {E₂ : SmallCat.{w₂}} {B : SmallCat.{w₃}} {p₁ : CatFunctor E₁ B}
    {p₂ : CatFunctor E₂ B} (T : CatFunctor E₁ E₂) (hT : CatFunctor.comp p₂ T = p₁) (b : B.Obj) :
    CatFunctor (FiberCat p₁ b) (FiberCat p₂ b) where
  obj X := ⟨T.obj X.1, (congrArg (fun G => G.obj X.1) hT).trans X.2⟩
  map {X Y} f := ⟨T.map f.1, (reidx_map_eq hT f.1 X.2 Y.2).trans f.2⟩
  map_id X := Subtype.ext (T.map_id X.1)
  map_comp g f := Subtype.ext (T.map_comp g.1 f.1)

theorem fun_map_heq {C : SmallCat.{w₁}} {D : SmallCat.{w₂}} {G G' : CatFunctor C D} (h : G = G')
    {X Y : C.Obj} (f : C.Hom X Y) : HEq (G.map f) (G'.map f) := by
  subst h; rfl

theorem fib_heq {E : SmallCat.{w₁}} {B : SmallCat.{w₂}} {p : CatFunctor E B} {b : B.Obj}
    {X X' Y Y' : (FiberCat p b).Obj} (hX : X = X') (hY : Y = Y') (f : (FiberCat p b).Hom X Y)
    (f' : (FiberCat p b).Hom X' Y') (h : HEq f.1 f'.1) : HEq f f' := by
  subst hX; subst hY
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

def fibIso {E₁ : SmallCat.{w₁}} {E₂ : SmallCat.{w₂}} {B : SmallCat.{w₃}} {p₁ : CatFunctor E₁ B}
    {p₂ : CatFunctor E₂ B} (Φ : CoCartIso p₁ p₂) (b : B.Obj) :
    CatIso (FiberCat p₁ b) (FiberCat p₂ b) where
  toFun := fibTo Φ.toFun Φ.comm_to b
  invFun := fibTo Φ.invFun Φ.comm_inv b
  left_inv := fext (funext fun X => Subtype.ext (congrArg (fun G => G.obj X.1) Φ.left_inv))
    (fun {X Y} f => fib_heq (Subtype.ext (congrArg (fun G => G.obj X.1) Φ.left_inv))
      (Subtype.ext (congrArg (fun G => G.obj Y.1) Φ.left_inv)) _ _ (fun_map_heq Φ.left_inv f.1))
  right_inv := fext (funext fun X => Subtype.ext (congrArg (fun G => G.obj X.1) Φ.right_inv))
    (fun {X Y} f => fib_heq (Subtype.ext (congrArg (fun G => G.obj X.1) Φ.right_inv))
      (Subtype.ext (congrArg (fun G => G.obj Y.1) Φ.right_inv)) _ _ (fun_map_heq Φ.right_inv f.1))

end isos

section gfib

variable {B : SmallCat.{w₁}} (F : CatFunctor B (CatCat.{w})) (b : B.Obj)

def trObj : ∀ {b0 : B.Obj}, b0 = b → (F.obj b0).Obj → (F.obj b).Obj
  | _, rfl, x => x

def trHom : ∀ {b0 b1 : B.Obj} (h0 : b0 = b) (h1 : b1 = b) (x0 : (F.obj b0).Obj)
    (x1 : (F.obj b1).Obj) (m : (Grothendieck F).Hom ⟨b0, x0⟩ ⟨b1, x1⟩),
    B.reidx h0 h1 m.1 = B.id b → (F.obj b).Hom (trObj F b h0 x0) (trObj F b h1 x1)
  | _, _, rfl, rfl, x0, _, m, hm => (F.obj b).comp m.2 (eqH _
      ((congrArg (fun G => G.down.obj x0) (F.map_id b)).symm.trans
        (congrArg (fun k => (F.map k).down.obj x0) hm.symm) : x0 = (F.map m.1).down.obj x0))

theorem Gid_snd' (x : (F.obj b).Obj) :
    ((Grothendieck F).id ⟨b, x⟩).2 = eqH (F.obj b)
      (congrArg (fun G => G.down.obj x) (F.map_id b) : (F.map (B.id b)).down.obj x = x) :=
  (reidx_rfl_right _ _ _).trans ((F.obj b).id_comp _)

theorem idlem (C : SmallCat.{w₂}) {X Y : C.Obj} {m : C.Hom Y X} {h0 : Y = X} {h : X = Y}
    (hm : m = eqH C h0) : C.comp m (eqH C h) = C.id X := by
  subst hm; rw [comp_eqH]; rfl

theorem chain3 (C : SmallCat.{w₂}) (H : CatFunctor C C)
    {x0 x1 x2 : C.Obj} (g2 : C.Hom (H.obj x1) x2) (f2 : C.Hom (H.obj x0) x1)
    (h1 : x1 = H.obj x1) (h2 : H.obj (H.obj x0) = H.obj x0)
    (hm : H.map f2 = C.comp (eqH C h1) (C.comp f2 (eqH C h2)))
    {X' : C.Obj} (hX : H.obj (H.obj x0) = X') (e : x0 = X') (e1 : x1 = H.obj x1)
    (e2 : x0 = H.obj x0) :
    C.comp (C.comp g2 (C.reidx hX rfl (H.map f2))) (eqH C e) =
      C.comp (C.comp g2 (eqH C e1)) (C.comp f2 (eqH C e2)) := by
  rw [reidx_rfl_right, hm]
  simp only [SmallCat.assoc, comp_eqH]

theorem chain4 (C : SmallCat.{w₂}) (H : CatFunctor C C)
    {x y z : C.Obj} (ψ : C.Hom y z) (φ : C.Hom x y) {X1 X3 : C.Obj} (e : X1 = x)
    (e1 : H.obj y = y) (e2 : H.obj x = x) (h1 : y = H.obj y)
    (h2 : H.obj (H.obj x) = H.obj x)
    (hm : H.map (C.comp φ (eqH C e2)) = C.comp (eqH C h1) (C.comp (C.comp φ (eqH C e2)) (eqH C h2)))
    (c : X3 = H.obj (H.obj x)) (e3 : X1 = X3) :
    C.comp (C.comp ψ φ) (eqH C e) = C.comp (C.comp (C.comp ψ (eqH C e1))
      (C.comp (H.map (C.comp φ (eqH C e2))) (eqH C c))) (eqH C e3) := by
  rw [hm]
  simp only [SmallCat.assoc, comp_eqH, comp_eqH_assoc, eqH_self, SmallCat.id_comp]

theorem chain5 (C : SmallCat.{w₂}) {X Y Z : C.Obj} (m : C.Hom Y Z) (h1 : X = Y) (h2 : Y = X)
    (h3 : Y = Y) : C.comp (C.comp m (eqH C h1)) (eqH C h2) = C.comp m (eqH C h3) := by
  simp only [SmallCat.assoc, comp_eqH, eqH_self]

def GfibTo : CatFunctor (FiberCat (Grothendieck.proj F) b) (F.obj b) where
  obj X := trObj F b X.2 X.1.2
  map {X Y} f := trHom F b X.2 Y.2 X.1.2 Y.1.2 f.1 f.2
  map_id X := by
    obtain ⟨⟨b0, x0⟩, h0⟩ := X
    change b0 = b at h0; subst b0
    exact idlem _ (Gid_snd' F b x0)
  map_comp {X Y Z} g f := by
    obtain ⟨⟨b0, x0⟩, h0⟩ := X
    obtain ⟨⟨b1, x1⟩, h1⟩ := Y
    obtain ⟨⟨b2, x2⟩, h2⟩ := Z
    change b0 = b at h0; subst b0; change b1 = b at h1; subst b1; change b2 = b at h2; subst b2
    obtain ⟨m, hm⟩ := f
    obtain ⟨n, hn⟩ := g
    obtain ⟨m1, m2, rfl⟩ := G_destr F m
    obtain ⟨n1, n2, rfl⟩ := G_destr F n
    change m1 = B.id b at hm
    change n1 = B.id b at hn
    subst hm; subst hn
    exact chain3 _ _ n2 m2 _ _ (map_of_eq (congrArg ULift.down (F.map_id b)) m2) _ _ _ _

def GfibInv : CatFunctor (F.obj b) (FiberCat (Grothendieck.proj F) b) where
  obj x := ⟨⟨b, x⟩, rfl⟩
  map {x y} φ := ⟨⟨B.id b, (F.obj b).comp φ (eqH _
    (congrArg (fun G => G.down.obj x) (F.map_id b) : (F.map (B.id b)).down.obj x = x))⟩, rfl⟩
  map_id x := Subtype.ext ((G_ext' F rfl ((SmallCat.id_comp _ _).trans (comp_eqH _ _ _).symm)).trans
    (G_id' F x).symm)
  map_comp {x y z} ψ φ := Subtype.ext (by
    refine Eq.trans ?_ (G_comp' F (B.id b) _ (B.id b) _).symm
    exact G_ext' F (B.id_comp _).symm
      (chain4 _ _ ψ φ _ _ _ _ _ (map_of_eq (congrArg ULift.down (F.map_id b)) _) _ _))

def Gfib : CatIso (FiberCat (Grothendieck.proj F) b) (F.obj b) where
  toFun := GfibTo F b
  invFun := GfibInv F b
  left_inv := by
    refine fext ?_ ?_
    · funext X
      obtain ⟨⟨b0, x0⟩, h0⟩ := X
      change b0 = b at h0; subst b0
      rfl
    · intro X Y f
      obtain ⟨⟨b0, x0⟩, h0⟩ := X
      obtain ⟨⟨b1, x1⟩, h1⟩ := Y
      change b0 = b at h0; subst b0; change b1 = b at h1; subst b1
      obtain ⟨m, hm⟩ := f
      obtain ⟨m1, m2, rfl⟩ := G_destr F m
      change m1 = B.id b at hm
      subst hm
      exact heq_of_eq (Subtype.ext (G_ext' F rfl (chain5 _ _ _ _ _)))
  right_inv := fext rfl (fun f => heq_of_eq (cancel1 _ _ _ _))

end gfib

def Dcg {A : SmallCat.{w₁}} {K : SmallCat.{w₂}} (E : CatFunctor (ProdCat A K) (CatCat.{w})) :
    FubData E where
  τ := sliceNatTrans E
  hτ _ _ := rfl
  hid := (CurriedGrothendieck E).map_id
  hcomp := (CurriedGrothendieck E).map_comp

def Dev (K : SmallCat.{u}) : FubData (EvalFunctor K) where
  τ η := η
  hτ {F G} η k := by
    show η.app k = ULift.up (CatFunctor.comp (G.map (K.id k)).down (η.app k).down)
    rw [G.map_id]
    rfl
  hid := (UnstraightenFunctor K).map_id
  hcomp := (UnstraightenFunctor K).map_comp

def TT : SmallCat.{0} where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def G0 : CatFunctor WalkingArrow (CatCat.{0}) where
  obj _ := TT
  map _ := ULift.up (CatFunctor.id TT)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem witness :
    ∃ (p q₁ q₂ : (Grothendieck (EvalFunctor WalkingArrow)).Obj)
        (φ₁ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₁)
        (φ₂ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₂),
      IsCoCartesian (Grothendieck.proj (EvalFunctor WalkingArrow)) φ₁ ∧
      IsCoCartesian
        (CatFunctor.comp (ProdCat.fst (FunCat WalkingArrow (CatCat.{0})) WalkingArrow)
          (Grothendieck.proj (EvalFunctor WalkingArrow))) φ₁ ∧
      IsCoCartesian (Grothendieck.proj (EvalFunctor WalkingArrow)) φ₂ ∧
      ¬ IsCoCartesian
        (CatFunctor.comp (ProdCat.fst (FunCat WalkingArrow (CatCat.{0})) WalkingArrow)
          (Grothendieck.proj (EvalFunctor WalkingArrow))) φ₂ := by
  refine ⟨⟨(G0, false), PUnit.unit⟩, ⟨(G0, false), PUnit.unit⟩, ⟨(G0, true), PUnit.unit⟩,
    (Grothendieck (EvalFunctor WalkingArrow)).id _,
    ⟨(CatNatTrans.id G0, ⟨Or.inl rfl⟩), PUnit.unit⟩, ?_, ?_, ?_, ?_⟩
  · exact cocart_of_iso _ _ (id_isIso _ _)
  · exact cocart_of_iso _ _ (id_isIso _ _)
  · exact (G_cocart_iff _ _).2 ⟨PUnit.unit, rfl, rfl⟩
  · intro h
    obtain ⟨⟨g⟩, _, _⟩ := ((qE_cocart_iff _ _).1 h).1
    rcases g with h' | h' <;> cases h'

end OMA.P_mo_504671

theorem OMA.solution : type_of% @OMA.S_mo_504671.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_504671.witness⟩
  · intro A K E
    exact ⟨OMA.P_mo_504671.G_fib _,
      OMA.P_mo_504671.fib_comp _ _ (OMA.P_mo_504671.G_fib E) (OMA.P_mo_504671.fst_fib A K),
      ⟨OMA.P_mo_504671.ΦIso E (OMA.P_mo_504671.Dcg E), rfl⟩,
      fun α => OMA.P_mo_504671.qE_cocart_iff E α⟩
  · intro K
    exact ⟨OMA.P_mo_504671.G_fib _,
      OMA.P_mo_504671.fib_comp _ _ (OMA.P_mo_504671.G_fib _) (OMA.P_mo_504671.fst_fib _ K),
      ⟨OMA.P_mo_504671.ΦIso (EvalFunctor K) (OMA.P_mo_504671.Dev K), rfl⟩,
      fun F => ⟨⟨OMA.P_mo_504671.Gfib _ F⟩,
        ⟨OMA.P_mo_504671.CatIso.trans'
          (OMA.P_mo_504671.CatIso.symm'
            (OMA.P_mo_504671.fibIso (OMA.P_mo_504671.ΦIso (EvalFunctor K)
              (OMA.P_mo_504671.Dev K)) F))
          (OMA.P_mo_504671.Gfib _ F)⟩⟩⟩
  · exact ⟨fun p q hp hq => OMA.P_mo_504671.fib_comp p q hp hq,
      fun F => OMA.P_mo_504671.G_cocart_iff F⟩
