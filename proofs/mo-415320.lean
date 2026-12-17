import OMAStatements.S_mo_415320

open OMA.S_mo_415320

namespace OMA.P_mo_415320

/-! ### OverEq and transport helpers -/

def castHom {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : S.Hom a₁ b₁) : S.Hom a₂ b₂ :=
  Eq.ndrec (motive := fun t => S.Hom a₂ t)
    (Eq.ndrec (motive := fun t => S.Hom t b₁) f ha) hb

lemma overEq_symm {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} {ha : a₁ = a₂} {hb : b₁ = b₂}
    {f : S.Hom a₁ b₁} {g : S.Hom a₂ b₂} (h : OverEq ha hb f g) :
    OverEq ha.symm hb.symm g f := by
  cases ha; cases hb; exact h.symm

lemma overEq_trans {S : Cat} {a₁ a₂ a₃ b₁ b₂ b₃ : S.Obj}
    {ha₁ : a₁ = a₂} {ha₂ : a₂ = a₃} {hb₁ : b₁ = b₂} {hb₂ : b₂ = b₃}
    {f : S.Hom a₁ b₁} {g : S.Hom a₂ b₂} {h : S.Hom a₃ b₃}
    (h1 : OverEq ha₁ hb₁ f g) (h2 : OverEq ha₂ hb₂ g h) :
    OverEq (ha₁.trans ha₂) (hb₁.trans hb₂) f h := by
  cases ha₁; cases ha₂; cases hb₁; cases hb₂
  exact h1.trans h2

lemma overEq_comp {S : Cat} {a₁ a₂ b₁ b₂ c₁ c₂ : S.Obj}
    {ha : a₁ = a₂} {hb : b₁ = b₂} {hc : c₁ = c₂}
    {g₁ : S.Hom b₁ c₁} {g₂ : S.Hom b₂ c₂} {f₁ : S.Hom a₁ b₁} {f₂ : S.Hom a₂ b₂}
    (hg : OverEq hb hc g₁ g₂) (hf : OverEq ha hb f₁ f₂) :
    OverEq ha hc (S.comp g₁ f₁) (S.comp g₂ f₂) := by
  cases ha; cases hb; cases hc
  dsimp only [OverEq] at hg hf ⊢
  rw [hg, hf]

lemma overEq_inj {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} {ha : a₁ = a₂} {hb : b₁ = b₂}
    {f₁ f₂ : S.Hom a₁ b₁} {g : S.Hom a₂ b₂}
    (h1 : OverEq ha hb f₁ g) (h2 : OverEq ha hb f₂ g) : f₁ = f₂ := by
  cases ha; cases hb
  exact h1.trans h2.symm

lemma overEq_castHom_left {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : S.Hom a₁ b₁) : OverEq ha.symm hb.symm (castHom ha hb f) f := by
  cases ha; cases hb; rfl

lemma overEq_id_self {S : Cat} {a b : S.Obj} (h : a = b) :
    OverEq h h (S.id a) (S.id b) := by
  cases h; rfl

lemma overEq_repack {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} {ha₁ ha₂ : a₁ = a₂} {hb₁ hb₂ : b₁ = b₂}
    {f : S.Hom a₁ b₁} {g : S.Hom a₂ b₂} (h : OverEq ha₁ hb₁ f g) :
    OverEq ha₂ hb₂ f g :=
  h

lemma overEq_subst {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} {ha : a₁ = a₂} {hb : b₁ = b₂}
    {f : S.Hom a₁ b₁} {g₁ g₂ : S.Hom a₂ b₂}
    (h : OverEq ha hb f g₁) (hg : g₁ = g₂) : OverEq ha hb f g₂ := by
  rw [← hg]; exact h

lemma overEq_unit_proj {S : Cat} {a b s : S.Obj} (hba : b = a) (ha : a = s) (hba' : b = s)
    {m : S.Hom a b} (hm : OverEq rfl hba m (S.id a)) :
    OverEq ha hba' m (S.id s) := by
  cases hba; cases ha; exact hm

lemma overEq_counit_proj {S : Cat} {a b s : S.Obj} (hab : a = b) (hb : b = s) (ha : a = s)
    {m : S.Hom a b} (hm : OverEq hab rfl m (S.id b)) :
    OverEq ha hb m (S.id s) := by
  cases hab; cases hb; exact hm

lemma overEq_unit_inv_proj {S : Cat} {a b s : S.Obj} (hba : b = a) (ha : a = s) (hb : b = s)
    {mhom : S.Hom a b} {minv : S.Hom b a}
    (hcomp : S.comp minv mhom = S.id a)
    (hhom : OverEq rfl hba mhom (S.id a)) :
    OverEq hb ha minv (S.id s) := by
  cases hba; cases ha
  dsimp only [OverEq] at hhom ⊢
  rw [hhom, S.comp_id] at hcomp
  exact hcomp

lemma overEq_counit_inv_proj {S : Cat} {a b s : S.Obj} (hab : a = b) (hb : b = s) (ha : a = s)
    {mhom : S.Hom a b} {minv : S.Hom b a}
    (hcomp : S.comp mhom minv = S.id b)
    (hhom : OverEq hab rfl mhom (S.id b)) :
    OverEq hb ha minv (S.id s) := by
  cases hab; cases hb
  dsimp only [OverEq] at hhom ⊢
  rw [hhom, S.id_comp] at hcomp
  exact hcomp

/-! ### Cartesian and cocartesian OverEq wrappers -/

lemma cart_factor_eq {E S : Cat} {p : Fun E S} {x y z : E.Obj} {c : E.Hom x y}
    {sx sy sz : S.Obj} (hx : p.obj x = sx) (hy : p.obj y = sy) (hz : p.obj z = sz)
    (fc : S.Hom sx sy) (g : S.Hom sz sx) (fu : S.Hom sz sy) (u : E.Hom z y)
    (hc : OverEq hx hy (p.map c) fc) (hu : OverEq hz hy (p.map u) fu)
    (hcomp : S.comp fc g = fu) :
    S.comp (p.map c) (castHom hz.symm hx.symm g) = p.map u := by
  apply overEq_inj (ha := hz) (hb := hy) _ hu
  exact overEq_subst (overEq_comp hc (overEq_castHom_left hz.symm hx.symm g)) hcomp

def cartFactor {E S : Cat} {p : Fun E S} {x y z : E.Obj} {c : E.Hom x y}
    (cart : CartesianData p c) (u : E.Hom z y)
    {sx sy sz : S.Obj} (hx : p.obj x = sx) (hy : p.obj y = sy) (hz : p.obj z = sz)
    (fc : S.Hom sx sy) (g : S.Hom sz sx) (fu : S.Hom sz sy)
    (hc : OverEq hx hy (p.map c) fc) (hu : OverEq hz hy (p.map u) fu)
    (hcomp : S.comp fc g = fu) : E.Hom z x :=
  cart.factor u (castHom hz.symm hx.symm g)
    (cart_factor_eq hx hy hz fc g fu u hc hu hcomp)

lemma cartFactor_comp {E S : Cat} {p : Fun E S} {x y z : E.Obj} {c : E.Hom x y}
    (cart : CartesianData p c) (u : E.Hom z y)
    {sx sy sz : S.Obj} (hx : p.obj x = sx) (hy : p.obj y = sy) (hz : p.obj z = sz)
    (fc : S.Hom sx sy) (g : S.Hom sz sx) (fu : S.Hom sz sy)
    (hc : OverEq hx hy (p.map c) fc) (hu : OverEq hz hy (p.map u) fu)
    (hcomp : S.comp fc g = fu) :
    E.comp c (cartFactor cart u hx hy hz fc g fu hc hu hcomp) = u :=
  cart.factor_comp u _ _

lemma cartFactor_over {E S : Cat} {p : Fun E S} {x y z : E.Obj} {c : E.Hom x y}
    (cart : CartesianData p c) (u : E.Hom z y)
    {sx sy sz : S.Obj} (hx : p.obj x = sx) (hy : p.obj y = sy) (hz : p.obj z = sz)
    (fc : S.Hom sx sy) (g : S.Hom sz sx) (fu : S.Hom sz sy)
    (hc : OverEq hx hy (p.map c) fc) (hu : OverEq hz hy (p.map u) fu)
    (hcomp : S.comp fc g = fu) :
    OverEq hz hx (p.map (cartFactor cart u hx hy hz fc g fu hc hu hcomp)) g := by
  dsimp only [cartFactor]
  rw [cart.factor_over]
  exact overEq_castHom_left hz.symm hx.symm g

lemma cartUniq {E S : Cat} {p : Fun E S} {x y z : E.Obj} {c : E.Hom x y}
    (cart : CartesianData p c) {sx sz : S.Obj} (hz : p.obj z = sz) (hx : p.obj x = sx)
    (g : S.Hom sz sx) (v₁ v₂ : E.Hom z x)
    (hcomp : E.comp c v₁ = E.comp c v₂)
    (ho1 : OverEq hz hx (p.map v₁) g) (ho2 : OverEq hz hx (p.map v₂) g) :
    v₁ = v₂ := by
  have hp : p.map v₁ = p.map v₂ := overEq_inj ho1 ho2
  exact cart.factor_uniq (E.comp c v₁) (p.map v₁) v₁ v₂ rfl rfl hcomp.symm hp.symm

lemma cocart_factor_eq {E S : Cat} {p : Fun E S} {x y z : E.Obj} {k : E.Hom x y}
    {sx sy sz : S.Obj} (hx : p.obj x = sx) (hy : p.obj y = sy) (hz : p.obj z = sz)
    (fk : S.Hom sx sy) (g : S.Hom sy sz) (fu : S.Hom sx sz) (u : E.Hom x z)
    (hk : OverEq hx hy (p.map k) fk) (hu : OverEq hx hz (p.map u) fu)
    (hcomp : S.comp g fk = fu) :
    S.comp (castHom hy.symm hz.symm g) (p.map k) = p.map u := by
  apply overEq_inj (ha := hx) (hb := hz) _ hu
  exact overEq_subst (overEq_comp (overEq_castHom_left hy.symm hz.symm g) hk) hcomp

def cocartFactor {E S : Cat} {p : Fun E S} {x y z : E.Obj} {k : E.Hom x y}
    (cocart : CocartesianData p k) (u : E.Hom x z)
    {sx sy sz : S.Obj} (hx : p.obj x = sx) (hy : p.obj y = sy) (hz : p.obj z = sz)
    (fk : S.Hom sx sy) (g : S.Hom sy sz) (fu : S.Hom sx sz)
    (hk : OverEq hx hy (p.map k) fk) (hu : OverEq hx hz (p.map u) fu)
    (hcomp : S.comp g fk = fu) : E.Hom y z :=
  cocart.factor u (castHom hy.symm hz.symm g)
    (cocart_factor_eq hx hy hz fk g fu u hk hu hcomp)

lemma cocartFactor_comp {E S : Cat} {p : Fun E S} {x y z : E.Obj} {k : E.Hom x y}
    (cocart : CocartesianData p k) (u : E.Hom x z)
    {sx sy sz : S.Obj} (hx : p.obj x = sx) (hy : p.obj y = sy) (hz : p.obj z = sz)
    (fk : S.Hom sx sy) (g : S.Hom sy sz) (fu : S.Hom sx sz)
    (hk : OverEq hx hy (p.map k) fk) (hu : OverEq hx hz (p.map u) fu)
    (hcomp : S.comp g fk = fu) :
    E.comp (cocartFactor cocart u hx hy hz fk g fu hk hu hcomp) k = u :=
  cocart.factor_comp u _ _

lemma cocartFactor_over {E S : Cat} {p : Fun E S} {x y z : E.Obj} {k : E.Hom x y}
    (cocart : CocartesianData p k) (u : E.Hom x z)
    {sx sy sz : S.Obj} (hx : p.obj x = sx) (hy : p.obj y = sy) (hz : p.obj z = sz)
    (fk : S.Hom sx sy) (g : S.Hom sy sz) (fu : S.Hom sx sz)
    (hk : OverEq hx hy (p.map k) fk) (hu : OverEq hx hz (p.map u) fu)
    (hcomp : S.comp g fk = fu) :
    OverEq hy hz (p.map (cocartFactor cocart u hx hy hz fk g fu hk hu hcomp)) g := by
  dsimp only [cocartFactor]
  rw [cocart.factor_over]
  exact overEq_castHom_left hy.symm hz.symm g

lemma cocartUniq {E S : Cat} {p : Fun E S} {x y z : E.Obj} {k : E.Hom x y}
    (cocart : CocartesianData p k) {sy sz : S.Obj} (hy : p.obj y = sy) (hz : p.obj z = sz)
    (g : S.Hom sy sz) (v₁ v₂ : E.Hom y z)
    (hcomp : E.comp v₁ k = E.comp v₂ k)
    (ho1 : OverEq hy hz (p.map v₁) g) (ho2 : OverEq hy hz (p.map v₂) g) :
    v₁ = v₂ := by
  have hp : p.map v₁ = p.map v₂ := overEq_inj ho1 ho2
  exact cocart.factor_uniq (E.comp v₁ k) (p.map v₁) v₁ v₂ rfl rfl hcomp.symm hp.symm

/-! ### FiberHom and Eq.ndrec helpers -/

lemma fiberHom_ext {E S : Cat} {p : Fun E S} {s : S.Obj} {x y : FiberObj p s}
    {f g : FiberHom p x y} (h : f.mor = g.mor) : f = g := by
  cases f; cases g; dsimp only at h; cases h; rfl

lemma natIso_inv_nat {C D : Cat} {F G : Fun C D}
    (hom : NatTrans F G) (invApp : ∀ x, D.Hom (G.obj x) (F.obj x))
    (hom_inv : ∀ x, D.comp (hom.app x) (invApp x) = D.id (G.obj x))
    (inv_hom : ∀ x, D.comp (invApp x) (hom.app x) = D.id (F.obj x))
    {a b : C.Obj} (α : C.Hom a b) :
    D.comp (F.map α) (invApp a) = D.comp (invApp b) (G.map α) :=
  Eq.trans (D.id_comp _).symm
    (Eq.trans (congrArg (fun f => D.comp f (D.comp (F.map α) (invApp a))) (inv_hom b).symm)
      (Eq.trans (D.comp_assoc _ _ _)
        (Eq.trans (congrArg (D.comp (invApp b)) (D.comp_assoc _ _ _).symm)
          (Eq.trans (congrArg (fun f => D.comp (invApp b) (D.comp f (invApp a)))
              (hom.naturality α).symm)
            (Eq.trans (congrArg (D.comp (invApp b)) (D.comp_assoc _ _ _))
              (Eq.trans (congrArg (fun f => D.comp (invApp b) (D.comp (G.map α) f)) (hom_inv a))
                (congrArg (D.comp (invApp b)) (D.comp_id _))))))))

def fiberCastId {E S : Cat} {p : Fun E S} {s : S.Obj} {w₁ w₂ y : FiberObj p s}
    (h₁ : w₁ = y) (h₂ : w₂ = y) : FiberHom p w₁ w₂ :=
  Eq.ndrec (motive := fun w => FiberHom p w₁ w)
    ((fiberCat p s).id w₁) (h₁.trans h₂.symm)

lemma fiberCastId_comp_left {E S : Cat} {p : Fun E S} {s : S.Obj}
    {w₁ w₂ y : FiberObj p s} (h₁ : w₁ = y) (h₂ : w₂ = y)
    {x₀ : E.Obj} (f : E.Hom x₀ y.ob) :
    E.comp (fiberCastId h₁ h₂).mor
      (Eq.ndrec (motive := fun w => E.Hom x₀ w.ob) f h₁.symm) =
    Eq.ndrec (motive := fun w => E.Hom x₀ w.ob) f h₂.symm := by
  cases h₁; cases h₂
  exact E.id_comp f

lemma fiberCastId_comp_inv {E S : Cat} {p : Fun E S} {s : S.Obj}
    {w₁ w₂ y : FiberObj p s} (h₁ : w₁ = y) (h₂ : w₂ = y) :
    (fiberCat p s).comp (fiberCastId h₁ h₂) (fiberCastId h₂ h₁) =
      (fiberCat p s).id w₂ := by
  cases h₁; cases h₂
  exact (fiberCat p s).id_comp _

def ndrec_cocart {E S : Cat} {p : Fun E S} {s : S.Obj} {x₀ : E.Obj}
    {w₁ w₂ : FiberObj p s} (h : w₁ = w₂) (f : E.Hom x₀ w₂.ob)
    (hc : CocartesianData p f) :
    CocartesianData p (Eq.ndrec (motive := fun w => E.Hom x₀ w.ob) f h.symm) := by
  cases h; exact hc

lemma ndrec_overEq {E S : Cat} {p : Fun E S} {s : S.Obj} {x₀ : E.Obj} {sx : S.Obj}
    (hx : p.obj x₀ = sx) {w₁ w₂ : FiberObj p s} (h : w₁ = w₂)
    (f : E.Hom x₀ w₂.ob) (g : S.Hom sx s)
    (ho : OverEq hx w₂.over (p.map f) g) :
    OverEq hx w₁.over
      (p.map (Eq.ndrec (motive := fun w => E.Hom x₀ w.ob) f h.symm)) g := by
  cases h; exact ho

lemma map_ndrec_fiber {S : Cat} {P Q : BicartFib S} (H : BicartMor P Q) (s : S.Obj)
    {x₀ : P.total.Obj} {w₁ w₂ : FiberObj P.proj s} (h : w₁ = w₂)
    (f : P.total.Hom x₀ w₂.ob) :
    H.toFun.map (Eq.ndrec (motive := fun w => P.total.Hom x₀ w.ob) f h.symm) =
    Eq.ndrec (motive := fun w =>
      Q.total.Hom (H.toFun.obj x₀) ((fiberFun H s).obj w).ob)
      (H.toFun.map f) h.symm := by
  cases h; rfl

def ndrec_fiberFun_cocart {S : Cat} {P Q : BicartFib S} (H : BicartMor P Q) (s : S.Obj)
    {x₀ : P.total.Obj} {w₁ w₂ : FiberObj P.proj s} (h : w₁ = w₂)
    (f : P.total.Hom x₀ w₂.ob) (hc : CocartesianData P.proj f) :
    CocartesianData Q.proj
      (Eq.ndrec (motive := fun w =>
        Q.total.Hom (H.toFun.obj x₀) ((fiberFun H s).obj w).ob)
        (H.toFun.map f) h.symm) := by
  cases h; exact H.preserves_cocart f hc

lemma ndrec_fiberFun_overEq {S : Cat} {P Q : BicartFib S} (H : BicartMor P Q) (s : S.Obj)
    {x₀ : P.total.Obj} {sx : S.Obj} (hx : P.proj.obj x₀ = sx)
    {w₁ w₂ : FiberObj P.proj s} (h : w₁ = w₂)
    (f : P.total.Hom x₀ w₂.ob) (g : S.Hom sx s)
    (ho : OverEq hx w₂.over (P.proj.map f) g) :
    OverEq (Eq.trans (H.comm_obj x₀) hx) ((fiberFun H s).obj w₁).over
      (Q.proj.map (Eq.ndrec (motive := fun w =>
        Q.total.Hom (H.toFun.obj x₀) ((fiberFun H s).obj w).ob)
        (H.toFun.map f) h.symm)) g := by
  cases h
  exact overEq_trans (H.comm_map f) ho

/-! ### Part 1: Pushforward / pullback adjunction between fibers -/

lemma pushMor_hw {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s)
    {y₁ y₂ : FiberObj P.proj s'} (u : FiberHom P.proj y₁ y₂) :
    OverEq y₁.over (P.pfObj ψ y₂).over
      (P.proj.map (P.total.comp (P.pfMor ψ y₂) u.mor)) (S.comp (S.id s) ψ) := by
  rw [P.proj.map_comp]
  refine overEq_subst (overEq_comp (P.pfOver ψ y₂) u.over) ?_
  rw [S.comp_id, S.id_comp]

def pushMor {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s)
    {y₁ y₂ : FiberObj P.proj s'} (u : FiberHom P.proj y₁ y₂) :
    FiberHom P.proj (P.pfObj ψ y₁) (P.pfObj ψ y₂) :=
  ⟨cocartFactor (P.pfCocart ψ y₁) (P.total.comp (P.pfMor ψ y₂) u.mor)
    y₁.over (P.pfObj ψ y₁).over (P.pfObj ψ y₂).over
    ψ (S.id s) (S.comp (S.id s) ψ) (P.pfOver ψ y₁) (pushMor_hw P ψ u) rfl,
   cocartFactor_over (P.pfCocart ψ y₁) (P.total.comp (P.pfMor ψ y₂) u.mor)
    y₁.over (P.pfObj ψ y₁).over (P.pfObj ψ y₂).over
    ψ (S.id s) (S.comp (S.id s) ψ) (P.pfOver ψ y₁) (pushMor_hw P ψ u) rfl⟩

lemma pushMor_comp_pfMor {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s)
    {y₁ y₂ : FiberObj P.proj s'} (u : FiberHom P.proj y₁ y₂) :
    P.total.comp (pushMor P ψ u).mor (P.pfMor ψ y₁) =
      P.total.comp (P.pfMor ψ y₂) u.mor :=
  cocartFactor_comp (P.pfCocart ψ y₁) (P.total.comp (P.pfMor ψ y₂) u.mor)
    y₁.over (P.pfObj ψ y₁).over (P.pfObj ψ y₂).over
    ψ (S.id s) (S.comp (S.id s) ψ) (P.pfOver ψ y₁) (pushMor_hw P ψ u) rfl

def pushFun {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s) :
    Fun (fiberCat P.proj s') (fiberCat P.proj s) where
  obj y := P.pfObj ψ y
  map u := pushMor P ψ u
  map_id y := by
    apply fiberHom_ext
    refine cocartUniq (P.pfCocart ψ y) (P.pfObj ψ y).over (P.pfObj ψ y).over (S.id s) _ _ ?_
      (pushMor P ψ ((fiberCat P.proj s').id y)).over ((fiberCat P.proj s).id (P.pfObj ψ y)).over
    exact Eq.trans (pushMor_comp_pfMor P ψ ((fiberCat P.proj s').id y))
      (Eq.trans (P.total.comp_id _) (P.total.id_comp _).symm)
  map_comp {y₁ y₂ y₃} v u := by
    apply fiberHom_ext
    refine cocartUniq (P.pfCocart ψ y₁) (P.pfObj ψ y₁).over (P.pfObj ψ y₃).over (S.id s) _ _ ?_
      (pushMor P ψ ((fiberCat P.proj s').comp v u)).over
      ((fiberCat P.proj s).comp (pushMor P ψ v) (pushMor P ψ u)).over
    exact Eq.trans (pushMor_comp_pfMor P ψ ((fiberCat P.proj s').comp v u))
      (Eq.trans (P.total.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (fun f => P.total.comp f u.mor) (pushMor_comp_pfMor P ψ v).symm)
          (Eq.trans (P.total.comp_assoc _ _ _)
            (Eq.trans (congrArg (P.total.comp (pushMor P ψ v).mor)
                (pushMor_comp_pfMor P ψ u).symm)
              (P.total.comp_assoc _ _ _).symm))))

lemma pullMor_hw {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s)
    {x₁ x₂ : FiberObj P.proj s} (v : FiberHom P.proj x₁ x₂) :
    OverEq (P.pbObj ψ x₁).over x₂.over
      (P.proj.map (P.total.comp v.mor (P.pbMor ψ x₁))) (S.comp ψ (S.id s')) := by
  rw [P.proj.map_comp]
  refine overEq_subst (overEq_comp v.over (P.pbOver ψ x₁)) ?_
  rw [S.id_comp, S.comp_id]

def pullMor {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s)
    {x₁ x₂ : FiberObj P.proj s} (v : FiberHom P.proj x₁ x₂) :
    FiberHom P.proj (P.pbObj ψ x₁) (P.pbObj ψ x₂) :=
  ⟨cartFactor (P.pbCart ψ x₂) (P.total.comp v.mor (P.pbMor ψ x₁))
    (P.pbObj ψ x₂).over x₂.over (P.pbObj ψ x₁).over
    ψ (S.id s') (S.comp ψ (S.id s')) (P.pbOver ψ x₂) (pullMor_hw P ψ v) rfl,
   cartFactor_over (P.pbCart ψ x₂) (P.total.comp v.mor (P.pbMor ψ x₁))
    (P.pbObj ψ x₂).over x₂.over (P.pbObj ψ x₁).over
    ψ (S.id s') (S.comp ψ (S.id s')) (P.pbOver ψ x₂) (pullMor_hw P ψ v) rfl⟩

lemma pbMor_comp_pullMor {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s)
    {x₁ x₂ : FiberObj P.proj s} (v : FiberHom P.proj x₁ x₂) :
    P.total.comp (P.pbMor ψ x₂) (pullMor P ψ v).mor =
      P.total.comp v.mor (P.pbMor ψ x₁) :=
  cartFactor_comp (P.pbCart ψ x₂) (P.total.comp v.mor (P.pbMor ψ x₁))
    (P.pbObj ψ x₂).over x₂.over (P.pbObj ψ x₁).over
    ψ (S.id s') (S.comp ψ (S.id s')) (P.pbOver ψ x₂) (pullMor_hw P ψ v) rfl

def pullFun {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s) :
    Fun (fiberCat P.proj s) (fiberCat P.proj s') where
  obj x := P.pbObj ψ x
  map v := pullMor P ψ v
  map_id x := by
    apply fiberHom_ext
    refine cartUniq (P.pbCart ψ x) (P.pbObj ψ x).over (P.pbObj ψ x).over (S.id s') _ _ ?_
      (pullMor P ψ ((fiberCat P.proj s).id x)).over ((fiberCat P.proj s').id (P.pbObj ψ x)).over
    exact Eq.trans (pbMor_comp_pullMor P ψ ((fiberCat P.proj s).id x))
      (Eq.trans (P.total.id_comp _) (P.total.comp_id _).symm)
  map_comp {x₁ x₂ x₃} w v := by
    apply fiberHom_ext
    refine cartUniq (P.pbCart ψ x₃) (P.pbObj ψ x₁).over (P.pbObj ψ x₃).over (S.id s') _ _ ?_
      (pullMor P ψ ((fiberCat P.proj s).comp w v)).over
      ((fiberCat P.proj s').comp (pullMor P ψ w) (pullMor P ψ v)).over
    exact Eq.trans (pbMor_comp_pullMor P ψ ((fiberCat P.proj s).comp w v))
      (Eq.trans (P.total.comp_assoc _ _ _)
        (Eq.trans (congrArg (P.total.comp w.mor) (pbMor_comp_pullMor P ψ v).symm)
          (Eq.trans (P.total.comp_assoc _ _ _).symm
            (Eq.trans (congrArg (fun f => P.total.comp f (pullMor P ψ v).mor)
                (pbMor_comp_pullMor P ψ w).symm)
              (P.total.comp_assoc _ _ _)))))

def fiberAdj {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s) :
    Adjunction (pushFun P ψ) (pullFun P ψ) :=
  let unitApp : ∀ y : FiberObj P.proj s',
      FiberHom P.proj y (P.pbObj ψ (P.pfObj ψ y)) := fun y =>
    let m := cartFactor (P.pbCart ψ (P.pfObj ψ y)) (P.pfMor ψ y)
      (P.pbObj ψ (P.pfObj ψ y)).over (P.pfObj ψ y).over y.over
      ψ (S.id s') ψ (P.pbOver ψ (P.pfObj ψ y)) (P.pfOver ψ y) (S.comp_id ψ)
    ⟨m, cartFactor_over (P.pbCart ψ (P.pfObj ψ y)) (P.pfMor ψ y)
      (P.pbObj ψ (P.pfObj ψ y)).over (P.pfObj ψ y).over y.over
      ψ (S.id s') ψ (P.pbOver ψ (P.pfObj ψ y)) (P.pfOver ψ y) (S.comp_id ψ)⟩
  let unitComp : ∀ y, P.total.comp (P.pbMor ψ (P.pfObj ψ y)) (unitApp y).mor =
      P.pfMor ψ y := fun y =>
    cartFactor_comp (P.pbCart ψ (P.pfObj ψ y)) (P.pfMor ψ y)
      (P.pbObj ψ (P.pfObj ψ y)).over (P.pfObj ψ y).over y.over
      ψ (S.id s') ψ (P.pbOver ψ (P.pfObj ψ y)) (P.pfOver ψ y) (S.comp_id ψ)
  let counitApp : ∀ x : FiberObj P.proj s,
      FiberHom P.proj (P.pfObj ψ (P.pbObj ψ x)) x := fun x =>
    let m := cocartFactor (P.pfCocart ψ (P.pbObj ψ x)) (P.pbMor ψ x)
      (P.pbObj ψ x).over (P.pfObj ψ (P.pbObj ψ x)).over x.over
      ψ (S.id s) ψ (P.pfOver ψ (P.pbObj ψ x)) (P.pbOver ψ x) (S.id_comp ψ)
    ⟨m, cocartFactor_over (P.pfCocart ψ (P.pbObj ψ x)) (P.pbMor ψ x)
      (P.pbObj ψ x).over (P.pfObj ψ (P.pbObj ψ x)).over x.over
      ψ (S.id s) ψ (P.pfOver ψ (P.pbObj ψ x)) (P.pbOver ψ x) (S.id_comp ψ)⟩
  let counitComp : ∀ x, P.total.comp (counitApp x).mor (P.pfMor ψ (P.pbObj ψ x)) =
      P.pbMor ψ x := fun x =>
    cocartFactor_comp (P.pfCocart ψ (P.pbObj ψ x)) (P.pbMor ψ x)
      (P.pbObj ψ x).over (P.pfObj ψ (P.pbObj ψ x)).over x.over
      ψ (S.id s) ψ (P.pfOver ψ (P.pbObj ψ x)) (P.pbOver ψ x) (S.id_comp ψ)
  { unit :=
      { app := unitApp
        naturality := fun {y₁ y₂} u => by
          apply fiberHom_ext
          refine cartUniq (P.pbCart ψ (P.pfObj ψ y₂))
            y₁.over (P.pbObj ψ (P.pfObj ψ y₂)).over (S.id s') _ _ ?_
            ((fiberCat P.proj s').comp (pullMor P ψ (pushMor P ψ u)) (unitApp y₁)).over
            ((fiberCat P.proj s').comp (unitApp y₂) u).over
          exact Eq.trans (P.total.comp_assoc _ _ _).symm
            (Eq.trans (congrArg (fun f => P.total.comp f (unitApp y₁).mor)
                (pbMor_comp_pullMor P ψ (pushMor P ψ u)))
              (Eq.trans (P.total.comp_assoc _ _ _)
                (Eq.trans (congrArg (P.total.comp (pushMor P ψ u).mor) (unitComp y₁))
                  (Eq.trans (pushMor_comp_pfMor P ψ u)
                    (Eq.trans (congrArg (fun f => P.total.comp f u.mor) (unitComp y₂).symm)
                      (P.total.comp_assoc _ _ _)))))) }
    counit :=
      { app := counitApp
        naturality := fun {x₁ x₂} v => by
          apply fiberHom_ext
          refine cocartUniq (P.pfCocart ψ (P.pbObj ψ x₁))
            (P.pfObj ψ (P.pbObj ψ x₁)).over x₂.over (S.id s) _ _ ?_
            ((fiberCat P.proj s).comp v (counitApp x₁)).over
            ((fiberCat P.proj s).comp (counitApp x₂) (pushMor P ψ (pullMor P ψ v))).over
          exact Eq.trans (P.total.comp_assoc _ _ _)
            (Eq.trans (congrArg (P.total.comp v.mor) (counitComp x₁))
              (Eq.trans (pbMor_comp_pullMor P ψ v).symm
                (Eq.trans (congrArg (fun f => P.total.comp f (pullMor P ψ v).mor)
                    (counitComp x₂).symm)
                  (Eq.trans (P.total.comp_assoc _ _ _)
                    (Eq.trans (congrArg (P.total.comp (counitApp x₂).mor)
                        (pushMor_comp_pfMor P ψ (pullMor P ψ v)).symm)
                      (P.total.comp_assoc _ _ _).symm))))) }
    left_triangle := fun y => by
      apply fiberHom_ext
      refine cocartUniq (P.pfCocart ψ y) (P.pfObj ψ y).over (P.pfObj ψ y).over (S.id s) _ _ ?_
        ((fiberCat P.proj s).comp (counitApp (P.pfObj ψ y)) (pushMor P ψ (unitApp y))).over
        ((fiberCat P.proj s).id (P.pfObj ψ y)).over
      exact Eq.trans (P.total.comp_assoc _ _ _)
        (Eq.trans (congrArg (P.total.comp (counitApp (P.pfObj ψ y)).mor)
            (pushMor_comp_pfMor P ψ (unitApp y)))
          (Eq.trans (P.total.comp_assoc _ _ _).symm
            (Eq.trans (congrArg (fun f => P.total.comp f (unitApp y).mor)
                (counitComp (P.pfObj ψ y)))
              (Eq.trans (unitComp y) (P.total.id_comp _).symm))))
    right_triangle := fun x => by
      apply fiberHom_ext
      refine cartUniq (P.pbCart ψ x) (P.pbObj ψ x).over (P.pbObj ψ x).over (S.id s') _ _ ?_
        ((fiberCat P.proj s').comp (pullMor P ψ (counitApp x)) (unitApp (P.pbObj ψ x))).over
        ((fiberCat P.proj s').id (P.pbObj ψ x)).over
      exact Eq.trans (P.total.comp_assoc _ _ _).symm
        (Eq.trans (congrArg (fun f => P.total.comp f (unitApp (P.pbObj ψ x)).mor)
            (pbMor_comp_pullMor P ψ (counitApp x)))
          (Eq.trans (P.total.comp_assoc _ _ _)
            (Eq.trans (congrArg (P.total.comp (counitApp x).mor) (unitComp (P.pbObj ψ x)))
              (Eq.trans (counitComp x) (P.total.comp_id _).symm)))) }

lemma part1_adjunction :
    ∀ (S : Cat) (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s),
      ∃ (F : Fun (fiberCat P.proj s') (fiberCat P.proj s))
        (G : Fun (fiberCat P.proj s) (fiberCat P.proj s')),
        (∀ y, F.obj y = P.pfObj ψ y) ∧
        (∀ x, G.obj x = P.pbObj ψ x) ∧
        Nonempty (Adjunction F G) :=
  fun _ P _ _ ψ => ⟨pushFun P ψ, pullFun P ψ, fun _ => rfl, fun _ => rfl, ⟨fiberAdj P ψ⟩⟩

/-! ### Part 2: Counit functor existence and uniqueness -/

def pbSliceTrans {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob :=
  cartFactor (P.pbCart b.hom x) (P.pbMor a.hom x)
    (P.pbObj b.hom x).over x.over (P.pbObj a.hom x).over
    b.hom α.mor a.hom (P.pbOver b.hom x) (P.pbOver a.hom x) α.comm

lemma pbSliceTrans_comp {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.comp (P.pbMor b.hom x) (pbSliceTrans P x α) = P.pbMor a.hom x :=
  cartFactor_comp (P.pbCart b.hom x) (P.pbMor a.hom x)
    (P.pbObj b.hom x).over x.over (P.pbObj a.hom x).over
    b.hom α.mor a.hom (P.pbOver b.hom x) (P.pbOver a.hom x) α.comm

lemma pbSliceTrans_over {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    {a b : SliceObj S s} (α : SliceHom a b) :
    OverEq (P.pbObj a.hom x).over (P.pbObj b.hom x).over
      (P.proj.map (pbSliceTrans P x α)) α.mor :=
  cartFactor_over (P.pbCart b.hom x) (P.pbMor a.hom x)
    (P.pbObj b.hom x).over x.over (P.pbObj a.hom x).over
    b.hom α.mor a.hom (P.pbOver b.hom x) (P.pbOver a.hom x) α.comm

lemma canonCounitMap_hw {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    {a b : SliceObj S s} (α : SliceHom a b) :
    OverEq (P.pbObj a.hom x).over (P.pfObj b.hom (P.pbObj b.hom x)).over
      (P.proj.map (P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (pbSliceTrans P x α)))
      (S.comp (S.id s) a.hom) := by
  rw [P.proj.map_comp]
  refine overEq_subst
    (overEq_comp (P.pfOver b.hom (P.pbObj b.hom x)) (pbSliceTrans_over P x α)) ?_
  rw [α.comm, S.id_comp]

def canonCounitMap {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    {a b : SliceObj S s} (α : SliceHom a b) :
    FiberHom P.proj (P.pfObj a.hom (P.pbObj a.hom x)) (P.pfObj b.hom (P.pbObj b.hom x)) :=
  ⟨cocartFactor (P.pfCocart a.hom (P.pbObj a.hom x))
    (P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (pbSliceTrans P x α))
    (P.pbObj a.hom x).over (P.pfObj a.hom (P.pbObj a.hom x)).over
    (P.pfObj b.hom (P.pbObj b.hom x)).over
    a.hom (S.id s) (S.comp (S.id s) a.hom)
    (P.pfOver a.hom (P.pbObj a.hom x)) (canonCounitMap_hw P x α) rfl,
   cocartFactor_over (P.pfCocart a.hom (P.pbObj a.hom x))
    (P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (pbSliceTrans P x α))
    (P.pbObj a.hom x).over (P.pfObj a.hom (P.pbObj a.hom x)).over
    (P.pfObj b.hom (P.pbObj b.hom x)).over
    a.hom (S.id s) (S.comp (S.id s) a.hom)
    (P.pfOver a.hom (P.pbObj a.hom x)) (canonCounitMap_hw P x α) rfl⟩

lemma canonCounitMap_comp {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.comp (canonCounitMap P x α).mor (P.pfMor a.hom (P.pbObj a.hom x)) =
      P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (pbSliceTrans P x α) :=
  cocartFactor_comp (P.pfCocart a.hom (P.pbObj a.hom x))
    (P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (pbSliceTrans P x α))
    (P.pbObj a.hom x).over (P.pfObj a.hom (P.pbObj a.hom x)).over
    (P.pfObj b.hom (P.pbObj b.hom x)).over
    a.hom (S.id s) (S.comp (S.id s) a.hom)
    (P.pfOver a.hom (P.pbObj a.hom x)) (canonCounitMap_hw P x α) rfl

def canonCounitFun {S : Cat} (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s) :
    Fun (sliceCat S s) (fiberCat P.proj s) where
  obj a := P.pfObj a.hom (P.pbObj a.hom x)
  map α := canonCounitMap P x α
  map_id a := by
    apply fiberHom_ext
    have hu : pbSliceTrans P x ((sliceCat S s).id a) = P.total.id (P.pbObj a.hom x).ob := by
      refine cartUniq (P.pbCart a.hom x) (P.pbObj a.hom x).over (P.pbObj a.hom x).over
        (S.id a.dom) _ _ ?_ (pbSliceTrans_over P x ((sliceCat S s).id a)) ?_
      · exact Eq.trans (pbSliceTrans_comp P x ((sliceCat S s).id a)) (P.total.comp_id _).symm
      · rw [P.proj.map_id]; exact overEq_id_self _
    refine cocartUniq (P.pfCocart a.hom (P.pbObj a.hom x))
      (P.pfObj a.hom (P.pbObj a.hom x)).over (P.pfObj a.hom (P.pbObj a.hom x)).over
      (S.id s) _ _ ?_
      (canonCounitMap P x ((sliceCat S s).id a)).over
      ((fiberCat P.proj s).id (P.pfObj a.hom (P.pbObj a.hom x))).over
    exact Eq.trans (canonCounitMap_comp P x ((sliceCat S s).id a))
      (Eq.trans (congrArg (P.total.comp (P.pfMor a.hom (P.pbObj a.hom x))) hu)
        (Eq.trans (P.total.comp_id _) (P.total.id_comp _).symm))
  map_comp {a b c} β α := by
    apply fiberHom_ext
    have hu : pbSliceTrans P x ((sliceCat S s).comp β α) =
        P.total.comp (pbSliceTrans P x β) (pbSliceTrans P x α) := by
      refine cartUniq (P.pbCart c.hom x) (P.pbObj a.hom x).over (P.pbObj c.hom x).over
        (S.comp β.mor α.mor) _ _ ?_ (pbSliceTrans_over P x ((sliceCat S s).comp β α)) ?_
      · exact Eq.trans (pbSliceTrans_comp P x ((sliceCat S s).comp β α))
          (Eq.trans (pbSliceTrans_comp P x α).symm
            (Eq.trans (congrArg (fun f => P.total.comp f (pbSliceTrans P x α))
                (pbSliceTrans_comp P x β).symm)
              (P.total.comp_assoc _ _ _)))
      · rw [P.proj.map_comp]
        exact overEq_comp (pbSliceTrans_over P x β) (pbSliceTrans_over P x α)
    refine cocartUniq (P.pfCocart a.hom (P.pbObj a.hom x))
      (P.pfObj a.hom (P.pbObj a.hom x)).over (P.pfObj c.hom (P.pbObj c.hom x)).over
      (S.id s) _ _ ?_
      (canonCounitMap P x ((sliceCat S s).comp β α)).over
      ((fiberCat P.proj s).comp (canonCounitMap P x β) (canonCounitMap P x α)).over
    exact Eq.trans (canonCounitMap_comp P x ((sliceCat S s).comp β α))
      (Eq.trans (congrArg (P.total.comp (P.pfMor c.hom (P.pbObj c.hom x))) hu)
        (Eq.trans (P.total.comp_assoc _ _ _).symm
          (Eq.trans (congrArg (fun f => P.total.comp f (pbSliceTrans P x α))
              (canonCounitMap_comp P x β).symm)
            (Eq.trans (P.total.comp_assoc _ _ _)
              (Eq.trans (congrArg (P.total.comp (canonCounitMap P x β).mor)
                  (canonCounitMap_comp P x α).symm)
                (P.total.comp_assoc _ _ _).symm)))))

def canonCounitEpsApp {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    (a : SliceObj S s) :
    FiberHom P.proj (P.pfObj a.hom (P.pbObj a.hom x)) x :=
  let m := cocartFactor (P.pfCocart a.hom (P.pbObj a.hom x)) (P.pbMor a.hom x)
    (P.pbObj a.hom x).over (P.pfObj a.hom (P.pbObj a.hom x)).over x.over
    a.hom (S.id s) a.hom (P.pfOver a.hom (P.pbObj a.hom x)) (P.pbOver a.hom x)
    (S.id_comp a.hom)
  ⟨m, cocartFactor_over (P.pfCocart a.hom (P.pbObj a.hom x)) (P.pbMor a.hom x)
    (P.pbObj a.hom x).over (P.pfObj a.hom (P.pbObj a.hom x)).over x.over
    a.hom (S.id s) a.hom (P.pfOver a.hom (P.pbObj a.hom x)) (P.pbOver a.hom x)
    (S.id_comp a.hom)⟩

lemma canonCounitEpsApp_comp {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    (a : SliceObj S s) :
    P.total.comp (canonCounitEpsApp P x a).mor (P.pfMor a.hom (P.pbObj a.hom x)) =
      P.pbMor a.hom x :=
  cocartFactor_comp (P.pfCocart a.hom (P.pbObj a.hom x)) (P.pbMor a.hom x)
    (P.pbObj a.hom x).over (P.pfObj a.hom (P.pbObj a.hom x)).over x.over
    a.hom (S.id s) a.hom (P.pfOver a.hom (P.pbObj a.hom x)) (P.pbOver a.hom x)
    (S.id_comp a.hom)

def canonCounitEps {S : Cat} (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s) :
    NatTrans (canonCounitFun P s x)
      (Fun.const (sliceCat S s) (fiberCat P.proj s) x) where
  app := canonCounitEpsApp P x
  naturality {a b} α := by
    apply fiberHom_ext
    refine cocartUniq (P.pfCocart a.hom (P.pbObj a.hom x))
      (P.pfObj a.hom (P.pbObj a.hom x)).over x.over (S.id s) _ _ ?_
      ((fiberCat P.proj s).comp ((Fun.const (sliceCat S s) (fiberCat P.proj s) x).map α)
        (canonCounitEpsApp P x a)).over
      ((fiberCat P.proj s).comp (canonCounitEpsApp P x b) (canonCounitMap P x α)).over
    exact Eq.trans (P.total.comp_assoc _ _ _)
      (Eq.trans (congrArg (P.total.comp (P.total.id x.ob)) (canonCounitEpsApp_comp P x a))
        (Eq.trans (P.total.id_comp _)
          (Eq.trans (pbSliceTrans_comp P x α).symm
            (Eq.trans (congrArg (fun f => P.total.comp f (pbSliceTrans P x α))
                (canonCounitEpsApp_comp P x b).symm)
              (Eq.trans (P.total.comp_assoc _ _ _)
                (Eq.trans (congrArg (P.total.comp (canonCounitEpsApp P x b).mor)
                    (canonCounitMap_comp P x α).symm)
                  (P.total.comp_assoc _ _ _).symm))))))

lemma canonCounit_isCounit {S : Cat} (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s) :
    IsCounitFunctor P s x (canonCounitFun P s x) (canonCounitEps P s x) := by
  refine ⟨fun _ => rfl, fun a => canonCounitEpsApp_comp P x a, ?_⟩
  intro a b α u hcomp hu
  have hu_eq : u = pbSliceTrans P x α := by
    refine cartUniq (P.pbCart b.hom x) (P.pbObj a.hom x).over (P.pbObj b.hom x).over
      α.mor u (pbSliceTrans P x α) ?_ hu (pbSliceTrans_over P x α)
    rw [hcomp, pbSliceTrans_comp]
  rw [hu_eq]
  exact canonCounitMap_comp P x α

lemma part2_counit_exists_uniq :
    ∀ (S : Cat) (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s),
      (∃ (coun : Fun (sliceCat S s) (fiberCat P.proj s))
         (eps : NatTrans coun (Fun.const (sliceCat S s) (fiberCat P.proj s) x)),
         IsCounitFunctor P s x coun eps) ∧
      (∀ coun₁ eps₁ coun₂ eps₂,
        IsCounitFunctor P s x coun₁ eps₁ →
        IsCounitFunctor P s x coun₂ eps₂ →
        ∃ Φ : NatIso coun₁ coun₂,
          ∀ a, (fiberCat P.proj s).comp (eps₂.app a) (Φ.hom.app a) = eps₁.app a) := by
  intro S P s x
  refine ⟨⟨canonCounitFun P s x, canonCounitEps P s x, canonCounit_isCounit P s x⟩, ?_⟩
  intro coun₁ eps₁ coun₂ eps₂ hc₁ hc₂
  let ⟨hobj₁, heps₁, hmap₁⟩ := hc₁
  let ⟨hobj₂, heps₂, hmap₂⟩ := hc₂
  let φHomApp : ∀ a, FiberHom P.proj (coun₁.obj a) (coun₂.obj a) :=
    fun a => fiberCastId (hobj₁ a) (hobj₂ a)
  let φInvApp : ∀ a, FiberHom P.proj (coun₂.obj a) (coun₁.obj a) :=
    fun a => fiberCastId (hobj₂ a) (hobj₁ a)
  have φHom_nat : ∀ {a b : SliceObj S s} (α : SliceHom a b),
      (fiberCat P.proj s).comp (coun₂.map α) (φHomApp a) =
        (fiberCat P.proj s).comp (φHomApp b) (coun₁.map α) := by
    intro a b α
    apply fiberHom_ext
    let pf₁a := Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
      (P.pfMor a.hom (P.pbObj a.hom x)) (hobj₁ a).symm
    let pf₁b := Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj b.hom x).ob w.ob)
      (P.pfMor b.hom (P.pbObj b.hom x)) (hobj₁ b).symm
    let pf₂a := Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
      (P.pfMor a.hom (P.pbObj a.hom x)) (hobj₂ a).symm
    let pf₂b := Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj b.hom x).ob w.ob)
      (P.pfMor b.hom (P.pbObj b.hom x)) (hobj₂ b).symm
    have hcoc : CocartesianData P.proj pf₁a :=
      ndrec_cocart (hobj₁ a) (P.pfMor a.hom (P.pbObj a.hom x)) (P.pfCocart a.hom (P.pbObj a.hom x))
    refine cocartUniq hcoc (coun₁.obj a).over (coun₂.obj b).over (S.id s) _ _ ?_
      ((fiberCat P.proj s).comp (coun₂.map α) (φHomApp a)).over
      ((fiberCat P.proj s).comp (φHomApp b) (coun₁.map α)).over
    change P.total.comp (P.total.comp (coun₂.map α).mor (fiberCastId (hobj₁ a) (hobj₂ a)).mor) pf₁a =
      P.total.comp (P.total.comp (fiberCastId (hobj₁ b) (hobj₂ b)).mor (coun₁.map α).mor) pf₁a
    calc P.total.comp (P.total.comp (coun₂.map α).mor (fiberCastId (hobj₁ a) (hobj₂ a)).mor) pf₁a
      _ = P.total.comp (coun₂.map α).mor
            (P.total.comp (fiberCastId (hobj₁ a) (hobj₂ a)).mor pf₁a) :=
          P.total.comp_assoc _ _ _
      _ = P.total.comp (coun₂.map α).mor pf₂a :=
          congrArg (P.total.comp (coun₂.map α).mor)
            (fiberCastId_comp_left (hobj₁ a) (hobj₂ a) (P.pfMor a.hom (P.pbObj a.hom x)))
      _ = P.total.comp pf₂b (pbSliceTrans P x α) :=
          hmap₂ α (pbSliceTrans P x α) (pbSliceTrans_comp P x α) (pbSliceTrans_over P x α)
      _ = P.total.comp (P.total.comp (fiberCastId (hobj₁ b) (hobj₂ b)).mor pf₁b)
            (pbSliceTrans P x α) :=
          congrArg (fun f => P.total.comp f (pbSliceTrans P x α))
            (fiberCastId_comp_left (hobj₁ b) (hobj₂ b) (P.pfMor b.hom (P.pbObj b.hom x))).symm
      _ = P.total.comp (fiberCastId (hobj₁ b) (hobj₂ b)).mor
            (P.total.comp pf₁b (pbSliceTrans P x α)) :=
          P.total.comp_assoc _ _ _
      _ = P.total.comp (fiberCastId (hobj₁ b) (hobj₂ b)).mor
            (P.total.comp (coun₁.map α).mor pf₁a) :=
          congrArg (P.total.comp (fiberCastId (hobj₁ b) (hobj₂ b)).mor)
            (hmap₁ α (pbSliceTrans P x α) (pbSliceTrans_comp P x α) (pbSliceTrans_over P x α)).symm
      _ = P.total.comp (P.total.comp (fiberCastId (hobj₁ b) (hobj₂ b)).mor (coun₁.map α).mor) pf₁a :=
          (P.total.comp_assoc _ _ _).symm
  let Φ : NatIso coun₁ coun₂ :=
    { hom := { app := φHomApp, naturality := φHom_nat }
      inv :=
        { app := φInvApp
          naturality := fun {a b} α =>
            natIso_inv_nat (C := sliceCat S s) (D := fiberCat P.proj s)
              (F := coun₁) (G := coun₂)
              { app := φHomApp, naturality := φHom_nat } φInvApp
              (fun a => fiberCastId_comp_inv (hobj₁ a) (hobj₂ a))
              (fun a => fiberCastId_comp_inv (hobj₂ a) (hobj₁ a)) α }
      hom_inv := fun a => fiberCastId_comp_inv (hobj₁ a) (hobj₂ a)
      inv_hom := fun a => fiberCastId_comp_inv (hobj₂ a) (hobj₁ a) }
  refine ⟨Φ, fun a => ?_⟩
  apply fiberHom_ext
  let pf₁a := Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
    (P.pfMor a.hom (P.pbObj a.hom x)) (hobj₁ a).symm
  have hcoc : CocartesianData P.proj pf₁a :=
    ndrec_cocart (hobj₁ a) (P.pfMor a.hom (P.pbObj a.hom x)) (P.pfCocart a.hom (P.pbObj a.hom x))
  refine cocartUniq hcoc (coun₁.obj a).over x.over (S.id s) _ _ ?_
    ((fiberCat P.proj s).comp (eps₂.app a) (Φ.hom.app a)).over (eps₁.app a).over
  change P.total.comp (P.total.comp (eps₂.app a).mor (fiberCastId (hobj₁ a) (hobj₂ a)).mor) pf₁a =
    P.total.comp (eps₁.app a).mor pf₁a
  exact Eq.trans (P.total.comp_assoc _ _ _)
    (Eq.trans (congrArg (P.total.comp (eps₂.app a).mor)
        (fiberCastId_comp_left (hobj₁ a) (hobj₂ a) (P.pfMor a.hom (P.pbObj a.hom x))))
      (Eq.trans (heps₂ a) (heps₁ a).symm))

/-! ### Part 3: Fiber equivalence and canonical natural isomorphism -/

def fiberEquivOfBicartEquiv {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) (s : S.Obj) :
    CatEquiv (fiberCat P.proj s) (fiberCat Q.proj s) :=
  let F := fiberFun E.toMor s
  let G := fiberFun E.invMor s
  let uHom : ∀ x : FiberObj P.proj s, FiberHom P.proj x ((Fun.comp G F).obj x) := fun x =>
    ⟨E.unitIso.hom.app x.ob,
      overEq_unit_proj (Eq.trans (E.invMor.comm_obj (E.toMor.toFun.obj x.ob)) (E.toMor.comm_obj x.ob))
        x.over ((Fun.comp G F).obj x).over (E.unit_over x.ob)⟩
  let uInv : ∀ x : FiberObj P.proj s, FiberHom P.proj ((Fun.comp G F).obj x) x := fun x =>
    ⟨E.unitIso.inv.app x.ob,
      overEq_unit_inv_proj
        (Eq.trans (E.invMor.comm_obj (E.toMor.toFun.obj x.ob)) (E.toMor.comm_obj x.ob))
        x.over ((Fun.comp G F).obj x).over
        (by
          have h := congrArg P.proj.map (E.unitIso.inv_hom x.ob)
          rw [P.proj.map_comp, P.proj.map_id] at h
          exact h) (E.unit_over x.ob)⟩
  let cHom : ∀ y : FiberObj Q.proj s, FiberHom Q.proj ((Fun.comp F G).obj y) y := fun y =>
    ⟨E.counitIso.hom.app y.ob,
      overEq_counit_proj
        (Eq.trans (E.toMor.comm_obj (E.invMor.toFun.obj y.ob)) (E.invMor.comm_obj y.ob))
        y.over ((Fun.comp F G).obj y).over (E.counit_over y.ob)⟩
  let cInv : ∀ y : FiberObj Q.proj s, FiberHom Q.proj y ((Fun.comp F G).obj y) := fun y =>
    ⟨E.counitIso.inv.app y.ob,
      overEq_counit_inv_proj
        (Eq.trans (E.toMor.comm_obj (E.invMor.toFun.obj y.ob)) (E.invMor.comm_obj y.ob))
        y.over ((Fun.comp F G).obj y).over
        (by
          have h := congrArg Q.proj.map (E.counitIso.hom_inv y.ob)
          rw [Q.proj.map_comp, Q.proj.map_id] at h
          exact h) (E.counit_over y.ob)⟩
  { toFun := F
    invFun := G
    unitIso :=
      { hom :=
          { app := uHom
            naturality := fun {x₁ x₂} u => by
              apply fiberHom_ext
              exact E.unitIso.hom.naturality u.mor }
        inv :=
          { app := uInv
            naturality := fun {x₁ x₂} u => by
              apply fiberHom_ext
              exact E.unitIso.inv.naturality u.mor }
        hom_inv := fun x => by
          apply fiberHom_ext
          exact E.unitIso.hom_inv x.ob
        inv_hom := fun x => by
          apply fiberHom_ext
          exact E.unitIso.inv_hom x.ob }
    counitIso :=
      { hom :=
          { app := cHom
            naturality := fun {y₁ y₂} v => by
              apply fiberHom_ext
              exact E.counitIso.hom.naturality v.mor }
        inv :=
          { app := cInv
            naturality := fun {y₁ y₂} v => by
              apply fiberHom_ext
              exact E.counitIso.inv.naturality v.mor }
        hom_inv := fun y => by
          apply fiberHom_ext
          exact E.counitIso.hom_inv y.ob
        inv_hom := fun y => by
          apply fiberHom_ext
          exact E.counitIso.inv_hom y.ob } }

lemma ePbMor_over {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) {s : S.Obj}
    (x : FiberObj P.proj s) (a : SliceObj S s) :
    OverEq (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
      ((fiberFun E.toMor s).obj x).over
      (Q.proj.map (E.toMor.toFun.map (P.pbMor a.hom x))) a.hom :=
  overEq_trans (E.toMor.comm_map (P.pbMor a.hom x)) (P.pbOver a.hom x)

def pbCompToQ {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) {s : S.Obj}
    (x : FiberObj P.proj s) (a : SliceObj S s) :
    Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob)
      (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).ob :=
  cartFactor (Q.pbCart a.hom ((fiberFun E.toMor s).obj x))
    (E.toMor.toFun.map (P.pbMor a.hom x))
    (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
    ((fiberFun E.toMor s).obj x).over
    (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
    a.hom (S.id a.dom) a.hom
    (Q.pbOver a.hom ((fiberFun E.toMor s).obj x))
    (ePbMor_over E x a)
    (S.comp_id a.hom)

lemma pbCompToQ_comp {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) {s : S.Obj}
    (x : FiberObj P.proj s) (a : SliceObj S s) :
    Q.total.comp (Q.pbMor a.hom ((fiberFun E.toMor s).obj x)) (pbCompToQ E x a) =
      E.toMor.toFun.map (P.pbMor a.hom x) :=
  cartFactor_comp (Q.pbCart a.hom ((fiberFun E.toMor s).obj x))
    (E.toMor.toFun.map (P.pbMor a.hom x))
    (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
    ((fiberFun E.toMor s).obj x).over
    (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
    a.hom (S.id a.dom) a.hom
    (Q.pbOver a.hom ((fiberFun E.toMor s).obj x))
    (ePbMor_over E x a)
    (S.comp_id a.hom)

lemma pbCompToQ_over {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) {s : S.Obj}
    (x : FiberObj P.proj s) (a : SliceObj S s) :
    OverEq (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
      (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
      (Q.proj.map (pbCompToQ E x a)) (S.id a.dom) :=
  cartFactor_over (Q.pbCart a.hom ((fiberFun E.toMor s).obj x))
    (E.toMor.toFun.map (P.pbMor a.hom x))
    (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
    ((fiberFun E.toMor s).obj x).over
    (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
    a.hom (S.id a.dom) a.hom
    (Q.pbOver a.hom ((fiberFun E.toMor s).obj x))
    (ePbMor_over E x a)
    (S.comp_id a.hom)

def pbCompFromQ {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) {s : S.Obj}
    (x : FiberObj P.proj s) (a : SliceObj S s) :
    Q.total.Hom (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).ob
      (E.toMor.toFun.obj (P.pbObj a.hom x).ob) :=
  cartFactor (E.toMor.preserves_cart (P.pbMor a.hom x) (P.pbCart a.hom x))
    (Q.pbMor a.hom ((fiberFun E.toMor s).obj x))
    (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
    ((fiberFun E.toMor s).obj x).over
    (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
    a.hom (S.id a.dom) a.hom
    (ePbMor_over E x a)
    (Q.pbOver a.hom ((fiberFun E.toMor s).obj x))
    (S.comp_id a.hom)

lemma pbCompFromQ_comp {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) {s : S.Obj}
    (x : FiberObj P.proj s) (a : SliceObj S s) :
    Q.total.comp (E.toMor.toFun.map (P.pbMor a.hom x)) (pbCompFromQ E x a) =
      Q.pbMor a.hom ((fiberFun E.toMor s).obj x) :=
  cartFactor_comp (E.toMor.preserves_cart (P.pbMor a.hom x) (P.pbCart a.hom x))
    (Q.pbMor a.hom ((fiberFun E.toMor s).obj x))
    (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
    ((fiberFun E.toMor s).obj x).over
    (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
    a.hom (S.id a.dom) a.hom
    (ePbMor_over E x a)
    (Q.pbOver a.hom ((fiberFun E.toMor s).obj x))
    (S.comp_id a.hom)

lemma pbCompFromQ_over {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) {s : S.Obj}
    (x : FiberObj P.proj s) (a : SliceObj S s) :
    OverEq (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
      (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
      (Q.proj.map (pbCompFromQ E x a)) (S.id a.dom) :=
  cartFactor_over (E.toMor.preserves_cart (P.pbMor a.hom x) (P.pbCart a.hom x))
    (Q.pbMor a.hom ((fiberFun E.toMor s).obj x))
    (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
    ((fiberFun E.toMor s).obj x).over
    (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
    a.hom (S.id a.dom) a.hom
    (ePbMor_over E x a)
    (Q.pbOver a.hom ((fiberFun E.toMor s).obj x))
    (S.comp_id a.hom)

lemma pbComp_to_from {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) {s : S.Obj}
    (x : FiberObj P.proj s) (a : SliceObj S s) :
    Q.total.comp (pbCompToQ E x a) (pbCompFromQ E x a) =
      Q.total.id (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).ob := by
  refine cartUniq (Q.pbCart a.hom ((fiberFun E.toMor s).obj x))
    (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
    (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over (S.id a.dom) _ _ ?_ ?_ ?_
  · exact Eq.trans (Q.total.comp_assoc _ _ _).symm
      (Eq.trans (congrArg (fun f => Q.total.comp f (pbCompFromQ E x a)) (pbCompToQ_comp E x a))
        (Eq.trans (pbCompFromQ_comp E x a) (Q.total.comp_id _).symm))
  · rw [Q.proj.map_comp]
    exact overEq_subst (overEq_comp (pbCompToQ_over E x a) (pbCompFromQ_over E x a)) (S.id_comp _)
  · rw [Q.proj.map_id]; exact overEq_id_self _

lemma pbComp_from_to {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) {s : S.Obj}
    (x : FiberObj P.proj s) (a : SliceObj S s) :
    Q.total.comp (pbCompFromQ E x a) (pbCompToQ E x a) =
      Q.total.id (E.toMor.toFun.obj (P.pbObj a.hom x).ob) := by
  refine cartUniq (E.toMor.preserves_cart (P.pbMor a.hom x) (P.pbCart a.hom x))
    (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
    (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
    (S.id a.dom) _ _ ?_ ?_ ?_
  · exact Eq.trans (Q.total.comp_assoc _ _ _).symm
      (Eq.trans (congrArg (fun f => Q.total.comp f (pbCompToQ E x a)) (pbCompFromQ_comp E x a))
        (Eq.trans (pbCompToQ_comp E x a) (Q.total.comp_id _).symm))
  · rw [Q.proj.map_comp]
    exact overEq_subst (overEq_comp (pbCompFromQ_over E x a) (pbCompToQ_over E x a)) (S.id_comp _)
  · rw [Q.proj.map_id]; exact overEq_id_self _

lemma pbComp_natural {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) {s : S.Obj}
    (x : FiberObj P.proj s) {a b : SliceObj S s} (α : SliceHom a b) :
    Q.total.comp (pbCompToQ E x b) (E.toMor.toFun.map (pbSliceTrans P x α)) =
      Q.total.comp (pbSliceTrans Q ((fiberFun E.toMor s).obj x) α) (pbCompToQ E x a) := by
  refine cartUniq (Q.pbCart b.hom ((fiberFun E.toMor s).obj x))
    (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
    (Q.pbObj b.hom ((fiberFun E.toMor s).obj x)).over α.mor _ _ ?_ ?_ ?_
  · exact Eq.trans (Q.total.comp_assoc _ _ _).symm
      (Eq.trans (congrArg (fun f => Q.total.comp f (E.toMor.toFun.map (pbSliceTrans P x α)))
          (pbCompToQ_comp E x b))
        (Eq.trans (E.toMor.toFun.map_comp _ _).symm
          (Eq.trans (congrArg E.toMor.toFun.map (pbSliceTrans_comp P x α))
            (Eq.trans (pbCompToQ_comp E x a).symm
              (Eq.trans (congrArg (fun f => Q.total.comp f (pbCompToQ E x a))
                  (pbSliceTrans_comp Q ((fiberFun E.toMor s).obj x) α).symm)
                (Q.total.comp_assoc _ _ _))))))
  · rw [Q.proj.map_comp]
    refine overEq_subst (overEq_comp (pbCompToQ_over E x b)
      (overEq_trans (E.toMor.comm_map (pbSliceTrans P x α)) (pbSliceTrans_over P x α))) ?_
    exact S.id_comp α.mor
  · rw [Q.proj.map_comp]
    refine overEq_subst (overEq_comp
      (pbSliceTrans_over Q ((fiberFun E.toMor s).obj x) α) (pbCompToQ_over E x a)) ?_
    exact S.comp_id α.mor

theorem part3_equiv_counit :
    ∀ (S : Cat) (P Q : BicartFib S) (E : BicartEquiv P Q)
        (s : S.Obj) (x : FiberObj P.proj s)
        (counP : Fun (sliceCat S s) (fiberCat P.proj s))
        (epsP : NatTrans counP (Fun.const (sliceCat S s) (fiberCat P.proj s) x))
        (counQ : Fun (sliceCat S s) (fiberCat Q.proj s))
        (epsQ : NatTrans counQ
          (Fun.const (sliceCat S s) (fiberCat Q.proj s) ((fiberFun E.toMor s).obj x))),
      IsCounitFunctor P s x counP epsP →
      IsCounitFunctor Q s ((fiberFun E.toMor s).obj x) counQ epsQ →
      (∃ eqv : CatEquiv (fiberCat P.proj s) (fiberCat Q.proj s),
        eqv.toFun = fiberFun E.toMor s) ∧
      (∃ Φ : NatIso (Fun.comp (fiberFun E.toMor s) counP) counQ,
        (∀ a : SliceObj S s,
          (fiberCat Q.proj s).comp (epsQ.app a) (Φ.hom.app a) =
            (fiberFun E.toMor s).map (epsP.app a)) ∧
        (∀ (Ψ : NatTrans (Fun.comp (fiberFun E.toMor s) counP) counQ),
          (∀ (a : SliceObj S s)
            (hP : counP.obj a = P.pfObj a.hom (P.pbObj a.hom x))
            (hQ : counQ.obj a = Q.pfObj a.hom (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)))
            (θ : Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob)
              (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).ob),
            Q.total.comp (Q.pbMor a.hom ((fiberFun E.toMor s).obj x)) θ =
              E.toMor.toFun.map (P.pbMor a.hom x) →
            OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over)
              (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
              (Q.proj.map θ) (S.id a.dom) →
            Q.total.comp (Ψ.app a).mor
              (Eq.ndrec
                (motive := fun w =>
                  Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob)
                    ((fiberFun E.toMor s).obj w).ob)
                (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) hP.symm) =
            Q.total.comp
              (Eq.ndrec
                (motive := fun w =>
                  Q.total.Hom (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).ob w.ob)
                (Q.pfMor a.hom (Q.pbObj a.hom ((fiberFun E.toMor s).obj x))) hQ.symm)
              θ) →
          ∀ a, Ψ.app a = Φ.hom.app a)) := by
  intro S P Q E s x counP epsP counQ epsQ hcP hcQ
  refine ⟨⟨fiberEquivOfBicartEquiv E s, rfl⟩, ?_⟩
  let xQ : FiberObj Q.proj s := (fiberFun E.toMor s).obj x
  let ⟨hP, hepsP, hmapP⟩ := hcP
  let ⟨hQ, hepsQ, hmapQ⟩ := hcQ
  let pfP : ∀ a : SliceObj S s,
      Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob)
        ((fiberFun E.toMor s).obj (counP.obj a)).ob := fun a =>
    Eq.ndrec (motive := fun w =>
      Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob) ((fiberFun E.toMor s).obj w).ob)
      (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) (hP a).symm
  let pfQ : ∀ a : SliceObj S s,
      Q.total.Hom (Q.pbObj a.hom xQ).ob (counQ.obj a).ob := fun a =>
    Eq.ndrec (motive := fun w => Q.total.Hom (Q.pbObj a.hom xQ).ob w.ob)
      (Q.pfMor a.hom (Q.pbObj a.hom xQ)) (hQ a).symm
  have pfP_cocart : ∀ a, CocartesianData Q.proj (pfP a) := fun a =>
    ndrec_fiberFun_cocart E.toMor s (hP a) (P.pfMor a.hom (P.pbObj a.hom x))
      (P.pfCocart a.hom (P.pbObj a.hom x))
  have pfQ_cocart : ∀ a, CocartesianData Q.proj (pfQ a) := fun a =>
    ndrec_cocart (hQ a) (Q.pfMor a.hom (Q.pbObj a.hom xQ))
      (Q.pfCocart a.hom (Q.pbObj a.hom xQ))
  have pfP_over : ∀ a,
      OverEq (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
        ((fiberFun E.toMor s).obj (counP.obj a)).over (Q.proj.map (pfP a)) a.hom := fun a =>
    ndrec_fiberFun_overEq E.toMor s (P.pbObj a.hom x).over (hP a)
      (P.pfMor a.hom (P.pbObj a.hom x)) a.hom (P.pfOver a.hom (P.pbObj a.hom x))
  have pfQ_over : ∀ a,
      OverEq (Q.pbObj a.hom xQ).over (counQ.obj a).over (Q.proj.map (pfQ a)) a.hom := fun a =>
    ndrec_overEq (Q.pbObj a.hom xQ).over (hQ a) (Q.pfMor a.hom (Q.pbObj a.hom xQ))
      a.hom (Q.pfOver a.hom (Q.pbObj a.hom xQ))
  let φW : ∀ a : SliceObj S s,
      Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob) (counQ.obj a).ob :=
    fun a => Q.total.comp (pfQ a) (pbCompToQ E x a)
  have φW_over : ∀ a,
      OverEq (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
        (counQ.obj a).over (Q.proj.map (φW a)) (S.comp (S.id s) a.hom) := by
    intro a
    dsimp only [φW]
    rw [Q.proj.map_comp]
    refine overEq_subst (overEq_comp (pfQ_over a) (pbCompToQ_over E x a)) ?_
    rw [S.comp_id, S.id_comp]
  let φHomApp : ∀ a : SliceObj S s,
      FiberHom Q.proj ((fiberFun E.toMor s).obj (counP.obj a)) (counQ.obj a) := fun a =>
    ⟨cocartFactor (pfP_cocart a) (φW a)
      (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
      ((fiberFun E.toMor s).obj (counP.obj a)).over (counQ.obj a).over
      a.hom (S.id s) (S.comp (S.id s) a.hom) (pfP_over a) (φW_over a) rfl,
     cocartFactor_over (pfP_cocart a) (φW a)
      (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
      ((fiberFun E.toMor s).obj (counP.obj a)).over (counQ.obj a).over
      a.hom (S.id s) (S.comp (S.id s) a.hom) (pfP_over a) (φW_over a) rfl⟩
  have φHomApp_comp : ∀ a,
      Q.total.comp (φHomApp a).mor (pfP a) = Q.total.comp (pfQ a) (pbCompToQ E x a) :=
    fun a => cocartFactor_comp (pfP_cocart a) (φW a)
      (Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over)
      ((fiberFun E.toMor s).obj (counP.obj a)).over (counQ.obj a).over
      a.hom (S.id s) (S.comp (S.id s) a.hom) (pfP_over a) (φW_over a) rfl
  let φInvW : ∀ a : SliceObj S s,
      Q.total.Hom (Q.pbObj a.hom xQ).ob ((fiberFun E.toMor s).obj (counP.obj a)).ob :=
    fun a => Q.total.comp (pfP a) (pbCompFromQ E x a)
  have φInvW_over : ∀ a,
      OverEq (Q.pbObj a.hom xQ).over
        ((fiberFun E.toMor s).obj (counP.obj a)).over (Q.proj.map (φInvW a))
        (S.comp (S.id s) a.hom) := by
    intro a
    dsimp only [φInvW]
    rw [Q.proj.map_comp]
    refine overEq_subst (overEq_comp (pfP_over a) (pbCompFromQ_over E x a)) ?_
    rw [S.comp_id, S.id_comp]
  let φInvApp : ∀ a : SliceObj S s,
      FiberHom Q.proj (counQ.obj a) ((fiberFun E.toMor s).obj (counP.obj a)) := fun a =>
    ⟨cocartFactor (pfQ_cocart a) (φInvW a)
      (Q.pbObj a.hom xQ).over (counQ.obj a).over
      ((fiberFun E.toMor s).obj (counP.obj a)).over
      a.hom (S.id s) (S.comp (S.id s) a.hom) (pfQ_over a) (φInvW_over a) rfl,
     cocartFactor_over (pfQ_cocart a) (φInvW a)
      (Q.pbObj a.hom xQ).over (counQ.obj a).over
      ((fiberFun E.toMor s).obj (counP.obj a)).over
      a.hom (S.id s) (S.comp (S.id s) a.hom) (pfQ_over a) (φInvW_over a) rfl⟩
  have φInvApp_comp : ∀ a,
      Q.total.comp (φInvApp a).mor (pfQ a) = Q.total.comp (pfP a) (pbCompFromQ E x a) :=
    fun a => cocartFactor_comp (pfQ_cocart a) (φInvW a)
      (Q.pbObj a.hom xQ).over (counQ.obj a).over
      ((fiberFun E.toMor s).obj (counP.obj a)).over
      a.hom (S.id s) (S.comp (S.id s) a.hom) (pfQ_over a) (φInvW_over a) rfl
  have h_hom_inv : ∀ a,
      (fiberCat Q.proj s).comp (φHomApp a) (φInvApp a) =
        (fiberCat Q.proj s).id (counQ.obj a) := fun a => by
    apply fiberHom_ext
    refine cocartUniq (pfQ_cocart a) (counQ.obj a).over (counQ.obj a).over (S.id s) _ _ ?_
      ((fiberCat Q.proj s).comp (φHomApp a) (φInvApp a)).over
      ((fiberCat Q.proj s).id (counQ.obj a)).over
    dsimp only [fiberCat]
    rw [Q.total.comp_assoc, φInvApp_comp, ← Q.total.comp_assoc, φHomApp_comp,
      Q.total.comp_assoc, pbComp_to_from, Q.total.comp_id, Q.total.id_comp]
  have h_inv_hom : ∀ a,
      (fiberCat Q.proj s).comp (φInvApp a) (φHomApp a) =
        (fiberCat Q.proj s).id ((fiberFun E.toMor s).obj (counP.obj a)) := fun a => by
    apply fiberHom_ext
    refine cocartUniq (pfP_cocart a)
      ((fiberFun E.toMor s).obj (counP.obj a)).over
      ((fiberFun E.toMor s).obj (counP.obj a)).over (S.id s) _ _ ?_
      ((fiberCat Q.proj s).comp (φInvApp a) (φHomApp a)).over
      ((fiberCat Q.proj s).id ((fiberFun E.toMor s).obj (counP.obj a))).over
    dsimp only [fiberCat]
    rw [Q.total.comp_assoc, φHomApp_comp, ← Q.total.comp_assoc, φInvApp_comp,
      Q.total.comp_assoc, pbComp_from_to, Q.total.comp_id, Q.total.id_comp]
  have h_nat : ∀ {a b : SliceObj S s} (α : SliceHom a b),
      (fiberCat Q.proj s).comp (counQ.map α) (φHomApp a) =
        (fiberCat Q.proj s).comp (φHomApp b) ((Fun.comp (fiberFun E.toMor s) counP).map α) := by
    intro a b α
    apply fiberHom_ext
    refine cocartUniq (pfP_cocart a)
      ((fiberFun E.toMor s).obj (counP.obj a)).over (counQ.obj b).over (S.id s) _ _ ?_
      ((fiberCat Q.proj s).comp (counQ.map α) (φHomApp a)).over
      ((fiberCat Q.proj s).comp (φHomApp b) ((Fun.comp (fiberFun E.toMor s) counP).map α)).over
    have hP_step :
        Q.total.comp (E.toMor.toFun.map (counP.map α).mor) (pfP a) =
          Q.total.comp (pfP b) (E.toMor.toFun.map (pbSliceTrans P x α)) := by
      have hpa : pfP a = E.toMor.toFun.map
          (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
            (P.pfMor a.hom (P.pbObj a.hom x)) (hP a).symm) :=
        (map_ndrec_fiber E.toMor s (hP a) _).symm
      have hpb' : pfP b = E.toMor.toFun.map
          (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj b.hom x).ob w.ob)
            (P.pfMor b.hom (P.pbObj b.hom x)) (hP b).symm) :=
        (map_ndrec_fiber E.toMor s (hP b) _).symm
      have h1 : Q.total.comp (E.toMor.toFun.map (counP.map α).mor) (pfP a) =
          E.toMor.toFun.map (P.total.comp (counP.map α).mor
            (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
              (P.pfMor a.hom (P.pbObj a.hom x)) (hP a).symm)) := by
        rw [hpa]; exact (E.toMor.toFun.map_comp _ _).symm
      have h2 : Q.total.comp (pfP b) (E.toMor.toFun.map (pbSliceTrans P x α)) =
          E.toMor.toFun.map (P.total.comp
            (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj b.hom x).ob w.ob)
              (P.pfMor b.hom (P.pbObj b.hom x)) (hP b).symm)
            (pbSliceTrans P x α)) := by
        rw [hpb']; exact (E.toMor.toFun.map_comp _ _).symm
      exact h1.trans (Eq.trans (congrArg E.toMor.toFun.map
        (hmapP α (pbSliceTrans P x α) (pbSliceTrans_comp P x α) (pbSliceTrans_over P x α))) h2.symm)
    have hQ_step :
        Q.total.comp (counQ.map α).mor (pfQ a) =
          Q.total.comp (pfQ b) (pbSliceTrans Q xQ α) :=
      hmapQ α (pbSliceTrans Q xQ α) (pbSliceTrans_comp Q xQ α) (pbSliceTrans_over Q xQ α)
    have hcomp_nat : Q.total.comp (pbCompToQ E x b) (E.toMor.toFun.map (pbSliceTrans P x α)) =
        Q.total.comp (pbSliceTrans Q xQ α) (pbCompToQ E x a) := pbComp_natural E x α
    change Q.total.comp (Q.total.comp (counQ.map α).mor (φHomApp a).mor) (pfP a) =
      Q.total.comp (Q.total.comp (φHomApp b).mor (E.toMor.toFun.map (counP.map α).mor)) (pfP a)
    rw [Q.total.comp_assoc, φHomApp_comp, ← Q.total.comp_assoc, hQ_step,
      Q.total.comp_assoc, ← hcomp_nat, ← Q.total.comp_assoc,
      ← φHomApp_comp, Q.total.comp_assoc, ← hP_step]
    exact (Q.total.comp_assoc _ _ _).symm
  let Φ : NatIso (Fun.comp (fiberFun E.toMor s) counP) counQ :=
    { hom := { app := φHomApp, naturality := h_nat }
      inv :=
        { app := φInvApp
          naturality := fun {a b} α =>
            natIso_inv_nat (C := sliceCat S s) (D := fiberCat Q.proj s)
              (F := Fun.comp (fiberFun E.toMor s) counP) (G := counQ)
              { app := φHomApp, naturality := h_nat } φInvApp h_hom_inv h_inv_hom α }
      hom_inv := h_hom_inv
      inv_hom := h_inv_hom }
  refine ⟨Φ, ?_, ?_⟩
  · intro (a : SliceObj S s)
    apply fiberHom_ext
    refine cocartUniq (pfP_cocart a)
      ((fiberFun E.toMor s).obj (counP.obj a)).over xQ.over (S.id s) _ _ ?_
      ((fiberCat Q.proj s).comp (epsQ.app a) (Φ.hom.app a)).over
      ((fiberFun E.toMor s).map (epsP.app a)).over
    have hQ_eps : Q.total.comp (epsQ.app a).mor (pfQ a) = Q.pbMor a.hom xQ := hepsQ a
    have hP_eps : Q.total.comp (E.toMor.toFun.map (epsP.app a).mor) (pfP a) =
        E.toMor.toFun.map (P.pbMor a.hom x) := by
      have hp : pfP a = E.toMor.toFun.map
          (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
            (P.pfMor a.hom (P.pbObj a.hom x)) (hP a).symm) :=
        (map_ndrec_fiber E.toMor s (hP a) _).symm
      rw [hp, ← E.toMor.toFun.map_comp, hepsP a]; rfl
    have hpb : Q.total.comp (Q.pbMor a.hom xQ) (pbCompToQ E x a) =
        E.toMor.toFun.map (P.pbMor a.hom x) := pbCompToQ_comp E x a
    change Q.total.comp (Q.total.comp (epsQ.app a).mor (φHomApp a).mor) (pfP a) =
      Q.total.comp (E.toMor.toFun.map (epsP.app a).mor) (pfP a)
    rw [Q.total.comp_assoc, φHomApp_comp, ← Q.total.comp_assoc, hQ_eps]
    exact hpb.trans hP_eps.symm
  · intro Ψ hΨ a
    apply fiberHom_ext
    refine cocartUniq (pfP_cocart a)
      ((fiberFun E.toMor s).obj (counP.obj a)).over (counQ.obj a).over (S.id s) _ _ ?_
      (Ψ.app a).over (Φ.hom.app a).over
    have h1 : Q.total.comp (Ψ.app a).mor (pfP a) = Q.total.comp (pfQ a) (pbCompToQ E x a) :=
      hΨ a (hP a) (hQ a) (pbCompToQ E x a) (pbCompToQ_comp E x a) (pbCompToQ_over E x a)
    exact h1.trans (φHomApp_comp a).symm

end OMA.P_mo_415320

theorem OMA.solution : type_of% @OMA.S_mo_415320.main :=
  ⟨OMA.P_mo_415320.part1_adjunction,
   OMA.P_mo_415320.part2_counit_exists_uniq,
   OMA.P_mo_415320.part3_equiv_counit⟩
