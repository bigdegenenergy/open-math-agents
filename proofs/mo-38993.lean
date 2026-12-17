import OMAStatements.S_mo_38993
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Card

open OMA.S_mo_38993

namespace OMA.P_mo_38993

open Classical

section Gen
variable {R : CRing}

instance acm (M : DGMod R) : AddCommMonoid M.Carrier where
  add := M.add
  zero := M.zero
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun x => (M.add_comm x M.zero).trans (M.zero_add x)
  add_comm := M.add_comm
  nsmul := fun n x => Nat.rec M.zero (fun _ y => M.add y x) n
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl

theorem addE (M : DGMod R) (x y : M.Carrier) : x + y = M.add x y := rfl
theorem zeroE (M : DGMod R) : (0 : M.Carrier) = M.zero := rfl

theorem add_zero' (M : DGMod R) (x : M.Carrier) : M.add x M.zero = x :=
  (M.add_comm x M.zero).trans (M.zero_add x)

theorem cancel_left (M : DGMod R) {a b c : M.Carrier} (h : M.add a b = M.add a c) : b = c := by
  have h2 : M.add (M.neg a) (M.add a b) = M.add (M.neg a) (M.add a c) := by rw [h]
  rwa [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg a) a, M.add_neg, M.zero_add,
    M.zero_add] at h2

theorem eq_zero_of_add_self (M : DGMod R) {a : M.Carrier} (h : M.add a a = a) : a = M.zero :=
  cancel_left M (h.trans (add_zero' M a).symm)

theorem neg_unique (M : DGMod R) {a b : M.Carrier} (h : M.add a b = M.zero) : b = M.neg a :=
  cancel_left M (h.trans (M.add_neg a).symm)

theorem am_zero {M N : DGMod R} (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) : f M.zero = N.zero := by
  have h := hf M.zero M.zero
  rw [M.zero_add] at h
  exact eq_zero_of_add_self N h.symm

theorem am_neg {M N : DGMod R} (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x : M.Carrier) : f (M.neg x) = N.neg (f x) := by
  apply neg_unique
  rw [← hf, M.add_neg, am_zero f hf]

theorem am_sum {M N : DGMod R} (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) {ι : Type} (s : Finset ι) (g : ι → M.Carrier) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]; exact am_zero f hf
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, addE, addE, hf, ih]

variable {D : DGCat R}

theorem comp_zero_left {X Y Z : D.Obj} (f : (D.Hom X Y).Carrier) :
    D.comp (D.Hom Y Z).zero f = (D.Hom X Z).zero :=
  am_zero (fun g => D.comp g f) (fun g1 g2 => D.comp_add_left g1 g2 f)
theorem comp_zero_right {X Y Z : D.Obj} (g : (D.Hom Y Z).Carrier) :
    D.comp g (D.Hom X Y).zero = (D.Hom X Z).zero :=
  am_zero (fun f => D.comp g f) (fun f1 f2 => D.comp_add_right g f1 f2)
theorem comp_neg_left {X Y Z : D.Obj} (g : (D.Hom Y Z).Carrier) (f : (D.Hom X Y).Carrier) :
    D.comp ((D.Hom Y Z).neg g) f = (D.Hom X Z).neg (D.comp g f) :=
  am_neg (fun g => D.comp g f) (fun g1 g2 => D.comp_add_left g1 g2 f) g
theorem comp_neg_right {X Y Z : D.Obj} (g : (D.Hom Y Z).Carrier) (f : (D.Hom X Y).Carrier) :
    D.comp g ((D.Hom X Y).neg f) = (D.Hom X Z).neg (D.comp g f) :=
  am_neg (fun f => D.comp g f) (fun f1 f2 => D.comp_add_right g f1 f2) f
theorem comp_sum_left {X Y Z : D.Obj} {ι : Type} (s : Finset ι) (g : ι → (D.Hom Y Z).Carrier)
    (f : (D.Hom X Y).Carrier) : D.comp (∑ i ∈ s, g i) f = ∑ i ∈ s, D.comp (g i) f :=
  am_sum (fun g => D.comp g f) (fun g1 g2 => D.comp_add_left g1 g2 f) s g
theorem comp_sum_right {X Y Z : D.Obj} {ι : Type} (s : Finset ι) (g : (D.Hom Y Z).Carrier)
    (f : ι → (D.Hom X Y).Carrier) : D.comp g (∑ i ∈ s, f i) = ∑ i ∈ s, D.comp g (f i) :=
  am_sum (fun f => D.comp g f) (fun f1 f2 => D.comp_add_right g f1 f2) s f

theorem d_zero (M : DGMod R) : M.d M.zero = M.zero := am_zero M.d M.d_add
theorem eps_zero (M : DGMod R) : M.eps M.zero = M.zero := am_zero M.eps M.eps_add
theorem smul_zero' (M : DGMod R) (a : R.Carrier) : M.smul a M.zero = M.zero :=
  am_zero (M.smul a) (M.smul_add a)
theorem d_sum (M : DGMod R) {ι : Type} (s : Finset ι) (g : ι → M.Carrier) :
    M.d (∑ i ∈ s, g i) = ∑ i ∈ s, M.d (g i) := am_sum M.d M.d_add s g
theorem eps_sum (M : DGMod R) {ι : Type} (s : Finset ι) (g : ι → M.Carrier) :
    M.eps (∑ i ∈ s, g i) = ∑ i ∈ s, M.eps (g i) := am_sum M.eps M.eps_add s g
theorem smul_sum (M : DGMod R) (a : R.Carrier) {ι : Type} (s : Finset ι) (g : ι → M.Carrier) :
    M.smul a (∑ i ∈ s, g i) = ∑ i ∈ s, M.smul a (g i) := am_sum (M.smul a) (M.smul_add a) s g

theorem comp_addL {X Y Z : D.Obj} (g1 g2 : (D.Hom Y Z).Carrier) (f : (D.Hom X Y).Carrier) :
    D.comp (g1 + g2) f = D.comp g1 f + D.comp g2 f := D.comp_add_left g1 g2 f
theorem comp_addR {X Y Z : D.Obj} (g : (D.Hom Y Z).Carrier) (f1 f2 : (D.Hom X Y).Carrier) :
    D.comp g (f1 + f2) = D.comp g f1 + D.comp g f2 := D.comp_add_right g f1 f2
theorem d_compP {X Y Z : D.Obj} (g : (D.Hom Y Z).Carrier) (f : (D.Hom X Y).Carrier) :
    (D.Hom X Z).d (D.comp g f) = D.comp ((D.Hom Y Z).d g) f + D.comp ((D.Hom Y Z).eps g) ((D.Hom X Y).d f) :=
  D.d_comp g f

variable {D2 : DGCat R}

theorem map_addP (Φ : DGFunctor D D2) {X Y : D.Obj} (f1 f2 : (D.Hom X Y).Carrier) :
    Φ.map (f1 + f2) = Φ.map f1 + Φ.map f2 := Φ.map_add f1 f2

theorem fmap_zero (Φ : DGFunctor D D2) {X Y : D.Obj} :
    Φ.map (D.Hom X Y).zero = (D2.Hom (Φ.obj X) (Φ.obj Y)).zero := am_zero Φ.map Φ.map_add
theorem fmap_neg (Φ : DGFunctor D D2) {X Y : D.Obj} (f : (D.Hom X Y).Carrier) :
    Φ.map ((D.Hom X Y).neg f) = (D2.Hom (Φ.obj X) (Φ.obj Y)).neg (Φ.map f) :=
  am_neg Φ.map Φ.map_add f
theorem fmap_sum (Φ : DGFunctor D D2) {X Y : D.Obj} {ι : Type} (s : Finset ι)
    (g : ι → (D.Hom X Y).Carrier) : Φ.map (∑ i ∈ s, g i) = ∑ i ∈ s, Φ.map (g i) :=
  am_sum Φ.map Φ.map_add s g

/-- codomain transport -/
def tC {X Y Y' : D.Obj} (h : Y = Y') (f : (D.Hom X Y).Carrier) : (D.Hom X Y').Carrier :=
  Eq.rec (motive := fun Z _ => (D.Hom X Z).Carrier) f h

theorem tD_tD {X X' X'' Y : D.Obj} (h1 : X = X') (h2 : X' = X'') (f : (D.Hom X Y).Carrier) :
    transportDom h2 (transportDom h1 f) = transportDom (h1.trans h2) f := by
  subst h1; subst h2; rfl
theorem comp_tD {X X' Y Z : D.Obj} (h : X = X') (g : (D.Hom Y Z).Carrier) (f : (D.Hom X Y).Carrier) :
    D.comp g (transportDom h f) = transportDom h (D.comp g f) := by subst h; rfl
theorem tD_comp_tC {X Y Y' Z : D.Obj} (h : Y = Y') (g : (D.Hom Y Z).Carrier) (f : (D.Hom X Y).Carrier) :
    D.comp (transportDom h g) (tC h f) = D.comp g f := by subst h; rfl
theorem tD_add {X X' Y : D.Obj} (h : X = X') (f g : (D.Hom X Y).Carrier) :
    transportDom h ((D.Hom X Y).add f g) = (D.Hom X' Y).add (transportDom h f) (transportDom h g) := by
  subst h; rfl
theorem tD_zero {X X' Y : D.Obj} (h : X = X') :
    transportDom h (D.Hom X Y).zero = (D.Hom X' Y).zero := by subst h; rfl
theorem tC_zero {X Y Y' : D.Obj} (h : Y = Y') :
    tC h (D.Hom X Y).zero = (D.Hom X Y').zero := by subst h; rfl
theorem tD_smul {X X' Y : D.Obj} (h : X = X') (a : R.Carrier) (f : (D.Hom X Y).Carrier) :
    transportDom h ((D.Hom X Y).smul a f) = (D.Hom X' Y).smul a (transportDom h f) := by subst h; rfl
theorem tD_d {X X' Y : D.Obj} (h : X = X') (f : (D.Hom X Y).Carrier) :
    transportDom h ((D.Hom X Y).d f) = (D.Hom X' Y).d (transportDom h f) := by subst h; rfl
theorem tD_eps {X X' Y : D.Obj} (h : X = X') (f : (D.Hom X Y).Carrier) :
    transportDom h ((D.Hom X Y).eps f) = (D.Hom X' Y).eps (transportDom h f) := by subst h; rfl
theorem map_tD (Φ : DGFunctor D D2) {X X' Y : D.Obj} (h : X = X') (f : (D.Hom X Y).Carrier) :
    Φ.map (transportDom h f) = transportDom (congrArg Φ.obj h) (Φ.map f) := by subst h; rfl
theorem map_of_eq {Φ Ψ : DGFunctor D D2} (h : Φ = Ψ) {X Y : D.Obj} (f : (D.Hom X Y).Carrier) :
    Ψ.map f = transportDom (congrArg (fun G => G.obj X) h)
      (tC (congrArg (fun G => G.obj Y) h) (Φ.map f)) := by subst h; rfl
theorem tD_id_tC {X X' W : D.Obj} (e : X = X') (h1 : X' = W) (h2 : X = W) :
    transportDom h1 (D.id X') = tC e (transportDom h2 (D.id X)) := by subst e; subst h1; rfl
theorem eqrecE {A : D.Obj} {T : Type} (L : T → D.Obj) {x x' : T} (e : x = x')
    (k : (D.Hom A (L x)).Carrier) :
    Eq.rec (motive := fun Z _ => (D.Hom A (L Z)).Carrier) k e = tC (congrArg L e) k := by
  subst e; rfl

theorem dgf_ext {Φ Ψ : DGFunctor D D2} (ho : Φ.obj = Ψ.obj)
    (hm : ∀ {X Y} (f : (D.Hom X Y).Carrier), HEq (Φ.map f) (Ψ.map f)) : Φ = Ψ := by
  obtain ⟨o1, m1, _, _, _, _, _, _⟩ := Φ
  obtain ⟨o2, m2, _, _, _, _, _, _⟩ := Ψ
  dsimp only at ho hm
  subst ho
  have : @m1 = @m2 := by
    funext X Y f; exact eq_of_heq (hm f)
  subst this; rfl

end Gen

section Groth
variable {R : CRing} {C : LocFinCat} (F : DGDiagram R C)

instance homFin (C : LocFinCat) (X Y : C.Obj) : Fintype (C.Hom X Y) :=
  Fintype.ofEquiv (Fin (C.homCard X Y))
    ⟨C.ofFin, C.toFin, fun i => C.toFin_ofFin i, fun f => C.ofFin_toFin f⟩

abbrev GO := Σ c : C.Obj, (F.obj c).Obj

abbrev HM (p q : GO F) (u : C.Hom p.1 q.1) : DGMod R := (F.obj q.1).Hom ((F.map u).obj p.2) q.2

def GH (p q : GO F) : DGMod R where
  Carrier := ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier
  zero := fun u => (HM F p q u).zero
  add := fun f g u => (HM F p q u).add (f u) (g u)
  neg := fun f u => (HM F p q u).neg (f u)
  smul := fun a f u => (HM F p q u).smul a (f u)
  d := fun f u => (HM F p q u).d (f u)
  eps := fun f u => (HM F p q u).eps (f u)
  add_assoc := fun _ _ _ => funext fun _ => DGMod.add_assoc _ _ _ _
  zero_add := fun _ => funext fun _ => DGMod.zero_add _ _
  add_neg := fun _ => funext fun _ => DGMod.add_neg _ _
  add_comm := fun _ _ => funext fun _ => DGMod.add_comm _ _ _
  one_smul := fun _ => funext fun _ => DGMod.one_smul _ _
  mul_smul := fun _ _ _ => funext fun _ => DGMod.mul_smul _ _ _ _
  smul_add := fun _ _ _ => funext fun _ => DGMod.smul_add _ _ _ _
  add_smul := fun _ _ _ => funext fun _ => DGMod.add_smul _ _ _ _
  d_add := fun _ _ => funext fun _ => DGMod.d_add _ _ _
  d_smul := fun _ _ => funext fun _ => DGMod.d_smul _ _ _
  d_d := fun _ => funext fun _ => DGMod.d_d _ _
  eps_add := fun _ _ => funext fun _ => DGMod.eps_add _ _ _
  eps_smul := fun _ _ => funext fun _ => DGMod.eps_smul _ _ _
  eps_eps := fun _ => funext fun _ => DGMod.eps_eps _ _
  eps_d := fun _ => funext fun _ => DGMod.eps_d _ _

theorem GH_apply_sum {p q : GO F} {ι : Type} (s : Finset ι) (g : ι → (GH F p q).Carrier)
    (w : C.Hom p.1 q.1) : (∑ i ∈ s, g i) w = ∑ i ∈ s, g i w :=
  am_sum (M := GH F p q) (N := HM F p q w) (fun φ => φ w) (fun _ _ => rfl) s g

theorem PE {c1 c2 c3 : C.Obj} (v : C.Hom c2 c3) (u : C.Hom c1 c2) (w : C.Hom c1 c3)
    (h : C.comp v u = w) (x : (F.obj c1).Obj) :
    (F.map v).obj ((F.map u).obj x) = (F.map w).obj x := by
  subst h; exact (congrArg (fun G => G.obj x) (F.map_comp v u)).symm

theorem PE3 {c1 c2 c3 c4 : C.Obj} (a : C.Hom c3 c4) (b : C.Hom c2 c3) (u : C.Hom c1 c2)
    (w : C.Hom c1 c4) (h : C.comp a (C.comp b u) = w) (x : (F.obj c1).Obj) :
    (F.map a).obj ((F.map b).obj ((F.map u).obj x)) = (F.map w).obj x := by
  subst h; rw [F.map_comp, F.map_comp]; rfl

theorem QE (c : C.Obj) (x : (F.obj c).Obj) : x = (F.map (C.id c)).obj x :=
  (congrArg (fun G => G.obj x) (F.map_id c)).symm

noncomputable def dl {c1 c2 c3 : C.Obj} (v : C.Hom c2 c3) (u : C.Hom c1 c2) (w : C.Hom c1 c3)
    {x : (F.obj c1).Obj} {z : (F.obj c3).Obj}
    (X : ((F.obj c3).Hom ((F.map v).obj ((F.map u).obj x)) z).Carrier) :
    ((F.obj c3).Hom ((F.map w).obj x) z).Carrier :=
  if h : C.comp v u = w then transportDom (PE F v u w h x) X else ((F.obj c3).Hom _ z).zero

noncomputable def dl3 {c1 c2 c3 c4 : C.Obj} (a : C.Hom c3 c4) (b : C.Hom c2 c3) (u : C.Hom c1 c2)
    (w : C.Hom c1 c4) {x : (F.obj c1).Obj} {z : (F.obj c4).Obj}
    (X : ((F.obj c4).Hom ((F.map a).obj ((F.map b).obj ((F.map u).obj x))) z).Carrier) :
    ((F.obj c4).Hom ((F.map w).obj x) z).Carrier :=
  if h : C.comp a (C.comp b u) = w then transportDom (PE3 F a b u w h x) X
  else ((F.obj c4).Hom _ z).zero

section dlLemmas
variable {c1 c2 c3 : C.Obj} (v : C.Hom c2 c3) (u : C.Hom c1 c2) (w : C.Hom c1 c3)
    {x : (F.obj c1).Obj} {z : (F.obj c3).Obj}

theorem dl_self (X : ((F.obj c3).Hom ((F.map v).obj ((F.map u).obj x)) z).Carrier) :
    dl F v u (C.comp v u) X = transportDom (PE F v u _ rfl x) X := dif_pos rfl
theorem dl_zero : dl F v u w (x := x) ((F.obj c3).Hom _ z).zero = ((F.obj c3).Hom _ z).zero := by
  unfold dl; split
  · exact tD_zero _
  · rfl
theorem dl_add (X Y : ((F.obj c3).Hom ((F.map v).obj ((F.map u).obj x)) z).Carrier) :
    dl F v u w ((F.obj c3).Hom _ z |>.add X Y) = ((F.obj c3).Hom _ z).add (dl F v u w X) (dl F v u w Y) := by
  unfold dl; split
  · exact tD_add _ _ _
  · exact ((DGMod.zero_add _ _)).symm
theorem dl_addP (X Y : ((F.obj c3).Hom ((F.map v).obj ((F.map u).obj x)) z).Carrier) :
    dl F v u w (X + Y) = dl F v u w X + dl F v u w Y := dl_add F v u w X Y
theorem dl_sum {ι : Type} (s : Finset ι)
    (g : ι → ((F.obj c3).Hom ((F.map v).obj ((F.map u).obj x)) z).Carrier) :
    dl F v u w (∑ i ∈ s, g i) = ∑ i ∈ s, dl F v u w (g i) :=
  am_sum (dl F v u w) (dl_add F v u w) s g
theorem dl_d (X : ((F.obj c3).Hom ((F.map v).obj ((F.map u).obj x)) z).Carrier) :
    dl F v u w ((F.obj c3).Hom _ z |>.d X) = ((F.obj c3).Hom _ z).d (dl F v u w X) := by
  unfold dl; split
  · exact tD_d _ _
  · exact (d_zero _).symm
theorem dl_eps (X : ((F.obj c3).Hom ((F.map v).obj ((F.map u).obj x)) z).Carrier) :
    dl F v u w ((F.obj c3).Hom _ z |>.eps X) = ((F.obj c3).Hom _ z).eps (dl F v u w X) := by
  unfold dl; split
  · exact tD_eps _ _
  · exact (eps_zero _).symm
theorem dl_smul (a : R.Carrier) (X : ((F.obj c3).Hom ((F.map v).obj ((F.map u).obj x)) z).Carrier) :
    dl F v u w ((F.obj c3).Hom _ z |>.smul a X) = ((F.obj c3).Hom _ z).smul a (dl F v u w X) := by
  unfold dl; split
  · exact tD_smul _ _ _
  · exact (smul_zero' _ _).symm
end dlLemmas

noncomputable def Gcomp {p q r : GO F} (g : ∀ v : C.Hom q.1 r.1, (HM F q r v).Carrier)
    (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) : ∀ w : C.Hom p.1 r.1, (HM F p r w).Carrier :=
  fun w => ∑ v : C.Hom q.1 r.1, ∑ u : C.Hom p.1 q.1,
    dl F v u w ((F.obj r.1).comp (g v) ((F.map v).map (f u)))

noncomputable def conc {p q : GO F} (u0 : C.Hom p.1 q.1) (k : (HM F p q u0).Carrier) :
    ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier :=
  fun u => if h : u0 = u then transportDom (congrArg (fun u => (F.map u).obj p.2) h) k
    else (HM F p q u).zero

theorem conc_self {p q : GO F} (u0 : C.Hom p.1 q.1) (k : (HM F p q u0).Carrier) :
    conc F u0 k u0 = k := by
  unfold conc; rw [dif_pos rfl]; rfl
theorem conc_ne {p q : GO F} {u0 u : C.Hom p.1 q.1} (h : u0 ≠ u) (k : (HM F p q u0).Carrier) :
    conc F u0 k u = (HM F p q u).zero := dif_neg h
theorem conc_eq {p q : GO F} {u0 u1 : C.Hom p.1 q.1} (h : u0 = u1) (k : (HM F p q u0).Carrier)
    (k' : (HM F p q u1).Carrier)
    (hk : k' = transportDom (congrArg (fun u => (F.map u).obj p.2) h) k) :
    conc F u0 k = conc F u1 k' := by
  subst h; subst hk; rfl

theorem conc_comp {p q r : GO F} (v0 : C.Hom q.1 r.1) (u0 : C.Hom p.1 q.1)
    (k : (HM F q r v0).Carrier) (m : (HM F p q u0).Carrier) :
    Gcomp F (conc F v0 k) (conc F u0 m) =
      conc F (C.comp v0 u0) (transportDom (PE F v0 u0 _ rfl p.2)
        ((F.obj r.1).comp k ((F.map v0).map m))) := by
  funext w
  unfold Gcomp
  rw [Finset.sum_eq_single v0, Finset.sum_eq_single u0, conc_self, conc_self]
  · unfold dl conc
    by_cases h : C.comp v0 u0 = w
    · subst h; rw [dif_pos rfl, dif_pos rfl, tD_tD]
    · rw [dif_neg h, dif_neg h]
  · intro b _ hb
    rw [conc_ne F (Ne.symm hb), fmap_zero, comp_zero_right, dl_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [conc_ne F (Ne.symm hb), comp_zero_left, dl_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def incl {c : C.Obj} {x y : (F.obj c).Obj} (f : ((F.obj c).Hom x y).Carrier) :
    ∀ u : C.Hom c c, (HM F ⟨c, x⟩ ⟨c, y⟩ u).Carrier :=
  conc F (p := ⟨c, x⟩) (q := ⟨c, y⟩) (C.id c) (transportDom (QE F c x) f)

noncomputable def Gid (p : GO F) : ∀ u : C.Hom p.1 p.1, (HM F p p u).Carrier := incl F ((F.obj p.1).id p.2)

theorem Fid_map {c : C.Obj} {x y : (F.obj c).Obj} (f : ((F.obj c).Hom x y).Carrier) :
    (F.map (C.id c)).map f = transportDom (QE F c x) (tC (QE F c y) f) :=
  map_of_eq (F.map_id c).symm f

theorem Fcomp_map {c1 c2 c3 : C.Obj} (v : C.Hom c2 c3) (u : C.Hom c1 c2) {x y : (F.obj c1).Obj}
    (f : ((F.obj c1).Hom x y).Carrier) :
    (F.map (C.comp v u)).map f = transportDom (PE F v u _ rfl x)
      (tC (PE F v u _ rfl y) ((F.map v).map ((F.map u).map f))) :=
  map_of_eq (F.map_comp v u).symm f

theorem G_id_comp {p q : GO F} (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) : Gcomp F (Gid F q) f = f := by
  funext w
  unfold Gcomp
  rw [Finset.sum_eq_single (C.id q.1)]
  · rw [Finset.sum_eq_single w]
    · unfold Gid incl
      rw [conc_self, Fid_map, comp_tD, tD_comp_tC, (F.obj q.1).id_comp]
      unfold dl
      rw [dif_pos (C.id_comp w), tD_tD]; rfl
    · intro b _ hb
      unfold dl
      rw [dif_neg (by rw [C.id_comp]; exact hb)]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero (fun u _ => ?_)
    unfold Gid incl
    rw [conc_ne F (Ne.symm hb), comp_zero_left, dl_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem G_comp_id {p q : GO F} (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) : Gcomp F f (Gid F p) = f := by
  funext w
  unfold Gcomp
  rw [Finset.sum_eq_single w]
  · rw [Finset.sum_eq_single (C.id p.1)]
    · unfold Gid incl
      rw [conc_self, map_tD, DGFunctor.map_id, comp_tD, (F.obj q.1).comp_id]
      unfold dl
      rw [dif_pos (C.comp_id w), tD_tD]; rfl
    · intro b _ hb
      unfold Gid incl
      rw [conc_ne F (Ne.symm hb), fmap_zero, comp_zero_right, dl_zero]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero (fun u _ => ?_)
    by_cases hu : C.id p.1 = u
    · subst hu
      unfold dl
      rw [dif_neg (by rw [C.comp_id]; exact hb)]; rfl
    · unfold Gid incl
      rw [conc_ne F hu, fmap_zero, comp_zero_right, dl_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem collapseL {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {M : Type}
    [AddCommMonoid M] (k : γ → δ → α) (T : β → γ → δ → M) :
    (∑ v : α, ∑ u : β, ∑ a : γ, ∑ b : δ, if k a b = v then T u a b else 0) =
      ∑ a, ∑ b, ∑ u, T u a b := by
  rw [Finset.sum_comm]
  have key : ∀ u, (∑ v : α, ∑ a : γ, ∑ b : δ, if k a b = v then T u a b else 0) =
      ∑ a, ∑ b, T u a b := by
    intro u
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_ite_eq]; simp
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]

theorem collapseR {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {M : Type}
    [AddCommMonoid M] (k : γ → δ → β) (T : α → γ → δ → M) :
    (∑ a : α, ∑ t : β, ∑ b : γ, ∑ u : δ, if k b u = t then T a b u else 0) =
      ∑ a, ∑ b, ∑ u, T a b u := by
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_ite_eq]; simp

theorem L1 {c1 c2 c3 c4 : C.Obj} (a : C.Hom c3 c4) (b : C.Hom c2 c3) (v : C.Hom c2 c4)
    (u : C.Hom c1 c2) (w : C.Hom c1 c4) {x : (F.obj c1).Obj} {y : (F.obj c2).Obj}
    {t : (F.obj c4).Obj}
    (K : ((F.obj c4).Hom ((F.map a).obj ((F.map b).obj y)) t).Carrier)
    (m : ((F.obj c2).Hom ((F.map u).obj x) y).Carrier) :
    dl F v u w ((F.obj c4).comp (dl F a b v K) ((F.map v).map m)) =
      if C.comp a b = v then dl3 F a b u w ((F.obj c4).comp K ((F.map a).map ((F.map b).map m)))
      else 0 := by
  by_cases hv : C.comp a b = v
  · subst hv
    rw [if_pos rfl, dl_self, Fcomp_map, comp_tD, tD_comp_tC]
    unfold dl dl3
    by_cases hw : C.comp (C.comp a b) u = w
    · rw [dif_pos hw, dif_pos (by rw [← C.comp_assoc]; exact hw), tD_tD]
    · rw [dif_neg hw, dif_neg (by rw [← C.comp_assoc]; exact hw)]
  · rw [if_neg hv]
    unfold dl
    rw [dif_neg hv, comp_zero_left]
    split
    · exact tD_zero _
    · rfl

theorem L2 {c1 c2 c3 c4 : C.Obj} (a : C.Hom c3 c4) (t : C.Hom c1 c3) (b : C.Hom c2 c3)
    (u : C.Hom c1 c2) (w : C.Hom c1 c4) {x : (F.obj c1).Obj}
    {z : (F.obj c3).Obj} {s : (F.obj c4).Obj}
    (H : ((F.obj c4).Hom ((F.map a).obj z) s).Carrier)
    (Y : ((F.obj c3).Hom ((F.map b).obj ((F.map u).obj x)) z).Carrier) :
    dl F a t w ((F.obj c4).comp H ((F.map a).map (dl F b u t Y))) =
      if C.comp b u = t then dl3 F a b u w ((F.obj c4).comp H ((F.map a).map Y)) else 0 := by
  by_cases ht : C.comp b u = t
  · subst ht
    rw [if_pos rfl, dl_self, map_tD, comp_tD]
    unfold dl dl3
    by_cases hw : C.comp a (C.comp b u) = w
    · rw [dif_pos hw, dif_pos hw, tD_tD]
    · rw [dif_neg hw, dif_neg hw]
  · rw [if_neg ht]
    unfold dl
    rw [dif_neg ht, fmap_zero, comp_zero_right]
    split
    · exact tD_zero _
    · rfl

theorem G_assoc {p q r s : GO F} (h : ∀ u : C.Hom r.1 s.1, (HM F r s u).Carrier)
    (g : ∀ u : C.Hom q.1 r.1, (HM F q r u).Carrier)
    (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) : Gcomp F (Gcomp F h g) f = Gcomp F h (Gcomp F g f) := by
  funext w
  unfold Gcomp
  simp only [comp_sum_left, comp_sum_right, fmap_sum, dl_sum, L1, L2]
  rw [collapseL, collapseR]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun u _ => ?_)))
  rw [DGFunctor.map_comp, (F.obj s.1).comp_assoc]

section GLin
variable {p q r : GO F}

theorem G_add_left (g1 g2 : ∀ v : C.Hom q.1 r.1, (HM F q r v).Carrier)
    (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    Gcomp F (fun v => (HM F q r v).add (g1 v) (g2 v)) f =
      fun w => (HM F p r w).add (Gcomp F g1 f w) (Gcomp F g2 f w) := by
  funext w
  unfold Gcomp
  simp only [← addE, comp_addL, dl_addP, Finset.sum_add_distrib]

theorem G_add_right (g : ∀ v : C.Hom q.1 r.1, (HM F q r v).Carrier)
    (f1 f2 : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    Gcomp F g (fun u => (HM F p q u).add (f1 u) (f2 u)) =
      fun w => (HM F p r w).add (Gcomp F g f1 w) (Gcomp F g f2 w) := by
  funext w
  unfold Gcomp
  simp only [← addE, map_addP, comp_addR, dl_addP, Finset.sum_add_distrib]

theorem G_smul_left (a : R.Carrier) (g : ∀ v : C.Hom q.1 r.1, (HM F q r v).Carrier)
    (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    Gcomp F (fun v => (HM F q r v).smul a (g v)) f =
      fun w => (HM F p r w).smul a (Gcomp F g f w) := by
  funext w
  unfold Gcomp
  simp only [DGCat.comp_smul_left, dl_smul, smul_sum]

theorem G_smul_right (a : R.Carrier) (g : ∀ v : C.Hom q.1 r.1, (HM F q r v).Carrier)
    (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    Gcomp F g (fun u => (HM F p q u).smul a (f u)) =
      fun w => (HM F p r w).smul a (Gcomp F g f w) := by
  funext w
  unfold Gcomp
  simp only [DGFunctor.map_smul, DGCat.comp_smul_right, dl_smul, smul_sum]

theorem G_d (g : ∀ v : C.Hom q.1 r.1, (HM F q r v).Carrier)
    (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    (fun w => (HM F p r w).d (Gcomp F g f w)) =
      fun w => (HM F p r w).add (Gcomp F (fun v => (HM F q r v).d (g v)) f w)
        (Gcomp F (fun v => (HM F q r v).eps (g v)) (fun u => (HM F p q u).d (f u)) w) := by
  funext w
  unfold Gcomp
  simp only [← addE, d_sum, ← dl_d, d_compP, ← DGFunctor.map_d, dl_addP, Finset.sum_add_distrib]

theorem G_eps (g : ∀ v : C.Hom q.1 r.1, (HM F q r v).Carrier)
    (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    (fun w => (HM F p r w).eps (Gcomp F g f w)) =
      Gcomp F (fun v => (HM F q r v).eps (g v)) (fun u => (HM F p q u).eps (f u)) := by
  funext w
  unfold Gcomp
  simp only [eps_sum, ← dl_eps, DGCat.eps_comp, ← DGFunctor.map_eps]

theorem conc_add (u0 : C.Hom p.1 q.1) (k1 k2 : (HM F p q u0).Carrier) :
    conc F u0 ((HM F p q u0).add k1 k2) = fun u => (HM F p q u).add (conc F u0 k1 u) (conc F u0 k2 u) := by
  funext u; unfold conc; split
  · exact tD_add _ _ _
  · exact (DGMod.zero_add _ _).symm
theorem conc_smul (u0 : C.Hom p.1 q.1) (a : R.Carrier) (k : (HM F p q u0).Carrier) :
    conc F u0 ((HM F p q u0).smul a k) = fun u => (HM F p q u).smul a (conc F u0 k u) := by
  funext u; unfold conc; split
  · exact tD_smul _ _ _
  · exact (smul_zero' _ _).symm
theorem conc_d (u0 : C.Hom p.1 q.1) (k : (HM F p q u0).Carrier) :
    conc F u0 ((HM F p q u0).d k) = fun u => (HM F p q u).d (conc F u0 k u) := by
  funext u; unfold conc; split
  · exact tD_d _ _
  · exact (d_zero _).symm
theorem conc_eps (u0 : C.Hom p.1 q.1) (k : (HM F p q u0).Carrier) :
    conc F u0 ((HM F p q u0).eps k) = fun u => (HM F p q u).eps (conc F u0 k u) := by
  funext u; unfold conc; split
  · exact tD_eps _ _
  · exact (eps_zero _).symm
theorem conc_zero (u0 : C.Hom p.1 q.1) :
    conc F u0 (HM F p q u0).zero = fun u => (HM F p q u).zero := by
  funext u; unfold conc; split
  · exact tD_zero _
  · rfl
theorem conc_eq' {u0 u1 : C.Hom p.1 q.1} (h : u0 = u1) (k : (HM F p q u0).Carrier) :
    conc F u0 k = conc F u1 (transportDom (congrArg (fun u => (F.map u).obj p.2) h) k) := by
  subst h; rfl

theorem Gid_d (p : GO F) : (fun u => (HM F p p u).d (Gid F p u)) = fun u => (HM F p p u).zero := by
  funext u; unfold Gid incl conc; split
  · rw [← tD_d, ← tD_d, DGCat.d_id, tD_zero, tD_zero]
  · exact d_zero _
theorem Gid_eps (p : GO F) : (fun u => (HM F p p u).eps (Gid F p u)) = Gid F p := by
  funext u; unfold Gid incl conc; split
  · rw [← tD_eps, ← tD_eps, DGCat.eps_id]
  · exact eps_zero _
end GLin

noncomputable def Gcat : DGCat R where
  Obj := GO F
  Hom := GH F
  id := Gid F
  comp := fun g f => Gcomp F g f
  id_comp := fun f => G_id_comp F f
  comp_id := fun f => G_comp_id F f
  comp_assoc := fun h g f => G_assoc F h g f
  comp_add_left := fun g1 g2 f => G_add_left F g1 g2 f
  comp_add_right := fun g f1 f2 => G_add_right F g f1 f2
  comp_smul_left := fun a g f => G_smul_left F a g f
  comp_smul_right := fun a g f => G_smul_right F a g f
  d_id := fun p => Gid_d F p
  eps_id := fun p => Gid_eps F p
  d_comp := fun g f => G_d F g f
  eps_comp := fun g f => G_eps F g f

theorem Gcat_comp {p q r : GO F} (g : ((Gcat F).Hom q r).Carrier) (f : ((Gcat F).Hom p q).Carrier) :
    (Gcat F).comp g f = Gcomp F g f := rfl

noncomputable def cnc {c c' : C.Obj} (u : C.Hom c c') (x : (F.obj c).Obj) :
    ∀ w : C.Hom c c', (HM F ⟨c, x⟩ ⟨c', (F.map u).obj x⟩ w).Carrier :=
  conc F (p := ⟨c, x⟩) (q := ⟨c', (F.map u).obj x⟩) u ((F.obj c').id _)

section inclL
variable {c : C.Obj} {x y z : (F.obj c).Obj}
theorem incl_add (f1 f2 : ((F.obj c).Hom x y).Carrier) :
    incl F ((F.obj c).Hom x y |>.add f1 f2) = fun u => (HM F ⟨c, x⟩ ⟨c, y⟩ u).add (incl F f1 u) (incl F f2 u) := by
  unfold incl; rw [tD_add, conc_add]
theorem incl_smul (a : R.Carrier) (f : ((F.obj c).Hom x y).Carrier) :
    incl F ((F.obj c).Hom x y |>.smul a f) = fun u => (HM F ⟨c, x⟩ ⟨c, y⟩ u).smul a (incl F f u) := by
  unfold incl; rw [tD_smul, conc_smul]
theorem incl_d (f : ((F.obj c).Hom x y).Carrier) :
    incl F ((F.obj c).Hom x y |>.d f) = fun u => (HM F ⟨c, x⟩ ⟨c, y⟩ u).d (incl F f u) := by
  unfold incl; rw [tD_d, conc_d]
theorem incl_eps (f : ((F.obj c).Hom x y).Carrier) :
    incl F ((F.obj c).Hom x y |>.eps f) = fun u => (HM F ⟨c, x⟩ ⟨c, y⟩ u).eps (incl F f u) := by
  unfold incl; rw [tD_eps, conc_eps]
theorem incl_comp (g : ((F.obj c).Hom y z).Carrier) (f : ((F.obj c).Hom x y).Carrier) :
    incl F ((F.obj c).comp g f) =
      Gcomp F (p := ⟨c, x⟩) (q := ⟨c, y⟩) (r := ⟨c, z⟩) (incl F g) (incl F f) := by
  unfold incl
  rw [conc_comp, conc_eq' F (p := ⟨c, x⟩) (q := ⟨c, z⟩) (C.id_comp (C.id c))]
  simp only [map_tD, Fid_map, comp_tD, tD_comp_tC, tD_tD]
end inclL

theorem cnc_d {c c' : C.Obj} (u : C.Hom c c') (x : (F.obj c).Obj) :
    (fun w => (HM F ⟨c, x⟩ ⟨c', (F.map u).obj x⟩ w).d (cnc F u x w)) = fun w => (HM F ⟨c, x⟩ ⟨c', (F.map u).obj x⟩ w).zero := by
  unfold cnc; rw [← conc_d, DGCat.d_id, conc_zero]
theorem cnc_eps {c c' : C.Obj} (u : C.Hom c c') (x : (F.obj c).Obj) :
    (fun w => (HM F ⟨c, x⟩ ⟨c', (F.map u).obj x⟩ w).eps (cnc F u x w)) = cnc F u x := by
  unfold cnc; rw [← conc_eps, DGCat.eps_id]

theorem cnc_incl_nat {c c' : C.Obj} (u : C.Hom c c') {x y : (F.obj c).Obj}
    (f : ((F.obj c).Hom x y).Carrier) :
    Gcomp F (p := ⟨c, x⟩) (q := ⟨c, y⟩) (r := ⟨c', (F.map u).obj y⟩) (cnc F u y) (incl F f) =
      Gcomp F (p := ⟨c, x⟩) (q := ⟨c', (F.map u).obj x⟩) (r := ⟨c', (F.map u).obj y⟩)
        (incl F ((F.map u).map f)) (cnc F u x) := by
  unfold cnc incl
  rw [conc_comp, conc_comp, conc_eq' F (p := ⟨c, x⟩) (q := ⟨c', (F.map u).obj y⟩) (C.comp_id u),
    conc_eq' F (p := ⟨c, x⟩) (q := ⟨c', (F.map u).obj y⟩) (C.id_comp u)]
  simp only [map_tD, DGCat.id_comp, DGFunctor.map_id, DGCat.comp_id, comp_tD, tD_tD]

theorem incl_cnc {c c' : C.Obj} (u : C.Hom c c') {x : (F.obj c).Obj} {y : (F.obj c').Obj}
    (k : ((F.obj c').Hom ((F.map u).obj x) y).Carrier) :
    Gcomp F (p := ⟨c, x⟩) (q := ⟨c', (F.map u).obj x⟩) (r := ⟨c', y⟩) (incl F k) (cnc F u x) =
      conc F (p := ⟨c, x⟩) (q := ⟨c', y⟩) u k := by
  unfold incl cnc
  rw [conc_comp, conc_eq' F (p := ⟨c, x⟩) (q := ⟨c', y⟩) (C.id_comp u)]
  simp only [DGFunctor.map_id, DGCat.comp_id, tD_tD]
  try rfl

theorem decomp {p q : GO F} (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    f = ∑ u : C.Hom p.1 q.1, (show (GH F p q).Carrier from conc F u (f u)) := by
  funext w
  rw [GH_apply_sum, Finset.sum_eq_single w]
  · exact (conc_self F w (f w)).symm
  · intro b _ hb; exact conc_ne F hb _
  · intro h; exact absurd (Finset.mem_univ _) h

section Cocone
variable {E : DGCat R}

noncomputable def legOf (Φ : DGFunctor (Gcat F) E) (c : C.Obj) : DGFunctor (F.obj c) E where
  obj := fun x => Φ.obj (⟨c, x⟩ : GO F)
  map := fun {x y} f => Φ.map (X := (⟨c, x⟩ : GO F)) (Y := (⟨c, y⟩ : GO F)) (incl F f)
  map_id := fun x => Φ.map_id (⟨c, x⟩ : GO F)
  map_comp := fun g f => (congrArg Φ.map (incl_comp F g f)).trans (Φ.map_comp _ _)
  map_add := fun f1 f2 => (congrArg Φ.map (incl_add F f1 f2)).trans (Φ.map_add _ _)
  map_smul := fun a f => (congrArg Φ.map (incl_smul F a f)).trans (Φ.map_smul _ _)
  map_d := fun f => (congrArg Φ.map (incl_d F f)).trans (Φ.map_d _)
  map_eps := fun f => (congrArg Φ.map (incl_eps F f)).trans (Φ.map_eps _)

theorem transId (Φ : DGFunctor (Gcat F) E) (c : C.Obj) (x x' : (F.obj c).Obj) (e : x = x') :
    Eq.rec (motive := fun Z _ => (E.Hom (Φ.obj (⟨c, x⟩ : GO F)) (Φ.obj (⟨c, Z⟩ : GO F))).Carrier)
      (E.id (Φ.obj (⟨c, x⟩ : GO F))) e =
    Φ.map (X := (⟨c, x⟩ : GO F)) (Y := (⟨c, x'⟩ : GO F)) (fun u => tC e (Gid F ⟨c, x⟩ u)) := by
  subst e; exact (Φ.map_id _).symm

theorem transComp' (Φ : DGFunctor (Gcat F) E) {c1 c2 c3 : C.Obj} (v : C.Hom c2 c3)
    (u : C.Hom c1 c2) (x : (F.obj c1).Obj) (y' : (F.obj c3).Obj)
    (e : (F.map v).obj ((F.map u).obj x) = y') :
    Eq.rec (motive := fun Z _ => (E.Hom (Φ.obj (⟨c1, x⟩ : GO F)) (Φ.obj (⟨c3, Z⟩ : GO F))).Carrier)
      (E.comp (Φ.map (X := (⟨c2, (F.map u).obj x⟩ : GO F))
          (Y := (⟨c3, (F.map v).obj ((F.map u).obj x)⟩ : GO F)) (cnc F v ((F.map u).obj x)))
        (Φ.map (X := (⟨c1, x⟩ : GO F)) (Y := (⟨c2, (F.map u).obj x⟩ : GO F)) (cnc F u x))) e =
    Φ.map (X := (⟨c1, x⟩ : GO F)) (Y := (⟨c3, y'⟩ : GO F)) (fun w => tC e
      (Gcomp F (p := ⟨c1, x⟩) (q := ⟨c2, (F.map u).obj x⟩)
        (r := ⟨c3, (F.map v).obj ((F.map u).obj x)⟩) (cnc F v ((F.map u).obj x)) (cnc F u x) w)) := by
  subst e; exact (Φ.map_comp _ _).symm

noncomputable def toCocone (Φ : DGFunctor (Gcat F) E) : LaxCocone F E where
  leg := legOf F Φ
  trans := fun {c c'} u x => Φ.map (X := (⟨c, x⟩ : GO F)) (Y := (⟨c', (F.map u).obj x⟩ : GO F)) (cnc F u x)
  trans_closed_even := fun u x =>
    ⟨(Φ.map_d _).symm.trans ((congrArg Φ.map (cnc_d F u x)).trans (fmap_zero Φ)),
     (Φ.map_eps _).symm.trans (congrArg Φ.map (cnc_eps F u x))⟩
  trans_nat := fun u x y f =>
    (Φ.map_comp _ _).symm.trans ((congrArg Φ.map (cnc_incl_nat F u f)).trans (Φ.map_comp _ _))
  trans_id := fun c x => by
    refine Eq.trans ?_ (transId F Φ c x _ _).symm
    refine congrArg Φ.map ?_
    funext u
    unfold cnc Gid incl conc
    by_cases h : C.id c = u
    · subst h; rw [dif_pos rfl, dif_pos rfl, tD_tD]; exact tD_id_tC _ _ _
    · rw [dif_neg h, dif_neg h]; exact (tC_zero _).symm
  trans_comp := fun {c1 c2 c3} v u x => by
    refine Eq.trans ?_ (transComp' F Φ v u x _ _).symm
    refine congrArg Φ.map ?_
    funext w
    unfold cnc
    rw [conc_comp]
    unfold conc
    by_cases h : C.comp v u = w
    · subst h
      rw [dif_pos rfl, dif_pos rfl, DGFunctor.map_id, DGCat.id_comp, tD_tD]
      exact tD_id_tC _ _ _
    · rw [dif_neg h, dif_neg h]; exact (tC_zero _).symm

noncomputable def fcmap (κ : LaxCocone F E) {p q : GO F}
    (φ : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    (E.Hom ((κ.leg p.1).obj p.2) ((κ.leg q.1).obj q.2)).Carrier :=
  ∑ u : C.Hom p.1 q.1, E.comp ((κ.leg q.1).map (φ u)) (κ.trans u p.2)

theorem trans_id_tC (κ : LaxCocone F E) (c : C.Obj) (x : (F.obj c).Obj) :
    κ.trans (C.id c) x = tC (congrArg (κ.leg c).obj (QE F c x)) (E.id _) :=
  (κ.trans_id c x).trans (eqrecE (D := E) (κ.leg c).obj (QE F c x) _)

theorem trans_comp_tC (κ : LaxCocone F E) {c1 c2 c3 : C.Obj} (v : C.Hom c2 c3) (u : C.Hom c1 c2)
    (x : (F.obj c1).Obj) :
    κ.trans (C.comp v u) x = tC (congrArg (κ.leg c3).obj (PE F v u _ rfl x))
      (E.comp (κ.trans v ((F.map u).obj x)) (κ.trans u x)) :=
  (κ.trans_comp v u x).trans (eqrecE (D := E) (κ.leg c3).obj (PE F v u _ rfl x) _)

theorem leg_tD_trans_id (κ : LaxCocone F E) (c : C.Obj) {x y : (F.obj c).Obj}
    (k : ((F.obj c).Hom x y).Carrier) :
    E.comp ((κ.leg c).map (transportDom (QE F c x) k)) (κ.trans (C.id c) x) = (κ.leg c).map k := by
  rw [map_tD, trans_id_tC, tD_comp_tC, DGCat.comp_id]

theorem fc_id (κ : LaxCocone F E) (p : GO F) : fcmap F κ (p := p) (q := p) (Gid F p) = E.id _ := by
  unfold fcmap
  rw [Finset.sum_eq_single (C.id p.1)]
  · unfold Gid incl; rw [conc_self, leg_tD_trans_id, DGFunctor.map_id]
  · intro b _ hb; unfold Gid incl
    rw [conc_ne F (Ne.symm hb), fmap_zero, comp_zero_left]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem L3 (κ : LaxCocone F E) {c1 c2 c3 : C.Obj} (v : C.Hom c2 c3) (u : C.Hom c1 c2)
    (w : C.Hom c1 c3) {x : (F.obj c1).Obj} {z : (F.obj c3).Obj}
    (M : ((F.obj c3).Hom ((F.map v).obj ((F.map u).obj x)) z).Carrier) :
    E.comp ((κ.leg c3).map (dl F v u w M)) (κ.trans w x) =
      if C.comp v u = w then
        E.comp ((κ.leg c3).map M) (E.comp (κ.trans v ((F.map u).obj x)) (κ.trans u x))
      else 0 := by
  by_cases h : C.comp v u = w
  · subst h
    rw [if_pos rfl, dl_self, map_tD, trans_comp_tC, tD_comp_tC]
  · rw [if_neg h]; unfold dl
    rw [dif_neg h, fmap_zero, comp_zero_left]; rfl

theorem collapse3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {M : Type}
    [AddCommMonoid M] (k : β → γ → α) (T : β → γ → M) :
    (∑ w : α, ∑ v : β, ∑ u : γ, if k v u = w then T v u else 0) = ∑ v, ∑ u, T v u := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_ite_eq]; simp

theorem trans_nat' (κ : LaxCocone F E) {c c' : C.Obj} (u : C.Hom c c') {x y : (F.obj c).Obj}
    (f : ((F.obj c).Hom x y).Carrier) {W : E.Obj} (X : (E.Hom W ((κ.leg c).obj x)).Carrier) :
    E.comp (κ.trans u y) (E.comp ((κ.leg c).map f) X) =
      E.comp ((κ.leg c').map ((F.map u).map f)) (E.comp (κ.trans u x) X) := by
  rw [← E.comp_assoc, κ.trans_nat, E.comp_assoc]

theorem fc_comp (κ : LaxCocone F E) {p q r : GO F} (g : ∀ v : C.Hom q.1 r.1, (HM F q r v).Carrier)
    (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    fcmap F κ (p := p) (q := r) (Gcomp F (p := p) (q := q) (r := r) g f) =
      E.comp (fcmap F κ (p := q) (q := r) g) (fcmap F κ (p := p) (q := q) f) := by
  unfold fcmap Gcomp
  simp only [fmap_sum, comp_sum_left, comp_sum_right, L3]
  rw [collapse3 (M := (E.Hom ((κ.leg p.1).obj p.2) ((κ.leg r.1).obj r.2)).Carrier), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  simp only [DGFunctor.map_comp, DGCat.comp_assoc]
  rw [trans_nat']

theorem fc_add (κ : LaxCocone F E) {p q : GO F} (f1 f2 : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    fcmap F κ (fun u => (HM F p q u).add (f1 u) (f2 u)) =
      (E.Hom _ _).add (fcmap F κ f1) (fcmap F κ f2) := by
  unfold fcmap
  simp only [← addE, map_addP, comp_addL, Finset.sum_add_distrib]

theorem fc_smul (κ : LaxCocone F E) {p q : GO F} (a : R.Carrier)
    (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    fcmap F κ (fun u => (HM F p q u).smul a (f u)) = (E.Hom _ _).smul a (fcmap F κ f) := by
  unfold fcmap
  simp only [DGFunctor.map_smul, DGCat.comp_smul_left, smul_sum]

theorem fc_d (κ : LaxCocone F E) {p q : GO F} (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    fcmap F κ (fun u => (HM F p q u).d (f u)) = (E.Hom _ _).d (fcmap F κ f) := by
  have h1 : ∀ {c c'} (u : C.Hom c c') (x : (F.obj c).Obj),
      (E.Hom _ _).d (κ.trans u x) = (E.Hom _ _).zero := fun u x => (κ.trans_closed_even u x).1
  unfold fcmap
  simp only [d_sum, DGCat.d_comp, h1, comp_zero_right, add_zero', DGFunctor.map_d]

theorem fc_eps (κ : LaxCocone F E) {p q : GO F} (f : ∀ u : C.Hom p.1 q.1, (HM F p q u).Carrier) :
    fcmap F κ (fun u => (HM F p q u).eps (f u)) = (E.Hom _ _).eps (fcmap F κ f) := by
  have h2 : ∀ {c c'} (u : C.Hom c c') (x : (F.obj c).Obj),
      (E.Hom _ _).eps (κ.trans u x) = κ.trans u x := fun u x => (κ.trans_closed_even u x).2
  unfold fcmap
  simp only [eps_sum, DGCat.eps_comp, h2, DGFunctor.map_eps]

noncomputable def fromCocone (κ : LaxCocone F E) : DGFunctor (Gcat F) E where
  obj := fun p => (κ.leg p.1).obj p.2
  map := fun φ => fcmap F κ φ
  map_id := fun p => fc_id F κ p
  map_comp := fun g f => fc_comp F κ g f
  map_add := fun f1 f2 => fc_add F κ f1 f2
  map_smul := fun a f => fc_smul F κ a f
  map_d := fun f => fc_d F κ f
  map_eps := fun f => fc_eps F κ f

theorem cocone_ext {κ1 κ2 : LaxCocone F E} (hl : ∀ c, κ1.leg c = κ2.leg c)
    (ht : ∀ {c c'} (u : C.Hom c c') x, HEq (κ1.trans u x) (κ2.trans u x)) : κ1 = κ2 := by
  obtain ⟨l1, t1, _, _, _, _⟩ := κ1
  obtain ⟨l2, t2, _, _, _, _⟩ := κ2
  have hl' : l1 = l2 := funext hl
  subst hl'
  have : @t1 = @t2 := by
    funext c c' u x; exact eq_of_heq (ht u x)
  subst this; rfl

theorem rt1 (Φ : DGFunctor (Gcat F) E) : fromCocone F (toCocone F Φ) = Φ := by
  refine dgf_ext rfl (fun {X Y} f => heq_of_eq ?_)
  show fcmap F (toCocone F Φ) (p := X) (q := Y) f = Φ.map f
  have h1 : fcmap F (toCocone F Φ) (p := X) (q := Y) f =
      ∑ u : C.Hom X.1 Y.1, Φ.map (X := X) (Y := Y) (show (GH F X Y).Carrier from conc F u (f u)) :=
    Finset.sum_congr rfl (fun u _ =>
      (Φ.map_comp _ _).symm.trans (congrArg Φ.map (incl_cnc F u (f u))))
  rw [h1]
  exact (fmap_sum Φ _ _).symm.trans (congrArg Φ.map (decomp F (p := X) (q := Y) f).symm)

theorem fc_incl (κ : LaxCocone F E) {c : C.Obj} {x y : (F.obj c).Obj}
    (f : ((F.obj c).Hom x y).Carrier) :
    fcmap F κ (p := ⟨c, x⟩) (q := ⟨c, y⟩) (incl F f) = (κ.leg c).map f := by
  unfold fcmap incl
  rw [Finset.sum_eq_single (C.id c), conc_self]
  · exact leg_tD_trans_id F κ c f
  · intro b _ hb
    rw [conc_ne F (Ne.symm hb), fmap_zero, comp_zero_left]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fc_cnc (κ : LaxCocone F E) {c c' : C.Obj} (u : C.Hom c c') (x : (F.obj c).Obj) :
    fcmap F κ (p := ⟨c, x⟩) (q := ⟨c', (F.map u).obj x⟩) (cnc F u x) = κ.trans u x := by
  unfold fcmap cnc
  rw [Finset.sum_eq_single u, conc_self, DGFunctor.map_id, DGCat.id_comp]
  · intro b _ hb
    rw [conc_ne F (Ne.symm hb), fmap_zero, comp_zero_left]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rt2 (κ : LaxCocone F E) : toCocone F (fromCocone F κ) = κ := by
  refine cocone_ext F (fun c => ?_) (fun u x => heq_of_eq (fc_cnc F κ u x))
  exact dgf_ext rfl (fun f => heq_of_eq (fc_incl F κ f))

end Cocone

theorem part1 : ∃ G : DGCat R,
    G.Obj = (Σ c : C.Obj, (F.obj c).Obj) ∧
    (∀ E : DGCat R,
      ∃ (toCocone : DGFunctor G E → LaxCocone F E)
        (fromCocone : LaxCocone F E → DGFunctor G E),
        (∀ Φ, fromCocone (toCocone Φ) = Φ) ∧
        (∀ κ, toCocone (fromCocone κ) = κ)) :=
  ⟨Gcat F, rfl, fun _ => ⟨toCocone F, fromCocone F, rt1 F, rt2 F⟩⟩

end Groth

section Cart
variable {R : CRing} {C : LocFinCat} (F : DGDiagram R C)

def Compat (s t : CartSection F) (φ : ∀ c, ((F.obj c).Hom (s.sec c) (t.sec c)).Carrier) : Prop :=
  ∀ {c c'} (u : C.Hom c c'),
    (F.obj c').comp (t.coh u) ((F.map u).map (φ c)) = (F.obj c').comp (φ c') (s.coh u)

theorem compat_d {s t : CartSection F} (φ : ∀ c, ((F.obj c).Hom (s.sec c) (t.sec c)).Carrier)
    (hφ : Compat F s t φ) : Compat F s t (fun c => ((F.obj c).Hom _ _).d (φ c)) := by
  intro c c' u
  have h := congrArg ((F.obj c').Hom _ _).d (hφ u)
  rw [DGCat.d_comp, DGCat.d_comp, (t.coh_iso u).1.1, (t.coh_iso u).1.2, (s.coh_iso u).1.1,
    comp_zero_left, comp_zero_right, DGMod.zero_add, add_zero', ← DGFunctor.map_d] at h
  exact h

theorem compat_eps {s t : CartSection F} (φ : ∀ c, ((F.obj c).Hom (s.sec c) (t.sec c)).Carrier)
    (hφ : Compat F s t φ) : Compat F s t (fun c => ((F.obj c).Hom _ _).eps (φ c)) := by
  intro c c' u
  have h := congrArg ((F.obj c').Hom _ _).eps (hφ u)
  rw [DGCat.eps_comp, DGCat.eps_comp, (t.coh_iso u).1.2, (s.coh_iso u).1.2,
    ← DGFunctor.map_eps] at h
  exact h

def LH (s t : CartSection F) : DGMod R where
  Carrier := {φ : ∀ c, ((F.obj c).Hom (s.sec c) (t.sec c)).Carrier // Compat F s t φ}
  zero := ⟨fun c => ((F.obj c).Hom _ _).zero, fun u => by
    rw [fmap_zero, comp_zero_right, comp_zero_left]⟩
  add := fun φ ψ => ⟨fun c => ((F.obj c).Hom _ _).add (φ.1 c) (ψ.1 c), fun u => by
    rw [DGFunctor.map_add, DGCat.comp_add_right, DGCat.comp_add_left, φ.2 u, ψ.2 u]⟩
  neg := fun φ => ⟨fun c => ((F.obj c).Hom _ _).neg (φ.1 c), fun u => by
    rw [fmap_neg, comp_neg_right, comp_neg_left, φ.2 u]⟩
  smul := fun a φ => ⟨fun c => ((F.obj c).Hom _ _).smul a (φ.1 c), fun u => by
    rw [DGFunctor.map_smul, DGCat.comp_smul_right, DGCat.comp_smul_left, φ.2 u]⟩
  d := fun φ => ⟨fun c => ((F.obj c).Hom _ _).d (φ.1 c), compat_d F φ.1 φ.2⟩
  eps := fun φ => ⟨fun c => ((F.obj c).Hom _ _).eps (φ.1 c), compat_eps F φ.1 φ.2⟩
  add_assoc := fun _ _ _ => Subtype.ext (funext fun _ => DGMod.add_assoc _ _ _ _)
  zero_add := fun _ => Subtype.ext (funext fun _ => DGMod.zero_add _ _)
  add_neg := fun _ => Subtype.ext (funext fun _ => DGMod.add_neg _ _)
  add_comm := fun _ _ => Subtype.ext (funext fun _ => DGMod.add_comm _ _ _)
  one_smul := fun _ => Subtype.ext (funext fun _ => DGMod.one_smul _ _)
  mul_smul := fun _ _ _ => Subtype.ext (funext fun _ => DGMod.mul_smul _ _ _ _)
  smul_add := fun _ _ _ => Subtype.ext (funext fun _ => DGMod.smul_add _ _ _ _)
  add_smul := fun _ _ _ => Subtype.ext (funext fun _ => DGMod.add_smul _ _ _ _)
  d_add := fun _ _ => Subtype.ext (funext fun _ => DGMod.d_add _ _ _)
  d_smul := fun _ _ => Subtype.ext (funext fun _ => DGMod.d_smul _ _ _)
  d_d := fun _ => Subtype.ext (funext fun _ => DGMod.d_d _ _)
  eps_add := fun _ _ => Subtype.ext (funext fun _ => DGMod.eps_add _ _ _)
  eps_smul := fun _ _ => Subtype.ext (funext fun _ => DGMod.eps_smul _ _ _)
  eps_eps := fun _ => Subtype.ext (funext fun _ => DGMod.eps_eps _ _)
  eps_d := fun _ => Subtype.ext (funext fun _ => DGMod.eps_d _ _)

def Lid (s : CartSection F) : (LH F s s).Carrier :=
  ⟨fun c => (F.obj c).id (s.sec c), fun u => by
    rw [DGFunctor.map_id, DGCat.comp_id, DGCat.id_comp]⟩

def Lcomp {s t r : CartSection F} (ψ : (LH F t r).Carrier) (φ : (LH F s t).Carrier) :
    (LH F s r).Carrier :=
  ⟨fun c => (F.obj c).comp (ψ.1 c) (φ.1 c), fun {c c'} u => by
    rw [DGFunctor.map_comp, ← DGCat.comp_assoc, ψ.2 u, DGCat.comp_assoc, φ.2 u,
      ← DGCat.comp_assoc]⟩

def Lcat : DGCat R where
  Obj := CartSection F
  Hom := LH F
  id := Lid F
  comp := fun ψ φ => Lcomp F ψ φ
  id_comp := fun _ => Subtype.ext (funext fun _ => DGCat.id_comp _ _)
  comp_id := fun _ => Subtype.ext (funext fun _ => DGCat.comp_id _ _)
  comp_assoc := fun _ _ _ => Subtype.ext (funext fun _ => DGCat.comp_assoc _ _ _ _)
  comp_add_left := fun _ _ _ => Subtype.ext (funext fun _ => DGCat.comp_add_left _ _ _ _)
  comp_add_right := fun _ _ _ => Subtype.ext (funext fun _ => DGCat.comp_add_right _ _ _ _)
  comp_smul_left := fun _ _ _ => Subtype.ext (funext fun _ => DGCat.comp_smul_left _ _ _ _)
  comp_smul_right := fun _ _ _ => Subtype.ext (funext fun _ => DGCat.comp_smul_right _ _ _ _)
  d_id := fun _ => Subtype.ext (funext fun _ => DGCat.d_id _ _)
  eps_id := fun _ => Subtype.ext (funext fun _ => DGCat.eps_id _ _)
  d_comp := fun _ _ => Subtype.ext (funext fun _ => DGCat.d_comp _ _ _)
  eps_comp := fun _ _ => Subtype.ext (funext fun _ => DGCat.eps_comp _ _ _)

variable {A : DGCat R}

def toCone (Ψ : DGFunctor A (Lcat F)) : PseudoCone A F where
  leg := fun c =>
    { obj := fun a => (Ψ.obj a).sec c
      map := fun f => (Ψ.map f).1 c
      map_id := fun a => congrArg (fun φ : (LH F (Ψ.obj a) (Ψ.obj a)).Carrier => φ.1 c) (Ψ.map_id a)
      map_comp := fun g f => congrArg (fun φ : (LH F _ _).Carrier => φ.1 c) (Ψ.map_comp g f)
      map_add := fun f1 f2 => congrArg (fun φ : (LH F _ _).Carrier => φ.1 c) (Ψ.map_add f1 f2)
      map_smul := fun a f => congrArg (fun φ : (LH F _ _).Carrier => φ.1 c) (Ψ.map_smul a f)
      map_d := fun f => congrArg (fun φ : (LH F _ _).Carrier => φ.1 c) (Ψ.map_d f)
      map_eps := fun f => congrArg (fun φ : (LH F _ _).Carrier => φ.1 c) (Ψ.map_eps f) }
  coh := fun u a => (Ψ.obj a).coh u
  coh_iso := fun u a => (Ψ.obj a).coh_iso u
  coh_nat := fun u _ _ f => (Ψ.map f).2 u
  coh_id := fun c a => (Ψ.obj a).coh_id c
  coh_comp := fun v u a => (Ψ.obj a).coh_comp v u

def fromCone (γ : PseudoCone A F) : DGFunctor A (Lcat F) where
  obj := fun a =>
    { sec := fun c => (γ.leg c).obj a
      coh := fun u => γ.coh u a
      coh_iso := fun u => γ.coh_iso u a
      coh_id := fun c => γ.coh_id c a
      coh_comp := fun v u => γ.coh_comp v u a }
  map := fun f => ⟨fun c => (γ.leg c).map f, fun u => γ.coh_nat u f⟩
  map_id := fun a => Subtype.ext (funext fun c => (γ.leg c).map_id a)
  map_comp := fun g f => Subtype.ext (funext fun c => (γ.leg c).map_comp g f)
  map_add := fun f1 f2 => Subtype.ext (funext fun c => (γ.leg c).map_add f1 f2)
  map_smul := fun a f => Subtype.ext (funext fun c => (γ.leg c).map_smul a f)
  map_d := fun f => Subtype.ext (funext fun c => (γ.leg c).map_d f)
  map_eps := fun f => Subtype.ext (funext fun c => (γ.leg c).map_eps f)

theorem part3 : ∃ L : DGCat R,
    L.Obj = CartSection F ∧
    (∀ A : DGCat R,
      ∃ (toCone : DGFunctor A L → PseudoCone A F)
        (fromCone : PseudoCone A F → DGFunctor A L),
        (∀ Ψ, fromCone (toCone Ψ) = Ψ) ∧
        (∀ γ, toCone (fromCone γ) = γ)) :=
  ⟨Lcat F, rfl, fun _ => ⟨toCone F, fromCone F, fun _ => rfl, fun _ => rfl⟩⟩

end Cart

section Part2
variable {R : CRing}

def postHom (D : DGCat R) {X Y : D.Obj} (f : (D.Hom X Y).Carrier) (hf : IsClosedEven D f) (z : D.Obj) :
    DGModHom (D.Hom z X) (D.Hom z Y) where
  fn := fun h => D.comp f h
  fn_add := fun h1 h2 => D.comp_add_right f h1 h2
  fn_smul := fun a h => D.comp_smul_right a f h
  fn_d := fun h => by
    rw [D.d_comp, hf.1, comp_zero_left, DGMod.zero_add, hf.2]
  fn_eps := fun h => by rw [D.eps_comp, hf.2]

theorem part2 {C : LocFinCat} (F : DGDiagram R C)
    {c c' : C.Obj} (u : C.Hom c c') (x : (F.obj c).Obj) (y : (F.obj c').Obj)
    (f : ((F.obj c').Hom ((F.map u).obj x) y).Carrier) :
    IsDGCartesian F u x y f ↔ IsClosedEvenIso (F.obj c') f := by
  constructor
  · rintro ⟨hce, hiso⟩
    obtain ⟨iso, hfn⟩ := hiso y
    obtain ⟨iso2, hfn2⟩ := hiso ((F.map u).obj x)
    refine ⟨hce, iso.invHom.fn ((F.obj c').id y), ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← iso.invHom.fn_d, DGCat.d_id]
      exact am_zero iso.invHom.fn iso.invHom.fn_add
    · rw [← iso.invHom.fn_eps, DGCat.eps_id]
    · have e1 : (F.obj c').comp f (iso.invHom.fn ((F.obj c').id y)) = (F.obj c').id y := by
        rw [← hfn]; exact iso.right_inv _
      have e2 : iso2.toHom.fn ((F.obj c').comp (iso.invHom.fn ((F.obj c').id y)) f) =
          iso2.toHom.fn ((F.obj c').id _) := by
        rw [hfn2, hfn2, ← DGCat.comp_assoc, e1, DGCat.id_comp, DGCat.comp_id]
      have e3 := congrArg iso2.invHom.fn e2
      rwa [iso2.left_inv, iso2.left_inv] at e3
    · rw [← hfn]; exact iso.right_inv _
  · rintro ⟨hce, g, hg, hgf, hfg⟩
    refine ⟨hce, fun z => ⟨⟨postHom _ f hce z, postHom _ g hg z, fun h => ?_, fun h => ?_⟩, fun h => rfl⟩⟩
    · show (F.obj c').comp g ((F.obj c').comp f h) = h
      rw [← DGCat.comp_assoc, hgf, DGCat.id_comp]
    · show (F.obj c').comp f ((F.obj c').comp g h) = h
      rw [← DGCat.comp_assoc, hfg, DGCat.id_comp]

end Part2

section Part4
variable (R : CRing) (C : LocFinCat)

noncomputable def RCcat : DGCat R where
  Obj := C.Obj
  Hom := fun X Y => (Gcat (constUnitDiagram R C)).Hom ⟨X, PUnit.unit⟩ ⟨Y, PUnit.unit⟩
  id := fun X => (Gcat (constUnitDiagram R C)).id ⟨X, PUnit.unit⟩
  comp := fun g f => (Gcat (constUnitDiagram R C)).comp g f
  id_comp := fun f => (Gcat (constUnitDiagram R C)).id_comp f
  comp_id := fun f => (Gcat (constUnitDiagram R C)).comp_id f
  comp_assoc := fun h g f => (Gcat (constUnitDiagram R C)).comp_assoc h g f
  comp_add_left := fun g1 g2 f => (Gcat (constUnitDiagram R C)).comp_add_left g1 g2 f
  comp_add_right := fun g f1 f2 => (Gcat (constUnitDiagram R C)).comp_add_right g f1 f2
  comp_smul_left := fun a g f => (Gcat (constUnitDiagram R C)).comp_smul_left a g f
  comp_smul_right := fun a g f => (Gcat (constUnitDiagram R C)).comp_smul_right a g f
  d_id := fun X => (Gcat (constUnitDiagram R C)).d_id ⟨X, PUnit.unit⟩
  eps_id := fun X => (Gcat (constUnitDiagram R C)).eps_id ⟨X, PUnit.unit⟩
  d_comp := fun g f => (Gcat (constUnitDiagram R C)).d_comp g f
  eps_comp := fun g f => (Gcat (constUnitDiagram R C)).eps_comp g f

noncomputable def isoTo : DGFunctor (Gcat (constUnitDiagram R C)) (RCcat R C) where
  obj := fun p => p.1
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_d := fun _ => rfl
  map_eps := fun _ => rfl

noncomputable def isoInv : DGFunctor (RCcat R C) (Gcat (constUnitDiagram R C)) where
  obj := fun X => ⟨X, PUnit.unit⟩
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_d := fun _ => rfl
  map_eps := fun _ => rfl

theorem part4 : ∃ (RC : DGCat R) (G : DGCat R),
        RC.Obj = C.Obj ∧
        (∀ (X Y : RC.Obj) (f : (RC.Hom X Y).Carrier),
          (RC.Hom X Y).d f = (RC.Hom X Y).zero ∧ (RC.Hom X Y).eps f = f) ∧
        G.Obj = (Σ c : C.Obj, ((constUnitDiagram R C).obj c).Obj) ∧
        (∀ E : DGCat R,
          ∃ (toCocone : DGFunctor G E → LaxCocone (constUnitDiagram R C) E)
            (fromCocone : LaxCocone (constUnitDiagram R C) E → DGFunctor G E),
            (∀ Φ, fromCocone (toCocone Φ) = Φ) ∧
            (∀ κ, toCocone (fromCocone κ) = κ)) ∧
        Nonempty (DGCatIso G RC) :=
  ⟨RCcat R C, Gcat (constUnitDiagram R C), rfl, fun _ _ _ => ⟨rfl, rfl⟩, rfl,
    fun _ => ⟨toCocone _, fromCocone _, rt1 _, rt2 _⟩,
    ⟨⟨isoTo R C, isoInv R C, rfl, rfl⟩⟩⟩

end Part4

end OMA.P_mo_38993

theorem OMA.solution : type_of% @OMA.S_mo_38993.main :=
  ⟨fun _ _ F => OMA.P_mo_38993.part1 F,
   fun _ _ F _ _ u x y f => OMA.P_mo_38993.part2 F u x y f,
   fun _ _ F => OMA.P_mo_38993.part3 F,
   fun R C => OMA.P_mo_38993.part4 R C⟩
