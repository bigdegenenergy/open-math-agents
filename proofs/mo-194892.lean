import OMAStatements.S_mo_194892
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_194892
namespace OMA.P_mo_194892

universe u
variable {C : SSchemeCat.{u}}

@[simp] theorem base_comp {T X : C.Obj} (x : C.Hom T X) :
    C.comp (C.toBase X) x = C.toBase T := C.toBase_unique _ _

@[simp] theorem pair_comp {T U X Y : C.Obj} (x : C.Hom U X) (y : C.Hom U Y)
    (a : C.Hom T U) : C.comp (C.pair x y) a = C.pair (C.comp x a) (C.comp y a) := by
  apply C.pair_unique <;> rw [← C.comp_assoc] <;> simp only [C.fst_pair, C.snd_pair]

def pointGroup (G : SGroupScheme C) (T : C.Obj) : Group (C.Hom T G.carrier) := by
  letI : Mul (C.Hom T G.carrier) := ⟨fun a b => C.comp G.mul (C.pair a b)⟩
  letI : One (C.Hom T G.carrier) := ⟨C.comp G.one (C.toBase T)⟩
  letI : Inv (C.Hom T G.carrier) := ⟨C.comp G.inv⟩
  apply Group.ofLeftAxioms
  · intro a b c
    change C.comp G.mul (C.pair (C.comp G.mul (C.pair a b)) c) =
      C.comp G.mul (C.pair a (C.comp G.mul (C.pair b c)))
    have h := congrArg (fun k => C.comp k (C.pair (C.pair a b) c)) G.mul_assoc
    simpa only [prodMap, C.comp_assoc, pair_comp, C.fst_pair, C.snd_pair, C.id_comp] using h
  · intro a
    change C.comp G.mul (C.pair (C.comp G.one (C.toBase T)) a) = a
    have h := congrArg (fun k => C.comp k a) G.one_mul
    simpa only [C.comp_assoc, pair_comp, base_comp, C.id_comp] using h
  · intro a
    change C.comp G.mul (C.pair (C.comp G.inv a) a) = C.comp G.one (C.toBase T)
    have h := congrArg (fun k => C.comp k a) G.mul_left_inv
    simpa only [C.comp_assoc, pair_comp, base_comp, C.id_comp] using h

theorem affine_factor {X V A : C.Obj} (hp : HasTrivialPushforward C X)
    (ha : C.IsAffine A) (q : C.Hom (C.prod X V) A) :
    ∃ r : C.Hom V A, q = C.comp r (C.snd X V) := by
  obtain ⟨ψ, _, hψ⟩ := hp V
  obtain ⟨r, hr, _⟩ := C.affine_spec ha V (RingMap.comp ψ (C.pullSec q))
  obtain ⟨_, _, hu⟩ := C.affine_spec ha (C.prod X V) (C.pullSec q)
  have he : C.pullSec (C.comp r (C.snd X V)) = C.pullSec q := by
    rw [C.pullSec_comp, hr]
    change RingMap.comp (RingMap.comp (C.pullSec (C.snd X V)) ψ) (C.pullSec q) = _
    rw [hψ]
    rfl
  exact ⟨r, (hu q rfl).trans (hu _ he).symm⟩

theorem rigid {X Y Z : C.Obj} (hx : IsProper C X) (hp : HasTrivialPushforward C X)
    (hX : C.IsFlatGeomIntegral X) (hY : C.IsFlatGeomIntegral Y) (hZ : C.IsSeparated Z)
    (eX : C.Hom C.base X) (eY : C.Hom C.base Y) (eZ : C.Hom C.base Z)
    (h : C.Hom (C.prod X Y) Z)
    (hx0 : C.comp h (C.pair (C.id X) (C.comp eY (C.toBase X))) = C.comp eZ (C.toBase X))
    (h0y : C.comp h (C.pair (C.comp eX (C.toBase Y)) (C.id Y)) = C.comp eZ (C.toBase Y)) :
    h = C.comp eZ (C.toBase (C.prod X Y)) := by
  apply C.zariski_local
  intro p
  let s := C.mapPt (C.toBase (C.prod X Y)) p
  obtain ⟨U, hU, hz, ha⟩ := C.exists_affine_open Z (C.mapPt eZ s)
  let V : C.Pt Y → Prop := fun y => ∀ q, C.mapPt (C.snd X Y) q = y → U (C.mapPt h q)
  have hV : C.IsOpen Y V := hx Y _ (C.isOpen_preimage h hU)
  let W₀ : C.Pt C.base → Prop := fun t => V (C.mapPt eY t)
  have hW₀ : C.IsOpen C.base W₀ := C.isOpen_preimage eY hV
  have hbase : C.toBase C.base = C.id C.base := C.toBase_unique _ _
  have hs : W₀ s := by
    intro q hq
    have hb : C.mapPt (C.toBase X) (C.mapPt (C.fst X Y) q) = s := by
      calc
        _ = C.mapPt (C.toBase (C.prod X Y)) q := by rw [← C.mapPt_comp, base_comp]
        _ = C.mapPt (C.toBase Y) (C.mapPt (C.snd X Y) q) := by rw [← C.mapPt_comp, base_comp]
        _ = s := by rw [hq, ← C.mapPt_comp, base_comp, hbase, C.mapPt_id]
    rw [C.prod_section_fiber eY q s hq, ← C.mapPt_comp, hx0, C.mapPt_comp, hb]
    exact hz
  let i := C.openIncl Y V hV
  let D := C.openObj Y V hV
  let a : C.Hom (C.prod X D) (C.prod X Y) :=
    C.pair (C.fst X D) (C.comp i (C.snd X D))
  obtain ⟨q, hq⟩ := C.open_factor U hU (C.comp h a) (by
    intro t
    rw [C.mapPt_comp]
    apply C.openIncl_mem Y V hV (C.mapPt (C.snd X D) t) (C.mapPt a t)
    rw [← C.mapPt_comp, C.snd_pair, C.mapPt_comp])
  obtain ⟨r, hr⟩ := affine_factor hp ha q
  have hfac : C.comp h a = C.comp (C.comp (C.openIncl Z U hU) r) (C.snd X D) := by
    rw [← hq, hr, C.comp_assoc]
  let j : C.Hom D (C.prod X D) := C.pair (C.comp eX (C.toBase D)) (C.id D)
  have haj : C.comp a j = C.comp (C.pair (C.comp eX (C.toBase Y)) (C.id Y)) i := by
    simp only [a, j, pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair, C.comp_id, C.id_comp, base_comp]
    rw [C.snd_pair, C.comp_id]
  have hr0 : C.comp (C.openIncl Z U hU) r = C.comp eZ (C.toBase D) := by
    have h' := congrArg (fun k => C.comp k j) hfac
    rw [C.comp_assoc, haj, ← C.comp_assoc, h0y, C.comp_assoc, base_comp,
      C.comp_assoc, C.snd_pair, C.comp_id] at h'
    exact h'.symm
  rw [hr0, C.comp_assoc, base_comp] at hfac
  refine ⟨_, C.isOpen_preimage (C.toBase _) hW₀, hs, ?_⟩
  apply C.flat_geom_integral_dense hX hY hZ W₀ hW₀ V hV
    (fun t ht => ⟨C.mapPt eY t, by rw [← C.mapPt_comp, base_comp, hbase, C.mapPt_id], ht⟩)
  let OV : C.Pt (C.prod X Y) → Prop :=
    fun t => V (C.mapPt (C.snd X Y) t) ∧ W₀ (C.mapPt (C.toBase (C.prod X Y)) t)
  let k := C.openIncl (C.prod X Y) OV
    (C.isOpen_inter (C.isOpen_preimage (C.snd X Y) hV) (C.isOpen_preimage (C.toBase _) hW₀))
  obtain ⟨b, hb⟩ := C.open_factor V hV (C.comp (C.snd X Y) k) (by
    intro t
    rw [C.mapPt_comp]
    exact (C.openIncl_mem _ OV _ t).1)
  let l := C.pair (C.comp (C.fst X Y) k) b
  have hl : C.comp a l = k := by
    apply C.pair_unique
    · rw [← C.comp_assoc, C.fst_pair, C.fst_pair]
    · rw [← C.comp_assoc, C.snd_pair, C.comp_assoc, C.snd_pair, hb]
  change C.comp h k = C.comp (C.comp eZ (C.toBase _)) k
  rw [← hl, ← C.comp_assoc h a l, hfac]
  simp only [C.comp_assoc, base_comp]

theorem group_hom (E F : EllipticCurve C) (f : C.Hom E.grp.carrier F.grp.carrier)
    (hf : C.comp f E.grp.one = F.grp.one) : IsGroupHom C E.grp F.grp f := by
  let X := E.grp.carrier
  let Z := F.grp.carrier
  let a := C.comp f E.grp.mul
  let b := C.comp F.grp.mul (prodMap C f f)
  let h := C.comp F.grp.mul (C.pair a (C.comp F.grp.inv b))
  have h1 {T : C.Obj} : C.comp f (C.comp E.grp.one (C.toBase T)) =
      C.comp F.grp.one (C.toBase T) := by rw [← C.comp_assoc, hf]
  have ha {T : C.Obj} (x y : C.Hom T X) :
      C.comp a (C.pair x y) = C.comp f (C.comp E.grp.mul (C.pair x y)) := C.comp_assoc _ _ _
  have hb {T : C.Obj} (x y : C.Hom T X) :
      C.comp b (C.pair x y) = C.comp F.grp.mul (C.pair (C.comp f x) (C.comp f y)) := by
    simp only [b, prodMap, C.comp_assoc, pair_comp, C.fst_pair, C.snd_pair]
  have he {T : C.Obj} (k : C.Hom T (C.prod X X)) (hk : C.comp a k = C.comp b k) :
      C.comp h k = C.comp F.grp.one (C.toBase T) := by
    letI := pointGroup F.grp T
    have hh : C.comp h k = C.comp a k * (C.comp b k)⁻¹ := by
      simp only [h, C.comp_assoc, pair_comp]
      rfl
    rw [hh, hk]
    exact mul_inv_cancel _
  have hd := rigid E.proper E.trivial_pushforward E.flat_geom_integral E.flat_geom_integral
    F.separated E.grp.one E.grp.one F.grp.one h
    (he _ (by rw [ha, hb, E.grp.mul_one, h1]; simpa only [C.comp_assoc, pair_comp, C.id_comp, C.comp_id, base_comp] using
      (congrArg (fun k => C.comp k f) F.grp.mul_one).symm))
    (he _ (by rw [ha, hb, E.grp.one_mul, h1]; simpa only [C.comp_assoc, pair_comp, C.id_comp, C.comp_id, base_comp] using
      (congrArg (fun k => C.comp k f) F.grp.one_mul).symm))
  letI := pointGroup F.grp (C.prod X X)
  exact eq_of_mul_inv_eq_one (show a * b⁻¹ = 1 from hd)

end OMA.P_mo_194892

open OMA.P_mo_194892

theorem OMA.solution : type_of% @OMA.S_mo_194892.main := by
  intro C E F f hf
  have hg := group_hom E F f hf
  have hm {T : C.Obj} (a b : C.Hom T E.grp.carrier) :
      C.comp f (C.comp E.grp.mul (C.pair a b)) =
        C.comp F.grp.mul (C.pair (C.comp f a) (C.comp f b)) := by
    have h := congrArg (fun k => C.comp k (C.pair a b)) hg
    simpa only [prodMap, C.comp_assoc, pair_comp, C.fst_pair, C.snd_pair] using h
  have hi : C.comp f E.grp.inv = C.comp F.grp.inv f := by
    letI := pointGroup F.grp E.grp.carrier
    apply eq_inv_of_mul_eq_one_left (b := f)
    change C.comp F.grp.mul (C.pair (C.comp f E.grp.inv) f) =
      C.comp F.grp.one (C.toBase E.grp.carrier)
    calc
      _ = C.comp f (C.comp E.grp.mul (C.pair E.grp.inv (C.id _))) := by
        simpa only [C.comp_id] using (hm E.grp.inv (C.id _)).symm
      _ = _ := by rw [E.grp.mul_left_inv, ← C.comp_assoc, hf]
  have ht (P : C.Hom C.base E.grp.carrier) :
      C.comp f (translate C E.grp P) = C.comp (translate C F.grp (C.comp f P)) f := by
    simp only [translate, hm, C.comp_assoc, pair_comp, base_comp, C.id_comp, C.comp_id]
  have hk (P : C.Hom C.base E.grp.carrier) (T : C.Obj) (x : C.Hom T E.grp.carrier) :
      preimageSubfunctor C f (sectionSubfunctor C (C.comp f P)) T x ↔
        translatedKernelSubfunctor C E.grp F.grp f P T x := by
    letI := pointGroup F.grp T
    let a := C.comp (C.comp f P) (C.toBase T)
    let b := C.comp f x
    have h : C.comp f (C.comp (translate C E.grp (C.comp E.grp.inv P)) x) = a⁻¹ * b := by
      rw [← C.comp_assoc f, ht]
      change _ = C.comp F.grp.mul (C.pair (C.comp F.grp.inv a) b)
      have hP : C.comp f (C.comp E.grp.inv P) = C.comp F.grp.inv (C.comp f P) := by
        rw [← C.comp_assoc, hi, C.comp_assoc]
      rw [hP]
      simp only [translate, a, b, C.comp_assoc, pair_comp, base_comp, C.id_comp]
    change b = a ↔ _ = (1 : C.Hom T F.grp.carrier)
    rw [h, inv_mul_eq_one]
    exact eq_comm
  refine ⟨hg, hi, ht, hk, fun I P => ?_⟩
  rw [I.pull_divIdeal]
  congr 1
  funext T x
  exact propext (hk P T x)
