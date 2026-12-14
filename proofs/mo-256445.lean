import OMAStatements.S_mo_256445
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_256445

namespace OMA.P_mo_256445

theorem swapPB {A B C D : Type} {f : A → B} {g : A → C} {h : B → D} {k : C → D}
    (p : IsPullbackSquare f g h k) : IsPullbackSquare g f k h := by
  refine ⟨fun a => (p.1 a).symm, fun c b e => ?_⟩
  simpa only [and_comm] using p.2 b c e.symm

theorem chain {A B C D E F : Type} {f : A → B} {g : C → D} {h : E → F}
    {u : A → C} {v : B → D} {s : C → E} {t : D → F}
    (comm : ∀ a, v (f a) = g (u a)) (p : IsPullbackSquare g s t h) :
    IsPullbackSquare f u v g ↔ IsPullbackSquare f (s ∘ u) (t ∘ v) h := by
  constructor
  · intro q
    refine ⟨fun a => (congrArg t (comm a)).trans (p.1 (u a)), fun b e he => ?_⟩
    obtain ⟨c, hc, uc⟩ := p.2 (v b) e he
    obtain ⟨a, ha, ua⟩ := q.2 b c hc.1.symm
    exact ⟨a, ⟨ha.1, (congrArg s ha.2).trans hc.2⟩,
      fun a' ha' => ua a' ⟨ha'.1, uc (u a') ⟨(comm a').symm.trans (congrArg v ha'.1), ha'.2⟩⟩⟩
  · intro q
    refine ⟨comm, fun b c hc => ?_⟩
    have he := (congrArg t hc).trans (p.1 c)
    obtain ⟨a, ha, ua⟩ := q.2 b (s c) he
    obtain ⟨c', hh, uu⟩ := p.2 (v b) (s c) he
    exact ⟨a, ⟨ha.1, (uu _ ⟨(comm a).symm.trans (congrArg v ha.1), ha.2⟩).trans
      (uu _ ⟨hc.symm, rfl⟩).symm⟩, fun a' ha' => ua a' ⟨ha'.1, congrArg s ha'.2⟩⟩

abbrev Lifts {X Y : AlgPresheaf} (f : AlgNatTrans X Y) {R S : NilCommRing}
    (q : R.carrier →+* S.carrier) :=
  IsPullbackSquare (f.app R) (X.map q) (Y.map q) (f.app S)

theorem liftChain {X Y : AlgPresheaf} (f : AlgNatTrans X Y) {R S T : NilCommRing}
    (q : R.carrier →+* S.carrier) (r : S.carrier →+* T.carrier) (h : Lifts f r) :
    Lifts f q ↔ Lifts f (r.comp q) := by
  change Lifts f q ↔ IsPullbackSquare (f.app R) (X.map (r.comp q)) (Y.map (r.comp q)) (f.app T)
  rw [show X.map (r.comp q) = X.map r ∘ X.map q from funext (X.map_comp r q),
    show Y.map (r.comp q) = Y.map r ∘ Y.map q from funext (Y.map_comp r q)]
  exact chain (fun x => (f.naturality q x).symm) h

theorem mapBij (X : AlgPresheaf) {R S : NilCommRing} (q : R.carrier →+* S.carrier)
    (h : Function.Bijective q) : Function.Bijective (X.map q) := by
  let e := RingEquiv.ofBijective q h
  let r := e.symm.toRingHom
  have l : ∀ x, X.map r (X.map q x) = x := by
    intro x
    rw [← X.map_comp, show r.comp q = RingHom.id _ from RingHom.ext e.symm_apply_apply, X.map_id]
  have k : ∀ x, X.map q (X.map r x) = x := by
    intro x
    rw [← X.map_comp, show q.comp r = RingHom.id _ from RingHom.ext e.apply_symm_apply, X.map_id]
  exact ⟨fun _ _ hh => (l _).symm.trans ((congrArg (X.map r) hh).trans (l _)), fun x => ⟨_, k x⟩⟩

theorem liftBij {X Y : AlgPresheaf} (f : AlgNatTrans X Y) {R S : NilCommRing}
    (q : R.carrier →+* S.carrier) (h : Function.Bijective q) : Lifts f q := by
  refine ⟨fun x => (f.naturality q x).symm, fun b c e => ?_⟩
  obtain ⟨a, ha⟩ := (mapBij X q h).2 c
  exact ⟨a, ⟨(mapBij Y q h).1 ((f.naturality q a).symm.trans ((congrArg _ ha).trans e.symm)),
    ha⟩, fun _ hh => (mapBij X q h).1 (hh.2.trans ha.symm)⟩

theorem squareSurj {X Y : AlgPresheaf} {f : AlgNatTrans X Y} (h : IsSquareZeroFormallyEtale f)
    {R S : NilCommRing} (q : R.carrier →+* S.carrier) (hq : Function.Surjective q)
    (hz : (RingHom.ker q) ^ 2 = ⊥) : Lifts f q := by
  let e := q.quotientKerEquivOfSurjective hq
  have he : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker q)) = q :=
    RingHom.ext (q.quotientKerEquivOfSurjective_apply_mk hq)
  rw [← he]
  exact (liftChain f _ (R := R) (S := quotNilCommRing R _ ⟨2, hz⟩) _
    (liftBij f e.toRingHom e.bijective)).1 (h R _ hz)

set_option maxHeartbeats 1000000 in
theorem nilLift {X Y : AlgPresheaf} {f : AlgNatTrans X Y} (h : IsSquareZeroFormallyEtale f)
    (n : ℕ) (R : NilCommRing) (I : Ideal R.carrier) (hn : I ^ n = ⊥) :
    Lifts f (R := R) (S := quotNilCommRing R I ⟨n, hn⟩) (Ideal.Quotient.mk I) := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases hn2 : n ≤ 2
    · have hz : I ^ 2 = ⊥ := le_bot_iff.mp (hn ▸ Ideal.pow_le_pow_right hn2)
      exact h R I hz
    · have hJ : (I ^ 2) ^ (n - 1) = ⊥ := by
        rw [← pow_mul, eq_bot_iff, ← hn]
        exact Ideal.pow_le_pow_right (by omega)
      let S := quotNilCommRing R (I ^ 2) ⟨n - 1, hJ⟩
      let le : I ^ 2 ≤ I := Ideal.pow_le_self two_ne_zero
      let q := Ideal.Quotient.factor le
      have hz : (RingHom.ker q) ^ 2 = ⊥ := by
        rw [Ideal.Quotient.factor_ker le, ← Ideal.map_pow, Ideal.map_quotient_self]
      let T := quotNilCommRing R I ⟨n, hn⟩
      have tail : Lifts f (R := S) (S := T) q :=
        squareSurj h (R := S) (S := T) q (Ideal.Quotient.factor_surjective le) hz
      have head : Lifts f (R := R) (S := S) (Ideal.Quotient.mk (I ^ 2)) :=
        ih (n - 1) (by omega) R (I ^ 2) hJ
      exact (liftChain f (R := R) (S := S) (T := T) (Ideal.Quotient.mk (I ^ 2)) q tail).1 head

theorem redBij (S : RedCommRing) : Function.Bijective S.toNil.redMap := by
  refine ⟨(injective_iff_map_eq_zero _).2 (fun x hx => ?_), Ideal.Quotient.mk_surjective⟩
  exact S.isReduced x (Ideal.Quotient.eq_zero_iff_mem.1 hx)

theorem redNatural {R S : NilCommRing} (q : R.carrier →+* S.carrier) :
    S.redMap.comp q = (NilCommRing.mapRed q).comp R.redMap := rfl

theorem redRed (R : NilCommRing) : NilCommRing.mapRed R.redMap = R.red.toNil.redMap := by
  apply Ideal.Quotient.ringHom_ext
  rfl

theorem quotientRed (R : NilCommRing) (I : Ideal R.carrier) (hi : ∃ n : ℕ, I ^ n = ⊥) :
    Function.Bijective (NilCommRing.mapRed (R := R) (S := quotNilCommRing R I hi)
      (Ideal.Quotient.mk I)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : IsNilpotent (Ideal.Quotient.mk I a) := Ideal.Quotient.eq_zero_iff_mem.1 hx
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hi
    have hm' : a ^ n ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow _ _ _).trans hn)
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨n * m, by
      rw [pow_mul, ← Ideal.mem_bot, ← hm]
      exact Ideal.pow_mem_pow hm' m⟩
  · intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩

theorem etale {X Y : AlgPresheaf} (f : AlgNatTrans X Y) :
    (IsDeRhamEtale f ↔ IsNilpotentFormallyEtale f) ∧
    (IsNilpotentFormallyEtale f ↔ IsSquareZeroFormallyEtale f) := by
  refine ⟨⟨?_, fun h R => h R _ R.nilpotent_nilradicalIdeal⟩,
    ⟨fun h R I hi => h R I ⟨2, hi⟩, fun h R I ⟨n, hn⟩ => nilLift h n R I hn⟩⟩
  intro h R I hi
  let S := quotNilCommRing R I hi
  let q : R.carrier →+* S.carrier := Ideal.Quotient.mk I
  apply (liftChain f q S.redMap (h S)).2
  rw [redNatural]
  exact (liftChain f R.redMap (NilCommRing.mapRed q) (liftBij f _ (quotientRed R I hi))).1 (h R)

theorem localAdj (X Y : AlgPresheaf) (h : IsDeRhamLocal Y) :
    Function.Bijective (fun (g : AlgNatTrans (deRham X) Y) => g.comp (deRhamUnit X)) := by
  classical
  let e (R : NilCommRing) : Y.obj R ≃ Y.obj R.red.toNil := Equiv.ofBijective (Y.map R.redMap) (h R)
  let extend (f : AlgNatTrans X Y) : AlgNatTrans (deRham X) Y :=
    ⟨fun R x => (e R).symm (f.app R.red.toNil x), fun {R S} q x => by
      change X.obj R.red.toNil at x
      apply (e S).injective
      change Y.map S.redMap ((e S).symm (f.app S.red.toNil (X.map (NilCommRing.mapRed q) x))) =
        Y.map S.redMap (Y.map q ((e R).symm (f.app R.red.toNil x)))
      rw [← Y.map_comp, redNatural, Y.map_comp]
      change (e S) ((e S).symm _) = Y.map (NilCommRing.mapRed q) ((e R) ((e R).symm _))
      simpa only [Equiv.apply_symm_apply] using f.naturality (NilCommRing.mapRed q) x⟩
  · refine ⟨?_, fun f => ⟨extend f, ?_⟩⟩
    · intro g k hg
      have key (R : NilCommRing) (x : (deRham X).obj R) :
          g.app R x = k.app R x := by
        apply (e R).injective
        change Y.map R.redMap (g.app R x) = Y.map R.redMap (k.app R x)
        rw [← g.naturality R.redMap, ← k.naturality R.redMap]
        change g.app R.red.toNil (X.map (NilCommRing.mapRed R.redMap) x) =
          k.app R.red.toNil (X.map (NilCommRing.mapRed R.redMap) x)
        rw [redRed]
        exact congrArg (fun u : AlgNatTrans X Y => u.app R.red.toNil x) hg
      cases g with | mk ga gn =>
        cases k with | mk ka kn =>
          congr
          exact funext fun R => funext (key R)
    · have key (R : NilCommRing) (x : X.obj R) : (extend f).app R (X.map R.redMap x) = f.app R x := by
        change (e R).symm (f.app R.red.toNil (X.map R.redMap x)) = f.app R x
        rw [f.naturality]
        exact (e R).symm_apply_apply _
      rcases f with ⟨fa, fn⟩
      change AlgNatTrans.mk _ _ = AlgNatTrans.mk fa fn
      congr
      exact funext fun R => funext (key R)

end OMA.P_mo_256445

open OMA.P_mo_256445

theorem OMA.solution : type_of% @OMA.S_mo_256445.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, localAdj⟩, ⟨fun _ _ => etale, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro X S
    refine ⟨fun g h e => funext fun q => Quotient.inductionOn q fun x => congrArg (fun k => k.toFun x) e,
      fun ⟨f, hf⟩ => ⟨Quotient.lift f (fun _ _ => hf), rfl⟩⟩
  · intro X Y f
    refine ⟨fun h x y e => ?_, fun h => ⟨fun _ => rfl, fun y q => ?_⟩⟩
    · have eq : (pi0Unit Y).toFun y = pi0Map f ((pi0Unit X).toFun x) := (Quotient.sound e).symm
      simpa only [and_comm] using
        (show ∃! z, f.toFun z = y ∧ X.rel.r x z from
          (by simpa only [show ∀ z, (pi0Unit X).toFun z = (pi0Unit X).toFun x ↔ X.rel.r x z
            from fun z => ⟨fun h => Quotient.exact h.symm, fun h => (Quotient.sound h).symm⟩] using
            h.2 y ((pi0Unit X).toFun x) eq))
    · refine Quotient.inductionOn q fun x e => ?_
      have hx : Y.rel.r (f.toFun x) y := Quotient.exact e.symm
      obtain ⟨z, hz, uz⟩ := h x y hx
      exact ⟨z, ⟨hz.2, (Quotient.sound hz.1).symm⟩, fun w hw =>
        uz w ⟨Quotient.exact hw.2.symm, hw.1⟩⟩
  · intro R S
    refine ⟨fun _ _ h => Ideal.Quotient.ringHom_ext h, fun f => ⟨Ideal.Quotient.lift _ f ?_, rfl⟩⟩
    intro x hx
    exact S.isReduced _ (IsNilpotent.map hx f)
  · intro X R
    change Function.Bijective (X.map (NilCommRing.mapRed R.redMap))
    rw [redRed]
    exact mapBij X _ (redBij R.red)
  · intro X Y Z f g hf hg R
    exact swapPB ((chain (f.naturality R.redMap) (swapPB (hg R))).1 (swapPB (hf R)))
  · intro X Y Z f g hg hfg R
    exact swapPB ((chain (f.naturality R.redMap) (swapPB (hg R))).2 (swapPB (hfg R)))
  · intro A B _ _ φ
    refine ((etale (specMap φ)).1.trans (etale (specMap φ)).2).trans ⟨fun h R I hz g b e =>
      (h R I hz).2 g b e.symm, fun h R I hz =>
      ⟨fun a => ((specMap φ).naturality (S := quotNilCommRing R I ⟨2, hz⟩) (Ideal.Quotient.mk I) a).symm,
        fun g b e => h R I hz g b e.symm⟩⟩
  · intro R
    refine ⟨fun _ => rfl, fun b c _ => ?_⟩
    have lift (x y : R.carrier) (hx : 2 * x = 1) (hy : 2 * y = 1) : x = y :=
      (IsUnit.of_mul_eq_one x hx).mul_right_inj.mp (hx.trans hy.symm)
    have hu : IsUnit (2 : R.carrier) := by
      apply (IsNilpotent.isUnit_quotient_mk_iff (I := nilradicalIdeal R.carrier) ?_).1
      · rw [map_ofNat]
        exact IsUnit.of_mul_eq_one _ c.2
      · exact R.nilpotent_nilradicalIdeal
    obtain ⟨x, hx⟩ := hu.exists_right_inv
    refine ⟨⟨x, hx⟩, ⟨(show PUnit.unit = b from Subsingleton.elim _ _), Subtype.ext ?_⟩,
      fun y _ => Subtype.ext (lift _ _ y.2 hx)⟩
    apply (IsUnit.of_mul_eq_one _ c.2).mul_right_inj.mp
    change (2 : R.red.toNil.carrier) * (R.redMap x) = 2 * c.val
    calc
      _ = R.redMap (2 * x) := by rw [map_mul, map_ofNat]
      _ = 1 := by rw [hx, map_one]
      _ = _ := c.2.symm
  · intro h
    let R : NilCommRing := ⟨ZMod 4, inferInstance, IsNoetherianRing.isNilpotent_nilradical _⟩
    obtain ⟨x, _, ux⟩ := (h R).2 PUnit.unit (0 : R.red.toNil.carrier) rfl
    have h0 : (0 : R.carrier) = x := ux (0 : R.carrier) ⟨rfl, map_zero R.redMap⟩
    have h2 : (2 : R.carrier) = x := ux (2 : R.carrier) ⟨rfl, Ideal.Quotient.eq_zero_iff_mem.2 ⟨2, by decide⟩⟩
    exact (by decide : (2 : ZMod 4) ≠ 0) (h2.trans h0.symm)
