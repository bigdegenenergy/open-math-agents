import OMAStatements.S_mo_60524
import Mathlib

open OMA.S_mo_60524

namespace OMA.P_mo_60524

def post {C : Cat} {d : Diagram C} {X Y : C.Obj} (c : Cocone d X) (f : C.Hom X Y) :
    Cocone d Y :=
  ⟨fun i => C.comp f (c.leg i), fun e => by rw [← C.comp_assoc, c.comm e]⟩

def push {S L : Cat} (F : Functor S L) {d : Diagram S} {X : S.Obj} (c : Cocone d X) :
    Cocone (d.mapF F) (F.obj X) :=
  ⟨fun i => F.map (c.leg i), fun e => by change L.comp _ (F.map (d.map e)) = _; rw [← F.map_comp, c.comm e]⟩

def pull {S L : Cat} {F : Functor S L} (ff : FullyFaithful F) {d : Diagram S}
    {X : S.Obj} (c : Cocone (d.mapF F) (F.obj X)) : Cocone d X :=
  ⟨fun i => ff.preimage (c.leg i), fun e => by
    erw [← ff.preimage_map (S.comp _ _), F.map_comp, ff.map_preimage]
    exact congrArg ff.preimage (c.comm e)⟩

theorem colSch (S L : Cat) (F : Functor S L) (ff : FullyFaithful F)
    (d : Diagram S) (Q : L.Obj) (c : Cocone (d.mapF F) Q) (hc : IsColimit c)
    (Y : S.Obj) :
    (∃ b : Cocone d Y, Nonempty (IsColimit b)) ↔ Nonempty (Schemification F Q Y) := by
  constructor
  · rintro ⟨b, ⟨hb⟩⟩
    let liftC := fun {Z : S.Obj} (f : L.Hom Q (F.obj Z)) => pull ff (post c f)
    refine ⟨⟨hc.desc (push F b), fun f => hb.desc (liftC f), ?_, ?_⟩⟩
    · intro Z f
      have h (g : L.Hom Q (F.obj Z))
          (hg : ∀ i, L.comp g (c.leg i) = L.comp f (c.leg i)) : g = hc.desc (post c f) :=
        hc.uniq (post c f) g hg
      refine (h _ ?_).trans (h f (fun _ => rfl)).symm
      intro i
      rw [← L.comp_assoc, hc.fac]
      change L.comp (F.map (hb.desc (liftC f))) (F.map (b.leg i)) = _
      rw [← F.map_comp]
      erw [hb.fac (liftC f) (show d.I from i)]
      exact ff.map_preimage _
    · intro Z f g h
      apply hb.uniq
      intro i
      change S.comp g (b.leg i) = ff.preimage (L.comp f (c.leg i))
      rw [← ff.preimage_map (S.comp _ _), F.map_comp]
      congr 1
      have hh := congrArg (fun x => L.comp x (c.leg i)) h
      rw [← L.comp_assoc] at hh
      erw [hc.fac (push F b) (show (d.mapF F).I from i)] at hh
      exact hh
  · rintro ⟨s⟩
    let b := pull ff (post c s.eta)
    refine ⟨b, ⟨⟨fun a => s.desc (hc.desc (push F a)), ?_, ?_⟩⟩⟩
    · intro Z a i
      rw [← ff.preimage_map (S.comp _ _), F.map_comp]
      change ff.preimage (L.comp _ (F.map (ff.preimage (L.comp s.eta (c.leg i))))) = _
      rw [ff.map_preimage]
      erw [L.comp_assoc, s.fac, hc.fac (push F a) (show (d.mapF F).I from i)]
      exact ff.preimage_map _
    · intro Z a g hg
      apply s.uniq
      apply hc.uniq
      intro i
      rw [← L.comp_assoc]
      have hi := congrArg (fun x => F.map x) (hg i)
      rw [F.map_comp] at hi
      change L.comp (F.map g) (F.map (ff.preimage (L.comp s.eta (c.leg i)))) = F.map (a.leg i) at hi
      erw [ff.map_preimage] at hi
      exact hi

def schIso {S L : Cat} {F : Functor S L} {Q : L.Obj} {X Y : S.Obj}
    (s : Schemification F Q X) (t : Schemification F Q Y) : CatIso S X Y := by
  have same {A B : S.Obj} (a : Schemification F Q A) (b : Schemification F Q B) :
      S.comp (b.desc a.eta) (a.desc b.eta) = S.id A := by
    refine (a.uniq a.eta _ ?_).trans (a.uniq a.eta (S.id A) ?_).symm
    · rw [F.map_comp, ← L.comp_assoc, a.fac, b.fac]
    · rw [F.map_id, L.id_comp]
  exact ⟨s.desc t.eta, t.desc s.eta, same t s, same s t⟩

abbrev compose {A B C : Cat} (F : Functor B C) (G : Functor A B) : Functor A C :=
  ⟨fun x => F.obj (G.obj x), fun f => F.map (G.map f),
   fun x => by rw [G.map_id, F.map_id], fun g f => by rw [G.map_comp, F.map_comp]⟩

def adjSch {C D : Cat} {F : Functor C D} {G : Functor D C} (h : Adjunction F G)
    (X : C.Obj) : Schemification G X (F.obj X) where
  eta := h.toRight (D.id _)
  desc := h.toLeft
  fac f := by rw [← h.nat_right, D.comp_id, h.right_inv]
  uniq f g hg := by rw [← h.nat_right, D.comp_id] at hg; rw [← hg, h.left_inv]

def chain {A B C : Cat} {F : Functor B C} {G : Functor A B} (ff : FullyFaithful F) {X : C.Obj}
    {Y : B.Obj} {Z : A.Obj} (s : Schemification F X Y)
    (t : Schemification (compose F G) (F.obj Y) Z) :
    Schemification (compose F G) X Z where
  eta := C.comp t.eta s.eta
  desc f := t.desc (F.map (s.desc f))
  fac f := by rw [C.comp_assoc, t.fac, s.fac]
  uniq f g hg := by
    apply t.uniq
    change C.comp (F.map (G.map g)) t.eta = _
    rw [C.comp_assoc] at hg
    let k := ff.preimage (C.comp (F.map (G.map g)) t.eta)
    have hk : F.map k = C.comp (F.map (G.map g)) t.eta := ff.map_preimage _
    have he := s.uniq f k (by rw [hk]; exact hg)
    exact hk.symm.trans (congrArg (fun x => F.map x) he)

theorem glue (S L : Cat) (F : Functor S L) (dl : Diagram L) (ds : Diagram S)
    (cd : CoverSchemData F dl ds)
    (Q : L.Obj) (c : Cocone dl Q) (Y : S.Obj) (b : Cocone ds Y)
    (hc : IsColimit c) (hb : IsColimit b) : Nonempty (Schemification F Q Y) := by
  cases dl with | mk I E U m =>
  cases ds with | mk J H V n =>
  obtain ⟨hI, hE, s, hs⟩ := cd
  change J = I at hI
  subst J
  have h : H = E := funext fun i => funext fun j => hE i j
  subst H
  let d : Cocone ⟨I, E, U, @m⟩ (F.obj Y) :=
    ⟨fun i => L.comp (F.map (b.leg i)) (s i).eta, fun e => by
      change L.comp (L.comp (F.map (b.leg _)) (s _).eta) (m e) = _
      have he := hs e
      dsimp at he
      rw [← L.comp_assoc, ← he, L.comp_assoc, ← F.map_comp]
      rw [b.comm e]⟩
  let k := fun {Z : S.Obj} (f : L.Hom Q (F.obj Z)) =>
    (⟨fun i => (s i).desc (L.comp f (c.leg i)), fun {i j} e => by
      apply (s i).uniq
      have he := hs e
      dsimp at he
      change L.comp (F.map (S.comp _ (n e))) (s i).eta = _
      rw [F.map_comp, ← L.comp_assoc, he, L.comp_assoc, (s j).fac, ← L.comp_assoc, c.comm e]⟩ :
      Cocone ⟨I, E, V, @n⟩ Z)
  refine ⟨⟨hc.desc d, fun f => hb.desc (k f), ?_, ?_⟩⟩
  · intro Z f
    refine (hc.uniq (post c f) _ ?_).trans (hc.uniq (post c f) f (fun _ => rfl)).symm
    intro i
    rw [← L.comp_assoc, hc.fac]
    change L.comp (F.map (hb.desc (k f))) (L.comp (F.map (b.leg i)) (s i).eta) = _
    rw [L.comp_assoc, ← F.map_comp, hb.fac]
    exact (s i).fac _
  · intro Z f g hg
    apply hb.uniq
    intro i
    apply (s i).uniq
    have hi := congrArg (fun x => L.comp x (c.leg i)) hg
    rw [← L.comp_assoc, hc.fac] at hi
    change L.comp (F.map g) (L.comp (F.map (b.leg i)) (s i).eta) = _ at hi
    rwa [L.comp_assoc, ← F.map_comp] at hi

abbrev toCRing (R : Type) [CommRing R] : CRing :=
  ⟨R, 0, 1, (· + ·), Neg.neg, (· * ·), add_assoc, zero_add, add_comm, neg_add_cancel,
    mul_assoc, one_mul, mul_comm, mul_add⟩

abbrev asRing (A : CRing) : CommRing A.R := by
  letI : Zero A.R := ⟨A.zero⟩
  letI : One A.R := ⟨A.one⟩
  letI : Add A.R := ⟨A.add⟩
  letI : Neg A.R := ⟨A.neg⟩
  letI : Mul A.R := ⟨A.mul⟩
  exact CommRing.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg A.mul_assoc
    A.mul_comm A.one_mul A.left_distrib

abbrev toIdeal {R : Type} [CommRing R] (I : OMA.S_mo_60524.Ideal (toCRing R)) : _root_.Ideal R where
  carrier := I.mem
  zero_mem' := I.mem_zero
  add_mem' := I.mem_add
  smul_mem' := I.mem_mul

abbrev fromIdeal {R : Type} [CommRing R] (I : _root_.Ideal R) : OMA.S_mo_60524.Ideal (toCRing R) :=
  ⟨(· ∈ I), I.zero_mem, I.add_mem, fun r {_} h => I.mul_mem_left r h⟩

theorem maxTo {R : Type} [CommRing R] {I : OMA.S_mo_60524.Ideal (toCRing R)}
    (h : IsMaximal I) : (toIdeal I).IsMaximal := by
  refine _root_.Ideal.isMaximal_iff.mpr ⟨h.1, fun J x hJ hx hxJ => ?_⟩
  exact (h.2 (fromIdeal J) (fun _ hx => hJ hx)).resolve_right (fun h' => hx (h' x hxJ))

theorem maxFrom {R : Type} [CommRing R] {I : _root_.Ideal R} (h : I.IsMaximal) :
    IsMaximal (fromIdeal I) := by
  classical
  refine ⟨(_root_.Ideal.isMaximal_iff.mp h).1, fun J hJ => ?_⟩
  by_cases h1 : J.mem 1
  · exact Or.inl h1
  right
  exact fun x hx => by
    by_contra hn
    exact h1 ((_root_.Ideal.isMaximal_iff.mp h).2 (toIdeal J) x (fun {x} => hJ x) hn hx)

theorem maxPrime {A : CRing} {M : OMA.S_mo_60524.Ideal A} (h : IsMaximal M) : IsPrime M := by
  letI := asRing A
  have hm := maxTo (R := A.R) (I := M) h
  exact ⟨h.1, fun _ _ => hm.isPrime.mem_or_mem⟩

theorem cover {A : CRing} {fs : List A.R} (h : GeneratesUnit A fs)
    (I : OMA.S_mo_60524.Ideal A) (hI : ¬ I.mem A.one) : ∃ f ∈ fs, ¬ I.mem f := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨cs, hlen, hs⟩ := h
  apply hI
  rw [← hs]
  clear hs hlen
  induction fs generalizing cs with
  | nil => cases cs <;> exact I.mem_zero
  | cons f fs ih =>
    cases cs with
    | nil => exact I.mem_zero
    | cons c cs =>
      exact I.mem_add (I.mem_mul c (hn f (by simp))) (ih (fun x hx => hn x (by simp [hx])) cs)

theorem intJacobson : IsJacobsonPrincipal cringInt := by
  intro f hf P hP
  change ℤ at f
  by_cases h : f = 0
  · subst f
    exact P.mem_zero
  have hnz : f.natAbs ≠ 0 := by simpa using h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := f.natAbs + 1) (by omega)
  let J : _root_.Ideal ℤ := _root_.Ideal.span {(p : ℤ)}
  have hj : J.IsPrime := (_root_.Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
    (Nat.prime_iff_prime_int.mp hp)
  have hm : J.IsMaximal := hj.isMaximal (by simp [J, hp.ne_zero])
  have hd' : (p : ℤ) ∣ f := _root_.Ideal.mem_span_singleton.mp (hf (fromIdeal J) (maxFrom hm))
  have hn : p ∣ f.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd'
  have h1 : p ∣ 1 := by simpa using Nat.dvd_sub hd hn
  exact (hp.ne_one (Nat.dvd_one.mp h1)).elim

abbrev twoIdeal : _root_.Ideal ℤ := _root_.Ideal.span {(2 : ℤ)}

local instance : twoIdeal.IsPrime :=
  (_root_.Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).2 Int.prime_two

abbrev LocalTwo := Localization.AtPrime twoIdeal

theorem oddDen (d : OddNat) : (d.val : ℤ) ∈ twoIdeal.primeCompl := by
  have hd := d.property
  rw [_root_.Ideal.mem_primeCompl_iff, _root_.Ideal.mem_span_singleton]
  omega

noncomputable def ratMap : ZLoc2Carrier → LocalTwo :=
  Quot.lift (fun p : ZLoc2Pair => IsLocalization.mk' LocalTwo p.1 ⟨p.2.val, oddDen p.2⟩)
    (fun p q h => IsLocalization.mk'_eq_iff_eq'.2 (congrArg (algebraMap ℤ LocalTwo) h))

theorem locInj : Function.Injective (algebraMap ℤ LocalTwo) :=
  IsLocalization.injective LocalTwo fun x hx => mem_nonZeroDivisors_iff_ne_zero.2 (by
    intro h
    exact (_root_.Ideal.mem_primeCompl_iff.mp hx) (h ▸ twoIdeal.zero_mem))

theorem ratBij : Function.Bijective ratMap := by
  constructor
  · intro x y
    refine Quot.inductionOn x (fun p => Quot.inductionOn y fun q h => Quot.sound ?_)
    exact locInj (IsLocalization.mk'_eq_iff_eq'.1 h)
  · intro x
    obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective twoIdeal.primeCompl x
    have hd := _root_.Ideal.mem_span_singleton.not.mp (_root_.Ideal.mem_primeCompl_iff.mp d.property)
    by_cases hs : 0 ≤ (d : ℤ)
    · let n : OddNat := ⟨(d : ℤ).toNat, by omega⟩
      refine ⟨Quot.mk ZLoc2Rel (a, n), IsLocalization.mk'_eq_iff_eq'.2 ?_⟩
      congr 1
      have : (n.val : ℤ) = d.val := by change ((d : ℤ).toNat : ℤ) = d.val; omega
      change a * (d.val : ℤ) = a * (n.val : ℤ)
      rw [this]
    · let n : OddNat := ⟨(-(d : ℤ)).toNat, by omega⟩
      refine ⟨Quot.mk ZLoc2Rel (-a, n), IsLocalization.mk'_eq_iff_eq'.2 ?_⟩
      congr 1
      have : (n.val : ℤ) = -d.val := by change ((-(d : ℤ)).toNat : ℤ) = -d.val; omega
      change -a * (d.val : ℤ) = a * (n.val : ℤ)
      rw [this, neg_mul, mul_neg]

noncomputable def eLoc : ZLoc2Carrier ≃ LocalTwo := Equiv.ofBijective ratMap ratBij

noncomputable instance : CommRing ZLoc2Carrier := eLoc.commRing

noncomputable def locEquiv : ZLoc2Carrier ≃+* LocalTwo := eLoc.ringEquiv

theorem locFacts :
    (0 : ZLoc2Carrier) = zLoc2Zero ∧ (1 : ZLoc2Carrier) = zLoc2One ∧
    (∀ M : OMA.S_mo_60524.Ideal (toCRing ZLoc2Carrier), IsMaximal M → M.mem zLoc2Two) ∧
    ¬ IsJacobsonPrincipal (toCRing ZLoc2Carrier) := by
  have h2 : locEquiv zLoc2Two = algebraMap ℤ LocalTwo 2 := IsLocalization.mk'_one (M := twoIdeal.primeCompl) LocalTwo 2
  have he0 : (0 : ZLoc2Carrier) = zLoc2Zero := locEquiv.injective (by
    rw [map_zero]
    change 0 = IsLocalization.mk' LocalTwo (0 : ℤ) (1 : twoIdeal.primeCompl)
    simp)
  have he1 : (1 : ZLoc2Carrier) = zLoc2One := locEquiv.injective (by
    rw [map_one]
    change 1 = IsLocalization.mk' LocalTwo (1 : ℤ) (1 : twoIdeal.primeCompl)
    rw [IsLocalization.mk'_one, map_one])
  have hu : ¬ IsUnit (locEquiv zLoc2Two) := by
    rw [h2, IsLocalization.AtPrime.isUnit_to_map_iff LocalTwo twoIdeal]
    exact fun h => (_root_.Ideal.mem_primeCompl_iff.mp h) (_root_.Ideal.subset_span (by simp))
  have hm (M : OMA.S_mo_60524.Ideal (toCRing ZLoc2Carrier)) (hM : IsMaximal M) :
      M.mem zLoc2Two := by
    letI : IsLocalRing ZLoc2Carrier := locEquiv.symm.isLocalRing
    have h := IsLocalRing.eq_maximalIdeal (maxTo hM)
    change zLoc2Two ∈ toIdeal M
    rw [h, IsLocalRing.mem_maximalIdeal]
    exact fun h => hu (h.map locEquiv)
  refine ⟨he0, he1, hm, fun h => ?_⟩
  let P : OMA.S_mo_60524.Ideal (toCRing ZLoc2Carrier) :=
    ⟨fun x => locEquiv x = 0, map_zero _, fun {_ _} hx hy => by simp [hx, hy], fun r {_} hx => by simp [hx]⟩
  have hp : IsPrime P := ⟨by simp [P], fun a b hab => by
    change locEquiv (a * b) = 0 at hab
    exact mul_eq_zero.mp (by simpa using hab)⟩
  have hz := h _ (fun M hM => hm M hM) P hp
  change locEquiv zLoc2Two = 0 at hz
  rw [h2, ← (algebraMap ℤ LocalTwo).map_zero] at hz
  exact (by decide : (2 : ℤ) ≠ 0) (locInj hz)

def limitMap {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {d : Diagram D} {P : D.Obj} {c : Cone d P} (hc : IsLimit c) :
    IsLimit (c.mapF R) := by
  let lower := fun {X : C.Obj} (b : Cone (d.mapF R) X) =>
    (⟨fun i => a.toLeft (b.proj i), fun e => by
      erw [← a.left_inv (D.comp _ _), a.nat_right, a.right_inv]
      exact congrArg a.toLeft (b.comm e)⟩ : Cone d (L.obj X))
  refine ⟨fun b => a.toRight (hc.lift (lower b)), ?_, ?_⟩
  · intro X b i
    change C.comp (R.map (c.proj i)) _ = _
    rw [← a.nat_right, hc.fac (lower b) (show d.I from i)]
    exact a.right_inv _
  · intro X b u hu
    rw [← a.right_inv u]
    congr 1
    apply hc.uniq
    intro i
    erw [← a.left_inv (D.comp _ _), a.nat_right, a.right_inv]
    exact congrArg a.toLeft (hu i)

def c46 : Cone pair46Diag ⟨1, by decide⟩ :=
  ⟨fun i => by cases i <;> exact ⟨by decide⟩, fun e => PEmpty.elim e⟩

def lim46 : IsLimit c46 :=
  ⟨fun {x} c => by
      have h4 : x.val ∣ 4 := (c.proj true).down
      have h6 : x.val ∣ 6 := (c.proj false).down
      have h2 : x.val ∣ 2 := Nat.dvd_gcd h4 h6
      have hx := x.property
      exact ⟨by simpa [((Nat.dvd_prime Nat.prime_two).mp h2).resolve_right hx]⟩,
    fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem bad46 (h : IsLimit (c46.mapF divNo2Incl)) : False := by
  let c : Cone (pair46Diag.mapF divNo2Incl) (2 : Nat) :=
    ⟨fun i => by
        cases i
        · exact (⟨by decide⟩ : PLift (2 ∣ 6))
        · exact (⟨by decide⟩ : PLift (2 ∣ 4)), fun e => PEmpty.elim e⟩
  exact (by decide : ¬ 2 ∣ 1) (h.lift c).down

end OMA.P_mo_60524

open OMA.P_mo_60524

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_60524.main := by
  classical
  refine ⟨⟨colSch, fun _ _ _ _ _ _ s t => ⟨schIso s t⟩⟩, ?_, glue, ⟨?_, ?_, ?_⟩,
    ⟨intJacobson, ⟨toCRing ZLoc2Carrier, rfl, locFacts⟩⟩,
    ⟨fun _ _ _ _ a _ _ _ h => ⟨limitMap a h⟩, ⟨c46, ⟨lim46⟩, bad46⟩,
     fun _ a => bad46 (limitMap a lim46)⟩⟩
  · intro ctx Q Y s
    let a := adjSch ctx.adj
    refine ⟨⟨schIso (a Q) (chain ctx.ι_ff s (a (ctx.ι.obj Y)))⟩, ?_⟩
    rintro A rfl
    let t : Schemification (compose ctx.ι ctx.spec) Q A :=
      ⟨s.eta, fun f => ctx.spec_ff.preimage (s.desc f),
        fun f => by change ctx.L.comp (ctx.ι.map (ctx.spec.map (ctx.spec_ff.preimage (s.desc f)))) s.eta = f
                    rw [ctx.spec_ff.map_preimage, s.fac],
        fun f g hg => by
          rw [← ctx.spec_ff.preimage_map g, s.uniq f (ctx.spec.map g) hg]⟩
    exact ⟨schIso (a Q) t⟩
  · intro A fs h
    exact ⟨fun P hp => (cover h P hp.1).imp fun f hf => ⟨hf.1, hp, hf.2⟩,
      fun M hm => (cover h M hm.1).imp fun f hf => ⟨hf.1, hm, hf.2⟩⟩
  · intro A h f
    exact ⟨fun hm P hp => hp.2 (h f (fun M hM => by
              by_contra hn; exact hm M ⟨hM, hn⟩) P hp.1),
           fun hp M hf => hp M ⟨maxPrime hf.1, hf.2⟩⟩
  · intro A B f m n u he hm hn hu x
    letI := asRing B
    change m (locMk A f f) * u = 1 at hu
    have unit := isUnit_iff_exists_inv.mpr ⟨u, hu⟩
    have hp (a : B.R) (k : ℕ) : B.pow a k = a ^ k := by
      induction k with
      | zero => exact (pow_zero a).symm
      | succ k ih =>
        rw [pow_succ]
        exact congrArg (fun x => B.mul x a) ih
    refine Quot.inductionOn x fun p => ?_
    have hh := (hm p).trans ((he _).trans (hn p).symm)
    rw [← he f] at hh
    simp only [hp] at hh
    exact (unit.pow p.2).mul_right_cancel hh
