import OMAStatements.S_mo_293921
import Mathlib

open OMA.S_mo_293921

namespace OMA.P_mo_293921

def ag (A : AbGrp) : AddCommGroup A.Carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero x := (A.add_comm x A.zero).trans (A.zero_add x)
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := nsmul A
  zsmul := zsmul A

def ab (G : Type) [AddCommGroup G] : AbGrp :=
  ⟨G, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩

def lm {A B : AbGrp} (f : AbHom A B) :
    letI := ag A; letI := ag B; A.Carrier →ₗ[ℤ] B.Carrier := by
  letI := ag A
  letI := ag B
  exact (AddMonoidHom.mk' f.toFun f.map_add).toIntLinearMap

lemma span_list (A : AbGrp) (l : List A.Carrier) (x : A.Carrier) :
    letI := ag A; x ∈ Submodule.span ℤ {a | a ∈ l} ↔ ∃ c, x = linComb A l c := by
  letI := ag A
  induction l generalizing x with
  | nil =>
    simp [linComb, show ({a : A.Carrier | a ∈ ([] : List A.Carrier)} : Set _) = ∅ by ext; simp]
    rfl
  | cons a l ih =>
    rw [show ({b : A.Carrier | b ∈ a :: l} : Set _) = insert a {b | b ∈ l} by ext; simp,
      Submodule.mem_span_insert]
    constructor
    · rintro ⟨k,y,hy,rfl⟩
      obtain ⟨c,rfl⟩ := (ih y).mp hy
      exact ⟨k :: c,rfl⟩
    · rintro ⟨c,rfl⟩
      cases c with
      | nil =>
        refine ⟨0,0,(Submodule.span ℤ _).zero_mem,?_⟩
        change (0 : A.Carrier) = (0 : ℤ) • a + 0
        simp
      | cons k c => exact ⟨k,_,(ih _).mpr ⟨c,rfl⟩,rfl⟩

lemma fg (A : AbGrp) : letI := ag A; IsFinitelyGenerated A ↔ Module.Finite ℤ A.Carrier := by
  letI := ag A
  classical
  rw [Module.finite_def]
  unfold Submodule.FG
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨l.toFinset, Submodule.eq_top_iff'.2 fun x => by simpa using (span_list A l x).2 (hl x)⟩
  · rintro ⟨s,hs⟩
    exact ⟨s.toList, fun x => (span_list A _ _).1 (by simpa [hs])⟩

lemma quot_fg (A B : AbGrp) (f : AbHom A B) (hf : Function.Surjective f.toFun)
    (h : IsFinitelyGenerated A) : IsFinitelyGenerated B := by
  letI := ag A; letI := ag B
  letI := (fg A).1 h
  exact (fg B).2 (Module.Finite.of_surjective (lm f) hf)

lemma sub_fg (A B : AbGrp) (f : AbHom A B) (hf : Function.Injective f.toFun)
    (h : IsFinitelyGenerated B) : IsFinitelyGenerated A := by
  letI := ag A; letI := ag B
  letI := (fg B).1 h
  letI : IsNoetherian ℤ A.Carrier := isNoetherian_of_injective (lm f) hf
  exact (fg A).2 inferInstance

lemma ext_fg (K E Q : AbGrp) (i : AbHom K E) (p : AbHom E Q)
    (hs : Function.Surjective p.toFun) (he : ∀ e, p.toFun e = Q.zero ↔ ∃ k, i.toFun k = e)
    (hk : IsFinitelyGenerated K) (hq : IsFinitelyGenerated Q) : IsFinitelyGenerated E := by
  letI := ag K; letI := ag E; letI := ag Q
  letI := (fg K).1 hk; letI := (fg Q).1 hq
  exact (fg E).2 (Module.Finite.of_exact (f := lm i) (g := lm p) he hs)

lemma descent (A B : AbGrp) (f : AbHom A B) (g : AbHom B A) (d : ℕ)
    (h : ∀ a, g.toFun (f.toFun a) = zsmul A (Int.ofNat d) a) (hb : IsFinitelyGenerated B)
    (ht : ∀ T : AbSubgroup A, (∀ a, T.mem a ↔ zsmul A (Int.ofNat d) a = A.zero) →
      IsFinitelyGenerated T.toAbGrp) : IsFinitelyGenerated A := by
  letI := ag A; letI := ag B
  let m : A.Carrier →+ A.Carrier := { toFun := fun a => (Int.ofNat d) • a, map_zero' := by simp, map_add' := by simp [smul_add] }
  let r : AddSubgroup A.Carrier := m.range
  let R : AbGrp := ab r
  let T : AbSubgroup A := ⟨fun a => a ∈ m.ker, m.ker.zero_mem, m.ker.add_mem, m.ker.neg_mem⟩
  let P : AddSubgroup B.Carrier := (lm f).range.toAddSubgroup
  let U : AbGrp := ab P
  have hu := sub_fg U B ⟨Subtype.val, fun _ _ => rfl⟩ Subtype.val_injective hb
  let j : AbHom U R :=
    ⟨fun b => ⟨g.toFun b.val, by obtain ⟨a,ha⟩ := b.property; exact ⟨a,(h a).symm.trans (congrArg g.toFun ha)⟩⟩,
      fun a b => Subtype.ext (g.map_add a.val b.val)⟩
  apply ext_fg T.toAbGrp A R ⟨Subtype.val, fun _ _ => rfl⟩
    ⟨m.rangeRestrict, fun a b => m.rangeRestrict.map_add a b⟩
  · exact m.rangeRestrict_surjective
  · intro a
    exact ⟨fun eq => ⟨⟨a,congrArg Subtype.val eq⟩,rfl⟩, by rintro ⟨⟨a,ha⟩,rfl⟩; exact Subtype.ext ha⟩
  · exact ht T fun _ => Iff.rfl
  · exact quot_fg U R j (by rintro ⟨x,a,ha⟩; exact ⟨⟨f.toFun a,⟨a,rfl⟩⟩,Subtype.ext ((h a).trans ha)⟩) hu

def DRel (D : DivisorSystem) : Setoid (FreeAb D.Prime) where
  r := LinearlyEquiv D
  iseqv := ⟨fun a => ⟨D.funOne, fun p => by rw [D.divRat_one]; simp⟩,
    fun ⟨f,h⟩ => ⟨D.funInv f, fun p => by rw [D.divRat_inv, ← h]; omega⟩,
    fun ⟨f,h⟩ ⟨g,k⟩ => ⟨D.funMul f g, fun p => by rw [D.divRat_mul, ← h, ← k]; omega⟩⟩

def blank {P : Type} : FreeAb P := ⟨fun _ => 0, [], by simp⟩
def sumD {P : Type} (a b : FreeAb P) : FreeAb P :=
  ⟨fun p => a.coeff p + b.coeff p, a.supp ++ b.supp,
    fun p h => by rw [List.mem_append, not_or] at h; simp [a.vanish p h.1,b.vanish p h.2]⟩
def negD {P : Type} (a : FreeAb P) : FreeAb P :=
  ⟨fun p => -a.coeff p, a.supp, fun p h => by simp [a.vanish p h]⟩

lemma eqD (D : DivisorSystem) (a b : FreeAb D.Prime) (h : ∀ p, a.coeff p = b.coeff p) :
    (Quot.mk (LinearlyEquiv D) a) = Quot.mk _ b :=
  Quot.sound ⟨D.funOne, fun p => by rw [D.divRat_one,h]; simp⟩

def cls (D : DivisorSystem) : AbGrp where
  Carrier := ClassGrp D
  zero := Quot.mk _ blank
  add := Quot.map₂ sumD
    (fun a b c ⟨f,h⟩ => ⟨f, fun p => by rw [← h]; simp [sumD]⟩)
    (fun a b c ⟨f,h⟩ => ⟨f, fun p => by rw [← h]; simp [sumD]⟩)
  neg := Quot.map negD (fun a b ⟨f,h⟩ => ⟨D.funInv f, fun p => by rw [D.divRat_inv, ← h]; simp [negD]; omega⟩)
  add_assoc := by intro a b c; induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind; exact eqD D _ _ (by simp [sumD,add_assoc])
  zero_add := by intro a; induction a using Quot.ind; exact eqD D _ _ (by simp [sumD,blank])
  add_comm := by intro a b; induction a using Quot.ind; induction b using Quot.ind; exact eqD D _ _ (by simp [sumD,add_comm])
  add_left_neg := by intro a; induction a using Quot.ind; exact eqD D _ _ (by simp [sumD,negD,blank])

def res (D : DivisorSystem) (o : D.Prime → Bool) : AbHom (cls D) (cls (restrictOpen D o)) where
  toFun := Quot.map (pullOpen D o) (fun _ _ ⟨f,h⟩ => ⟨f, fun p => h p.val⟩)
  map_add := by intro a b; induction a using Quot.ind; induction b using Quot.ind; exact eqD _ _ _ (fun _ => rfl)

def extD {P : Type} {s : P → Prop} [DecidablePred s] (a : FreeAb (Subtype s)) : FreeAb P :=
  ⟨fun p => if h : s p then a.coeff ⟨p,h⟩ else 0, a.supp.map Subtype.val, fun p hp => by
    split
    · apply a.vanish; intro hm; exact hp (List.mem_map.mpr ⟨_,hm,rfl⟩)
    · rfl⟩

lemma res_surj (D : DivisorSystem) (o : D.Prime → Bool) : Function.Surjective (res D o).toFun := by
  intro c
  induction c using Quot.ind with
  | mk a =>
    exact ⟨Quot.mk _ (extD a), eqD _ _ _ (fun p => by simp [pullOpen,extD,p.property])⟩

lemma res_ker (D : DivisorSystem) (o : D.Prime → Bool) (c : ClassGrp D) :
    (res D o).toFun c = (cls (restrictOpen D o)).zero ↔
      ∃ z, Quot.mk (LinearlyEquiv D) (pushClosed D o z) = c := by
  induction c using Quot.ind with
  | mk a =>
    constructor
    · intro h
      have he : Quotient.mk (DRel (restrictOpen D o)) (pullOpen D o a) = Quotient.mk _ blank := h
      obtain ⟨f,hf⟩ := Quotient.exact he
      change D.RatFun at f
      let e := sumD a (negD (D.divRat f))
      let w : FreeAb {p : D.Prime // o p = false} :=
        ⟨fun p => e.coeff p.val, e.supp.filterMap (fun p => if h : o p = false then some ⟨p,h⟩ else none),
          fun p hp => e.vanish p.val (fun hm => hp (List.mem_filterMap.mpr ⟨_,hm,by simp [p.property]⟩))⟩
      refine ⟨w,Quot.sound ⟨D.funInv f,fun p => ?_⟩⟩
      change (pushClosed D o w).coeff p - a.coeff p = (D.divRat (D.funInv f)).coeff p
      rw [D.divRat_inv]
      cases hp : o p
      · simp [pushClosed,hp,w,e,sumD,negD]
      · have hh := hf ⟨p,hp⟩
        change a.coeff p - 0 = (D.divRat f).coeff p at hh
        simp [pushClosed,hp]; omega
    · rintro ⟨z,hz⟩
      rw [← hz]
      exact eqD _ _ _ (fun p => by simp [pullOpen,pushClosed,blank,p.property])

lemma split_prod (A : AbGrp) [Finite A.Carrier] :
    ∃ (i : AbHom A (prodAbGrp intAbGrp A)) (p : AbHom (prodAbGrp intAbGrp A) intAbGrp),
      IsShortExact i p ∧ IsFinitelyGenerated (prodAbGrp intAbGrp A) := by
  let i : AbHom A (prodAbGrp intAbGrp A) := ⟨fun a => (intAbGrp.zero,a),fun _ _ => rfl⟩
  let p : AbHom (prodAbGrp intAbGrp A) intAbGrp := ⟨Prod.fst,fun _ _ => rfl⟩
  have h : IsShortExact i p := by
    refine ⟨fun x y h => congrArg Prod.snd h,fun n => ⟨(n,A.zero),rfl⟩,?_⟩
    rintro ⟨n,a⟩
    exact ⟨fun h => ⟨a,Prod.ext h.symm rfl⟩,by rintro ⟨b,h⟩; exact (congrArg Prod.fst h).symm⟩
  refine ⟨i,p,h,ext_fg A _ intAbGrp i p h.2.1 h.2.2 ?_ ?_⟩
  · letI := ag A; exact (fg A).2 inferInstance
  · have hn (m : ℕ) : nsmul intAbGrp m (1 : ℤ) = (m : ℤ) := by
      induction m with
      | zero => rfl
      | succ m ih => change Int.add (nsmul intAbGrp m (1 : ℤ)) 1 = _; rw [ih]; rfl
    refine ⟨[(1 : ℤ)],fun n => ⟨[n],?_⟩⟩
    change (n : ℤ) = Int.add (zsmul intAbGrp n (1 : ℤ)) 0
    cases n with
    | ofNat m =>
      change Int.ofNat m = Int.add (nsmul intAbGrp m (1 : ℤ)) 0
      rw [hn]
      rfl
    | negSucc m =>
      change Int.negSucc m = Int.add (Int.neg (nsmul intAbGrp (m+1) (1 : ℤ))) 0
      rw [hn]
      rfl

lemma rat_nsmul (n : ℕ) (x : ℚ) : nsmul ratAddGrp n x = (n : ℚ) * x := by
  induction n with
  | zero => simp [nsmul,ratAddGrp]
  | succ n ih =>
    change Rat.add (nsmul ratAddGrp n x) x = _
    change (HAdd.hAdd (α := ℚ) (β := ℚ) (γ := ℚ) (nsmul ratAddGrp n x) x) = _
    rw [ih,Nat.cast_succ,add_mul,one_mul]

lemma rat_zsmul (n : ℤ) (x : ℚ) : zsmul ratAddGrp n x = (n : ℚ) * x := by
  cases n with
  | ofNat n => simpa [zsmul] using rat_nsmul n x
  | negSucc n =>
    change Rat.neg (nsmul ratAddGrp (n+1) x) = _
    change Neg.neg (α := ℚ) (nsmul ratAddGrp (n+1) x) = _
    rw [rat_nsmul]
    simp [Int.cast_negSucc]
    ring

lemma list_den (l : List ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ c, (linComb ratAddGrp l c).den ∣ d := by
  induction l with
  | nil => exact ⟨1,by decide,fun c => by simp [linComb,ratAddGrp]⟩
  | cons x l ih =>
    obtain ⟨d,hd,ih⟩ := ih
    refine ⟨x.den * d,Nat.mul_pos x.den_pos hd,?_⟩
    intro c
    cases c with
    | nil => simp [linComb,ratAddGrp]
    | cons k c =>
      change (HAdd.hAdd (α := ℚ) (β := ℚ) (γ := ℚ) (zsmul ratAddGrp k x) (linComb ratAddGrp l c)).den ∣ _
      rw [rat_zsmul]
      exact (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul
        (by simpa using Rat.mul_den_dvd (k : ℚ) x) (ih c))

lemma rat_not_fg : ¬ IsFinitelyGenerated ratAddGrp := by
  rintro ⟨l,hl⟩
  obtain ⟨d,hd,h⟩ := list_den l
  obtain ⟨c,hc⟩ := hl (show ℚ from ((d+1 : ℕ) : ℚ)⁻¹)
  have hh := h c
  rw [← hc,Rat.inv_natCast_den_of_pos (Nat.succ_pos d)] at hh
  exact (Nat.not_succ_le_self d) (Nat.le_of_dvd hd hh)

def transport {G X : Type} [AddCommGroup G] (e : G ≃ X) : AbGrp where
  Carrier := X
  zero := e 0
  add a b := e (e.symm a + e.symm b)
  neg a := e (-e.symm a)
  add_assoc a b c := by simp [add_assoc]
  zero_add a := by simp
  add_comm a b := by simp [add_comm]
  add_left_neg a := by simp

def unitEquiv (p : ℕ) [Fact p.Prime] [NeZero p] :
    Additive (ZMod p)ˣ ≃ {x : Fin p // x.val ≠ 0} where
  toFun u := ⟨⟨(u.toMul.val).val,ZMod.val_lt _⟩, (ZMod.val_eq_zero _).not.mpr u.toMul.ne_zero⟩
  invFun x := Additive.ofMul (Units.mk0 (x.val.val : ZMod p)
    (fun h => x.property (by simpa [ZMod.val_natCast_of_lt x.val.isLt] using congrArg ZMod.val h)))
  left_inv u := Units.ext (ZMod.natCast_zmod_val _)
  right_inv x := Subtype.ext (Fin.ext (ZMod.val_natCast_of_lt x.val.isLt))

lemma unitGroup (p : ℕ) (hp : IsPrimeNat p) :
    ∃ (U : AbGrp) (hU : U.Carrier = {x : Fin p // x.val ≠ 0}),
      (∀ a b : {x : Fin p // x.val ≠ 0},
        (cast hU (U.add (cast hU.symm a) (cast hU.symm b))).val.val =
          (a.val.val * b.val.val) % p) ∧
      ∃ (i : AbHom U (prodAbGrp intAbGrp U)) (pr : AbHom (prodAbGrp intAbGrp U) intAbGrp),
        IsShortExact i pr ∧ IsFinitelyGenerated (prodAbGrp intAbGrp U) := by
  have h2 := hp.1
  letI : Fact p.Prime := ⟨Nat.prime_iff.mpr ⟨by omega,by simp [Nat.isUnit_iff]; omega,hp.2⟩⟩
  letI : NeZero p := ⟨by omega⟩
  haveI : Finite (transport (unitEquiv p)).Carrier := (inferInstance : Finite {x : Fin p // x.val ≠ 0})
  refine ⟨transport (unitEquiv p),rfl,?_, split_prod _⟩
  intro a b
  change (((a.val.val : ZMod p) * (b.val.val : ZMod p))).val = _
  rw [ZMod.val_mul,ZMod.val_natCast_of_lt a.val.isLt,ZMod.val_natCast_of_lt b.val.isLt]

lemma node_diff (p a b : ℕ) (hp : 0 < p) :
    (((a*a % p + p - b*b % p) % p : ℕ) : ZMod p) =
      (a : ZMod p)*(a : ZMod p) - (b : ZMod p)*(b : ZMod p) := by
  rw [ZMod.natCast_mod,Nat.cast_sub (by have := Nat.mod_lt (b*b) hp; omega),Nat.cast_add,
    ZMod.natCast_mod,ZMod.natCast_self,add_zero,ZMod.natCast_mod]
  push_cast
  rfl

lemma node_curve (p : ℕ) (hp : 0 < p) (s t : Fin p) :
    let q := normNode p hp s t
    onNodal p q.1 q.2.1 q.2.2 := by
  unfold normNode onNodal
  dsimp only
  rw [← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,node_diff p _ _ hp]
  ring

lemma node_point (p : ℕ) (hp : 0 < p) (h1 : 1 < p) (a : Fin p)
    (ha : (a.val : ZMod p) * (a.val : ZMod p) = 1) :
    normNode p hp a ⟨1,h1⟩ = (⟨0,hp⟩,⟨0,hp⟩,⟨1,h1⟩) := by
  have hd := node_diff p a.val 1 hp
  have hz : (a.val*a.val % p + p - 1*1 % p) % p = 0 := by
    have hh : (((a.val*a.val % p + p - 1*1 % p) % p : ℕ) : ZMod p) = 0 := by simpa [ha] using hd
    have hv := congrArg ZMod.val hh
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp),ZMod.val_zero] at hv
  apply Prod.ext
  · apply Fin.ext
    simp [normNode,show 1 % p = 1 from Nat.mod_eq_of_lt h1, show (a.val*a.val % p+p-1)%p = 0 by simpa [Nat.mod_eq_of_lt h1] using hz]
  · apply Prod.ext <;> apply Fin.ext <;>
      simp [normNode,show 1 % p = 1 from Nat.mod_eq_of_lt h1, show (a.val*a.val % p+p-1)%p = 0 by simpa [Nat.mod_eq_of_lt h1] using hz]

end OMA.P_mo_293921

open OMA.P_mo_293921

theorem OMA.solution : type_of% @OMA.S_mo_293921.main := by
  refine ⟨?_,⟨quot_fg,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro D o
    exact ⟨cls D,cls (restrictOpen D o),res D o,rfl,rfl,fun _ => rfl,res_surj D o,res_ker D o,
      quot_fg _ _ _ (res_surj D o)⟩
  · intro A S h
    exact sub_fg _ _ ⟨Subtype.val,fun _ _ => rfl⟩ Subtype.val_injective h
  · intro K E Q i p h
    exact ext_fg K E Q i p h.2.1 h.2.2
  · intro A B f g d _
    exact descent A B f g d
  · intro K E Q A B i p f g j d hs hk hq _ h ht hj
    have ha := descent A E f g d h (ext_fg K E Q i p hs.2.1 hs.2.2 hk hq) ht
    exact ⟨ha,quot_fg A B j hj ha⟩
  · intro p hp
    simp only
    have hpos : 0 < p := Nat.zero_lt_of_lt hp.1
    haveI : Finite (fpAddGrp p hpos).Carrier := (inferInstance : Finite (Fin p))
    refine ⟨by simp [onCuspidal], by simp [cuspidalGradZero], ?_, split_prod _⟩
    intro s t
    unfold normCusp onCuspidal
    dsimp only
    rw [← ZMod.natCast_eq_natCast_iff']
    simp only [Nat.cast_mul,ZMod.natCast_mod]
    ring
  · intro p hp h3
    simp only
    have hpos : 0 < p := by omega
    have h1 : 1 < p := by omega
    refine ⟨by simp [onNodal],by simp [nodalGradZero],node_curve p hpos,?_,?_,unitGroup p hp⟩
    · apply node_point
      simp
    · apply node_point
      change (((p-1 : ℕ) : ZMod p) * ((p-1 : ℕ) : ZMod p)) = 1
      rw [Nat.cast_sub (by omega : 1 ≤ p),ZMod.natCast_self,Nat.cast_one,zero_sub,neg_mul_neg,one_mul]
  · exact rat_not_fg
