import OMAStatements.S_mo_144293
import Mathlib.Tactic

open OMA.S_mo_144293

namespace OMA.P_mo_144293

variable {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}

def zeroHom (M N : GrMod A) : GrHom M N where
  fn := fun _ => N.zero
  map_zero := rfl
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_smul := fun c _ => (N.smul_zero_right c).symm
  map_act := fun a _ => (N.act_zero_right a).symm
  map_hom := fun n _ _ => N.isHom_zero n

def idHom (M : GrMod A) : GrHom M M where
  fn := id
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_act := fun _ _ => rfl
  map_hom := fun _ _ h => h

theorem castZero {F : Int → Type} (z : ∀ i, F i) {i j : Int} (h : i = j) :
    cast (congrArg F h) (z i) = z j := by
  cases h
  rfl

theorem castEqZero {F : Int → Type} (z : ∀ i, F i) {i j : Int}
    (h : i = j) {x : F i} : cast (congrArg F h) x = z j ↔ x = z i := by
  cases h
  rfl

def augMod (A : ConnGradedAlg k C) : GrMod A where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· * ·)
  act := fun a x => A.aug a * x
  isHom := fun _ _ => True
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_zero_right := mul_zero
  act_zero_right := fun _ => mul_zero _
  act_add_right := fun _ _ _ => mul_add _ _ _
  act_one := fun x => by simp [A.aug_one]
  act_mul := fun a b x => by rw [A.aug_mul, mul_assoc]
  isHom_zero := fun _ => trivial
  isHom_act := fun _ _ _ _ _ _ => trivial

theorem topDim (I : GrComplex A) (d : Int) (hm : IsMinimalComplex I)
    (ht : HasTopDeg I d) : HasInjDim I d := by
  constructor
  · intro M i hi f _
    refine ⟨zeroHom M _, fun x => ?_⟩
    dsimp [zeroHom]
    rw [(I.d _).map_zero, ht.1 i hi (f.fn x),
      castZero (fun j => (I.obj j).zero) (Int.sub_add_cancel i 1).symm]
  · refine ⟨I.obj d, idHom _, fun x => ht.1 (d + 1) (by omega) _, ?_⟩
    intro g
    by_contra! hg
    change ∀ x, (I.d (d - 1)).fn (g.fn x) =
      cast (congrArg (fun j => (I.obj j).carrier) (Int.sub_add_cancel d 1).symm) x at hg
    obtain ⟨n, x, hx, hx0⟩ := ht.2
    have hxg : g.fn x ≠ (I.obj (d - 1)).zero := by
      intro h
      apply hx0
      apply (castEqZero (fun j => (I.obj j).zero) (Int.sub_add_cancel d 1).symm).1
      rw [← hg x, h, (I.d _).map_zero]
    obtain ⟨_, a, _, ha, hd⟩ := hm (d - 1) n (g.fn x) (g.map_hom n x hx) hxg
    rw [← g.map_act, hg] at hd
    have hz := (castEqZero (fun j => (I.obj j).zero) (Int.sub_add_cancel d 1).symm).1 hd
    exact ha (by rw [← g.map_act, hz, g.map_zero])

theorem dualDim (I : GrComplex A) (L : DerivedLocalCohom A)
    (hz : ∀ M i, ExtZero M I i ↔ KZeroCohom (L.complex M) (-i))
    (hn : ∀ M i, ExtNonzero M I i ↔ KNonzeroCohom (L.complex M) (-i)) :
    HasInjDim I 0 := by
  constructor
  · intro M i hi
    apply (hz M i).2
    intro x _
    refine ⟨(L.complex M).zero _, ?_⟩
    rw [(L.complex M).d_zero, L.concentrated_nonneg M (-i) (by omega) x,
      castZero (L.complex M).zero (Int.sub_add_cancel (-i) 1).symm]
  · refine ⟨augMod A, (hn _ 0).2 ?_⟩
    simpa using L.h0_detects_torsion (augMod A) (1 : k)
      ⟨1, fun m a hm ha => by change A.aug a * 1 = 0; simp [A.aug_pos m a hm ha]⟩
      (by change (1 : k) ≠ 0; exact one_ne_zero)

theorem dimUnique (I : GrComplex A) {a b : Int} (ha : HasInjDim I a)
    (hb : HasInjDim I b) : a = b := by
  have bound {p q : Int} (hp : HasInjDim I p) (hq : HasInjDim I q) : p ≤ q := by
    by_contra! h
    obtain ⟨M, f, hf, hne⟩ := hp.2
    obtain ⟨g, hg⟩ := hq.1 M p h f hf
    obtain ⟨x, hx⟩ := hne g
    exact hx (hg x)
  exact le_antisymm (bound ha hb) (bound hb ha)

theorem bottomCohom (I : GrComplex A) (a : Int) (hm : IsMinimalComplex I)
    (hb : HasBottomDeg I a) : HasNonzeroCohom I a := by
  obtain ⟨n, x, hx, hx0⟩ := hb.2
  obtain ⟨_, b, _, hn, hd⟩ := hm a n x hx hx0
  refine ⟨_, hd, fun y hy => hn ?_⟩
  rw [hb.1 _ (by omega) y, (I.d _).map_zero,
    ← castZero (fun j => (I.obj j).zero) (Int.sub_add_cancel a 1).symm] at hy
  simpa using hy.symm

theorem cohomBound (I : GrComplex A) {a i : Int} (hb : HasBottomDeg I a)
    (hn : HasNonzeroCohom I i) : a ≤ i := by
  by_contra! hi
  obtain ⟨x, _, hx⟩ := hn
  apply hx (I.obj (i - 1)).zero
  rw [(I.d _).map_zero, hb.1 i hi x,
    castZero (fun j => (I.obj j).zero) (Int.sub_add_cancel i 1).symm]

def baseAlg (k : Type) [Field k] : ConnGradedAlg k k where
  smul := (· * ·)
  one := 1
  mul := (· * ·)
  isHom := fun n a => n = 0 ∨ a = 0
  aug := id
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_add_left := add_mul
  mul_add_right := mul_add
  smul_one := one_mul
  smul_zero := zero_mul
  smul_add := mul_add
  smul_mul_left := mul_assoc
  smul_mul_right := fun c a b => by rw [← mul_assoc, mul_comm a c, mul_assoc]
  isHom_zero := fun _ => Or.inr rfl
  isHom_one := Or.inl rfl
  isHom_mul := by
    rintro m n a b (rfl | rfl) (rfl | rfl) <;> simp [*]
  aug_one := rfl
  aug_add := fun _ _ => rfl
  aug_mul := fun _ _ => rfl
  aug_pos := fun n _ hn h => h.resolve_left (by omega)

def Slice (k : Type) [Field k] (i : Int) :=
  {x : k × k // (i ≠ -1 → x.1 = 0) ∧ (i ≠ -1 ∧ i ≠ 0 → x.2 = 0)}

def sampleZero (k : Type) [Field k] (i : Int) : Slice k i := ⟨(0, 0), by simp⟩

def sampleObj (k : Type) [Field k] (i : Int) : GrMod (baseAlg k) where
  carrier := Slice k i
  zero := sampleZero k i
  add := fun x y => ⟨(x.val.1 + y.val.1, x.val.2 + y.val.2),
    fun h => by simp [x.property.1 h, y.property.1 h],
    fun h => by simp [x.property.2 h, y.property.2 h]⟩
  neg := fun x => ⟨(-x.val.1, -x.val.2),
    fun h => by simp [x.property.1 h], fun h => by simp [x.property.2 h]⟩
  smul := fun _ _ => sampleZero k i
  act := fun _ x => x
  isHom := fun _ x => x.val.2 = 0 ∨ i ≠ -1
  add_assoc := fun x y z => Subtype.ext (Prod.ext (add_assoc ..) (add_assoc ..))
  zero_add := fun x => Subtype.ext (Prod.ext (zero_add _) (zero_add _))
  add_zero := fun x => Subtype.ext (Prod.ext (add_zero _) (add_zero _))
  neg_add_cancel := fun x => Subtype.ext (Prod.ext (neg_add_cancel _) (neg_add_cancel _))
  add_comm := fun x y => Subtype.ext (Prod.ext (add_comm ..) (add_comm ..))
  smul_zero_right := fun _ => rfl
  act_zero_right := fun _ => rfl
  act_add_right := fun _ _ _ => rfl
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  isHom_zero := fun _ => Or.inl rfl
  isHom_act := fun _ _ _ _ _ h => h

def sampleD (k : Type) [Field k] (i : Int) : GrHom (sampleObj k i) (sampleObj k (i + 1)) where
  fn := fun x => ⟨(0, if i = -1 then x.val.2 else 0), fun _ => rfl,
    fun h => if hi : i = -1 then (h.2 (by omega)).elim else if_neg hi⟩
  map_zero := by apply Subtype.ext; change (0, if i = -1 then (0 : k) else 0) = (0, 0); simp
  map_add := by
    intro x y
    apply Subtype.ext
    change (0, if i = -1 then x.val.2 + y.val.2 else 0) =
      (0 + 0, (if i = -1 then x.val.2 else 0) + (if i = -1 then y.val.2 else 0))
    split <;> simp
  map_smul := fun _ _ => by
    apply Subtype.ext
    change (0, if i = -1 then (0 : k) else 0) = (0, 0)
    simp
  map_act := fun _ _ => rfl
  map_hom := by
    intro n x hx
    change (if i = -1 then x.val.2 else 0) = 0 ∨ i + 1 ≠ -1
    by_cases hi : i = -1
    · exact Or.inr (by omega)
    · exact Or.inl (if_neg hi)

def sample (k : Type) [Field k] : GrComplex (baseAlg k) where
  obj := sampleObj k
  d := sampleD k
  d_comp := by
    intro i x
    apply Subtype.ext
    change (0, if i + 1 = -1 then (if i = -1 then x.val.2 else 0) else 0) = (0, 0)
    split
    · rw [if_neg (by omega)]
    · rfl

theorem sampleTrivial (i : Int) (h₁ : i ≠ -1) (h₂ : i ≠ 0) (x : Slice k i) :
    x = sampleZero k i :=
  Subtype.ext (Prod.ext (x.property.1 h₁) (x.property.2 ⟨h₁, h₂⟩))

theorem sampleWitness (k : Type) [Field k] :
    IsMinimalComplex (sample k) ∧ HasBottomDeg (sample k) (-1) ∧
    HasTopDeg (sample k) 0 ∧ (∀ i, i ≠ -1 → HasZeroCohom (sample k) i) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i n x hx hne
    refine ⟨0, 1, Or.inl rfl, hne, Subtype.ext (Prod.ext rfl ?_)⟩
    change (if i = -1 then x.val.2 else 0) = 0
    rcases hx with h | h
    · simp [h]
    · exact if_neg h
  · intro i hi x
    exact sampleTrivial i (by omega) (by omega) x
  · refine ⟨0, ⟨(1, 0), by simp⟩, Or.inl rfl, ?_⟩
    intro h
    exact one_ne_zero (congrArg (fun x : Slice k (-1) => x.val.1) h)
  · intro i hi x
    exact sampleTrivial i (by omega) (by omega) x
  · refine ⟨0, ⟨(0, 1), by simp⟩, Or.inr (by omega), ?_⟩
    intro h
    exact one_ne_zero (congrArg (fun x : Slice k 0 => x.val.2) h)
  · intro i hi x _
    by_cases h : i = 0
    · subst i
      refine ⟨⟨x.val, by simp⟩, Subtype.ext ?_⟩
      change (0, if (0 : Int) - 1 = -1 then x.val.2 else 0) = x.val
      exact Prod.ext (x.property.1 (by omega)).symm (by simp)
    · let I := sample k
      change ∃ y : (I.obj (i - 1)).carrier, (I.d (i - 1)).fn y =
        cast (congrArg (fun j => (I.obj j).carrier) (Int.sub_add_cancel i 1).symm) x
      have hx : x = (I.obj i).zero := sampleTrivial i hi h x
      exact ⟨(I.obj (i - 1)).zero, ((I.d _).map_zero).trans
        ((congrArg _ hx).trans (castZero (fun j => (I.obj j).zero)
          (Int.sub_add_cancel i 1).symm)).symm⟩

end OMA.P_mo_144293

open OMA.P_mo_144293

theorem OMA.solution : type_of% @OMA.S_mo_144293.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k C _ _ A R B
    have l := dualDim B.resL B.locL B.localDualityL_zero B.localDualityL_nonzero
    have r := dualDim B.resR B.locR B.localDualityR_zero B.localDualityR_nonzero
    exact ⟨l, r, fun _ _ hl hr => ⟨(dimUnique _ hl l).trans (dimUnique _ hr r).symm, dimUnique _ hl l⟩⟩
  · intro k C _ _ A I d hm ht
    exact topDim I d hm ht
  · intro k C _ _ A R B aL dL aR dR hbl htl hbr htr
    have l := dimUnique _ (topDim _ _ B.minL htl)
      (dualDim B.resL B.locL B.localDualityL_zero B.localDualityL_nonzero)
    have r := dimUnique _ (topDim _ _ B.minR htr)
      (dualDim B.resR B.locR B.localDualityR_zero B.localDualityR_nonzero)
    have hl := (B.qisL_nonzero aL).1 (bottomCohom _ _ B.minL hbl)
    have hr := (B.qisR_nonzero aR).1 (bottomCohom _ _ B.minR hbr)
    have ha := le_antisymm (cohomBound _ hbl ((B.qisL_nonzero aR).2 hr))
      (cohomBound _ hbr ((B.qisR_nonzero aL).2 hl))
    exact ⟨l.trans r.symm, l, ha, by rw [l, r, ha]⟩
  · intro k _
    obtain ⟨hm, hb, ht, hz⟩ := sampleWitness k
    exact ⟨k, inferInstance, baseAlg k, sample k, hm, hb, ht,
      bottomCohom _ _ hm hb, hz, topDim _ _ hm ht⟩
