import OMAStatements.S_mo_361408
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_361408

namespace OMA.P_mo_361408

variable {R : RingData}

def acg (M : RMod R) : AddCommGroup M.carrier :=
  letI : Zero M.carrier := ⟨M.zero⟩
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  { add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := fun x => (M.add_comm x M.zero).trans (M.zero_add x)
    add_comm := M.add_comm
    neg_add_cancel := M.add_left_neg
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem sub_self' (M : RMod R) (x : M.carrier) : M.add x (M.neg x) = M.zero :=
  (M.add_comm _ _).trans (M.add_left_neg x)

theorem sub_zero' (M : RMod R) (x : M.carrier) : M.add x (M.neg M.zero) = x := by
  letI := acg M
  show x + -0 = x
  rw [neg_zero, add_zero]

theorem eq_of_sub (M : RMod R) {a b : M.carrier} (h : M.add a (M.neg b) = M.zero) : a = b := by
  letI := acg M
  have h' : a + -b = 0 := h
  rw [← sub_eq_add_neg] at h'
  exact sub_eq_zero.mp h'

theorem hom_zero {M N : RMod R} (f : RHom M N) : f.toFun M.zero = N.zero := by
  letI := acg N
  have h : f.toFun M.zero + f.toFun M.zero = f.toFun M.zero + 0 := by
    show N.add _ _ = N.add _ N.zero
    rw [← f.map_add, M.zero_add, N.add_comm, N.zero_add]
  exact add_left_cancel h

theorem hom_neg {M N : RMod R} (f : RHom M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  letI := acg N
  have h : f.toFun (M.neg x) + f.toFun x = 0 := by
    show N.add _ _ = N.zero
    rw [← f.map_add, M.add_left_neg, hom_zero]
  exact eq_neg_of_add_eq_zero_left h

theorem inj_of_ker {M N : RMod R} (f : RHom M N) (h : ∀ x, f.toFun x = N.zero → x = M.zero) :
    IsRInjective f := by
  intro a b hab
  apply eq_of_sub M
  apply h
  rw [f.map_add, hom_neg, hab]
  exact sub_self' N _

theorem coker_eq {M N : RMod R} (f : RHom M N) (a b : N.carrier)
    (h : Quot.mk (CokerRel f) a = Quot.mk (CokerRel f) b) :
    ∃ x, N.add a (N.neg b) = f.toFun x := by
  let P : Quot (CokerRel f) → Prop := Quot.lift (fun c => ∃ x, N.add a (N.neg c) = f.toFun x) (by
    intro c₁ c₂ ⟨y, hy⟩
    apply propext
    letI := acg N
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨M.add x y, ?_⟩
      rw [f.map_add, ← hx, ← hy]
      show a + -c₂ = (a + -c₁) + (c₁ + -c₂)
      abel
    · rintro ⟨x, hx⟩
      refine ⟨M.add x (M.neg y), ?_⟩
      rw [f.map_add, hom_neg, ← hx, ← hy]
      show a + -c₁ = (a + -c₂) + -(c₁ + -c₂)
      abel)
  have h1 : P (Quot.mk _ a) := ⟨M.zero, by rw [sub_self', hom_zero]⟩
  rw [h] at h1
  exact h1

theorem gbij {A B C : RMod R} {f : RHom A B} {g : RHom B C} (hs : IsShortExact f g)
    (hA : ∀ a, f.toFun a = B.zero) : IsRBijective g := by
  refine ⟨inj_of_ker g ?_, hs.2.1⟩
  intro y hy
  obtain ⟨a, ha⟩ := (hs.2.2 y).mp hy
  rw [← ha, hA]

theorem fbij {A B C : RMod R} {f : RHom A B} {g : RHom B C} (hs : IsShortExact f g)
    (hC : ∀ b, g.toFun b = C.zero) : IsRBijective f :=
  ⟨hs.1, fun y => (hs.2.2 y).mp (hC y)⟩

theorem fzero {A B C : RMod R} {f : RHom A B} {g : RHom B C} (hs : IsShortExact f g)
    (hg : IsRInjective g) (a : A.carrier) : f.toFun a = B.zero := by
  apply hg
  rw [(hs.2.2 (f.toFun a)).mpr ⟨a, rfl⟩, hom_zero]

theorem part1_ses (D : MayerVietorisCoverData R) :
    IsShortExact (mvCokerToPi2 D) (mvPi2ToKer D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quot.ind with
    | _ y₁ =>
      induction q₂ using Quot.ind with
      | _ y₂ =>
        have h' : D.j2.toFun y₁ = D.j2.toFun y₂ := h
        have hz : D.j2.toFun ((directSum D.H2A D.H2B).add y₁ ((directSum D.H2A D.H2B).neg y₂))
            = D.pi2X.zero := by
          rw [D.j2.map_add, hom_neg, h']
          exact sub_self' _ _
        obtain ⟨x, hx⟩ := (D.exact_H2AB _).mp hz
        exact Quot.sound ⟨x, hx.symm⟩
  · intro y
    obtain ⟨x, hx⟩ := (D.exact_H1C y.val).mp y.property
    exact ⟨x, Subtype.ext hx⟩
  · intro y
    constructor
    · intro h
      have h' : D.bdry.toFun y = D.H1C.zero := congrArg Subtype.val h
      obtain ⟨x, hx⟩ := (D.exact_pi2 y).mp h'
      exact ⟨Quot.mk _ x, hx⟩
    · rintro ⟨q, hq⟩
      induction q using Quot.ind with
      | _ x =>
        apply Subtype.ext
        exact (D.exact_pi2 y).mpr ⟨x, hq⟩

theorem part1 (D : MayerVietorisCoverData R) :
      IsShortExact (mvCokerToPi2 D) (mvPi2ToKer D) ∧
      ((IsTrivialMod D.H2A ∧ IsTrivialMod D.H2B) → IsRBijective (mvPi2ToKer D)) ∧
      (IsRBijective (mvPi2ToKer D) ↔ IsZeroRHom D.j2) ∧
      (IsZeroRHom D.j2 ↔ IsRSurjective D.alpha2) ∧
      (IsRSurjective D.alpha2 ↔ IsTrivialMod (cokerMod D.alpha2)) := by
  have hs := part1_ses D
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hA, hB⟩
    apply gbij hs
    intro q
    induction q using Quot.ind with
    | _ y =>
      have hy : y = (directSum D.H2A D.H2B).zero := Prod.ext (hA y.1) (hB y.2)
      show D.j2.toFun y = _
      rw [hy, hom_zero]
  · constructor
    · intro hb y
      exact fzero hs hb.1 (Quot.mk _ y)
    · intro hz
      apply gbij hs
      intro q
      induction q using Quot.ind with
      | _ y => exact hz y
  · constructor
    · intro hz y
      exact (D.exact_H2AB y).mp (hz y)
    · intro hs' y
      obtain ⟨x, hx⟩ := hs' y
      exact (D.exact_H2AB y).mpr ⟨x, hx⟩
  · constructor
    · intro hsurj q
      induction q using Quot.ind with
      | _ y =>
        obtain ⟨x, hx⟩ := hsurj y
        apply Quot.sound
        refine ⟨x, ?_⟩
        rw [sub_zero', hx]
    · intro ht y
      obtain ⟨x, hx⟩ := coker_eq D.alpha2 y _ (ht (Quot.mk _ y))
      rw [sub_zero'] at hx
      exact ⟨x, hx.symm⟩

theorem part2a (C : ChainComplex3 R) (hC : IsTrivialMod C.C2) :
    IsTrivialMod (chainH2 C) ∧ IsRBijective (chainH1Proj C) := by
  refine ⟨fun x => Subtype.ext (hC x.val), ?_, ?_⟩
  · intro x₁ x₂ h
    obtain ⟨c, hc⟩ := coker_eq (chainD2Lift C) x₁ x₂ h
    apply eq_of_sub (kerMod C.d1)
    rw [hc, hC c, hom_zero]
  · intro q
    induction q using Quot.ind with
    | _ y => exact ⟨y, rfl⟩

theorem part2b (T : ThreePieceAsphericalData R) :
    ((IsTrivialMod (chainH2 T.row0) ∨ IsRInjective T.d2) → IsRBijective T.filtIncl) ∧
    (IsTrivialMod (chainH1 T.row1) → IsRBijective T.filtProj) := by
  constructor
  · intro h
    apply fbij T.filt_exact
    intro p
    apply Subtype.ext
    rcases h with ht | hi
    · exact ht _
    · exact hi _ _ ((T.filtProj.toFun p).property.trans (hom_zero T.d2).symm)
  · intro ht
    apply gbij T.filt_exact
    intro a
    rw [ht a]
    exact hom_zero _

def triv (R : RingData) : RMod R where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

def intMod : RMod intRing where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

theorem intMod_nontriv : ¬ IsTrivialMod intMod := fun h =>
  absurd (h (1 : Int)) (by decide : ¬ ((1 : Int) = 0))

def toTriv (M : RMod R) : RHom M (triv R) where
  toFun _ := ()
  map_add _ _ := rfl
  map_smul _ _ := rfl

def toTriv2 (M : RMod R) : RHom M (directSum (triv R) (triv R)) where
  toFun _ := ((), ())
  map_add _ _ := rfl
  map_smul _ _ := rfl

def idInt : RHom intMod intMod where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def D1 : MayerVietorisCoverData intRing where
  H2C := triv intRing
  H2A := triv intRing
  H2B := triv intRing
  pi2X := intMod
  H1C := intMod
  H1A := triv intRing
  H1B := triv intRing
  alpha2 := toTriv2 _
  j2 :=
    { toFun := fun _ => (0 : Int)
      map_add := fun _ _ => rfl
      map_smul := fun r _ => (Int.mul_zero r).symm }
  bdry := idInt
  psi1 := toTriv2 _
  exact_H2AB := fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_pi2 := fun _ => ⟨fun h => ⟨((), ()), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  exact_H1C := fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩

def D2 : MayerVietorisCoverData intRing where
  H2C := triv intRing
  H2A := intMod
  H2B := triv intRing
  pi2X := intMod
  H1C := triv intRing
  H1A := triv intRing
  H1B := triv intRing
  alpha2 :=
    { toFun := fun _ => ((0 : Int), ())
      map_add := fun _ _ => rfl
      map_smul := fun r _ => Prod.ext (Int.mul_zero r).symm rfl }
  j2 :=
    { toFun := fun y => y.1
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  bdry := toTriv _
  psi1 := toTriv2 _
  exact_H2AB := fun y => ⟨fun h => ⟨(), Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ => by subst h; rfl⟩
  exact_pi2 := fun y => ⟨fun _ => ⟨(y, ()), rfl⟩, fun _ => rfl⟩
  exact_H1C := fun _ => ⟨fun _ => ⟨(0 : Int), rfl⟩, fun _ => rfl⟩

def row0 : ChainComplex3 intRing where
  C2 := intMod
  C1 := triv intRing
  C0 := triv intRing
  d2 := toTriv _
  d1 := toTriv _
  dd_zero _ := rfl

def row1 : ChainComplex3 intRing where
  C2 := triv intRing
  C1 := triv intRing
  C0 := triv intRing
  d2 := toTriv _
  d1 := toTriv _
  dd_zero _ := rfl

def tD2 : RHom (chainH2 row0) (chainH0 row1) where
  toFun _ := (chainH0 row1).zero
  map_add _ _ := rfl
  map_smul _ _ := rfl

def tIncl : RHom (chainH1 row1) intMod where
  toFun _ := (0 : Int)
  map_add _ _ := rfl
  map_smul r _ := (Int.mul_zero r).symm

def tProj : RHom intMod (kerMod tD2) where
  toFun n := ⟨⟨n, rfl⟩, rfl⟩
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem row1_H1_triv : IsTrivialMod (chainH1 row1) := by
  intro q
  induction q using Quot.ind with
  | _ a => exact congrArg (Quot.mk _) (Subtype.ext rfl)

def T3 : ThreePieceAsphericalData intRing where
  row0 := row0
  row1 := row1
  pi2X := intMod
  d2 := tD2
  filtIncl := tIncl
  filtProj := tProj
  filt_exact := by
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ _
      rw [row1_H1_triv x₁, row1_H1_triv x₂]
    · intro y
      exact ⟨y.val.val, Subtype.ext (Subtype.ext rfl)⟩
    · intro y
      constructor
      · intro h
        have h' : y = (0 : Int) := congrArg (fun z => z.val.val) h
        exact ⟨(chainH1 row1).zero, h'.symm⟩
      · rintro ⟨_, hx⟩
        subst hx
        rfl

end OMA.P_mo_361408

open OMA.P_mo_361408 in
theorem OMA.solution : type_of% @OMA.S_mo_361408.main := by
  refine ⟨fun R D => part1 D, ⟨fun R C hC => part2a C hC, fun R T => part2b T⟩, ?_, ?_, ?_⟩
  · exact ⟨D1, fun _ => rfl, fun _ => rfl, intMod_nontriv, (part1 D1).2.1 ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · refine ⟨D2, fun x => Subtype.ext rfl, intMod_nontriv, ?_⟩
    rintro ⟨hi, _⟩
    exact absurd (hi (1 : Int) (0 : Int) rfl) (by decide : ¬ ((1 : Int) = 0))
  · refine ⟨T3, row1_H1_triv, ?_, intMod_nontriv, (part2b T3).2 row1_H1_triv⟩
    intro h
    have h1 := congrArg Subtype.val (h ⟨(1 : Int), rfl⟩)
    exact absurd h1 (by decide : ¬ ((1 : Int) = 0))
