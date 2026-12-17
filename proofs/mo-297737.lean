import OMAStatements.S_mo_297737
import Mathlib

open OMA.S_mo_297737

namespace OMA.P_mo_297737

theorem eext {a b : EisensteinInt} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

@[simp] theorem re_mul (a b : EisensteinInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem im_mul (a b : EisensteinInt) :
    (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl
@[simp] theorem re_add (a b : EisensteinInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem im_add (a b : EisensteinInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem re_one : (1 : EisensteinInt).re = 1 := rfl
@[simp] theorem im_one : (1 : EisensteinInt).im = 0 := rfl
@[simp] theorem re_zero : (0 : EisensteinInt).re = 0 := rfl
@[simp] theorem im_zero : (0 : EisensteinInt).im = 0 := rfl

theorem natCast_eq (n : ℕ) : (n : EisensteinInt) = ⟨n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    apply eext <;> simp

theorem mem_order (m : ℕ) (x : EisensteinInt) : x ∈ eisensteinOrder m ↔ (m : ℤ) ∣ x.im := Iff.rfl

theorem mem_cond (m : ℕ) (x : EisensteinInt) :
    x ∈ conductorIdeal (eisensteinOrder m) ↔ (m : ℤ) ∣ x.re ∧ (m : ℤ) ∣ x.im := by
  constructor
  · intro h
    have h1 : (m : ℤ) ∣ (x * 1).im := h 1
    have h2 : (m : ℤ) ∣ (x * ⟨0, 1⟩).im := h ⟨0, 1⟩
    simp at h1 h2
    refine ⟨?_, h1⟩
    have := dvd_add h2 h1
    simpa using this
  · rintro ⟨h1, h2⟩ r
    show (m : ℤ) ∣ (x * r).im
    rw [im_mul]
    exact dvd_sub (dvd_add (h1.mul_right _) (h2.mul_right _)) (h2.mul_right _)

theorem mem_condSub {R : Type} [CommRing R] (O : Subring R) (x : O) :
    x ∈ conductorSubIdeal O ↔ (x : R) ∈ conductorIdeal O := Iff.rfl

theorem cond_mem_O {R : Type} [CommRing R] (O : Subring R) {c : R} (hc : c ∈ conductorIdeal O) :
    c ∈ O := by
  have := hc 1; rwa [mul_one] at this

/-- The auxiliary ideal used for `comap (map I) = I`. -/
def condK {R : Type} [CommRing R] (O : Subring R) (I : Ideal O) : Ideal R where
  carrier := {y : R | ∀ c : R, ∀ hc : c ∈ conductorIdeal O, (⟨c * y, hc y⟩ : O) ∈ I}
  add_mem' := fun {a b} ha hb c hc => by
    have e : (⟨c * (a + b), hc (a + b)⟩ : O) = ⟨c * a, hc a⟩ + ⟨c * b, hc b⟩ :=
      Subtype.ext (mul_add _ _ _)
    rw [e]; exact I.add_mem (ha c hc) (hb c hc)
  zero_mem' := fun c hc => by
    have e : (⟨c * 0, hc 0⟩ : O) = 0 := Subtype.ext (mul_zero _)
    rw [e]; exact I.zero_mem
  smul_mem' := fun r y hy c hc => by
    have hcr : c * r ∈ conductorIdeal O := (conductorIdeal O).mul_mem_right r hc
    have e : (⟨c * (r • y), hc (r • y)⟩ : O) = ⟨c * r * y, hcr y⟩ :=
      Subtype.ext (by simp [smul_eq_mul, mul_assoc])
    rw [e]; exact hy (c * r) hcr

theorem one_split {R : Type} [CommRing R] (O : Subring R) (I : Ideal O)
    (h : I ⊔ conductorSubIdeal O = ⊤) :
    ∃ i ∈ I, ∃ c ∈ conductorSubIdeal O, i + c = 1 := by
  have : (1 : O) ∈ I ⊔ conductorSubIdeal O := by rw [h]; trivial
  obtain ⟨i, hi, c, hc, e⟩ := Submodule.mem_sup.1 this
  exact ⟨i, hi, c, hc, e⟩

theorem comap_map {R : Type} [CommRing R] (O : Subring R) (I : Ideal O)
    (h : I ⊔ conductorSubIdeal O = ⊤) :
    Ideal.comap O.subtype (Ideal.map O.subtype I) = I := by
  apply le_antisymm _ (Ideal.le_comap_map)
  intro x hx
  have hle : Ideal.map O.subtype I ≤ condK O I := by
    rw [Ideal.map_le_iff_le_comap]
    intro i hi c hc
    have e : (⟨c * (O.subtype i), hc _⟩ : O) = ⟨c, cond_mem_O O hc⟩ * i := rfl
    rw [e]; exact I.mul_mem_left _ hi
  have hxK : (x : R) ∈ condK O I := hle hx
  obtain ⟨i, hi, c, hc, e⟩ := one_split O I h
  have h1 : (⟨(c : R) * x, ((mem_condSub O c).1 hc) x⟩ : O) ∈ I := hxK c hc
  have e2 : x = x * i + ⟨(c : R) * x, ((mem_condSub O c).1 hc) x⟩ := by
    have eR : (i : R) + c = 1 := by rw [← Subring.coe_add, e]; rfl
    apply Subtype.ext
    simp only [Subring.coe_add, Subring.coe_mul]
    linear_combination (-(x : R)) * eR
  rw [e2]
  exact I.add_mem (I.mul_mem_left _ hi) h1

theorem part2 (R : Type) [CommRing R] (O : Subring R) (I : Ideal O)
    (h : I ⊔ conductorSubIdeal O = ⊤) :
    Ideal.map O.subtype I ⊔ conductorIdeal O = ⊤ ∧
      Ideal.comap O.subtype (Ideal.map O.subtype I) = I ∧
      Nonempty (O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I) ∧
      Nat.card (O ⧸ I) = Nat.card (R ⧸ Ideal.map O.subtype I) := by
  obtain ⟨i, hi, c, hc, e⟩ := one_split O I h
  have hcR : (c : R) ∈ conductorIdeal O := hc
  have hiR : (i : R) ∈ Ideal.map O.subtype I := Ideal.mem_map_of_mem O.subtype hi
  have eR : (i : R) + c = 1 := by rw [← Subring.coe_add, e]; rfl
  have hcm := comap_map O I h
  let f : O →+* R ⧸ Ideal.map O.subtype I := (Ideal.Quotient.mk _).comp O.subtype
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hrc : (c : R) * r ∈ O := hcR r
    refine ⟨⟨(c : R) * r, hrc⟩, ?_⟩
    show Ideal.Quotient.mk _ ((c : R) * r) = Ideal.Quotient.mk _ r
    rw [Ideal.Quotient.eq]
    have : (c : R) * r - r = -(r * i) := by
      have : r = r * (i + c) := by rw [eR, mul_one]
      nth_rewrite 2 [this]; ring
    rw [this]
    exact (Ideal.map O.subtype I).neg_mem ((Ideal.map O.subtype I).mul_mem_left r hiR)
  have hker : RingHom.ker f = I := by
    show RingHom.ker ((Ideal.Quotient.mk _).comp O.subtype) = I
    rw [← RingHom.comap_ker, Ideal.mk_ker, hcm]
  let E : O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  refine ⟨?_, hcm, ⟨E⟩, Nat.card_congr E.toEquiv⟩
  rw [Ideal.eq_top_iff_one, ← eR]
  exact Submodule.add_mem_sup hiR hcR

theorem part3 (R : Type) [CommRing R] (O : Subring R) (J : Ideal R)
    (h : J ⊔ conductorIdeal O = ⊤) :
    Ideal.comap O.subtype J ⊔ conductorSubIdeal O = ⊤ ∧
      Ideal.map O.subtype (Ideal.comap O.subtype J) = J := by
  have : (1 : R) ∈ J ⊔ conductorIdeal O := by rw [h]; trivial
  obtain ⟨j, hj, c, hc, e⟩ := Submodule.mem_sup.1 this
  have hcO : c ∈ O := cond_mem_O O hc
  have hjO : j ∈ O := by
    have : j = 1 - c := by rw [← e]; ring
    rw [this]; exact O.sub_mem O.one_mem hcO
  have hjc : (⟨j, hjO⟩ : O) ∈ Ideal.comap O.subtype J := hj
  refine ⟨?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    have e' : (1 : O) = ⟨j, hjO⟩ + ⟨c, hcO⟩ := Subtype.ext (by simp [e])
    rw [e']
    exact Submodule.add_mem_sup hjc hc
  · apply le_antisymm Ideal.map_comap_le
    intro y hy
    have hy' : y = y * j + y * c := by rw [← mul_add, e, mul_one]
    rw [hy']
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem O.subtype hjc)) ?_
    have hyc : y * c ∈ O := by rw [mul_comm]; exact hc y
    have : (⟨y * c, hyc⟩ : O) ∈ Ideal.comap O.subtype J := J.mul_mem_right c hy
    exact Ideal.mem_map_of_mem O.subtype this

theorem part1 (R : Type) [CommRing R] (O : Subring R) [O.toAddSubgroup.FiniteIndex] :
    O.toAddSubgroup.index ≠ 0 ∧ ((O.toAddSubgroup.index : R) ∈ conductorIdeal O) := by
  refine ⟨AddSubgroup.FiniteIndex.index_ne_zero, fun r => ?_⟩
  have := O.toAddSubgroup.nsmul_index_mem r
  rw [nsmul_eq_mul] at this
  exact this

theorem part4 (R : Type) [CommRing R] (O : Subring R) :
    MonoidHom.ker (Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom) ≤
        unitSubgroup O ∧
      (Finite (R ⧸ conductorIdeal O)ˣ →
        (unitSubgroup O).FiniteIndex ∧
        (unitSubgroup O).index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ) := by
  set φ := Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom with hφ
  have key : ∀ u : Rˣ, u ∈ φ.ker → (u : R) ∈ O := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu
    have h2 : Ideal.Quotient.mk (conductorIdeal O) (u : R) = 1 := by
      have := congrArg Units.val hu
      simpa [hφ] using this
    have h3 : (u : R) - 1 ∈ conductorIdeal O := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h2, map_one, sub_self]
    have h4 := cond_mem_O O h3
    have e : (u : R) = ((u : R) - 1) + 1 := by ring
    rw [e]; exact O.add_mem h4 O.one_mem
  have hk : φ.ker ≤ unitSubgroup O := fun u hu => ⟨key u hu, key u⁻¹ (φ.ker.inv_mem hu)⟩
  refine ⟨hk, fun hfin => ?_⟩
  have hd : (unitSubgroup O).index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ := by
    have h1 := Subgroup.index_dvd_of_le hk
    rw [Subgroup.index_ker] at h1
    exact h1.trans (Subgroup.card_subgroup_dvd_card _)
  refine ⟨⟨fun h0 => ?_⟩, hd⟩
  rw [h0, zero_dvd_iff] at hd
  exact (Nat.card_pos (α := (R ⧸ conductorIdeal O)ˣ)).ne' hd

theorem part5 (R : Type) [CommRing R] (O : Subring R) (I : Ideal O) :
    O ≤ multiplierRing O I ∧
      (∀ a : O, (∀ r : R, r * (a : R) = 0 → r = 0) →
        I = Ideal.span {a} → multiplierRing O I = O) := by
  have hle : O ≤ multiplierRing O I := by
    intro r hr
    show ∀ x ∈ I, ∃ y ∈ I, r * (x : R) = (y : R)
    intro x hx
    exact ⟨⟨r, hr⟩ * x, I.mul_mem_left _ hx, rfl⟩
  refine ⟨hle, fun a ha hI => le_antisymm ?_ hle⟩
  intro r hr
  have hr' : ∀ x ∈ I, ∃ y ∈ I, r * (x : R) = (y : R) := hr
  have haI : a ∈ I := by rw [hI]; exact Ideal.mem_span_singleton_self a
  obtain ⟨y, hy, hry⟩ := hr' a haI
  rw [hI, Ideal.mem_span_singleton'] at hy
  obtain ⟨o, rfl⟩ := hy
  have h0 : r - o = 0 := ha _ (by rw [sub_mul, hry]; simp)
  have : r = o := sub_eq_zero.1 h0
  rw [this]; exact o.2

/-- Reduction of the real part modulo `m`. -/
def rho (m : ℕ) : eisensteinOrder m →+* ZMod m where
  toFun x := (((x : EisensteinInt).re : ℤ) : ZMod m)
  map_one' := by simp
  map_mul' x y := by
    have hx : (((x : EisensteinInt).im : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 x.2
    simp only [Subring.coe_mul, re_mul]
    push_cast
    rw [hx]; ring
  map_zero' := by simp
  map_add' x y := by simp

theorem rho_card (m : ℕ) [NeZero m] :
    Nonempty (eisensteinOrder m ⧸ conductorSubIdeal (eisensteinOrder m) ≃+* ZMod m) := by
  have hker : RingHom.ker (rho m) = conductorSubIdeal (eisensteinOrder m) := by
    ext x
    rw [RingHom.mem_ker, mem_condSub, mem_cond]
    show (((x : EisensteinInt).re : ℤ) : ZMod m) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
  have hsurj : Function.Surjective (rho m) := by
    intro k
    refine ⟨⟨⟨(k.val : ℤ), 0⟩, dvd_zero _⟩, ?_⟩
    show (((k.val : ℕ) : ℤ) : ZMod m) = k
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

theorem part6 (m : ℕ) (hm : 2 ≤ m) :
    (eisensteinOrder m).toAddSubgroup.index = m ∧
      conductorIdeal (eisensteinOrder m) = Ideal.span {(m : EisensteinInt)} ∧
      Nat.card (eisensteinOrder m ⧸ conductorSubIdeal (eisensteinOrder m)) = m ∧
      multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) = ⊤ ∧
      multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) ≠
        eisensteinOrder m := by
  have : NeZero m := ⟨by omega⟩
  let φ : EisensteinInt →+ ZMod m :=
    AddMonoidHom.mk' (fun x => ((x.im : ℤ) : ZMod m)) (fun a b => by simp)
  have hker : (eisensteinOrder m).toAddSubgroup = φ.ker := by
    ext x
    rw [AddMonoidHom.mem_ker]
    show (m : ℤ) ∣ x.im ↔ ((x.im : ℤ) : ZMod m) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsurj : Function.Surjective φ := by
    intro k
    refine ⟨⟨0, (k.val : ℤ)⟩, ?_⟩
    show (((k.val : ℕ) : ℤ) : ZMod m) = k
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hidx : (eisensteinOrder m).toAddSubgroup.index = m := by
    rw [hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top,
      Nat.card_zmod]
  have hcond : conductorIdeal (eisensteinOrder m) = Ideal.span {(m : EisensteinInt)} := by
    ext x
    rw [mem_cond, Ideal.mem_span_singleton', natCast_eq]
    constructor
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      refine ⟨⟨p, q⟩, eext ?_ ?_⟩
      · simp only [re_mul]; rw [hp]; ring
      · simp only [im_mul]; rw [hq]; ring
    · rintro ⟨a, rfl⟩
      refine ⟨⟨a.re, ?_⟩, ⟨a.im, ?_⟩⟩
      · simp only [re_mul]; ring
      · simp only [im_mul]; ring
  have hcard : Nat.card (eisensteinOrder m ⧸ conductorSubIdeal (eisensteinOrder m)) = m := by
    obtain ⟨E⟩ := rho_card m
    rw [Nat.card_congr E.toEquiv, Nat.card_zmod]
  have htop : multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    show ∀ x ∈ conductorSubIdeal (eisensteinOrder m), ∃ y ∈ conductorSubIdeal (eisensteinOrder m),
      r * (x : EisensteinInt) = (y : EisensteinInt)
    intro x hx
    have hx' : (x : EisensteinInt) ∈ conductorIdeal (eisensteinOrder m) := hx
    refine ⟨⟨r * x, ?_⟩, ?_, rfl⟩
    · rw [mul_comm]; exact hx' r
    · exact (conductorIdeal _).mul_mem_left r hx'
  refine ⟨hidx, hcond, hcard, htop, ?_⟩
  rw [htop]
  intro h
  have h0 : (⟨0, 1⟩ : EisensteinInt) ∈ eisensteinOrder m := by rw [← h]; trivial
  have h1 : (m : ℤ) ∣ 1 := h0
  have := Int.le_of_dvd one_pos h1
  omega

def F4 : Type := ZMod 2 × ZMod 2
instance : DecidableEq F4 := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))
instance : Fintype F4 := inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
instance : Zero F4 := ⟨((0 : ZMod 2), (0 : ZMod 2))⟩
instance : One F4 := ⟨((1 : ZMod 2), (0 : ZMod 2))⟩
instance : Add F4 := ⟨fun a b => (Prod.fst (a : ZMod 2 × ZMod 2) + Prod.fst (b : ZMod 2 × ZMod 2),
  Prod.snd (a : ZMod 2 × ZMod 2) + Prod.snd (b : ZMod 2 × ZMod 2))⟩
instance : Neg F4 := ⟨fun a => (-Prod.fst (a : ZMod 2 × ZMod 2), -Prod.snd (a : ZMod 2 × ZMod 2))⟩
instance : Sub F4 := ⟨fun a b => (Prod.fst (a : ZMod 2 × ZMod 2) - Prod.fst (b : ZMod 2 × ZMod 2),
  Prod.snd (a : ZMod 2 × ZMod 2) - Prod.snd (b : ZMod 2 × ZMod 2))⟩
instance : Mul F4 := ⟨fun a b =>
  (Prod.fst (a : ZMod 2 × ZMod 2) * Prod.fst (b : ZMod 2 × ZMod 2) -
      Prod.snd (a : ZMod 2 × ZMod 2) * Prod.snd (b : ZMod 2 × ZMod 2),
    Prod.fst (a : ZMod 2 × ZMod 2) * Prod.snd (b : ZMod 2 × ZMod 2) +
      Prod.snd (a : ZMod 2 × ZMod 2) * Prod.fst (b : ZMod 2 × ZMod 2) -
      Prod.snd (a : ZMod 2 × ZMod 2) * Prod.snd (b : ZMod 2 × ZMod 2))⟩

instance : CommRing F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by decide
  add_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  sub_eq_add_neg := by decide

def psi : EisensteinInt →+* F4 where
  toFun x := ((((x.re : ℤ) : ZMod 2), ((x.im : ℤ) : ZMod 2)) : ZMod 2 × ZMod 2)
  map_one' := by
    show ((((1 : ℤ) : ZMod 2), ((0 : ℤ) : ZMod 2)) : ZMod 2 × ZMod 2) = ((1 : ZMod 2), (0 : ZMod 2))
    simp
  map_mul' x y := by
    show ((((x * y).re : ℤ) : ZMod 2), (((x * y).im : ℤ) : ZMod 2)) =
      (((x.re : ZMod 2) * (y.re : ZMod 2) - (x.im : ZMod 2) * (y.im : ZMod 2)),
        ((x.re : ZMod 2) * (y.im : ZMod 2) + (x.im : ZMod 2) * (y.re : ZMod 2) -
          (x.im : ZMod 2) * (y.im : ZMod 2)))
    simp only [re_mul, im_mul]
    push_cast
    rfl
  map_zero' := by
    show ((((0 : ℤ) : ZMod 2), ((0 : ℤ) : ZMod 2)) : ZMod 2 × ZMod 2) = ((0 : ZMod 2), (0 : ZMod 2))
    simp
  map_add' x y := by
    show ((((x + y).re : ℤ) : ZMod 2), (((x + y).im : ℤ) : ZMod 2)) =
      (((x.re : ZMod 2) + (y.re : ZMod 2)), ((x.im : ZMod 2) + (y.im : ZMod 2)))
    simp only [re_add, im_add]
    push_cast
    rfl

theorem F4_units : Nat.card F4ˣ = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem part7 :
    (unitSubgroup (eisensteinOrder 2)).index = 3 ∧
      Nat.card (EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2))ˣ = 3 ∧
      Nat.card (eisensteinOrder 2 ⧸ conductorSubIdeal (eisensteinOrder 2))ˣ = 1 := by
  have hker : RingHom.ker psi = conductorIdeal (eisensteinOrder 2) := by
    ext x
    rw [RingHom.mem_ker, mem_cond]
    show ((((x.re : ℤ) : ZMod 2), ((x.im : ℤ) : ZMod 2)) : ZMod 2 × ZMod 2) =
      ((0 : ZMod 2), (0 : ZMod 2)) ↔ _
    rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsurj : Function.Surjective psi := by
    intro p
    refine ⟨⟨((Prod.fst (p : ZMod 2 × ZMod 2)).val : ℤ),
      ((Prod.snd (p : ZMod 2 × ZMod 2)).val : ℤ)⟩, ?_⟩
    show (((((Prod.fst (p : ZMod 2 × ZMod 2)).val : ℕ) : ℤ) : ZMod 2),
      ((((Prod.snd (p : ZMod 2 × ZMod 2)).val : ℕ) : ℤ) : ZMod 2)) = (p : ZMod 2 × ZMod 2)
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rfl
  let E : EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2) ≃+* F4 :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have h3 : Nat.card (EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2))ˣ = 3 := by
    rw [Nat.card_congr (Units.mapEquiv E.toMulEquiv).toEquiv, F4_units]
  have hfin : Finite (EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2))ˣ :=
    Nat.finite_of_card_ne_zero (by rw [h3]; norm_num)
  have hd := ((part4 EisensteinInt (eisensteinOrder 2)).2 hfin).2
  rw [h3] at hd
  have hne : (unitSubgroup (eisensteinOrder 2)).index ≠ 1 := by
    rw [Ne, Subgroup.index_eq_one]
    intro h
    let w : EisensteinIntˣ := ⟨⟨0, 1⟩, ⟨-1, -1⟩, by decide, by decide⟩
    have hw : w ∈ unitSubgroup (eisensteinOrder 2) := by rw [h]; trivial
    have h1 : ((2 : ℕ) : ℤ) ∣ 1 := hw.1
    norm_num at h1
  refine ⟨?_, h3, ?_⟩
  · rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
    · exact absurd h hne
    · exact h
  · obtain ⟨E2⟩ := rho_card 2
    rw [Nat.card_congr (Units.mapEquiv E2.toMulEquiv).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    rfl

end OMA.P_mo_297737

theorem OMA.solution : type_of% @OMA.S_mo_297737.main := by
  exact ⟨fun R _ O _ => OMA.P_mo_297737.part1 R O, OMA.P_mo_297737.part2,
    OMA.P_mo_297737.part3, OMA.P_mo_297737.part4, OMA.P_mo_297737.part5,
    OMA.P_mo_297737.part6, OMA.P_mo_297737.part7⟩
