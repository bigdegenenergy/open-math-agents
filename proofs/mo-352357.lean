import OMAStatements.S_mo_352357
import Mathlib

open OMA.S_mo_352357

namespace OMA.P_mo_352357

abbrev ring (R : Ring1) : Ring R.α :=
  letI : Add R.α := ⟨R.add⟩
  letI : Mul R.α := ⟨R.mul⟩
  letI : Neg R.α := ⟨R.neg⟩
  letI : Zero R.α := ⟨R.zero⟩
  letI : One R.α := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.one_mul R.mul_one R.left_distrib R.right_distrib

lemma mz (R : Ring1) (a : R.α) : R.mul a R.zero = R.zero :=
  @mul_zero R.α (ring R).toSemiring.toMulZeroClass a

lemma zm (R : Ring1) (a : R.α) : R.mul R.zero a = R.zero :=
  @zero_mul R.α (ring R).toSemiring.toMulZeroClass a

def ann (R : Ring1) (a : R.α) : RightIdeal R where
  carrier x := R.mul a x = R.zero
  zero_mem := mz R a
  add_mem hx hy := by change R.mul a _ = R.zero; rw [R.left_distrib, hx, hy, R.zero_add]
  rmul_mem r hx := by change R.mul a _ = R.zero; rw [← R.mul_assoc, hx, zm]

lemma rickart_ns (R : Ring1) (h : IsRightRickart R) : IsRightNonSingular R := by
  intro E hE a ha
  obtain ⟨e, he, hgen⟩ := h a
  have hz : ∀ x, (ann R e).carrier x → x = R.zero := by
    intro x hx
    by_contra hn
    obtain ⟨y, hy, hye, hyn⟩ := hE (ann R e) ⟨x, hx, hn⟩
    obtain ⟨r, hr⟩ := (hgen y).mp (ha y hy)
    change R.mul e y = R.zero at hye
    rw [hr, ← R.mul_assoc, he, ← hr] at hye
    exact hyn hye
  have h1 : e = R.one := by
    letI := ring R
    have he' : e * e = e := he
    have hh : (ann R e).carrier (1 - e) := by
      change e * (1-e) = 0
      rw [mul_sub, mul_one, he', sub_self]
    have hh' : 1 - e = 0 := hz _ hh
    exact (sub_eq_zero.mp hh').symm
  have ha1 := (hgen R.one).mpr ⟨R.one, by rw [h1, R.one_mul]⟩
  rwa [R.mul_one] at ha1

lemma ideal_ext {R : Ring1} (I J : RightIdeal R)
    (h : I.carrier = J.carrier) : I = J := by
  cases I
  cases J
  cases h
  rfl

lemma ann_closed (R : Ring1) (h : IsRightNonSingular R) (a : R.α) :
    (ann R a).IsClosed := by
  intro J hJ
  apply ideal_ext
  funext x
  apply propext
  refine ⟨?_, hJ.1 x⟩
  intro hx
  change R.mul a x = R.zero
  apply h (ann R (R.mul a x)) _ _ (fun _ hr => hr)
  intro K hK
  obtain ⟨k, hk, hk0⟩ := hK
  by_cases hz : R.mul x k = R.zero
  · exact ⟨k, by change R.mul (R.mul a x) k = R.zero; rw [R.mul_assoc, hz, mz], hk, hk0⟩
  · let L : RightIdeal R :=
      { carrier := fun y => ∃ r, K.carrier r ∧ y = R.mul x r
        zero_mem := ⟨R.zero, K.zero_mem, (mz R x).symm⟩
        add_mem := by
          rintro y z ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
          exact ⟨R.add r s, K.add_mem hr hs, (R.left_distrib x r s).symm⟩
        rmul_mem := by
          rintro y s ⟨r, hr, rfl⟩
          exact ⟨R.mul r s, K.rmul_mem s hr, R.mul_assoc x r s⟩ }
    obtain ⟨y, hy, ⟨r, hr, rfl⟩, hy0⟩ :=
      hJ.2 L (by rintro y ⟨s, hs, rfl⟩; exact J.rmul_mem s hx)
        ⟨R.mul x k, ⟨k, hk, rfl⟩, hz⟩
    refine ⟨r, ?_, hr, ?_⟩
    · change R.mul (R.mul a x) r = R.zero
      rw [R.mul_assoc]
      exact hy
    · intro hr0
      exact hy0 (hr0 ▸ mz R x)

abbrev fromRing (A : Type) [Ring A] : Ring1 where
  α := A
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul

lemma reduced_ns (A : Type) [CommRing A] (hs : ∀ x : A, x*x = 0 → x = 0) :
    IsRightNonSingular (fromRing A) := by
  intro E hE a ha
  by_contra hn
  let K : RightIdeal (fromRing A) :=
    { carrier := fun x => ∃ r : A, x = a*r
      zero_mem := ⟨0, (mul_zero a).symm⟩
      add_mem := by rintro x y ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨r+s, (mul_add a r s).symm⟩
      rmul_mem := by rintro x s ⟨r, rfl⟩; exact ⟨r*s, mul_assoc a r s⟩ }
  obtain ⟨x, hx, ⟨r, hr⟩, hx0⟩ := hE K ⟨a, ⟨1, (mul_one a).symm⟩, hn⟩
  have hh : a*x = 0 := ha x hx
  apply hx0
  apply hs
  calc x*x = x*(a*r) := congrArg (x * ·) hr
    _ = (a*x)*r := by rw [← mul_assoc, mul_comm x a]
    _ = 0 := by rw [hh, zero_mul]

def parityRing : Subring (ℤ × ℤ) where
  carrier := {x | Int.ModEq 2 x.1 x.2}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' hx hy := Int.ModEq.add hx hy
  mul_mem' hx hy := Int.ModEq.mul hx hy
  neg_mem' hx := Int.ModEq.neg hx

abbrev A := ↥parityRing

lemma counter : ∃ R : Ring1, IsRightNonSingular R ∧ ¬ IsRightRickart R := by
  refine ⟨fromRing A, reduced_ns A ?_, ?_⟩
  · intro x hx
    have h1 : x.val.1 * x.val.1 = 0 := congrArg (fun z : A => z.val.1) hx
    have h2 : x.val.2 * x.val.2 = 0 := congrArg (fun z : A => z.val.2) hx
    exact Subtype.ext (Prod.ext (show x.val.1 = 0 from (mul_eq_zero.mp h1).elim id id)
      (show x.val.2 = 0 from (mul_eq_zero.mp h2).elim id id))
  · intro h
    let a : A := ⟨(2,0), by change Int.ModEq 2 2 0; decide⟩
    let b : A := ⟨(0,2), by change Int.ModEq 2 0 2; decide⟩
    obtain ⟨e, he, hgen⟩ := h a
    have he1 : e.val.1 * e.val.1 = e.val.1 := congrArg (fun z : A => z.val.1) he
    have he2 : e.val.2 * e.val.2 = e.val.2 := congrArg (fun z : A => z.val.2) he
    have hae : a*e = 0 := (hgen e).mpr ⟨1, (mul_one e).symm⟩
    have hb : a*b = 0 := Subtype.ext (show ((2,0) : ℤ × ℤ) * (0,2) = 0 by decide)
    obtain ⟨r, hr⟩ := (hgen b).mp hb
    have h0 : 2 * e.val.1 = 0 := congrArg (fun z : A => z.val.1) hae
    have h2 : 2 = e.val.2 * r.val.2 := congrArg (fun z : A => z.val.2) hr
    have hp : e.val.1 % 2 = e.val.2 % 2 := e.property
    have h01 : e.val.1 = 0 := by omega
    have h02 : e.val.2 = 0 ∨ e.val.2 = 1 := by
      have hf : e.val.2 * (e.val.2 - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hf with hf | hf <;> omega
    rcases h02 with h02 | h02
    · rw [h02, zero_mul] at h2
      omega
    · omega

end OMA.P_mo_352357

open OMA.P_mo_352357

theorem OMA.solution : type_of% @OMA.S_mo_352357.main := by
  refine ⟨rickart_ns, counter, ?_⟩
  intro R hns hcs a
  exact hcs (ann R a) (ann_closed R hns a)
