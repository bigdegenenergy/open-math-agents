import OMAStatements.S_mo_315926
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_315926

namespace OMA.P_mo_315926

theorem mul_zero' (R : CRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.mul_add, R.add_zero]
  calc R.mul a R.zero = R.add (R.mul a R.zero) R.zero := (R.add_zero _).symm
    _ = R.add (R.mul a R.zero) (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by
        rw [R.add_neg]
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) := by
        rw [R.add_assoc]
    _ = R.zero := by rw [h, R.add_neg]

def nsm (R : CRingData) : Nat → R.Carrier → R.Carrier
  | 0, _ => R.zero
  | n + 1, a => R.add (nsm R n a) a

def zsm (R : CRingData) : Int → R.Carrier → R.Carrier
  | Int.ofNat n, a => nsm R n a
  | Int.negSucc n, a => R.neg (nsm R (n + 1) a)

instance crInst (R : CRingData) : CommRing R.Carrier where
  add := R.add
  zero := R.zero
  one := R.one
  mul := R.mul
  neg := R.neg
  sub := R.sub
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.mul_add
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]
  zero_mul := fun a => by
    show R.mul R.zero a = R.zero
    rw [R.mul_comm]; exact mul_zero' R a
  mul_zero := mul_zero' R
  neg_add_cancel := fun a => by
    show R.add (R.neg a) a = R.zero
    rw [R.add_comm]; exact R.add_neg a
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := nsm R
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsm R
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem cadd (R : CRingData) (a b : R.Carrier) : R.add a b = a + b := rfl
theorem cmul (R : CRingData) (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem cneg (R : CRingData) (a : R.Carrier) : R.neg a = -a := rfl
theorem csub (R : CRingData) (a b : R.Carrier) : R.sub a b = a - b := rfl
theorem czero (R : CRingData) : R.zero = (0 : R.Carrier) := rfl
theorem cone (R : CRingData) : R.one = (1 : R.Carrier) := rfl

theorem part4 (R : CRingData) (a u x : R.Carrier) (w : InvertibleIdealWitness R a u x) :
    ∃ p : HeckePoint R a u x, ∀ q : HeckePoint R a u x, ProjEq R p.pair q.pair := by
  obtain ⟨d, nzd, ⟨c1, c2, r, s, hU⟩, eq_u, eq_xa⟩ := w
  simp only [cadd, cmul, cneg, csub, czero, cone] at hU eq_u eq_xa nzd
  refine ⟨⟨⟨c1, -c2, r, -s, ?_⟩, ?_⟩, ?_⟩
  · simp only [cadd, cmul, cneg, csub, czero, cone]
    linear_combination hU
  · simp only [cadd, cmul, cneg, csub, czero, cone]
    linear_combination c1 * eq_xa - c2 * eq_u
  · rintro ⟨⟨L, M, r', s', hqU⟩, hq⟩
    simp only [cadd, cmul, cneg, csub, czero, cone] at hqU hq
    have hz : L * c2 + M * c1 = 0 := by
      apply nzd
      linear_combination hq - L * eq_xa - M * eq_u
    refine ⟨r * L - s * M, r' * c1 - s' * c2, ?_, ?_, ?_⟩
    · simp only [cadd, cmul, cneg, csub, czero, cone]
      linear_combination -r' * (s * hz - L * hU) - s' * (r * hz - M * hU) + hqU
    · simp only [cadd, cmul, cneg, csub, czero, cone]
      linear_combination s * hz - L * hU
    · simp only [cadd, cmul, cneg, csub, czero, cone]
      linear_combination r * hz - M * hU

end OMA.P_mo_315926

open OMA.P_mo_315926

theorem OMA.solution : type_of% @OMA.S_mo_315926.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R a u x
    refine ⟨fun p => ⟨⟨p.pair.lam, -p.pair.mu, p.pair.cofR, -p.pair.cofS, ?_⟩, ?_⟩,
      fun q => ⟨⟨q.pair.lam, -q.pair.mu, q.pair.cofR, -q.pair.cofS, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · have h := p.pair.unimod
      simp only [cadd, cmul, cneg, csub, czero, cone] at h ⊢
      linear_combination h
    · have h := p.rel
      simp only [cadd, cmul, cneg, csub, czero, cone] at h ⊢
      linear_combination h
    · have h := q.pair.unimod
      simp only [cadd, cmul, cneg, csub, czero, cone] at h ⊢
      linear_combination h
    · have h := q.rel
      simp only [cadd, cmul, cneg, csub, czero, cone] at h ⊢
      linear_combination h
    · intro p
      refine ⟨1, 1, ?_, ?_, ?_⟩ <;> simp only [cadd, cmul, cneg, csub, czero, cone] <;> ring
    · intro q
      refine ⟨1, 1, ?_, ?_, ?_⟩ <;> simp only [cadd, cmul, cneg, csub, czero, cone] <;> ring
    · intro p₁ p₂
      constructor
      · rintro ⟨c, c', h1, h2, h3⟩
        refine ⟨c, c', h1, h2, ?_⟩
        simp only [cadd, cmul, cneg, csub, czero, cone] at h3 ⊢
        linear_combination -h3
      · rintro ⟨c, c', h1, h2, h3⟩
        refine ⟨c, c', h1, h2, ?_⟩
        simp only [cadd, cmul, cneg, csub, czero, cone] at h3 ⊢
        linear_combination -h3
  · intro K a u x h
    have hmi := K.mul_inv
    simp only [cmul, czero, cone] at hmi
    rcases h with hu | hx
    · have hinv : u * K.inv u = 1 := hmi u hu
      apply part4
      refine ⟨u, ?_, ⟨1, (x - a) * K.inv u, 1, 0, ?_⟩, ?_, ?_⟩
      · intro z hz
        simp only [cadd, cmul, cneg, csub, czero, cone] at hz ⊢
        linear_combination (-z) * hinv + K.inv u * hz
      · simp only [cadd, cmul, cneg, csub, czero, cone]; ring
      · simp only [cadd, cmul, cneg, csub, czero, cone]; ring
      · simp only [cadd, cmul, cneg, csub, czero, cone]
        linear_combination (-(x - a)) * hinv
    · have hne : x - a ≠ 0 := by
        intro h0; apply hx; linear_combination h0
      have hinv : (x - a) * K.inv (x - a) = 1 := hmi _ hne
      apply part4
      refine ⟨x - a, ?_, ⟨u * K.inv (x - a), 1, 0, 1, ?_⟩, ?_, ?_⟩
      · intro z hz
        simp only [cadd, cmul, cneg, csub, czero, cone] at hz ⊢
        linear_combination (-z) * hinv + K.inv (x - a) * hz
      · simp only [cadd, cmul, cneg, csub, czero, cone]; ring
      · simp only [cadd, cmul, cneg, csub, czero, cone]
        linear_combination (-u) * hinv
      · simp only [cadd, cmul, cneg, csub, czero, cone]; ring
  · intro R a u x hc p
    obtain ⟨hu, hx⟩ := hc
    refine ⟨⟨p, ?_⟩, rfl⟩
    simp only [cadd, cmul, cneg, csub, czero, cone] at hu ⊢
    rw [hu, hx]; ring
  · intro R a u x w
    exact part4 R a u x w
