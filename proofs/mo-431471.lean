import OMAStatements.S_mo_431471
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Ring

open OMA.S_mo_431471

namespace OMA.P_mo_431471

section FieldAndComplex

instance instZeroK (K : EuclideanField) : Zero K.carrier := ⟨K.zero⟩
instance instOneK (K : EuclideanField) : One K.carrier := ⟨K.one⟩
instance instAddK (K : EuclideanField) : Add K.carrier := ⟨K.add⟩
instance instNegK (K : EuclideanField) : Neg K.carrier := ⟨K.neg⟩
instance instMulK (K : EuclideanField) : Mul K.carrier := ⟨K.mul⟩
instance instCommRingK (K : EuclideanField) : CommRing K.carrier :=
  CommRing.ofMinimalAxioms
    K.add_assoc
    K.zero_add
    (fun a => by change K.add (K.neg a) a = K.zero; rw [K.add_comm, K.add_neg_cancel])
    K.mul_assoc
    K.mul_comm
    K.one_mul
    K.left_distrib

lemma k_zero (K : EuclideanField) : K.zero = (0 : K.carrier) := rfl
lemma k_one (K : EuclideanField) : K.one = (1 : K.carrier) := rfl
lemma k_add (K : EuclideanField) (a b : K.carrier) : K.add a b = a + b := rfl
lemma k_neg (K : EuclideanField) (a : K.carrier) : K.neg a = -a := rfl
lemma k_mul (K : EuclideanField) (a b : K.carrier) : K.mul a b = a * b := rfl
lemma k_sub (K : EuclideanField) (a b : K.carrier) : sub K a b = a - b := rfl
lemma k_two (K : EuclideanField) : two K = (2 : K.carrier) := by
  change K.add K.one K.one = (2 : K.carrier)
  rw [k_add, k_one]; ring

lemma k_mul_eq_zero {K : EuclideanField} {a b : K.carrier} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc b = K.one * b := by rw [k_one, one_mul]
      _ = K.mul (K.inv a) a * b := by rw [K.inv_mul_cancel a ha]
      _ = (K.inv a * a) * b := rfl
      _ = K.inv a * (a * b) := mul_assoc _ _ _
      _ = K.inv a * 0 := by rw [h]
      _ = 0 := mul_zero _

lemma k_zero_lt_one (K : EuclideanField) : K.lt (0 : K.carrier) 1 := by
  rcases K.lt_trichotomy (0 : K.carrier) 1 with h | h | h
  · exact h
  · exact absurd h K.zero_ne_one
  · have h1 : K.lt (K.add (K.neg 1) 1) (K.add (K.neg 1) 0) := K.add_lt_add_left 1 0 (K.neg 1) h
    have h2 : K.add (K.neg 1) 1 = 0 := by rw [k_add, k_neg]; ring
    have h3 : K.add (K.neg 1) 0 = K.neg 1 := by rw [k_add, k_neg]; ring
    rw [h2, h3] at h1
    have h4 : K.lt 0 (K.mul (K.neg 1) (K.neg 1)) := K.mul_pos _ _ h1 h1
    have h5 : K.mul (K.neg 1) (K.neg 1) = 1 := by rw [k_mul, k_neg]; ring
    rw [h5] at h4
    exact absurd (K.lt_trans _ _ _ h h4) (K.lt_irrefl 1)

lemma k_pos_add {K : EuclideanField} {a b : K.carrier}
    (ha : K.lt 0 a) (hb : K.lt 0 b) : K.lt 0 (a + b) := by
  have h : K.lt (K.add a 0) (K.add a b) := K.add_lt_add_left 0 b a hb
  have ha0 : K.add a 0 = a := by rw [k_add]; ring
  rw [ha0] at h
  exact K.lt_trans 0 a (a + b) ha h

lemma k_nat_pos (K : EuclideanField) (n : Nat) (hn : n ≠ 0) :
    K.lt (0 : K.carrier) (n : K.carrier) := by
  induction n with
  | zero => exact absurd rfl hn
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simpa using k_zero_lt_one K
    · rw [Nat.cast_succ]
      exact k_pos_add (ih hm) (k_zero_lt_one K)

lemma k_nat_ne_zero (K : EuclideanField) (n : Nat) (hn : n ≠ 0) :
    (n : K.carrier) ≠ 0 := by
  intro h
  have hp := k_nat_pos K n hn
  rw [h] at hp
  exact K.lt_irrefl 0 hp

lemma k_two_pos (K : EuclideanField) : K.lt (0 : K.carrier) (two K) := by
  rw [k_two]
  exact k_nat_pos K 2 (by omega)

lemma k_two_ne_zero (K : EuclideanField) : two K ≠ 0 := by
  rw [k_two]
  exact k_nat_ne_zero K 2 (by omega)

lemma k_lt_neg_zero {K : EuclideanField} {a : K.carrier} (ha : K.lt a 0) :
    K.lt 0 (-a) := by
  have h := K.add_lt_add_left a 0 (-a) ha
  have h1 : K.add (-a) a = 0 := by rw [k_add]; ring
  have h2 : K.add (-a) 0 = -a := by rw [k_add]; ring
  rw [h1, h2] at h
  exact h

lemma k_sq_nonneg {K : EuclideanField} (a : K.carrier) : ¬ K.lt (a * a) 0 := by
  intro hlt
  rcases K.lt_trichotomy a 0 with ha | ha | ha
  · have hna := k_lt_neg_zero ha
    have hp : K.lt 0 ((-a) * (-a)) := K.mul_pos _ _ hna hna
    have hsq : (-a) * (-a) = a * a := by ring
    rw [hsq] at hp
    exact K.lt_irrefl 0 (K.lt_trans _ _ _ hp hlt)
  · rw [ha] at hlt
    have hz : (0 : K.carrier) * 0 = 0 := by ring
    rw [hz] at hlt
    exact K.lt_irrefl 0 hlt
  · have hp : K.lt 0 (a * a) := K.mul_pos _ _ ha ha
    exact K.lt_irrefl 0 (K.lt_trans _ _ _ hp hlt)

def kLe (K : EuclideanField) (a b : K.carrier) : Prop := K.lt a b ∨ a = b

lemma kLe_refl (K : EuclideanField) (a : K.carrier) : kLe K a a := Or.inr rfl

lemma kLe_add {K : EuclideanField} {a b c d : K.carrier}
    (hab : kLe K a b) (hcd : kLe K c d) : kLe K (a + c) (b + d) := by
  rcases hab with hab | rfl <;> rcases hcd with hcd | rfl
  · have h1 : K.lt (a + c) (a + d) := K.add_lt_add_left c d a hcd
    have h3 : K.lt (d + a) (d + b) := K.add_lt_add_left a b d hab
    have h3' : K.lt (a + d) (b + d) := by
      rwa [show d + a = a + d by ring, show d + b = b + d by ring] at h3
    exact Or.inl (K.lt_trans _ _ _ h1 h3')
  · have h : K.lt (c + a) (c + b) := K.add_lt_add_left a b c hab
    exact Or.inl (by rwa [show c + a = a + c by ring, show c + b = b + c by ring] at h)
  · exact Or.inl (K.add_lt_add_left c d a hcd)
  · exact Or.inr rfl

lemma kLe_sq (K : EuclideanField) (a : K.carrier) : kLe K 0 (a * a) := by
  rcases K.lt_trichotomy 0 (a * a) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h (k_sq_nonneg a)

lemma complexOver_ext {K : EuclideanField} {z w : ComplexOver K}
    (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only [ComplexOver.mk.injEq]; exact ⟨hre, him⟩

instance instZeroC (K : EuclideanField) : Zero (ComplexOver K) := ⟨cZero K⟩
instance instOneC (K : EuclideanField) : One (ComplexOver K) := ⟨cOne K⟩
instance instAddC (K : EuclideanField) : Add (ComplexOver K) := ⟨cAdd K⟩
instance instNegC (K : EuclideanField) : Neg (ComplexOver K) := ⟨cNeg K⟩
instance instMulC (K : EuclideanField) : Mul (ComplexOver K) := ⟨cMul K⟩

lemma c_zero (K : EuclideanField) : cZero K = (0 : ComplexOver K) := rfl
lemma c_one (K : EuclideanField) : cOne K = (1 : ComplexOver K) := rfl
lemma c_add (K : EuclideanField) (a b : ComplexOver K) : cAdd K a b = a + b := rfl
lemma c_neg (K : EuclideanField) (a : ComplexOver K) : cNeg K a = -a := rfl
lemma c_mul (K : EuclideanField) (a b : ComplexOver K) : cMul K a b = a * b := rfl

lemma cAdd_re (K : EuclideanField) (z w : ComplexOver K) : (z + w).re = z.re + w.re := rfl
lemma cAdd_im (K : EuclideanField) (z w : ComplexOver K) : (z + w).im = z.im + w.im := rfl
lemma cNeg_re (K : EuclideanField) (z : ComplexOver K) : (-z).re = -z.re := rfl
lemma cNeg_im (K : EuclideanField) (z : ComplexOver K) : (-z).im = -z.im := rfl
lemma cMul_re (K : EuclideanField) (z w : ComplexOver K) : (z * w).re = z.re * w.re - z.im * w.im := rfl
lemma cMul_im (K : EuclideanField) (z w : ComplexOver K) : (z * w).im = z.re * w.im + z.im * w.re := rfl
lemma cZero_re (K : EuclideanField) : (0 : ComplexOver K).re = 0 := rfl
lemma cZero_im (K : EuclideanField) : (0 : ComplexOver K).im = 0 := rfl
lemma cOne_re (K : EuclideanField) : (1 : ComplexOver K).re = 1 := rfl
lemma cOne_im (K : EuclideanField) : (1 : ComplexOver K).im = 0 := rfl
lemma cOfReal_re (K : EuclideanField) (a : K.carrier) : (cOfReal K a).re = a := rfl
lemma cOfReal_im (K : EuclideanField) (a : K.carrier) : (cOfReal K a).im = 0 := rfl
lemma cI_re (K : EuclideanField) : (cI K).re = 0 := rfl
lemma cI_im (K : EuclideanField) : (cI K).im = 1 := rfl

instance instCommRingC (K : EuclideanField) : CommRing (ComplexOver K) :=
  CommRing.ofMinimalAxioms
    (fun a b c => by
      apply complexOver_ext <;> simp only [cAdd_re, cAdd_im] <;> ring)
    (fun a => by
      apply complexOver_ext <;> simp only [cAdd_re, cAdd_im, cZero_re, cZero_im] <;> ring)
    (fun a => by
      apply complexOver_ext <;>
        simp only [cAdd_re, cAdd_im, cNeg_re, cNeg_im, cZero_re, cZero_im] <;> ring)
    (fun a b c => by
      apply complexOver_ext <;> simp only [cMul_re, cMul_im] <;> ring)
    (fun a b => by
      apply complexOver_ext <;> simp only [cMul_re, cMul_im] <;> ring)
    (fun a => by
      apply complexOver_ext <;> simp only [cMul_re, cMul_im, cOne_re, cOne_im] <;> ring)
    (fun a b c => by
      apply complexOver_ext <;> simp only [cMul_re, cMul_im, cAdd_re, cAdd_im] <;> ring)

lemma cPow_two (K : EuclideanField) (z : ComplexOver K) : z ^ 2 = z * z := pow_two z

lemma cConj_zero (K : EuclideanField) : cConj K 0 = 0 := by
  apply complexOver_ext <;> dsimp [cConj] <;> simp only [cZero_re, cZero_im, k_neg] <;> ring

lemma cConj_one (K : EuclideanField) : cConj K 1 = 1 := by
  apply complexOver_ext <;> dsimp [cConj] <;> simp only [cOne_re, cOne_im, k_neg] <;> ring

lemma cConj_add (K : EuclideanField) (z w : ComplexOver K) :
    cConj K (z + w) = cConj K z + cConj K w := by
  apply complexOver_ext <;> dsimp [cConj] <;> simp only [cAdd_re, cAdd_im, k_neg] <;> ring

lemma cConj_neg (K : EuclideanField) (z : ComplexOver K) :
    cConj K (-z) = -cConj K z := by
  apply complexOver_ext <;> dsimp [cConj] <;> simp only [cNeg_re, cNeg_im, k_neg] <;> ring

lemma cConj_mul (K : EuclideanField) (z w : ComplexOver K) :
    cConj K (z * w) = cConj K z * cConj K w := by
  apply complexOver_ext <;> dsimp [cConj] <;> simp only [cMul_re, cMul_im, k_neg] <;> ring

lemma cConj_conj (K : EuclideanField) (z : ComplexOver K) :
    cConj K (cConj K z) = z := by
  apply complexOver_ext <;> dsimp [cConj, k_neg] <;> ring

lemma cConj_cOfReal (K : EuclideanField) (a : K.carrier) :
    cConj K (cOfReal K a) = cOfReal K a := by
  apply complexOver_ext <;> dsimp [cConj, cOfReal, k_zero, k_neg] <;> ring

lemma cConj_cI (K : EuclideanField) : cConj K (cI K) = -cI K := by
  apply complexOver_ext <;> dsimp [cConj] <;>
    simp only [cNeg_re, cNeg_im, cI_re, cI_im, k_neg] <;> ring

lemma cOfReal_zero (K : EuclideanField) : cOfReal K 0 = 0 := rfl
lemma cOfReal_one (K : EuclideanField) : cOfReal K 1 = 1 := rfl
lemma cOfReal_add (K : EuclideanField) (a b : K.carrier) :
    cOfReal K (a + b) = cOfReal K a + cOfReal K b := by
  apply complexOver_ext <;> simp only [cOfReal_re, cOfReal_im, cAdd_re, cAdd_im, add_zero]
lemma cOfReal_neg (K : EuclideanField) (a : K.carrier) :
    cOfReal K (-a) = -cOfReal K a := by
  apply complexOver_ext <;> simp only [cOfReal_re, cOfReal_im, cNeg_re, cNeg_im, neg_zero]
lemma cOfReal_mul (K : EuclideanField) (a b : K.carrier) :
    cOfReal K (a * b) = cOfReal K a * cOfReal K b := by
  apply complexOver_ext <;>
    simp only [cOfReal_re, cOfReal_im, cMul_re, cMul_im, mul_zero, zero_mul, sub_zero, add_zero]

lemma cOfReal_mul_eq_zero {K : EuclideanField} {a : K.carrier} {z : ComplexOver K}
    (ha : a ≠ 0) (hz : cOfReal K a * z = 0) : z = 0 := by
  have hre : a * z.re = 0 := by
    have := congrArg ComplexOver.re hz
    simpa only [cMul_re, cOfReal_re, cOfReal_im, cZero_re, zero_mul, sub_zero] using this
  have him : a * z.im = 0 := by
    have := congrArg ComplexOver.im hz
    simpa only [cMul_im, cOfReal_re, cOfReal_im, cZero_im, zero_mul, add_zero] using this
  apply complexOver_ext
  · exact (k_mul_eq_zero hre).resolve_left ha
  · exact (k_mul_eq_zero him).resolve_left ha

lemma cConj_mul_self (K : EuclideanField) (z : ComplexOver K) :
    cConj K z * z = cOfReal K (z.re * z.re + z.im * z.im) := by
  apply complexOver_ext <;>
    simp only [cMul_re, cMul_im, cOfReal_re, cOfReal_im] <;>
    dsimp [cConj] <;> simp only [k_neg] <;> ring

lemma cI_sq (K : EuclideanField) : cI K * cI K = -1 := by
  apply complexOver_ext <;>
    simp only [cMul_re, cMul_im, cNeg_re, cNeg_im, cOne_re, cOne_im, cI_re, cI_im] <;> ring

end FieldAndComplex

section Part1

lemma rlie_add_zero {K : EuclideanField} (L : RealLieAlgebra K) (x : L.carrier) :
    L.add x L.zero = x := by
  rw [L.add_comm, L.zero_add]

lemma rlie_bracket_zero_left {K : EuclideanField} (L : RealLieAlgebra K) (x : L.carrier) :
    L.bracket L.zero x = L.zero := by
  have h : L.bracket L.zero x = L.add (L.bracket L.zero x) (L.bracket L.zero x) := by
    calc L.bracket L.zero x
        = L.bracket (L.add L.zero L.zero) x := by rw [L.zero_add]
      _ = L.add (L.bracket L.zero x) (L.bracket L.zero x) := L.bracket_add_left _ _ _
  have h2 := congrArg (fun y => L.add y (L.neg (L.bracket L.zero x))) h
  rw [L.add_neg_cancel, L.add_assoc, L.add_neg_cancel, rlie_add_zero] at h2
  exact h2.symm

lemma part1 (K : EuclideanField) (L : RealLieAlgebra K)
    (hB : Nonempty (NegDefInvariantForm K L)) (h e f : L.carrier)
    (hhe : L.bracket h e = L.smul (two K) e)
    (hhf : L.bracket h f = L.smul (K.neg (two K)) f)
    (hef : L.bracket e f = h) :
    h = L.zero ∧ e = L.zero ∧ f = L.zero := by
  rcases hB with ⟨B⟩
  have he_eq : B.form (L.bracket h e) e = -(B.form (L.bracket h e) e) := by
    calc B.form (L.bracket h e) e
        = K.neg (B.form e (L.bracket h e)) := B.invariant h e e
      _ = -(B.form (L.bracket h e) e) := by rw [B.symm, k_neg]
  have he0 : B.form e e = 0 := by
    rw [hhe, B.map_smul_left, k_mul] at he_eq
    have h4 : (4 : K.carrier) * B.form e e = 0 := by
      have h2 := congrArg (fun x => x + two K * B.form e e) he_eq
      rw [k_two] at h2
      calc (4 : K.carrier) * B.form e e
          = 2 * B.form e e + 2 * B.form e e := by ring
        _ = -(2 * B.form e e) + 2 * B.form e e := h2
        _ = 0 := by ring
    exact (k_mul_eq_zero h4).resolve_left (k_nat_ne_zero K 4 (by omega))
  have he_zero : e = L.zero := by
    rcases B.neg_def e with hlt | hz
    · rw [he0] at hlt
      exact absurd hlt (K.lt_irrefl 0)
    · exact hz
  have hf_eq : B.form (L.bracket h f) f = -(B.form (L.bracket h f) f) := by
    calc B.form (L.bracket h f) f
        = K.neg (B.form f (L.bracket h f)) := B.invariant h f f
      _ = -(B.form (L.bracket h f) f) := by rw [B.symm, k_neg]
  have hf0 : B.form f f = 0 := by
    rw [hhf, B.map_smul_left, k_mul, k_neg] at hf_eq
    have h4 : (4 : K.carrier) * B.form f f = 0 := by
      have h2 := congrArg (fun x => x + -(two K) * B.form f f) hf_eq
      rw [k_two] at h2
      calc (4 : K.carrier) * B.form f f
          = -(-(2 * B.form f f) + -(2 * B.form f f)) := by ring
        _ = -(-(-(2) * B.form f f) + -(2) * B.form f f) := by
            have := congrArg Neg.neg h2; rw [← this]; ring
        _ = 0 := by ring
    exact (k_mul_eq_zero h4).resolve_left (k_nat_ne_zero K 4 (by omega))
  have hf_zero : f = L.zero := by
    rcases B.neg_def f with hlt | hz
    · rw [hf0] at hlt
      exact absurd hlt (K.lt_irrefl 0)
    · exact hz
  have hh_zero : h = L.zero := by
    rw [← hef, he_zero, rlie_bracket_zero_left]
  exact ⟨hh_zero, he_zero, hf_zero⟩

end Part1

section Part2

lemma clie_add_zero {K : EuclideanField} (g : ComplexLieAlgebra K) (x : g.carrier) :
    g.add x g.zero = x := by
  rw [g.add_comm, g.zero_add]

lemma clie_neg_unique {K : EuclideanField} (g : ComplexLieAlgebra K) {x y : g.carrier}
    (h : g.add x y = g.zero) : y = g.neg x := by
  calc y = g.add g.zero y := (g.zero_add y).symm
    _ = g.add (g.add (g.neg x) x) y := by rw [g.add_comm (g.neg x) x, g.add_neg_cancel]
    _ = g.add (g.neg x) (g.add x y) := g.add_assoc _ _ _
    _ = g.add (g.neg x) g.zero := by rw [h]
    _ = g.neg x := clie_add_zero g _

lemma clie_zero_smul {K : EuclideanField} (g : ComplexLieAlgebra K) (x : g.carrier) :
    g.smul (0 : ComplexOver K) x = g.zero := by
  have h : g.smul (0 : ComplexOver K) x =
      g.add (g.smul (0 : ComplexOver K) x) (g.smul (0 : ComplexOver K) x) := by
    calc g.smul (0 : ComplexOver K) x
        = g.smul (cAdd K 0 0) x := by rw [c_add, zero_add]
      _ = g.add (g.smul 0 x) (g.smul 0 x) := g.add_smul _ _ _
  have h2 := congrArg (fun y => g.add y (g.neg (g.smul 0 x))) h
  rw [g.add_neg_cancel, g.add_assoc, g.add_neg_cancel, clie_add_zero] at h2
  exact h2.symm

lemma clie_neg_eq_smul {K : EuclideanField} (g : ComplexLieAlgebra K) (x : g.carrier) :
    g.neg x = g.smul (-1 : ComplexOver K) x := by
  symm
  apply clie_neg_unique
  calc g.add x (g.smul (-1 : ComplexOver K) x)
      = g.add (g.smul (cOne K) x) (g.smul (-1 : ComplexOver K) x) := by rw [g.one_smul]
    _ = g.smul (cAdd K 1 (-1)) x := (g.add_smul _ _ _).symm
    _ = g.smul 0 x := by rw [c_add, add_neg_cancel]
    _ = g.zero := clie_zero_smul g x

lemma clie_neg_smul {K : EuclideanField} (g : ComplexLieAlgebra K)
    (a : ComplexOver K) (x : g.carrier) :
    g.neg (g.smul a x) = g.smul (-a) x := by
  rw [clie_neg_eq_smul, ← g.mul_smul, c_mul, neg_one_mul]

lemma clie_smul_neg {K : EuclideanField} (g : ComplexLieAlgebra K)
    (a : ComplexOver K) (x : g.carrier) :
    g.smul a (g.neg x) = g.smul (-a) x := by
  rw [clie_neg_eq_smul, ← g.mul_smul, c_mul, mul_neg_one]

lemma clie_neg_neg {K : EuclideanField} (g : ComplexLieAlgebra K) (x : g.carrier) :
    g.neg (g.neg x) = x := by
  rw [clie_neg_eq_smul, clie_neg_eq_smul, ← g.mul_smul, c_mul]
  have h : (-1 : ComplexOver K) * -1 = 1 := by ring
  rw [h, ← c_one K, g.one_smul]

lemma clie_neg_add {K : EuclideanField} (g : ComplexLieAlgebra K) (x y : g.carrier) :
    g.neg (g.add x y) = g.add (g.neg x) (g.neg y) := by
  rw [clie_neg_eq_smul, g.smul_add, ← clie_neg_eq_smul, ← clie_neg_eq_smul]

lemma clie_tau_neg {K : EuclideanField} {g : ComplexLieAlgebra K}
    (σ : CompactInvolution K g) (x : g.carrier) :
    σ.tau (g.neg x) = g.neg (σ.tau x) := by
  rw [clie_neg_eq_smul, σ.map_smul, cConj_neg, cConj_one, ← clie_neg_eq_smul]

lemma clie_bracket_add_right {K : EuclideanField} (g : ComplexLieAlgebra K)
    (x y z : g.carrier) :
    g.bracket x (g.add y z) = g.add (g.bracket x y) (g.bracket x z) := by
  rw [g.bracket_antisymm x (g.add y z), g.bracket_add_left]
  rw [clie_neg_add, ← g.bracket_antisymm x y, ← g.bracket_antisymm x z]

lemma clie_bracket_smul_right {K : EuclideanField} (g : ComplexLieAlgebra K)
    (a : ComplexOver K) (x y : g.carrier) :
    g.bracket x (g.smul a y) = g.smul a (g.bracket x y) := by
  rw [g.bracket_antisymm x (g.smul a y), g.bracket_smul_left]
  rw [clie_neg_smul, ← clie_smul_neg, ← g.bracket_antisymm x y]

lemma clie_bracket_neg_left {K : EuclideanField} (g : ComplexLieAlgebra K) (x y : g.carrier) :
    g.bracket (g.neg x) y = g.neg (g.bracket x y) := by
  rw [clie_neg_eq_smul, g.bracket_smul_left, ← clie_neg_eq_smul]

lemma clie_bracket_neg_right {K : EuclideanField} (g : ComplexLieAlgebra K) (x y : g.carrier) :
    g.bracket x (g.neg y) = g.neg (g.bracket x y) := by
  rw [clie_neg_eq_smul, clie_bracket_smul_right, ← clie_neg_eq_smul]

lemma part2 (K : EuclideanField) (g : ComplexLieAlgebra K) (σ : CompactInvolution K g)
    (t : Sl2Triple K g) (ht : IsTauSymmetricTriple K g σ t) :
    ∃ u₁ u₂ u₃ : g.carrier,
      σ.tau u₁ = u₁ ∧ σ.tau u₂ = u₂ ∧ σ.tau u₃ = u₃ ∧
      g.bracket u₁ u₂ = u₃ ∧ g.bracket u₂ u₃ = u₁ ∧ g.bracket u₃ u₁ = u₂ ∧
      t.h = g.smul (cNeg K (cMul K (cOfReal K (two K)) (cI K))) u₁ ∧
      t.e = g.add u₂ (g.neg (g.smul (cI K) u₃)) ∧
      t.f = g.add (g.neg u₂) (g.neg (g.smul (cI K) u₃)) := by
  let inv2 : K.carrier := K.inv (two K)
  have h2 : inv2 * (2 : K.carrier) = 1 := by
    rw [← k_two K]
    exact K.inv_mul_cancel _ (k_two_ne_zero K)
  let half : ComplexOver K := cOfReal K inv2
  let ihalf : ComplexOver K := cI K * half
  have h_half_2 : half * cOfReal K (two K) = 1 := by
    rw [← cOfReal_mul, k_two, h2, cOfReal_one]
  have h_half_add : half + half = 1 := by
    rw [← cOfReal_add]
    have : inv2 + inv2 = inv2 * (2 : K.carrier) := by ring
    rw [this, h2, cOfReal_one]
  refine ⟨g.smul ihalf t.h,
    g.smul half (g.add t.e (g.neg t.f)),
    g.smul ihalf (g.add t.e t.f), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [σ.map_smul, ht.1, clie_smul_neg]
    congr 1
    dsimp [ihalf, half]
    rw [cConj_mul, cConj_cI, cConj_cOfReal]
    ring
  · rw [σ.map_smul, cConj_cOfReal, σ.map_add, clie_tau_neg, ht.2.1, ht.2.2, clie_neg_neg,
      g.add_comm]
  · rw [σ.map_smul, σ.map_add, ht.2.1, ht.2.2]
    have hconj : cConj K ihalf = -ihalf := by
      dsimp [ihalf, half]; rw [cConj_mul, cConj_cI, cConj_cOfReal]; ring
    rw [hconj, ← clie_smul_neg, clie_neg_add, clie_neg_neg, clie_neg_neg, g.add_comm]
  · rw [g.bracket_smul_left, clie_bracket_smul_right, clie_bracket_add_right,
      clie_bracket_neg_right, t.br_he, t.br_hf, clie_neg_smul]
    rw [g.smul_add, g.smul_add, ← g.mul_smul, ← g.mul_smul, ← g.mul_smul, ← g.mul_smul]
    rw [g.smul_add]
    congr 1
    · congr 1
      rw [c_mul, c_mul, mul_assoc, h_half_2, mul_one]
    · congr 1
      rw [c_mul, c_mul, c_neg, neg_neg, mul_assoc, h_half_2, mul_one]
  · rw [g.bracket_smul_left, clie_bracket_smul_right, g.bracket_add_left,
      clie_bracket_add_right, clie_bracket_add_right]
    simp only [clie_bracket_neg_left]
    rw [g.bracket_self, g.bracket_self, t.br_ef]
    have hfe : g.bracket t.f t.e = g.neg t.h := by
      rw [g.bracket_antisymm, t.br_ef]
    have hneg0 : g.neg g.zero = g.zero := (clie_neg_unique g (g.zero_add g.zero)).symm
    rw [hfe, clie_neg_neg, hneg0, g.zero_add, clie_add_zero]
    have h2t : g.add t.h t.h = g.smul (cOfReal K (two K)) t.h := by
      rw [k_two, show (2 : K.carrier) = 1 + 1 by ring, cOfReal_add, cOfReal_one, ← c_add,
        g.add_smul, ← c_one K, g.one_smul]
    rw [h2t, ← g.mul_smul, ← g.mul_smul, c_mul, c_mul]
    congr 1
    calc half * ihalf * cOfReal K (two K)
        = (half * cOfReal K (two K)) * ihalf := by ring
      _ = 1 * ihalf := by rw [h_half_2]
      _ = ihalf := one_mul ihalf
  · have heh : g.bracket t.e t.h = g.neg (g.smul (cOfReal K (two K)) t.e) := by
      rw [g.bracket_antisymm, t.br_he]
    have hfh : g.bracket t.f t.h = g.neg (g.smul (cNeg K (cOfReal K (two K))) t.f) := by
      rw [g.bracket_antisymm, t.br_hf]
    rw [g.bracket_smul_left, clie_bracket_smul_right, g.bracket_add_left, heh, hfh]
    rw [clie_neg_smul, clie_neg_smul, g.smul_add, g.smul_add, g.smul_add, clie_smul_neg]
    rw [← g.mul_smul, ← g.mul_smul, ← g.mul_smul, ← g.mul_smul]
    congr 1
    · congr 1
      simp only [c_mul]
      calc ihalf * ihalf * -cOfReal K (two K)
          = -(cI K * cI K) * (half * cOfReal K (two K)) * half := by
              dsimp [ihalf]; ring
        _ = -(-1) * 1 * half := by rw [cI_sq, h_half_2]
        _ = half := by ring
    · congr 1
      simp only [c_mul, c_neg]
      calc ihalf * ihalf * -(-(cOfReal K (two K)))
          = (cI K * cI K) * (half * cOfReal K (two K)) * half := by
              dsimp [ihalf]; ring
        _ = (-1) * 1 * half := by rw [cI_sq, h_half_2]
        _ = -half := by ring
  · rw [← g.mul_smul, c_mul, c_neg, c_mul]
    have hc : -(cOfReal K (two K) * cI K) * ihalf = 1 := by
      calc -(cOfReal K (two K) * cI K) * ihalf
          = -(cI K * cI K) * (half * cOfReal K (two K)) := by dsimp [ihalf]; ring
        _ = -(-1) * 1 := by rw [cI_sq, h_half_2]
        _ = 1 := by ring
    rw [hc, ← c_one K, g.one_smul]
  · rw [clie_neg_smul, ← g.mul_smul, c_mul]
    have hci : -cI K * ihalf = half := by
      calc -cI K * ihalf = -(cI K * cI K) * half := by dsimp [ihalf]; ring
        _ = -(-1) * half := by rw [cI_sq]
        _ = half := by ring
    rw [hci, g.smul_add, g.smul_add, clie_smul_neg]
    symm
    calc g.add (g.add (g.smul half t.e) (g.smul (-half) t.f))
          (g.add (g.smul half t.e) (g.smul half t.f))
        = g.add (g.smul half t.e)
            (g.add (g.smul (-half) t.f) (g.add (g.smul half t.e) (g.smul half t.f))) :=
          g.add_assoc _ _ _
      _ = g.add (g.smul half t.e)
            (g.add (g.add (g.smul (-half) t.f) (g.smul half t.f)) (g.smul half t.e)) := by
          congr 1
          rw [g.add_comm (g.smul half t.e) (g.smul half t.f), ← g.add_assoc]
      _ = g.add (g.smul half t.e) (g.add g.zero (g.smul half t.e)) := by
          congr 2
          rw [← g.add_smul, c_add, neg_add_cancel, clie_zero_smul]
      _ = g.add (g.smul half t.e) (g.smul half t.e) := by rw [g.zero_add]
      _ = g.smul (cAdd K half half) t.e := (g.add_smul _ _ _).symm
      _ = t.e := by rw [c_add, h_half_add, ← c_one K, g.one_smul]
  · rw [clie_neg_smul, clie_neg_smul, ← g.mul_smul, c_mul]
    have hci : -cI K * ihalf = half := by
      calc -cI K * ihalf = -(cI K * cI K) * half := by dsimp [ihalf]; ring
        _ = -(-1) * half := by rw [cI_sq]
        _ = half := by ring
    rw [hci, g.smul_add, g.smul_add, clie_smul_neg]
    have hnn : -(-half) = half := by ring
    rw [hnn]
    symm
    calc g.add (g.add (g.smul (-half) t.e) (g.smul half t.f))
          (g.add (g.smul half t.e) (g.smul half t.f))
        = g.add (g.add (g.smul (-half) t.e) (g.smul half t.e))
            (g.add (g.smul half t.f) (g.smul half t.f)) := by
          rw [g.add_assoc, ← g.add_assoc (g.smul half t.f), g.add_comm (g.smul half t.f) (g.smul half t.e),
            g.add_assoc (g.smul half t.e), ← g.add_assoc]
      _ = g.add g.zero (g.add (g.smul half t.f) (g.smul half t.f)) := by
          rw [← g.add_smul, c_add, neg_add_cancel, clie_zero_smul]
      _ = g.smul (cAdd K half half) t.f := by rw [g.zero_add, ← g.add_smul]
      _ = t.f := by rw [c_add, h_half_add, ← c_one K, g.one_smul]

end Part2

section FinSumAndMatrices

lemma finSum_zero {α : Type} [AddCommMonoid α] {n : Nat} :
    finSum (0 : α) (· + ·) (fun _ : Fin n => (0 : α)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => dsimp [finSum]; rw [ih, zero_add]

lemma finSum_add {α : Type} [AddCommMonoid α] {n : Nat} (f g : Fin n → α) :
    finSum (0 : α) (· + ·) (fun i => f i + g i) =
      finSum (0 : α) (· + ·) f + finSum (0 : α) (· + ·) g := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    dsimp [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ac_rfl

lemma finSum_neg {α : Type} [AddCommGroup α] {n : Nat} (f : Fin n → α) :
    finSum (0 : α) (· + ·) (fun i => -f i) = -finSum (0 : α) (· + ·) f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    dsimp [finSum]
    rw [ih (fun i => f i.castSucc), neg_add]

lemma finSum_mul_left {α : Type} [NonUnitalNonAssocSemiring α] {n : Nat}
    (c : α) (f : Fin n → α) :
    finSum (0 : α) (· + ·) (fun i => c * f i) = c * finSum (0 : α) (· + ·) f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    dsimp [finSum]
    rw [ih (fun i => f i.castSucc), mul_add]

lemma finSum_mul_right {α : Type} [NonUnitalNonAssocSemiring α] {n : Nat}
    (f : Fin n → α) (c : α) :
    finSum (0 : α) (· + ·) (fun i => f i * c) = finSum (0 : α) (· + ·) f * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    dsimp [finSum]
    rw [ih (fun i => f i.castSucc), add_mul]

lemma finSum_comm {α : Type} [AddCommMonoid α] {n m : Nat} (f : Fin n → Fin m → α) :
    finSum (0 : α) (· + ·) (fun i => finSum (0 : α) (· + ·) (fun j => f i j)) =
      finSum (0 : α) (· + ·) (fun j => finSum (0 : α) (· + ·) (fun i => f i j)) := by
  induction n with
  | zero => simp [finSum, finSum_zero]
  | succ k ih =>
    dsimp [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    exact (finSum_add (fun j => finSum 0 (· + ·) fun i => f i.castSucc j)
      (fun j => f (Fin.last k) j)).symm

lemma finSum_eq_single {α : Type} [AddCommMonoid α] {n : Nat} (k : Fin n) (f : Fin n → α)
    (hf : ∀ i, i ≠ k → f i = 0) :
    finSum (0 : α) (· + ·) f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    dsimp [finSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have h0 : finSum (0 : α) (· + ·) (fun i : Fin m => f i.castSucc) = 0 := by
        calc finSum (0 : α) (· + ·) (fun i : Fin m => f i.castSucc)
            = finSum (0 : α) (· + ·) (fun _ : Fin m => (0 : α)) := by
              congr 1; funext i
              exact hf i.castSucc (fun heq => by
                have hv := congrArg Fin.val heq
                simp only [Fin.val_castSucc, Fin.val_last] at hv
                omega)
          _ = 0 := finSum_zero
      rw [h0, zero_add]
    · have hlast : f (Fin.last m) = 0 := hf (Fin.last m) (Ne.symm hk)
      have hk_lt : k.val < m := by
        have hk' := k.isLt
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk') (fun h => hk (Fin.ext h))
      let k' : Fin m := ⟨k.val, hk_lt⟩
      have hk' : k'.castSucc = k := Fin.ext rfl
      have hsub := ih k' (fun i => f i.castSucc) (fun i hi => by
        apply hf
        intro heq
        apply hi
        have h1 : i.castSucc.val = k.val := congrArg Fin.val heq
        have hv : i.val = k'.val := h1
        exact Fin.ext hv)
      rw [hsub, hk', hlast, add_zero]

lemma finSum_map {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {n : Nat}
    (φ : α → β) (h0 : φ 0 = 0) (hadd : ∀ x y, φ (x + y) = φ x + φ y) (f : Fin n → α) :
    φ (finSum (0 : α) (· + ·) f) = finSum (0 : β) (· + ·) (fun i => φ (f i)) := by
  induction n with
  | zero => simpa [finSum] using h0
  | succ m ih => dsimp [finSum]; rw [hadd, ih]

lemma finSum_kLe {K : EuclideanField} {n : Nat} (f : Fin n → K.carrier)
    (hf : ∀ i, kLe K 0 (f i)) :
    kLe K 0 (finSum (0 : K.carrier) (· + ·) f) := by
  induction n with
  | zero => exact kLe_refl K 0
  | succ m ih =>
    dsimp [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last m)
    simpa [zero_add] using kLe_add h1 h2

lemma cMat_ext {K : EuclideanField} {n : Nat} {A B : CMat K n}
    (h : ∀ i j, A i j = B i j) : A = B := by
  funext i j; exact h i j

def cMatZero (K : EuclideanField) (n : Nat) : CMat K n := fun _ _ => 0

lemma cMatAdd_apply (K : EuclideanField) (n : Nat) (A B : CMat K n) (i j : Fin n) :
    cMatAdd K n A B i j = A i j + B i j := rfl

lemma cMatNeg_apply (K : EuclideanField) (n : Nat) (A : CMat K n) (i j : Fin n) :
    cMatNeg K n A i j = -A i j := rfl

lemma cMatSmul_apply (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A : CMat K n) (i j : Fin n) :
    cMatSmul K n z A i j = z * A i j := rfl

lemma cMatMul_assoc (K : EuclideanField) (n : Nat) (A B C : CMat K n) :
    cMatMul K n (cMatMul K n A B) C = cMatMul K n A (cMatMul K n B C) := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k =>
      finSum (0 : ComplexOver K) (· + ·) (fun p => A i p * B p k) * C k j) =
    finSum (0 : ComplexOver K) (· + ·) (fun p =>
      A i p * finSum (0 : ComplexOver K) (· + ·) (fun k => B p k * C k j))
  calc finSum (0 : ComplexOver K) (· + ·) (fun k =>
        finSum (0 : ComplexOver K) (· + ·) (fun p => A i p * B p k) * C k j)
      = finSum (0 : ComplexOver K) (· + ·) (fun k =>
          finSum (0 : ComplexOver K) (· + ·) (fun p => A i p * B p k * C k j)) := by
        congr 1; funext k; exact (finSum_mul_right _ _).symm
    _ = finSum (0 : ComplexOver K) (· + ·) (fun p =>
          finSum (0 : ComplexOver K) (· + ·) (fun k => A i p * B p k * C k j)) := finSum_comm _
    _ = finSum (0 : ComplexOver K) (· + ·) (fun p =>
          finSum (0 : ComplexOver K) (· + ·) (fun k => A i p * (B p k * C k j))) := by
        congr 1; funext p; congr 1; funext k; exact mul_assoc _ _ _
    _ = finSum (0 : ComplexOver K) (· + ·) (fun p =>
          A i p * finSum (0 : ComplexOver K) (· + ·) (fun k => B p k * C k j)) := by
        congr 1; funext p; exact finSum_mul_left _ _

lemma cMatId_mul (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatMul K n (cMatId K n) A = A := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k =>
      (if i = k then (1 : ComplexOver K) else 0) * A k j) = A i j
  rw [finSum_eq_single i]
  · simp
  · intro k hk; simp [Ne.symm hk]

lemma cMatMul_id (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatMul K n A (cMatId K n) = A := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k =>
      A i k * (if k = j then (1 : ComplexOver K) else 0)) = A i j
  rw [finSum_eq_single j]
  · simp
  · intro k hk; simp [hk]

lemma cMatMul_zero_left (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatMul K n (cMatZero K n) A = cMatZero K n := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k => (0 : ComplexOver K) * A k j) = 0
  simp [finSum_zero]

lemma cMatMul_zero_right (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatMul K n A (cMatZero K n) = cMatZero K n := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * (0 : ComplexOver K)) = 0
  simp [finSum_zero]

lemma cMatMul_add_left (K : EuclideanField) (n : Nat) (A B C : CMat K n) :
    cMatMul K n (cMatAdd K n A B) C = cMatAdd K n (cMatMul K n A C) (cMatMul K n B C) := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k => (A i k + B i k) * C k j) =
    finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * C k j) +
    finSum (0 : ComplexOver K) (· + ·) (fun k => B i k * C k j)
  simp_rw [add_mul]
  exact finSum_add _ _

lemma cMatMul_add_right (K : EuclideanField) (n : Nat) (A B C : CMat K n) :
    cMatMul K n A (cMatAdd K n B C) = cMatAdd K n (cMatMul K n A B) (cMatMul K n A C) := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * (B k j + C k j)) =
    finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * B k j) +
    finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * C k j)
  simp_rw [mul_add]
  exact finSum_add _ _

lemma cMatMul_neg_left (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatMul K n (cMatNeg K n A) B = cMatNeg K n (cMatMul K n A B) := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k => (-A i k) * B k j) =
    -finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * B k j)
  simp_rw [neg_mul]
  exact finSum_neg _

lemma cMatMul_neg_right (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatMul K n A (cMatNeg K n B) = cMatNeg K n (cMatMul K n A B) := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * (-B k j)) =
    -finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * B k j)
  simp_rw [mul_neg]
  exact finSum_neg _

lemma cMatMul_smul_left (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A B : CMat K n) :
    cMatMul K n (cMatSmul K n z A) B = cMatSmul K n z (cMatMul K n A B) := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k => (z * A i k) * B k j) =
    z * finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * B k j)
  simp_rw [mul_assoc]
  exact finSum_mul_left _ _

lemma cMatMul_smul_right (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A B : CMat K n) :
    cMatMul K n A (cMatSmul K n z B) = cMatSmul K n z (cMatMul K n A B) := by
  apply cMat_ext; intro i j
  change finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * (z * B k j)) =
    z * finSum (0 : ComplexOver K) (· + ·) (fun k => A i k * B k j)
  have h : (fun k => A i k * (z * B k j)) = (fun k => z * (A i k * B k j)) := by
    funext k; ring
  rw [h]
  exact finSum_mul_left _ _

lemma cMatConjTranspose_conjTranspose (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatConjTranspose K n (cMatConjTranspose K n A) = A := by
  apply cMat_ext; intro i j
  exact cConj_conj K (A i j)

lemma cMatConjTranspose_add (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatConjTranspose K n (cMatAdd K n A B) =
      cMatAdd K n (cMatConjTranspose K n A) (cMatConjTranspose K n B) := by
  apply cMat_ext; intro i j
  exact cConj_add K (A j i) (B j i)

lemma cMatConjTranspose_neg (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatConjTranspose K n (cMatNeg K n A) = cMatNeg K n (cMatConjTranspose K n A) := by
  apply cMat_ext; intro i j
  exact cConj_neg K (A j i)

lemma cMatConjTranspose_smul (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A : CMat K n) :
    cMatConjTranspose K n (cMatSmul K n z A) =
      cMatSmul K n (cConj K z) (cMatConjTranspose K n A) := by
  apply cMat_ext; intro i j
  exact cConj_mul K z (A j i)

lemma cMatConjTranspose_mul (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatConjTranspose K n (cMatMul K n A B) =
      cMatMul K n (cMatConjTranspose K n B) (cMatConjTranspose K n A) := by
  apply cMat_ext; intro i j
  dsimp [cMatConjTranspose]
  change cConj K (finSum (0 : ComplexOver K) (· + ·) (fun k => A j k * B k i)) =
    finSum (0 : ComplexOver K) (· + ·) (fun k => cConj K (B k i) * cConj K (A j k))
  rw [finSum_map (cConj K) (cConj_zero K) (cConj_add K)]
  congr 1; funext k
  rw [cConj_mul, mul_comm]

lemma cMatTrace_add (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatTrace K n (cMatAdd K n A B) = cMatTrace K n A + cMatTrace K n B := by
  change finSum (0 : ComplexOver K) (· + ·) (fun i => A i i + B i i) =
    finSum (0 : ComplexOver K) (· + ·) (fun i => A i i) +
    finSum (0 : ComplexOver K) (· + ·) (fun i => B i i)
  exact finSum_add _ _

lemma cMatTrace_neg (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatTrace K n (cMatNeg K n A) = -cMatTrace K n A := by
  change finSum (0 : ComplexOver K) (· + ·) (fun i => -A i i) =
    -finSum (0 : ComplexOver K) (· + ·) (fun i => A i i)
  exact finSum_neg _

lemma cMatTrace_smul (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A : CMat K n) :
    cMatTrace K n (cMatSmul K n z A) = z * cMatTrace K n A := by
  change finSum (0 : ComplexOver K) (· + ·) (fun i => z * A i i) =
    z * finSum (0 : ComplexOver K) (· + ·) (fun i => A i i)
  exact finSum_mul_left _ _

def cMatLieAlgebra (K : EuclideanField) (n : Nat) : ComplexLieAlgebra K where
  carrier := CMat K n
  zero := cMatZero K n
  add := cMatAdd K n
  neg := cMatNeg K n
  smul := cMatSmul K n
  bracket := cMatComm K n
  add_assoc := fun A B C => by
    apply cMat_ext; intro i j; dsimp [cMatAdd]; simp only [c_add]; ring
  add_comm := fun A B => by
    apply cMat_ext; intro i j; dsimp [cMatAdd]; simp only [c_add]; ring
  zero_add := fun A => by
    apply cMat_ext; intro i j; dsimp [cMatAdd, cMatZero]; simp only [c_add]; ring
  add_neg_cancel := fun A => by
    apply cMat_ext; intro i j; dsimp [cMatAdd, cMatNeg, cMatZero]; simp only [c_add, c_neg]; ring
  smul_add := fun a A B => by
    apply cMat_ext; intro i j; dsimp [cMatSmul, cMatAdd]; simp only [c_mul, c_add]; ring
  add_smul := fun a b A => by
    apply cMat_ext; intro i j; dsimp [cMatSmul, cMatAdd]; simp only [c_mul, c_add]; ring
  mul_smul := fun a b A => by
    apply cMat_ext; intro i j; dsimp [cMatSmul]; simp only [c_mul]; ring
  one_smul := fun A => by
    apply cMat_ext; intro i j; dsimp [cMatSmul]; simp only [c_mul, c_one]; ring
  bracket_add_left := fun A B C => by
    dsimp [cMatComm]
    rw [cMatMul_add_left, cMatMul_add_right]
    apply cMat_ext; intro i j; dsimp [cMatAdd, cMatNeg]; simp only [c_add, c_neg]; ring
  bracket_smul_left := fun a A B => by
    dsimp [cMatComm]
    rw [cMatMul_smul_left, cMatMul_smul_right]
    apply cMat_ext; intro i j; dsimp [cMatAdd, cMatNeg, cMatSmul]; simp only [c_add, c_neg, c_mul]; ring
  bracket_self := fun A => by
    apply cMat_ext; intro i j; dsimp [cMatComm, cMatAdd, cMatNeg, cMatZero]; simp only [c_add, c_neg]; ring
  bracket_antisymm := fun A B => by
    apply cMat_ext; intro i j; dsimp [cMatComm, cMatAdd, cMatNeg]; simp only [c_add, c_neg]; ring
  jacobi := fun A B C => by
    dsimp [cMatComm]
    simp only [cMatMul_add_left, cMatMul_add_right, cMatMul_neg_left, cMatMul_neg_right,
      cMatMul_assoc]
    apply cMat_ext; intro i j; dsimp [cMatAdd, cMatNeg, cMatZero]; simp only [c_add, c_neg]; ring

def cMatCompactInvolution (K : EuclideanField) (n : Nat) :
    CompactInvolution K (cMatLieAlgebra K n) where
  tau := fun A => cMatNeg K n (cMatConjTranspose K n A)
  map_add := fun A0 B0 => by
    let A : CMat K n := A0
    let B : CMat K n := B0
    change cMatNeg K n (cMatConjTranspose K n (cMatAdd K n A B)) =
      cMatAdd K n (cMatNeg K n (cMatConjTranspose K n A)) (cMatNeg K n (cMatConjTranspose K n B))
    rw [cMatConjTranspose_add]
    apply cMat_ext; intro i j; dsimp [cMatAdd, cMatNeg]; simp only [c_add, c_neg]; ring
  map_smul := fun z A0 => by
    let A : CMat K n := A0
    change cMatNeg K n (cMatConjTranspose K n (cMatSmul K n z A)) =
      cMatSmul K n (cConj K z) (cMatNeg K n (cMatConjTranspose K n A))
    rw [cMatConjTranspose_smul]
    apply cMat_ext; intro i j; dsimp [cMatSmul, cMatNeg]; simp only [c_mul, c_neg]; ring
  map_bracket := fun A0 B0 => by
    let A : CMat K n := A0
    let B : CMat K n := B0
    change cMatNeg K n (cMatConjTranspose K n (cMatComm K n A B)) =
      cMatComm K n (cMatNeg K n (cMatConjTranspose K n A)) (cMatNeg K n (cMatConjTranspose K n B))
    dsimp [cMatComm]
    rw [cMatConjTranspose_add, cMatConjTranspose_neg, cMatConjTranspose_mul, cMatConjTranspose_mul]
    simp only [cMatMul_neg_left, cMatMul_neg_right]
    apply cMat_ext; intro i j; dsimp [cMatAdd, cMatNeg]; simp only [c_add, c_neg]; ring
  involutive := fun A0 => by
    let A : CMat K n := A0
    change cMatNeg K n (cMatConjTranspose K n (cMatNeg K n (cMatConjTranspose K n A))) = A
    rw [cMatConjTranspose_neg, cMatConjTranspose_conjTranspose]
    apply cMat_ext; intro i j; dsimp [cMatNeg]; simp only [c_neg]; ring

end FinSumAndMatrices

section Part3

def spinDiag (K : EuclideanField) (n k : Nat) : K.carrier :=
  ((n - 1 : Nat) : K.carrier) - (2 : K.carrier) * (k : K.carrier)

def spinH (K : EuclideanField) (n : Nat) : CMat K n :=
  fun i j => if i = j then cOfReal K (spinDiag K n i.val) else 0

def spinCoeff (K : EuclideanField) (n k : Nat) : K.carrier :=
  if h : 0 < (k + 1) * (n - 1 - k) then
    K.sqrt (((k + 1) * (n - 1 - k) : Nat) : K.carrier) (k_nat_pos K _ (Nat.ne_of_gt h))
  else 0

def spinE (K : EuclideanField) (n : Nat) : CMat K n :=
  fun i j => if i.val + 1 = j.val then cOfReal K (spinCoeff K n i.val) else 0

def spinF (K : EuclideanField) (n : Nat) : CMat K n :=
  fun i j => if j.val + 1 = i.val then cOfReal K (spinCoeff K n j.val) else 0

lemma spinCoeff_pos (K : EuclideanField) (n k : Nat) (hk : k + 1 < n) :
    K.lt 0 (spinCoeff K n k) := by
  have hpos : 0 < (k + 1) * (n - 1 - k) := Nat.mul_pos (Nat.succ_pos k) (by omega)
  unfold spinCoeff
  rw [dif_pos hpos]
  exact K.sqrt_pos _ _

lemma spinCoeff_ne_zero (K : EuclideanField) (n k : Nat) (hk : k + 1 < n) :
    spinCoeff K n k ≠ 0 := by
  intro h
  have hp := spinCoeff_pos K n k hk
  rw [h] at hp
  exact K.lt_irrefl 0 hp

lemma spinCoeff_sq (K : EuclideanField) (n k : Nat) (hk : k < n) :
    spinCoeff K n k * spinCoeff K n k =
      ((k : K.carrier) + 1) * (((n - 1 : Nat) : K.carrier) - (k : K.carrier)) := by
  have hkn : k ≤ n - 1 := by omega
  have hsub : ((n - 1 - k : Nat) : K.carrier) = ((n - 1 : Nat) : K.carrier) - (k : K.carrier) := by
    have heq : n - 1 = (n - 1 - k) + k := by omega
    have hc := congrArg (Nat.cast : Nat → K.carrier) heq
    rw [Nat.cast_add] at hc
    calc ((n - 1 - k : Nat) : K.carrier)
        = ((n - 1 - k : Nat) : K.carrier) + (k : K.carrier) - (k : K.carrier) := by ring
      _ = ((n - 1 : Nat) : K.carrier) - (k : K.carrier) := by rw [← hc]
  unfold spinCoeff
  split_ifs with h
  · rw [← k_mul, K.sqrt_sq, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub]
  · have hzero : n - 1 - k = 0 := by
      rcases Nat.eq_zero_or_pos (n - 1 - k) with hz | hp
      · exact hz
      · exfalso; exact h (Nat.mul_pos (Nat.succ_pos k) hp)
    rw [← hsub, hzero, Nat.cast_zero]
    ring

lemma spinH_comm_spinE (K : EuclideanField) (n : Nat) :
    cMatComm K n (spinH K n) (spinE K n) = cMatSmul K n (cOfReal K (two K)) (spinE K n) := by
  apply cMat_ext; intro i j
  dsimp [cMatComm, cMatAdd, cMatNeg, cMatSmul]
  have h1 : cMatMul K n (spinH K n) (spinE K n) i j = spinH K n i i * spinE K n i j := by
    change finSum (0 : ComplexOver K) (· + ·) (fun k => spinH K n i k * spinE K n k j) = _
    rw [finSum_eq_single i]
    intro k hk; simp [spinH, Ne.symm hk]
  have h2 : cMatMul K n (spinE K n) (spinH K n) i j = spinE K n i j * spinH K n j j := by
    change finSum (0 : ComplexOver K) (· + ·) (fun k => spinE K n i k * spinH K n k j) = _
    rw [finSum_eq_single j]
    intro k hk; simp [spinH, hk]
  rw [h1, h2]
  dsimp [spinE]
  split_ifs with hij
  · dsimp [spinH]; simp only [↓reduceIte]
    simp only [c_add, c_neg, c_mul]
    rw [← cOfReal_mul, ← cOfReal_mul, ← cOfReal_mul, ← cOfReal_neg, ← cOfReal_add]
    congr 1
    have hj : (j.val : K.carrier) = (i.val : K.carrier) + 1 := by
      rw [← hij, Nat.cast_add, Nat.cast_one]
    dsimp [spinDiag]
    rw [hj, k_two]
    ring
  · rw [c_add, c_neg, c_mul]; ring

lemma spinH_comm_spinF (K : EuclideanField) (n : Nat) :
    cMatComm K n (spinH K n) (spinF K n) =
      cMatSmul K n (cNeg K (cOfReal K (two K))) (spinF K n) := by
  apply cMat_ext; intro i j
  dsimp [cMatComm, cMatAdd, cMatNeg, cMatSmul]
  have h1 : cMatMul K n (spinH K n) (spinF K n) i j = spinH K n i i * spinF K n i j := by
    change finSum (0 : ComplexOver K) (· + ·) (fun k => spinH K n i k * spinF K n k j) = _
    rw [finSum_eq_single i]
    intro k hk; simp [spinH, Ne.symm hk]
  have h2 : cMatMul K n (spinF K n) (spinH K n) i j = spinF K n i j * spinH K n j j := by
    change finSum (0 : ComplexOver K) (· + ·) (fun k => spinF K n i k * spinH K n k j) = _
    rw [finSum_eq_single j]
    intro k hk; simp [spinH, hk]
  rw [h1, h2]
  dsimp [spinF]
  split_ifs with hij
  · dsimp [spinH]; simp only [↓reduceIte]
    simp only [c_add, c_neg, c_mul]
    rw [neg_mul, ← cOfReal_mul, ← cOfReal_mul, ← cOfReal_mul,
      ← cOfReal_neg, ← cOfReal_neg, ← cOfReal_add]
    congr 1
    have hi : (i.val : K.carrier) = (j.val : K.carrier) + 1 := by
      rw [← hij, Nat.cast_add, Nat.cast_one]
    dsimp [spinDiag]
    rw [hi, k_two]
    ring
  · rw [c_add, c_neg, c_mul]; ring

lemma spinE_mul_spinF (K : EuclideanField) (n : Nat) (i j : Fin n) :
    cMatMul K n (spinE K n) (spinF K n) i j =
      if i = j then cOfReal K (spinCoeff K n i.val * spinCoeff K n i.val) else 0 := by
  change finSum (0 : ComplexOver K) (· + ·) (fun k => spinE K n i k * spinF K n k j) = _
  by_cases hlt : i.val + 1 < n
  · let k0 : Fin n := ⟨i.val + 1, hlt⟩
    rw [finSum_eq_single k0]
    · dsimp [spinE, spinF]
      have hk0 : i.val + 1 = k0.val := rfl
      by_cases hij : i = j
      · rw [if_pos hk0]; subst hij
        rw [if_pos hk0, if_pos rfl, ← cOfReal_mul]
      · have hk0' : j.val + 1 ≠ k0.val := by
          intro heq; apply hij; apply Fin.ext; dsimp [k0] at heq; omega
        rw [if_pos hk0, if_neg hk0', if_neg hij, mul_zero]
    · intro k hk
      dsimp [spinE]
      rw [if_neg (fun heq => hk (Fin.ext heq.symm))]
      ring
  · have h0 : finSum (0 : ComplexOver K) (· + ·) (fun k => spinE K n i k * spinF K n k j) = 0 := by
      calc finSum (0 : ComplexOver K) (· + ·) (fun k => spinE K n i k * spinF K n k j)
          = finSum (0 : ComplexOver K) (· + ·) (fun _ : Fin n => (0 : ComplexOver K)) := by
            congr 1; funext k
            have hne : i.val + 1 ≠ k.val := by omega
            dsimp [spinE]; rw [if_neg hne]; ring
        _ = 0 := finSum_zero
    rw [h0]
    split_ifs with hij
    · have hzero : n - 1 - i.val = 0 := by omega
      have hsc : spinCoeff K n i.val = 0 := by
        unfold spinCoeff
        have : ¬ 0 < (i.val + 1) * (n - 1 - i.val) := by rw [hzero]; simp
        rw [dif_neg this]
      rw [hsc, mul_zero, cOfReal_zero]
    · rfl

lemma spinF_mul_spinE (K : EuclideanField) (n : Nat) (i j : Fin n) :
    cMatMul K n (spinF K n) (spinE K n) i j =
      if i = j then
        if 0 < i.val then cOfReal K (spinCoeff K n (i.val - 1) * spinCoeff K n (i.val - 1))
        else 0
      else 0 := by
  change finSum (0 : ComplexOver K) (· + ·) (fun k => spinF K n i k * spinE K n k j) = _
  by_cases hpos : 0 < i.val
  · let k0 : Fin n := ⟨i.val - 1, by omega⟩
    rw [finSum_eq_single k0]
    · dsimp [spinF, spinE]
      have hk0 : k0.val + 1 = i.val := by dsimp [k0]; omega
      by_cases hij : i = j
      · rw [if_pos hk0]; subst hij
        rw [if_pos hk0, if_pos rfl, if_pos hpos, ← cOfReal_mul]
      · have hk0' : k0.val + 1 ≠ j.val := by
          intro heq; apply hij; apply Fin.ext; dsimp [k0] at heq; omega
        rw [if_pos hk0, if_neg hk0', if_neg hij, mul_zero]
    · intro k hk
      dsimp [spinF]
      have hne : k.val + 1 ≠ i.val := by
        intro heq; apply hk; apply Fin.ext; dsimp [k0]; omega
      rw [if_neg hne]; ring
  · have h0 : finSum (0 : ComplexOver K) (· + ·) (fun k => spinF K n i k * spinE K n k j) = 0 := by
      calc finSum (0 : ComplexOver K) (· + ·) (fun k => spinF K n i k * spinE K n k j)
          = finSum (0 : ComplexOver K) (· + ·) (fun _ : Fin n => (0 : ComplexOver K)) := by
            congr 1; funext k
            have hne : k.val + 1 ≠ i.val := by omega
            dsimp [spinF]; rw [if_neg hne]; ring
        _ = 0 := finSum_zero
    rw [h0]
    split_ifs with hij
    · rfl
    · rfl

lemma spinE_comm_spinF (K : EuclideanField) (n : Nat) :
    cMatComm K n (spinE K n) (spinF K n) = spinH K n := by
  apply cMat_ext; intro i j
  dsimp [cMatComm, cMatAdd, cMatNeg, spinH]
  rw [spinE_mul_spinF, spinF_mul_spinE]
  split_ifs with hij hpos
  · rw [c_add, c_neg, ← cOfReal_neg, ← cOfReal_add]
    congr 1
    rw [spinCoeff_sq K n i.val i.isLt, spinCoeff_sq K n (i.val - 1) (by omega)]
    have hi : ((i.val - 1 : Nat) : K.carrier) = (i.val : K.carrier) - 1 := by
      have heq : i.val = (i.val - 1) + 1 := by omega
      have hc := congrArg (Nat.cast : Nat → K.carrier) heq
      rw [Nat.cast_add, Nat.cast_one] at hc
      calc ((i.val - 1 : Nat) : K.carrier)
          = ((i.val - 1 : Nat) : K.carrier) + 1 - 1 := by ring
        _ = (i.val : K.carrier) - 1 := by rw [← hc]
    rw [hi]
    dsimp [spinDiag]
    ring
  · have hi0 : i.val = 0 := by omega
    rw [spinCoeff_sq K n i.val i.isLt, hi0, Nat.cast_zero, c_add, c_neg, neg_zero, add_zero]
    dsimp [spinDiag]
    congr 1
    simp [Nat.cast_zero]
  · rw [c_add, c_neg]; ring

lemma finSum_two_mul_fin (K : EuclideanField) (n : Nat) :
    finSum (0 : K.carrier) (· + ·) (fun i : Fin n => (2 : K.carrier) * (i.val : K.carrier)) =
      (n : K.carrier) * ((n - 1 : Nat) : K.carrier) := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    dsimp [finSum]
    rw [ih, Nat.cast_succ]
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : m = (m - 1) + 1 := by omega
      have hc : ((m - 1 : Nat) : K.carrier) = (m : K.carrier) - 1 := by
        have hcast := congrArg (Nat.cast : Nat → K.carrier) hm1
        rw [Nat.cast_add, Nat.cast_one] at hcast
        calc ((m - 1 : Nat) : K.carrier)
            = ((m - 1 : Nat) : K.carrier) + 1 - 1 := by ring
          _ = (m : K.carrier) - 1 := by rw [← hcast]
      rw [hc]
      ring

lemma spinH_trace (K : EuclideanField) (n : Nat) : cMatTrace K n (spinH K n) = 0 := by
  change finSum (0 : ComplexOver K) (· + ·) (fun i => spinH K n i i) = 0
  have h1 : (fun i : Fin n => spinH K n i i) =
      (fun i : Fin n => cOfReal K (spinDiag K n i.val)) := by
    funext i; dsimp [spinH]; simp
  rw [h1]
  have hmap := finSum_map (cOfReal K) (cOfReal_zero K) (cOfReal_add K) (fun i : Fin n => spinDiag K n i.val)
  rw [← hmap, ← cOfReal_zero K]
  congr 1
  dsimp [spinDiag]
  have hsub : (fun i : Fin n => ((n - 1 : Nat) : K.carrier) + (-(2 * (i.val : K.carrier)))) =
      (fun i : Fin n => ((n - 1 : Nat) : K.carrier) - 2 * (i.val : K.carrier)) := rfl
  rw [← hsub, finSum_add, finSum_neg, finSum_two_mul_fin]
  have hconst : finSum (0 : K.carrier) (· + ·) (fun _ : Fin n => ((n - 1 : Nat) : K.carrier)) =
      (n : K.carrier) * ((n - 1 : Nat) : K.carrier) := by
    clear hsub hmap h1
    induction n with
    | zero => simp [finSum]
    | succ m ih =>
      dsimp [finSum]
      have h_ind : ∀ (c : K.carrier) (k : Nat),
          finSum (0 : K.carrier) (· + ·) (fun _ : Fin k => c) = (k : K.carrier) * c := by
        intro c k
        induction k with
        | zero => simp [finSum]
        | succ r ihr => dsimp [finSum]; rw [ihr, Nat.cast_succ]; ring
      rw [h_ind, Nat.cast_succ]
      ring
  rw [hconst, add_neg_cancel]

lemma spinE_trace (K : EuclideanField) (n : Nat) : cMatTrace K n (spinE K n) = 0 := by
  change finSum (0 : ComplexOver K) (· + ·) (fun i => spinE K n i i) = 0
  have h1 : (fun i : Fin n => spinE K n i i) = (fun _ : Fin n => (0 : ComplexOver K)) := by
    funext i; dsimp [spinE]; rw [if_neg (by omega)]
  rw [h1, finSum_zero]

lemma spinF_trace (K : EuclideanField) (n : Nat) : cMatTrace K n (spinF K n) = 0 := by
  change finSum (0 : ComplexOver K) (· + ·) (fun i => spinF K n i i) = 0
  have h1 : (fun i : Fin n => spinF K n i i) = (fun _ : Fin n => (0 : ComplexOver K)) := by
    funext i; dsimp [spinF]; rw [if_neg (by omega)]
  rw [h1, finSum_zero]

lemma part3 (K : EuclideanField) (n : Nat) (hn : 2 ≤ n) :
    ∃ u₁ u₂ u₃ : CMat K n,
      IsInSu K n u₁ ∧ IsInSu K n u₂ ∧ IsInSu K n u₃ ∧
      cMatComm K n u₁ u₂ = u₃ ∧ cMatComm K n u₂ u₃ = u₁ ∧ cMatComm K n u₃ u₁ = u₂ ∧
      IsSchurIrreducible K n (fun A => A = u₁ ∨ A = u₂ ∨ A = u₃) := by
  let g := cMatLieAlgebra K n
  let σ := cMatCompactInvolution K n
  let t : Sl2Triple K g :=
    { h := spinH K n
      e := spinE K n
      f := spinF K n
      br_he := spinH_comm_spinE K n
      br_hf := spinH_comm_spinF K n
      br_ef := spinE_comm_spinF K n }
  have hsym : IsTauSymmetricTriple K g σ t := by
    refine ⟨?_, ?_, ?_⟩
    · apply cMat_ext; intro i j
      dsimp [σ, g, cMatLieAlgebra, cMatCompactInvolution, cMatNeg, cMatConjTranspose, t, spinH]
      congr 1
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact cConj_cOfReal K _
      · rw [if_neg (Ne.symm hij), if_neg hij]; exact cConj_zero K
    · apply cMat_ext; intro i j
      dsimp [σ, g, cMatLieAlgebra, cMatCompactInvolution, cMatNeg, cMatConjTranspose, t, spinE, spinF]
      congr 1
      split_ifs
      · exact cConj_cOfReal K _
      · exact cConj_zero K
    · apply cMat_ext; intro i j
      dsimp [σ, g, cMatLieAlgebra, cMatCompactInvolution, cMatNeg, cMatConjTranspose, t, spinE, spinF]
      congr 1
      split_ifs
      · exact cConj_cOfReal K _
      · exact cConj_zero K
  rcases part2 K g σ t hsym with ⟨u₁, u₂, u₃, hτ₁, hτ₂, hτ₃, hb₁₂, hb₂₃, hb₃₁, hh, he, hf⟩
  let u₁c : CMat K n := u₁
  let u₂c : CMat K n := u₂
  let u₃c : CMat K n := u₃
  have hskew : ∀ u : CMat K n, σ.tau u = u → cMatConjTranspose K n u = cMatNeg K n u := by
    intro u hτ
    calc cMatConjTranspose K n u
        = cMatConjTranspose K n (σ.tau u) := by rw [hτ]
      _ = cMatConjTranspose K n (cMatNeg K n (cMatConjTranspose K n u)) := rfl
      _ = cMatNeg K n (cMatConjTranspose K n (cMatConjTranspose K n u)) :=
        cMatConjTranspose_neg K n _
      _ = cMatNeg K n u := by rw [cMatConjTranspose_conjTranspose]
  have hh_eq : spinH K n = cMatSmul K n (cNeg K (cMul K (cOfReal K (two K)) (cI K))) u₁c := hh
  have he_eq : spinE K n = cMatAdd K n u₂c (cMatNeg K n (cMatSmul K n (cI K) u₃c)) := he
  have hf_eq : spinF K n = cMatAdd K n (cMatNeg K n u₂c) (cMatNeg K n (cMatSmul K n (cI K) u₃c)) := hf
  have htr₁ : cMatTrace K n u₁c = 0 := by
    have h1 := congrArg (cMatTrace K n) hh_eq
    rw [spinH_trace, cMatTrace_smul] at h1
    have hc : cNeg K (cMul K (cOfReal K (two K)) (cI K)) =
        cOfReal K (two K) * (-cI K) := by rw [c_neg, c_mul]; ring
    rw [hc, mul_assoc] at h1
    have h2 : -cI K * cMatTrace K n u₁c = 0 :=
      cOfReal_mul_eq_zero (k_two_ne_zero K) h1.symm
    have h3 := congrArg (fun z => cI K * z) h2
    calc cMatTrace K n u₁c
        = -(cI K * cI K) * cMatTrace K n u₁c := by rw [cI_sq]; ring
      _ = cI K * (-cI K * cMatTrace K n u₁c) := by ring
      _ = cI K * 0 := h3
      _ = 0 := mul_zero _
  have htr₂ : cMatTrace K n u₂c = 0 := by
    have he' := congrArg (cMatTrace K n) he_eq
    have hf' := congrArg (cMatTrace K n) hf_eq
    rw [spinE_trace, cMatTrace_add, cMatTrace_neg, cMatTrace_smul] at he'
    rw [spinF_trace, cMatTrace_add, cMatTrace_neg, cMatTrace_neg, cMatTrace_smul] at hf'
    have hsum : cMatTrace K n u₂c + cMatTrace K n u₂c = 0 := by
      calc cMatTrace K n u₂c + cMatTrace K n u₂c
          = (cMatTrace K n u₂c + -(cI K * cMatTrace K n u₃c)) +
            -((-(cMatTrace K n u₂c)) + -(cI K * cMatTrace K n u₃c)) := by ring
        _ = 0 + -(0) := by rw [← he', ← hf']
        _ = 0 := by ring
    have h2 : cOfReal K (two K) * cMatTrace K n u₂c = 0 := by
      rw [k_two, show (2 : K.carrier) = 1 + 1 by ring, cOfReal_add, cOfReal_one, add_mul,
        one_mul, hsum]
    exact cOfReal_mul_eq_zero (k_two_ne_zero K) h2
  have htr₃ : cMatTrace K n u₃c = 0 := by
    have he' := congrArg (cMatTrace K n) he_eq
    rw [spinE_trace, cMatTrace_add, cMatTrace_neg, cMatTrace_smul, htr₂, zero_add] at he'
    have h1 := congrArg (fun z => cI K * z) he'.symm
    calc cMatTrace K n u₃c
        = -(cI K * cI K) * cMatTrace K n u₃c := by rw [cI_sq]; ring
      _ = cI K * -(cI K * cMatTrace K n u₃c) := by ring
      _ = cI K * 0 := h1
      _ = 0 := mul_zero _
  refine ⟨u₁c, u₂c, u₃c, ⟨hskew u₁c hτ₁, htr₁⟩, ⟨hskew u₂c hτ₂, htr₂⟩, ⟨hskew u₃c hτ₃, htr₃⟩,
    hb₁₂, hb₂₃, hb₃₁, ?_⟩
  intro M hM
  have hMu₁ : cMatMul K n M u₁c = cMatMul K n u₁c M := hM u₁c (Or.inl rfl)
  have hMu₂ : cMatMul K n M u₂c = cMatMul K n u₂c M := hM u₂c (Or.inr (Or.inl rfl))
  have hMu₃ : cMatMul K n M u₃c = cMatMul K n u₃c M := hM u₃c (Or.inr (Or.inr rfl))
  have hMh : cMatMul K n M (spinH K n) = cMatMul K n (spinH K n) M := by
    rw [hh_eq, cMatMul_smul_right, cMatMul_smul_left, hMu₁]
  have hMe : cMatMul K n M (spinE K n) = cMatMul K n (spinE K n) M := by
    rw [he_eq, cMatMul_add_right, cMatMul_add_left, cMatMul_neg_right, cMatMul_neg_left,
      cMatMul_smul_right, cMatMul_smul_left, hMu₂, hMu₃]
  have hMoff : ∀ i j : Fin n, i ≠ j → M i j = 0 := by
    intro i j hij
    have hij_eq := congrFun (congrFun hMh i) j
    have hL : cMatMul K n M (spinH K n) i j = M i j * spinH K n j j := by
      change finSum (0 : ComplexOver K) (· + ·) (fun k => M i k * spinH K n k j) = _
      rw [finSum_eq_single j]
      intro k hk; simp [spinH, hk]
    have hR : cMatMul K n (spinH K n) M i j = spinH K n i i * M i j := by
      change finSum (0 : ComplexOver K) (· + ·) (fun k => spinH K n i k * M k j) = _
      rw [finSum_eq_single i]
      intro k hk; simp [spinH, Ne.symm hk]
    rw [hL, hR] at hij_eq
    dsimp [spinH] at hij_eq
    simp only [↓reduceIte] at hij_eq
    have hdiff : (cOfReal K (spinDiag K n j.val) - cOfReal K (spinDiag K n i.val)) * M i j = 0 := by
      calc (cOfReal K (spinDiag K n j.val) - cOfReal K (spinDiag K n i.val)) * M i j
          = M i j * cOfReal K (spinDiag K n j.val) - cOfReal K (spinDiag K n i.val) * M i j := by
            ring
        _ = 0 := by rw [hij_eq, sub_self]
    rw [sub_eq_add_neg, ← cOfReal_neg, ← cOfReal_add] at hdiff
    have hne : spinDiag K n j.val + -spinDiag K n i.val ≠ 0 := by
      dsimp [spinDiag]
      rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hpos : ((j.val - i.val : Nat) : K.carrier) ≠ 0 := k_nat_ne_zero K _ (by omega)
        have hj : (j.val : K.carrier) = ((j.val - i.val : Nat) : K.carrier) + (i.val : K.carrier) := by
          have : j.val = (j.val - i.val) + i.val := by omega
          have := congrArg (Nat.cast : Nat → K.carrier) this
          simpa [Nat.cast_add] using this
        have hcalc : ((n - 1 : Nat) : K.carrier) - 2 * (j.val : K.carrier) +
            -(((n - 1 : Nat) : K.carrier) - 2 * (i.val : K.carrier)) =
            -(2 * ((j.val - i.val : Nat) : K.carrier)) := by rw [hj]; ring
        rw [hcalc]
        intro h0
        have hmul : (2 : K.carrier) * ((j.val - i.val : Nat) : K.carrier) = 0 := by
          have := congrArg Neg.neg h0; simpa using this
        rcases k_mul_eq_zero hmul with h2 | hsub
        · exact k_nat_ne_zero K 2 (by omega) h2
        · exact hpos hsub
      · exact absurd (Fin.ext heq) hij
      · have hpos : ((i.val - j.val : Nat) : K.carrier) ≠ 0 := k_nat_ne_zero K _ (by omega)
        have hi : (i.val : K.carrier) = ((i.val - j.val : Nat) : K.carrier) + (j.val : K.carrier) := by
          have : i.val = (i.val - j.val) + j.val := by omega
          have := congrArg (Nat.cast : Nat → K.carrier) this
          simpa [Nat.cast_add] using this
        have hcalc : ((n - 1 : Nat) : K.carrier) - 2 * (j.val : K.carrier) +
            -(((n - 1 : Nat) : K.carrier) - 2 * (i.val : K.carrier)) =
            (2 : K.carrier) * ((i.val - j.val : Nat) : K.carrier) := by rw [hi]; ring
        rw [hcalc]
        intro h0
        rcases k_mul_eq_zero h0 with h2 | hsub
        · exact k_nat_ne_zero K 2 (by omega) h2
        · exact hpos hsub
    exact cOfReal_mul_eq_zero hne hdiff
  have hMstep : ∀ (k : Nat) (hk : k + 1 < n),
      M ⟨k, by omega⟩ ⟨k, by omega⟩ = M ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ := by
    intro k hk
    let i0 : Fin n := ⟨k, by omega⟩
    let j0 : Fin n := ⟨k + 1, hk⟩
    have heq := congrFun (congrFun hMe i0) j0
    have hL : cMatMul K n M (spinE K n) i0 j0 = M i0 i0 * spinE K n i0 j0 := by
      change finSum (0 : ComplexOver K) (· + ·) (fun p => M i0 p * spinE K n p j0) = _
      rw [finSum_eq_single i0]
      intro p hp
      dsimp [spinE]
      have hne : p.val + 1 ≠ j0.val := by
        intro he; apply hp; apply Fin.ext; dsimp [i0, j0] at *; omega
      rw [if_neg hne]; ring
    have hR : cMatMul K n (spinE K n) M i0 j0 = spinE K n i0 j0 * M j0 j0 := by
      change finSum (0 : ComplexOver K) (· + ·) (fun p => spinE K n i0 p * M p j0) = _
      rw [finSum_eq_single j0]
      intro p hp
      dsimp [spinE]
      have hne : i0.val + 1 ≠ p.val := by
        intro he; apply hp; apply Fin.ext; dsimp [i0, j0] at *; omega
      rw [if_neg hne]; ring
    rw [hL, hR] at heq
    dsimp [spinE] at heq
    have hk1 : i0.val + 1 = j0.val := rfl
    rw [if_pos hk1] at heq
    have hdiff : cOfReal K (spinCoeff K n k) * (M i0 i0 - M j0 j0) = 0 := by
      calc cOfReal K (spinCoeff K n k) * (M i0 i0 - M j0 j0)
          = M i0 i0 * cOfReal K (spinCoeff K n i0.val) -
            cOfReal K (spinCoeff K n i0.val) * M j0 j0 := by dsimp [i0]; ring
        _ = 0 := by rw [heq, sub_self]
    have hsub0 : M i0 i0 - M j0 j0 = 0 :=
      cOfReal_mul_eq_zero (spinCoeff_ne_zero K n k hk) hdiff
    exact sub_eq_zero.mp hsub0
  have hMdiag : ∀ (k : Nat) (hk : k < n),
      M ⟨k, hk⟩ ⟨k, hk⟩ = M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← hMstep m hm, ih (by omega)]
  refine ⟨M ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
  apply cMat_ext; intro i j
  dsimp [cMatSmul, cMatId]
  split_ifs with hij
  · subst hij
    rw [c_mul, c_one, mul_one]
    exact hMdiag i.val i.isLt
  · rw [c_mul, c_zero, mul_zero]
    exact hMoff i j hij

end Part3

section Part4

lemma part4 (K : EuclideanField) (n : Nat) (hn : 1 ≤ n)
    (u₁ u₂ u₃ v₁ v₂ v₃ : CMat K n)
    (hu₁ : IsInSu K n u₁) (hu₂ : IsInSu K n u₂) (hu₃ : IsInSu K n u₃)
    (hv₁ : IsInSu K n v₁) (hv₂ : IsInSu K n v₂) (hv₃ : IsInSu K n v₃)
    (hirr : IsSchurIrreducible K n (fun A => A = u₁ ∨ A = u₂ ∨ A = u₃))
    (hconj : ∃ G Ginv : CMat K n,
      cMatMul K n Ginv G = cMatId K n ∧ cMatMul K n G Ginv = cMatId K n ∧
      cMatMul K n G u₁ = cMatMul K n v₁ G ∧
      cMatMul K n G u₂ = cMatMul K n v₂ G ∧
      cMatMul K n G u₃ = cMatMul K n v₃ G) :
    ∃ U : CMat K n,
      IsUnitary K n U ∧
      cMatMul K n U u₁ = cMatMul K n v₁ U ∧
      cMatMul K n U u₂ = cMatMul K n v₂ U ∧
      cMatMul K n U u₃ = cMatMul K n v₃ U := by
  rcases hconj with ⟨G, Ginv, _, hGGinv, hGu₁, hGu₂, hGu₃⟩
  let Gs := cMatConjTranspose K n G
  let H := cMatMul K n Gs G
  have hcomm_aux : ∀ u v : CMat K n,
      cMatConjTranspose K n u = cMatNeg K n u →
      cMatConjTranspose K n v = cMatNeg K n v →
      cMatMul K n G u = cMatMul K n v G →
      cMatMul K n H u = cMatMul K n u H := by
    intro u v hu hv hGu
    have hct := congrArg (cMatConjTranspose K n) hGu
    rw [cMatConjTranspose_mul, cMatConjTranspose_mul, hu, hv,
      cMatMul_neg_left, cMatMul_neg_right] at hct
    have hct' : cMatMul K n u Gs = cMatMul K n Gs v := by
      have hneg := congrArg (cMatNeg K n) hct
      apply cMat_ext; intro i j
      have := congrFun (congrFun hneg i) j
      dsimp [cMatNeg] at this
      simp only [c_neg, neg_neg] at this
      exact this
    calc cMatMul K n H u
        = cMatMul K n Gs (cMatMul K n G u) := cMatMul_assoc K n Gs G u
      _ = cMatMul K n Gs (cMatMul K n v G) := by rw [hGu]
      _ = cMatMul K n (cMatMul K n Gs v) G := (cMatMul_assoc K n Gs v G).symm
      _ = cMatMul K n (cMatMul K n u Gs) G := by rw [← hct']
      _ = cMatMul K n u H := cMatMul_assoc K n u Gs G
  have hHcomm : ∀ A, (A = u₁ ∨ A = u₂ ∨ A = u₃) →
      cMatMul K n H A = cMatMul K n A H := by
    intro A hA
    rcases hA with hA | hA | hA
    · rw [hA]; exact hcomm_aux u₁ v₁ hu₁.1 hv₁.1 hGu₁
    · rw [hA]; exact hcomm_aux u₂ v₂ hu₂.1 hv₂.1 hGu₂
    · rw [hA]; exact hcomm_aux u₃ v₃ hu₃.1 hv₃.1 hGu₃
  rcases hirr H hHcomm with ⟨c, hc⟩
  let i0 : Fin n := ⟨0, by omega⟩
  have hH00 : H i0 i0 = c := by
    have := congrFun (congrFun hc i0) i0
    dsimp [cMatSmul, cMatId] at this
    simpa [c_mul, c_one] using this
  have hc_real : c = cOfReal K c.re := by
    have him : c.im = 0 := by
      rw [← hH00]
      change (finSum (0 : ComplexOver K) (· + ·)
        (fun k => cConj K (G k i0) * G k i0)).im = 0
      rw [finSum_map ComplexOver.im rfl (fun x y => rfl)]
      have hz : (fun k : Fin n => (cConj K (G k i0) * G k i0).im) =
          (fun _ : Fin n => (0 : K.carrier)) := by
        funext k
        rw [cConj_mul_self]
        rfl
      rw [hz, finSum_zero]
    apply complexOver_ext
    · rfl
    · exact him
  have hc_nonneg : kLe K 0 c.re := by
    rw [← hH00]
    change kLe K 0 (finSum (0 : ComplexOver K) (· + ·)
      (fun k => cConj K (G k i0) * G k i0)).re
    rw [finSum_map ComplexOver.re rfl (fun x y => rfl)]
    apply finSum_kLe
    intro k
    rw [cConj_mul_self]
    dsimp [cOfReal]
    simpa [zero_add] using kLe_add (kLe_sq K (G k i0).re) (kLe_sq K (G k i0).im)
  have hc_pos : K.lt 0 c.re := by
    rcases hc_nonneg with hlt | h0
    · exact hlt
    · exfalso
      have hc0 : c = 0 := by rw [hc_real, ← h0]; rfl
      have hH0 : H = cMatZero K n := by
        apply cMat_ext; intro i j
        have := congrFun (congrFun hc i) j
        dsimp [cMatSmul, cMatId, cMatZero] at this
        simp only [c_mul] at this
        rw [this, hc0, zero_mul]; rfl
      have hGs0 : Gs = cMatZero K n := by
        calc Gs = cMatMul K n Gs (cMatId K n) := (cMatMul_id K n Gs).symm
          _ = cMatMul K n Gs (cMatMul K n G Ginv) := by rw [hGGinv]
          _ = cMatMul K n H Ginv := (cMatMul_assoc K n Gs G Ginv).symm
          _ = cMatMul K n (cMatZero K n) Ginv := by rw [hH0]
          _ = cMatZero K n := cMatMul_zero_left K n Ginv
      have hG0 : G = cMatZero K n := by
        calc G = cMatConjTranspose K n Gs := (cMatConjTranspose_conjTranspose K n G).symm
          _ = cMatConjTranspose K n (cMatZero K n) := by rw [hGs0]
          _ = cMatZero K n := by
            apply cMat_ext; intro i j; dsimp [cMatConjTranspose, cMatZero]; exact cConj_zero K
      have hid0 : cMatId K n = cMatZero K n := by
        calc cMatId K n = cMatMul K n G Ginv := hGGinv.symm
          _ = cMatMul K n (cMatZero K n) Ginv := by rw [hG0]
          _ = cMatZero K n := cMatMul_zero_left K n Ginv
      have h01 := congrFun (congrFun hid0 i0) i0
      dsimp [cMatId, cMatZero] at h01
      simp only [↓reduceIte, c_one, c_zero] at h01
      exact K.zero_ne_one (congrArg ComplexOver.re h01).symm
  let r : K.carrier := K.sqrt c.re hc_pos
  have hr_pos : K.lt 0 r := K.sqrt_pos c.re hc_pos
  have hr_ne : r ≠ 0 := by intro h; rw [h] at hr_pos; exact K.lt_irrefl 0 hr_pos
  let invr : K.carrier := K.inv r
  have hrinv : invr * r = 1 := K.inv_mul_cancel r hr_ne
  have hrsq : r * r = c.re := K.sqrt_sq c.re hc_pos
  have hinv_c : cOfReal K (invr * invr) * c = 1 := by
    rw [hc_real, ← cOfReal_mul, ← cOfReal_one]
    congr 1
    calc invr * invr * c.re = invr * invr * (r * r) := by rw [hrsq]
      _ = (invr * r) * (invr * r) := by ring
      _ = 1 * 1 := by rw [hrinv]
      _ = 1 := by ring
  let U : CMat K n := cMatSmul K n (cOfReal K invr) G
  have hUstarU : cMatMul K n (cMatConjTranspose K n U) U = cMatId K n := by
    dsimp [U]
    rw [cMatConjTranspose_smul, cConj_cOfReal, cMatMul_smul_left, cMatMul_smul_right]
    change cMatSmul K n (cOfReal K invr) (cMatSmul K n (cOfReal K invr) H) = cMatId K n
    rw [hc]
    apply cMat_ext; intro i j
    dsimp [cMatSmul, cMatId]
    simp only [c_mul, c_one, c_zero]
    rw [← mul_assoc, ← mul_assoc, ← cOfReal_mul, hinv_c, one_mul]
  have hUUstar : cMatMul K n U (cMatConjTranspose K n U) = cMatId K n := by
    let V : CMat K n := cMatSmul K n (cOfReal K r) Ginv
    have hUV : cMatMul K n U V = cMatId K n := by
      dsimp [U, V]
      rw [cMatMul_smul_left, cMatMul_smul_right, hGGinv]
      apply cMat_ext; intro i j
      dsimp [cMatSmul, cMatId]
      simp only [c_mul, c_one, c_zero]
      rw [← mul_assoc, ← cOfReal_mul, hrinv, cOfReal_one, one_mul]
    have hUstar_eq_V : cMatConjTranspose K n U = V := by
      calc cMatConjTranspose K n U
          = cMatMul K n (cMatConjTranspose K n U) (cMatId K n) :=
            (cMatMul_id K n _).symm
        _ = cMatMul K n (cMatConjTranspose K n U) (cMatMul K n U V) := by rw [← hUV]
        _ = cMatMul K n (cMatMul K n (cMatConjTranspose K n U) U) V :=
            (cMatMul_assoc K n _ U V).symm
        _ = cMatMul K n (cMatId K n) V := by rw [hUstarU]
        _ = V := cMatId_mul K n V
    rw [hUstar_eq_V, hUV]
  refine ⟨U, ⟨hUstarU, hUUstar⟩, ?_, ?_, ?_⟩
  · dsimp [U]; rw [cMatMul_smul_left, hGu₁, cMatMul_smul_right]
  · dsimp [U]; rw [cMatMul_smul_left, hGu₂, cMatMul_smul_right]
  · dsimp [U]; rw [cMatMul_smul_left, hGu₃, cMatMul_smul_right]

end Part4

section Part5

lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

lemma finSum_two {α : Type} (z : α) (add : α → α → α) (f : Fin 2 → α) :
    finSum z add f = add (add z (f 0)) (f 1) := rfl

lemma finSum_three {α : Type} (z : α) (add : α → α → α) (f : Fin 3 → α) :
    finSum z add f = add (add (add z (f 0)) (f 1)) (f 2) := rfl

lemma part5 (K : EuclideanField) :
    (∃ G Ginv : CMat K 2,
      IsInSL2Complex K G ∧
      cMatMul K 2 Ginv G = cMatId K 2 ∧ cMatMul K 2 G Ginv = cMatId K 2 ∧
      cMatMul K 2 G (cMatOfReal K 2 (sl2E K)) =
        cMatMul K 2 (cMatNeg K 2 (cMatOfReal K 2 (sl2E K))) G) ∧
    (∀ G : RMat K 2,
      IsInSL2Real K G →
      rMatMul K 2 G (sl2E K) ≠ rMatMul K 2 (rMatNeg K 2 (sl2E K)) G) := by
  constructor
  · let G : CMat K 2 := fun i j =>
      if i = 0 ∧ j = 0 then cI K else if i = 1 ∧ j = 1 then cNeg K (cI K) else 0
    let Ginv : CMat K 2 := fun i j =>
      if i = 0 ∧ j = 0 then cNeg K (cI K) else if i = 1 ∧ j = 1 then cI K else 0
    refine ⟨G, Ginv, ?_, ?_, ?_, ?_⟩
    · dsimp [IsInSL2Complex, G]
      simp only [c_add, c_neg, c_mul, c_one]
      apply complexOver_ext <;>
        simp only [cAdd_re, cAdd_im, cNeg_re, cNeg_im, cMul_re, cMul_im, cOne_re, cOne_im,
          cZero_re, cZero_im, cI_re, cI_im, ite_true, ite_false, and_self] <;>
        ring
    · apply cMat_ext; intro i j
      rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp [cMatMul, cMatId, G, Ginv, finSum_two, c_add, c_mul, c_zero, c_one, c_neg] <;>
        apply complexOver_ext <;>
        simp [cNeg_re, cNeg_im, cMul_re, cMul_im, cOne_re, cOne_im, cI_re, cI_im] <;>
        ring
    · apply cMat_ext; intro i j
      rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp [cMatMul, cMatId, G, Ginv, finSum_two, c_add, c_mul, c_zero, c_one, c_neg] <;>
        apply complexOver_ext <;>
        simp [cNeg_re, cNeg_im, cMul_re, cMul_im, cOne_re, cOne_im, cI_re, cI_im] <;>
        ring
    · apply cMat_ext; intro i j
      rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp [cMatMul, cMatNeg, cMatOfReal, sl2E, G, finSum_two,
          c_add, c_mul, c_zero, c_neg, k_zero, k_one] <;>
        apply complexOver_ext <;>
        simp [cNeg_re, cNeg_im, cMul_re, cMul_im, cOfReal_re, cOfReal_im, cI_re, cI_im] <;>
        ring
  · intro G hdet heq
    have h11 := congrFun (congrFun heq 1) 1
    dsimp [rMatMul, rMatNeg, sl2E, finSum] at h11
    have hc : G 1 0 = 0 := by
      have h11' : G 1 0 = 0 := by
        simpa [k_add, k_mul, k_neg, k_zero, k_one] using h11
      exact h11'
    have h01 := congrFun (congrFun heq 0) 1
    dsimp [rMatMul, rMatNeg, sl2E, finSum] at h01
    have hda : G 0 0 = -(G 1 1) := by
      simpa [k_add, k_mul, k_neg, k_zero, k_one] using h01
    have hdet' : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
      simpa [IsInSL2Real, k_sub, k_mul, k_one] using hdet
    rw [hc, hda] at hdet'
    have hsq : G 1 1 * G 1 1 = -1 := by
      calc G 1 1 * G 1 1 = -(-(G 1 1) * G 1 1 - G 0 1 * 0) := by ring
        _ = -1 := by rw [hdet']
    have hlt : K.lt (G 1 1 * G 1 1) 0 := by
      rw [hsq]
      have hneg := K.add_lt_add_left 0 1 (-1) (k_zero_lt_one K)
      have h1 : K.add (-1) 0 = -1 := by rw [k_add]; ring
      have h2 : K.add (-1) 1 = 0 := by rw [k_add]; ring
      rw [h1, h2] at hneg
      exact hneg
    exact k_sq_nonneg (G 1 1) hlt

end Part5

section Part6

lemma part6 (K : EuclideanField) :
    ∃ (X₁ X₂ X₃ H E F : RMat K 3) (P Pinv : CMat K 3),
      rMatTrace K 3 X₁ = K.zero ∧ rMatTrace K 3 X₂ = K.zero ∧ rMatTrace K 3 X₃ = K.zero ∧
      rMatComm K 3 X₁ X₂ = X₃ ∧ rMatComm K 3 X₂ X₃ = X₁ ∧ rMatComm K 3 X₃ X₁ = X₂ ∧
      rMatTrace K 3 H = K.zero ∧ rMatTrace K 3 E = K.zero ∧ rMatTrace K 3 F = K.zero ∧
      rMatComm K 3 H E = rMatSmul K 3 (two K) E ∧
      rMatComm K 3 H F = rMatSmul K 3 (K.neg (two K)) F ∧
      rMatComm K 3 E F = H ∧
      E ≠ rMatZero K 3 ∧
      cMatMul K 3 Pinv P = cMatId K 3 ∧ cMatMul K 3 P Pinv = cMatId K 3 ∧
      cMatMul K 3 Pinv
        (cMatMul K 3
          (cMatSmul K 3 (cNeg K (cMul K (cOfReal K (two K)) (cI K))) (cMatOfReal K 3 X₃)) P) =
        cMatOfReal K 3 H ∧
      cMatMul K 3 Pinv
        (cMatMul K 3
          (cMatAdd K 3 (cMatOfReal K 3 X₂) (cMatSmul K 3 (cI K) (cMatOfReal K 3 X₁))) P) =
        cMatOfReal K 3 E ∧
      cMatMul K 3 Pinv
        (cMatMul K 3
          (cMatAdd K 3 (cMatNeg K 3 (cMatOfReal K 3 X₂))
            (cMatSmul K 3 (cI K) (cMatOfReal K 3 X₁))) P) =
        cMatOfReal K 3 F := by
  let inv2 : K.carrier := K.inv (two K)
  have h2 : inv2 * (2 : K.carrier) = 1 := by
    rw [← k_two K]
    exact K.inv_mul_cancel _ (k_two_ne_zero K)
  have h2' : (2 : K.carrier) * inv2 = 1 := by rw [mul_comm, h2]
  have k_inv2_solve : ∀ (a b c : K.carrier),
      a - b = ((2 : K.carrier) * inv2 - 1) * c → a = b := by
    intro a b c h
    have hsub : (2 : K.carrier) * inv2 - 1 = 0 := sub_eq_zero.mpr h2'
    rw [hsub, zero_mul, sub_eq_zero] at h
    exact h
  let X₁ : RMat K 3 := fun i j =>
    if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0
  let X₂ : RMat K 3 := fun i j =>
    if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1 else 0
  let X₃ : RMat K 3 := fun i j =>
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  let H : RMat K 3 := fun i j =>
    if i = 0 ∧ j = 0 then two K else if i = 2 ∧ j = 2 then K.neg (two K) else 0
  let E : RMat K 3 := fun i j =>
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 1 else 0
  let F : RMat K 3 := fun i j =>
    if i = 1 ∧ j = 0 then two K else if i = 2 ∧ j = 1 then two K else 0
  let P : CMat K 3 := fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 2 then cOfReal K (-inv2)
    else if i = 1 ∧ j = 0 then -cI K
    else if i = 1 ∧ j = 2 then (-cI K) * cOfReal K inv2
    else if i = 2 ∧ j = 1 then 1
    else 0
  let Pinv : CMat K 3 := fun i j =>
    if i = 0 ∧ j = 0 then cOfReal K inv2
    else if i = 0 ∧ j = 1 then cI K * cOfReal K inv2
    else if i = 1 ∧ j = 2 then 1
    else if i = 2 ∧ j = 0 then -1
    else if i = 2 ∧ j = 1 then cI K
    else 0
  refine ⟨X₁, X₂, X₃, H, E, F, P, Pinv,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rMatTrace, X₁, finSum, k_zero, k_add]
  · simp [rMatTrace, X₂, finSum, k_zero, k_add]
  · simp [rMatTrace, X₃, finSum, k_zero, k_add]
  · funext i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [rMatComm, rMatAdd, rMatNeg, rMatMul, X₁, X₂, X₃, finSum_three, k_zero, k_add, k_neg, k_mul]
  · funext i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [rMatComm, rMatAdd, rMatNeg, rMatMul, X₁, X₂, X₃, finSum_three, k_zero, k_add, k_neg, k_mul]
  · funext i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [rMatComm, rMatAdd, rMatNeg, rMatMul, X₁, X₂, X₃, finSum_three, k_zero, k_add, k_neg, k_mul]
  · simp [rMatTrace, H, finSum_three, k_zero, k_add, k_neg, k_two]
  · simp [rMatTrace, E, finSum_three, k_zero, k_add]
  · simp [rMatTrace, F, finSum_three, k_zero, k_add]
  · funext i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [rMatComm, rMatAdd, rMatNeg, rMatMul, rMatSmul, H, E, finSum_three,
        k_zero, k_add, k_neg, k_mul, k_two]
  · funext i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [rMatComm, rMatAdd, rMatNeg, rMatMul, rMatSmul, H, F, finSum_three,
        k_zero, k_add, k_neg, k_mul, k_two]
  · funext i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [rMatComm, rMatAdd, rMatNeg, rMatMul, E, F, H, finSum_three,
        k_zero, k_add, k_neg, k_mul, k_two]
  · intro he0
    have h01 := congrFun (congrFun he0 0) 1
    change (1 : K.carrier) = K.zero at h01
    exact K.zero_ne_one h01.symm
  · apply cMat_ext; intro i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [cMatMul, cMatId, P, Pinv, finSum_three, c_add, c_mul, c_zero, c_one] <;>
      apply complexOver_ext <;>
      simp [cAdd_re, cAdd_im, cNeg_re, cNeg_im, cMul_re, cMul_im, cOne_re, cOne_im,
        cZero_re, cZero_im, cOfReal_re, cOfReal_im, cI_re, cI_im] <;>
      first
        | ring1
        | (apply k_inv2_solve _ _ 1; ring1)
        | (apply k_inv2_solve _ _ (-1); ring1)
        | (apply k_inv2_solve _ _ 2; ring1)
        | (apply k_inv2_solve _ _ (-2); ring1)
  · apply cMat_ext; intro i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [cMatMul, cMatId, P, Pinv, finSum_three, c_add, c_mul, c_zero, c_one] <;>
      apply complexOver_ext <;>
      simp [cAdd_re, cAdd_im, cNeg_re, cNeg_im, cMul_re, cMul_im, cOne_re, cOne_im,
        cZero_re, cZero_im, cOfReal_re, cOfReal_im, cI_re, cI_im] <;>
      first
        | ring1
        | (apply k_inv2_solve _ _ 1; ring1)
        | (apply k_inv2_solve _ _ (-1); ring1)
        | (apply k_inv2_solve _ _ 2; ring1)
        | (apply k_inv2_solve _ _ (-2); ring1)
  · apply cMat_ext; intro i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [cMatMul, cMatSmul, cMatOfReal, X₃, H, P, Pinv, finSum_three,
        c_add, c_mul, c_zero, c_neg, k_two, k_neg] <;>
      apply complexOver_ext <;>
      simp [cAdd_re, cAdd_im, cNeg_re, cNeg_im, cMul_re, cMul_im,
        cOfReal_re, cOfReal_im, cI_re, cI_im] <;>
      first
        | ring1
        | (apply k_inv2_solve _ _ 1; ring1)
        | (apply k_inv2_solve _ _ (-1); ring1)
        | (apply k_inv2_solve _ _ 2; ring1)
        | (apply k_inv2_solve _ _ (-2); ring1)
  · apply cMat_ext; intro i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [cMatMul, cMatAdd, cMatSmul, cMatOfReal, X₁, X₂, E, P, Pinv, finSum_three,
        c_add, c_mul, c_zero] <;>
      apply complexOver_ext <;>
      simp [cAdd_re, cAdd_im, cNeg_re, cNeg_im, cMul_re, cMul_im,
        cZero_re, cZero_im, cOfReal_re, cOfReal_im, cI_re, cI_im] <;>
      first
        | ring1
        | (apply k_inv2_solve _ _ 1; ring1)
        | (apply k_inv2_solve _ _ (-1); ring1)
        | (apply k_inv2_solve _ _ 2; ring1)
        | (apply k_inv2_solve _ _ (-2); ring1)
  · apply cMat_ext; intro i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [cMatMul, cMatAdd, cMatNeg, cMatSmul, cMatOfReal, X₁, X₂, F, P, Pinv, finSum_three,
        c_add, c_mul, c_zero, c_neg, k_two] <;>
      apply complexOver_ext <;>
      simp [cAdd_re, cAdd_im, cNeg_re, cNeg_im, cMul_re, cMul_im,
        cOfReal_re, cOfReal_im, cI_re, cI_im] <;>
      ring1

end Part6

end OMA.P_mo_431471

theorem OMA.solution : type_of% @OMA.S_mo_431471.main :=
  ⟨OMA.P_mo_431471.part1,
   OMA.P_mo_431471.part2,
   OMA.P_mo_431471.part3,
   OMA.P_mo_431471.part4,
   OMA.P_mo_431471.part5,
   OMA.P_mo_431471.part6⟩
