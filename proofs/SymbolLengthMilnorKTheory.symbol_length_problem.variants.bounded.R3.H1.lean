import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R3
import Mathlib

/-! The higher Milnor groups of the complex rational function field in one variable vanish
modulo a prime. -/

-- Credit: @bigdegenenergy

namespace OneVariableMilnor

open MilnorK Polynomial

section PolynomialEmbedding

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F]

private noncomputable def polyUnit (f : Polynomial K →+* F) (hf : Function.Injective f)
    (q : Polynomial K) (hq : q ≠ 0) : Fˣ :=
  Units.mk0 (f q) (fun h ↦ hq (hf (h.trans (map_zero f).symm)))

private noncomputable def constUnit (f : Polynomial K →+* F) (hf : Function.Injective f)
    (c : K) (hc : c ≠ 0) : Fˣ :=
  polyUnit f hf (C c) (by simpa using hc)

private noncomputable def linearUnit (f : Polynomial K →+* F) (hf : Function.Injective f)
    (c : K) : Fˣ :=
  polyUnit f hf (X - C c) (X_sub_C_ne_zero c)

private theorem constant_zero (f : Polynomial K →+* F) (hf : Function.Injective f)
    (p : ℕ) (hp : 0 < p) (c : K) (hc : c ≠ 0) :
    MilnorK.of p (constUnit f hf c hc) = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp
  have hd₀ : d ≠ 0 := by
    intro h
    exact hc (by rw [← hd, h, zero_pow hp.ne'])
  have hu : constUnit f hf d hd₀ ^ p = constUnit f hf c hc := by
    apply Units.ext
    change (f (C d)) ^ p = f (C c)
    rw [← map_pow, ← map_pow, hd]
  rw [← hu, of_pow, nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul]

-- Applying Steinberg to a and to a⁻¹ gives the diagonal identity after killing −1.
private theorem square_zero (p : ℕ) (e : Fˣ) (he : (e : F) = -1)
    (he₀ : MilnorK.of p e = 0) (a : Fˣ) : MilnorK.of p a * MilnorK.of p a = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have ha' : (a : F) ≠ 1 := fun h ↦ ha (Units.ext h)
  let b : Fˣ := Units.mk0 (1 - (a : F)) (sub_ne_zero.mpr (Ne.symm ha'))
  have h₁ : MilnorK.of p a * MilnorK.of p b = 0 :=
    of_mul_of_eq_zero p a b (by change (a : F) + (1 - (a : F)) = 1; ring)
  have h₂ : MilnorK.of p a⁻¹ * MilnorK.of p (e * a⁻¹ * b) = 0 := by
    apply of_mul_of_eq_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, he]
    change (a : F)⁻¹ + -1 * (a : F)⁻¹ * (1 - (a : F)) = 1
    field_simp [a.ne_zero]
    <;> ring
  have h₂' : -MilnorK.of p a * (-MilnorK.of p a + MilnorK.of p b) = 0 := by
    simpa only [of_mul, of_inv, he₀, zero_add] using h₂
  have hb : -MilnorK.of p a * MilnorK.of p b = 0 :=
    (_root_.neg_mul (MilnorK.of p a) (MilnorK.of p b)).trans (by rw [h₁, neg_zero])
  calc
    MilnorK.of p a * MilnorK.of p a = -MilnorK.of p a * -MilnorK.of p a :=
      (neg_mul_neg (MilnorK.of p a) (MilnorK.of p a)).symm
    _ = -MilnorK.of p a * (-MilnorK.of p a + MilnorK.of p b) := by rw [mul_add, hb, add_zero]
    _ = 0 := h₂'

private theorem linear_pair_zero (f : Polynomial K →+* F) (hf : Function.Injective f)
    (p : ℕ) (hp : 0 < p) (a b : K) :
    MilnorK.of p (linearUnit f hf a) * MilnorK.of p (linearUnit f hf b) = 0 := by
  by_cases hab : a = b
  · subst b
    exact square_zero p (constUnit f hf (-1) (by simp))
      (by change f (C (-1)) = -1; simp) (constant_zero f hf p hp (-1) (by simp)) _
  · let c := b - a
    have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    let u := linearUnit f hf a / constUnit f hf c hc
    let v := linearUnit f hf b / constUnit f hf (-c) (neg_ne_zero.mpr hc)
    have huv : (u : F) + (v : F) = 1 := by
      simp only [u, v, Units.val_div_eq_div_val, linearUnit, constUnit, polyUnit, Units.val_mk0]
      have hd : f (C c) ≠ 0 := (constUnit f hf c hc).ne_zero
      rw [map_neg, map_neg, div_neg, ← sub_eq_add_neg, ← sub_div, div_eq_iff hd]
      simp only [c, map_sub, one_mul]
      ring
    have hu : MilnorK.of p u = MilnorK.of p (linearUnit f hf a) := by
      simp only [u, div_eq_mul_inv, of_mul, of_inv, constant_zero f hf p hp, neg_zero, add_zero]
    have hv : MilnorK.of p v = MilnorK.of p (linearUnit f hf b) := by
      simp only [v, div_eq_mul_inv, of_mul, of_inv, constant_zero f hf p hp, neg_zero, add_zero]
    rw [← hu, ← hv]
    exact of_mul_of_eq_zero p u v huv

-- Over an algebraically closed field a nonzero polynomial is a product of a
-- nonzero constant and linear factors. Induct by removing one root at a time.
private theorem polynomial_induction (f : Polynomial K →+* F) (hf : Function.Injective f)
    (p : ℕ) (hp : 0 < p) (P : MilnorK F p → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x + y))
    (hl : ∀ c, P (MilnorK.of p (linearUnit f hf c)))
    (q : Polynomial K) (hq : q ≠ 0) : P (MilnorK.of p (polyUnit f hf q hq)) := by
  induction h : q.natDegree using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases hn : n = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (h.trans hn)
      have hc : c ≠ 0 := by simpa using hq
      change P (MilnorK.of p (constUnit f hf c hc))
      rw [constant_zero f hf p hp]
      exact hz
    · have hdeg : q.degree ≠ 0 := (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q hdeg
      obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      have hr : r ≠ 0 := by
        intro h₀
        exact hq (by simp [h₀])
      have hr_lt : r.natDegree < n := by
        rw [Polynomial.natDegree_mul (X_sub_C_ne_zero c) hr, Polynomial.natDegree_X_sub_C] at h
        omega
      have heq : polyUnit f hf ((X - C c) * r) hq = linearUnit f hf c * polyUnit f hf r hr :=
        Units.ext (map_mul f _ _)
      rw [heq, of_mul]
      exact ha _ _ (hl c) (ih _ hr_lt r hr rfl)

end PolynomialEmbedding

private abbrev M := MvPolynomial (Fin 1) ℂ
private abbrev L := MvRatFunc (Fin 1) ℂ

private noncomputable def polEquiv : M ≃ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)

private noncomputable def incl : Polynomial ℂ →+* L :=
  (algebraMap M L).comp polEquiv.symm.toRingHom

private theorem incl_injective : Function.Injective incl :=
  (IsFractionRing.injective M L).comp polEquiv.symm.injective

-- A unit of the rational function field is a quotient of nonzero polynomials.
private theorem rational_induction (p : ℕ) (hp : 0 < p) (P : MilnorK L p → Prop)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y)) (hn : ∀ x, P x → P (-x))
    (hl : ∀ c, P (MilnorK.of p (linearUnit incl incl_injective c))) (u : Lˣ) :
    P (MilnorK.of p u) := by
  have h := IsFractionRing.mk'_num_den' M (u : L)
  let a := IsFractionRing.num M (u : L)
  let b := IsFractionRing.den M (u : L)
  change algebraMap M L a / algebraMap M L (b : M) = (u : L) at h
  have ha₀ : a ≠ 0 := by
    intro h₀
    exact u.ne_zero (by simpa [h₀] using h.symm)
  have hb₀ : (b : M) ≠ 0 := nonZeroDivisors.ne_zero b.prop
  have ha' : polEquiv a ≠ 0 := fun h₀ ↦ ha₀ (polEquiv.injective (h₀.trans (map_zero _).symm))
  have hb' : polEquiv (b : M) ≠ 0 := fun h₀ ↦ hb₀ (polEquiv.injective (h₀.trans (map_zero _).symm))
  have hu : u = polyUnit incl incl_injective (polEquiv a) ha' /
      polyUnit incl incl_injective (polEquiv (b : M)) hb' := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    change (u : L) = algebraMap M L (polEquiv.symm (polEquiv a)) /
      algebraMap M L (polEquiv.symm (polEquiv (b : M)))
    simpa only [AlgEquiv.symm_apply_apply] using h.symm
  rw [hu, div_eq_mul_inv, of_mul, of_inv]
  exact ha _ _ (polynomial_induction incl incl_injective p hp P hz ha hl _ ha')
    (hn _ (polynomial_induction incl incl_injective p hp P hz ha hl _ hb'))

private theorem pair_zero (p : ℕ) (hp : 0 < p) (u v : Lˣ) :
    MilnorK.of p u * MilnorK.of p v = 0 := by
  refine rational_induction p hp (fun x ↦ x * MilnorK.of p v = 0) (zero_mul _) ?_ ?_ ?_ u
  · intro x y hx hy
    rw [add_mul, hx, hy, add_zero]
  · intro x hx
    exact (_root_.neg_mul x (MilnorK.of p v)).trans (by rw [hx, neg_zero])
  · intro a
    refine rational_induction p hp (fun y ↦ MilnorK.of p (linearUnit incl incl_injective a) * y = 0)
      (mul_zero _) ?_ ?_ (linear_pair_zero incl incl_injective p hp a) v
    · intro x y hx hy
      rw [mul_add, hx, hy, add_zero]
    · intro x hx
      exact (_root_.mul_neg (MilnorK.of p (linearUnit incl incl_injective a)) x).trans
        (by rw [hx, neg_zero])

end OneVariableMilnor

open MilnorK

theorem OMA.solution : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R3.H1 := by
  intro n p hn hp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [eq_bot_iff, MilnorK.grade, AddSubgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_bot, symbol_succ, symbol_succ, ← mul_assoc,
    OneVariableMilnor.pair_zero p hp.pos, zero_mul]
