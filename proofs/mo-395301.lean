import OMAStatements.S_mo_395301
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

open OMA.S_mo_395301
open LieAlgebra.SpecialLinear

namespace OMA.P_mo_395301

universe u

section Sl2Helpers

lemma sl2_decomp {K : Type u} [CommRing K] (x : sl (Fin 2) K) :
    x = x.1 0 0 • sl2H K + x.1 0 1 • sl2E K + x.1 1 0 • sl2F K := by
  ext i j
  have htr : Matrix.trace x.1 = 0 := x.2
  have h11 : x.1 1 1 = -x.1 0 0 := by
    have hsum : x.1 0 0 + x.1 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using htr
    exact eq_neg_of_add_eq_zero_right hsum
  fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, sl2F, h11]

lemma sl2_rep_ext {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]
    {ρ₁ ρ₂ : Sl2Rep K M}
    (hE : ρ₁ (sl2E K) = ρ₂ (sl2E K))
    (hH : ρ₁ (sl2H K) = ρ₂ (sl2H K))
    (hF : ρ₁ (sl2F K) = ρ₂ (sl2F K)) : ρ₁ = ρ₂ := by
  apply DFunLike.coe_injective
  funext x
  conv_lhs => rw [sl2_decomp x]
  conv_rhs => rw [sl2_decomp x]
  simp only [map_add, map_smul, hE, hH, hF]

def mkSl2Rep {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]
    (E H F : Module.End K M)
    (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = (-2 : K) • F)
    (hEF : E * F - F * E = H) :
    Sl2Rep K M :=
  @LieHom.mk K (sl (Fin 2) K) (Module.End K M) _ _ _
    LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
    (toLinearMap :=
      { toFun := fun x => x.1 0 0 • H + x.1 0 1 • E + x.1 1 0 • F
        map_add' := fun x y => by
          have hadd : (x + y).1 = x.1 + y.1 := rfl
          rw [hadd]
          simp only [Matrix.add_apply, add_smul]
          abel
        map_smul' := fun c x => by
          have hsmul : (c • x).1 = c • x.1 := rfl
          rw [hsmul]
          simp only [Matrix.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply] })
    (map_lie' := fun {x y} => by
      have htr_x : x.1 1 1 = -x.1 0 0 := by
        have htr : Matrix.trace x.1 = 0 := x.2
        have hsum : x.1 0 0 + x.1 1 1 = 0 := by
          simpa [Matrix.trace, Fin.sum_univ_two] using htr
        exact eq_neg_of_add_eq_zero_right hsum
      have htr_y : y.1 1 1 = -y.1 0 0 := by
        have htr : Matrix.trace y.1 = 0 := y.2
        have hsum : y.1 0 0 + y.1 1 1 = 0 := by
          simpa [Matrix.trace, Fin.sum_univ_two] using htr
        exact eq_neg_of_add_eq_zero_right hsum
      have h00 : ⁅x, y⁆.1 0 0 = x.1 0 1 * y.1 1 0 - y.1 0 1 * x.1 1 0 := by
        rw [sl_bracket]
        simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have h01 : ⁅x, y⁆.1 0 1 = 2 * (x.1 0 0 * y.1 0 1 - y.1 0 0 * x.1 0 1) := by
        rw [sl_bracket]
        simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, htr_x, htr_y]
        ring
      have h10 : ⁅x, y⁆.1 1 0 = 2 * (y.1 0 0 * x.1 1 0 - x.1 0 0 * y.1 1 0) := by
        rw [sl_bracket]
        simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, htr_x, htr_y]
        ring
      change ⁅x, y⁆.1 0 0 • H + ⁅x, y⁆.1 0 1 • E + ⁅x, y⁆.1 1 0 • F =
        (x.1 0 0 • H + x.1 0 1 • E + x.1 1 0 • F) *
          (y.1 0 0 • H + y.1 0 1 • E + y.1 1 0 • F) -
        (y.1 0 0 • H + y.1 0 1 • E + y.1 1 0 • F) *
          (x.1 0 0 • H + x.1 0 1 • E + x.1 1 0 • F)
      rw [h00, h01, h10]
      have hexp :
          (x.1 0 0 • H + x.1 0 1 • E + x.1 1 0 • F) *
            (y.1 0 0 • H + y.1 0 1 • E + y.1 1 0 • F) -
          (y.1 0 0 • H + y.1 0 1 • E + y.1 1 0 • F) *
            (x.1 0 0 • H + x.1 0 1 • E + x.1 1 0 • F) =
          (x.1 0 0 * y.1 0 1 - y.1 0 0 * x.1 0 1) • (H * E - E * H) +
          (x.1 0 0 * y.1 1 0 - y.1 0 0 * x.1 1 0) • (H * F - F * H) +
          (x.1 0 1 * y.1 1 0 - y.1 0 1 * x.1 1 0) • (E * F - F * E) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sub_smul,
          add_smul, neg_smul, mul_sub]
        simp only [mul_comm (y.1 _ _) (x.1 _ _)]
        module
      rw [hexp, hHE, hHF, hEF]
      module)

lemma mkSl2Rep_apply_E {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]
    (E H F : Module.End K M)
    (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = (-2 : K) • F)
    (hEF : E * F - F * E = H) :
    mkSl2Rep E H F hHE hHF hEF (sl2E K) = E := by
  change (sl2E K).1 0 0 • H + (sl2E K).1 0 1 • E + (sl2E K).1 1 0 • F = E
  simp [sl2E]

lemma mkSl2Rep_apply_H {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]
    (E H F : Module.End K M)
    (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = (-2 : K) • F)
    (hEF : E * F - F * E = H) :
    mkSl2Rep E H F hHE hHF hEF (sl2H K) = H := by
  change (sl2H K).1 0 0 • H + (sl2H K).1 0 1 • E + (sl2H K).1 1 0 • F = H
  simp [sl2H]

lemma mkSl2Rep_apply_F {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]
    (E H F : Module.End K M)
    (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = (-2 : K) • F)
    (hEF : E * F - F * E = H) :
    mkSl2Rep E H F hHE hHF hEF (sl2F K) = F := by
  change (sl2F K).1 0 0 • H + (sl2F K).1 0 1 • E + (sl2F K).1 1 0 • F = F
  simp [sl2F]

end Sl2Helpers

section GradedHelpers

lemma end_ext_single {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {A B : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (h : ∀ (j : Fin (2 * d + 1)) (v : V j), A (Pi.single j v) = B (Pi.single j v)) :
    A = B := by
  apply LinearMap.ext
  intro x
  have hx : x = ∑ j : Fin (2 * d + 1), Pi.single j (x j) :=
    (LinearMap.sum_single_apply V x).symm
  rw [hx]
  simp only [map_sum, h]

lemma gradingOp_single {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (j : Fin (2 * d + 1)) (v : V j) :
    gradingOp K d V (Pi.single j v) =
      (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) • Pi.single j v := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp [gradingOp]
  · simp [gradingOp, Pi.single_eq_of_ne hij]

lemma hasDegreePosTwo_single {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {L : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hL : HasDegreePosTwo L) (j : Fin (2 * d + 1)) (v : V j) :
    (∀ h : j.1 + 2 < 2 * d + 1,
      L (Pi.single j v) = Pi.single ⟨j.1 + 2, h⟩ (L (Pi.single j v) ⟨j.1 + 2, h⟩)) ∧
    (2 * d + 1 ≤ j.1 + 2 → L (Pi.single j v) = 0) := by
  constructor
  · intro h
    ext i
    by_cases hi : i.1 = j.1 + 2
    · have hieq : i = ⟨j.1 + 2, h⟩ := Fin.ext hi
      subst hieq
      simp
    · rw [hL j v i hi, Pi.single_eq_of_ne (fun h' => hi (congrArg Fin.val h'))]
  · intro h
    ext i
    have hi : i.1 ≠ j.1 + 2 := by omega
    simp [hL j v i hi]

lemma hasDegreePosTwo_single_eq {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {L : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hL : HasDegreePosTwo L) {j : Fin (2 * d + 1)} (v : V j)
    (h : j.1 + 2 < 2 * d + 1) :
    L (Pi.single j v) = Pi.single ⟨j.1 + 2, h⟩ (L (Pi.single j v) ⟨j.1 + 2, h⟩) :=
  (hasDegreePosTwo_single hL j v).1 h

lemma hasDegreePosTwo_single_zero {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {L : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hL : HasDegreePosTwo L) {j : Fin (2 * d + 1)} (v : V j)
    (h : 2 * d + 1 ≤ j.1 + 2) :
    L (Pi.single j v) = 0 :=
  (hasDegreePosTwo_single hL j v).2 h

lemma hasDegreePosTwo_pow_single {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {L : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hL : HasDegreePosTwo L) :
    ∀ (m : ℕ) (j : Fin (2 * d + 1)) (v : V j),
      (∀ h : j.1 + 2 * m < 2 * d + 1,
        (L ^ m) (Pi.single j v) =
          Pi.single ⟨j.1 + 2 * m, h⟩ ((L ^ m) (Pi.single j v) ⟨j.1 + 2 * m, h⟩)) ∧
      (2 * d + 1 ≤ j.1 + 2 * m → (L ^ m) (Pi.single j v) = 0)
  | 0, j, v => by
    constructor
    · intro _; simp
    · intro h; exfalso; omega
  | m + 1, j, v => by
    have ih := hasDegreePosTwo_pow_single hL m j v
    have hpow : (L ^ (m + 1)) (Pi.single j v) = L ((L ^ m) (Pi.single j v)) := by
      rw [pow_succ', Module.End.mul_apply]
    constructor
    · intro h
      have hm : j.1 + 2 * m < 2 * d + 1 := by omega
      rw [hpow, ih.1 hm]
      have h1 := hasDegreePosTwo_single_eq hL ((L ^ m) (Pi.single j v) ⟨j.1 + 2 * m, hm⟩)
        (by dsimp only; omega)
      have heq : (⟨(⟨j.1 + 2 * m, hm⟩ : Fin (2 * d + 1)).1 + 2, by dsimp only; omega⟩ :
          Fin (2 * d + 1)) = ⟨j.1 + 2 * (m + 1), h⟩ := Fin.ext (by dsimp only; omega)
      rw [← heq]
      exact h1
    · intro h
      by_cases hm : j.1 + 2 * m < 2 * d + 1
      · rw [hpow, ih.1 hm]
        exact hasDegreePosTwo_single_zero hL _ (by omega)
      · rw [hpow, ih.2 (by omega), map_zero]

lemma hasDegreePosTwo_pow_single_eq {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {L : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hL : HasDegreePosTwo L) (m : ℕ) {j : Fin (2 * d + 1)} (v : V j)
    (h : j.1 + 2 * m < 2 * d + 1) :
    (L ^ m) (Pi.single j v) =
      Pi.single ⟨j.1 + 2 * m, h⟩ ((L ^ m) (Pi.single j v) ⟨j.1 + 2 * m, h⟩) :=
  (hasDegreePosTwo_pow_single hL m j v).1 h

lemma hasDegreePosTwo_pow_single_zero {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {L : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hL : HasDegreePosTwo L) (m : ℕ) {j : Fin (2 * d + 1)} (v : V j)
    (h : 2 * d + 1 ≤ j.1 + 2 * m) :
    (L ^ m) (Pi.single j v) = 0 :=
  (hasDegreePosTwo_pow_single hL m j v).2 h

lemma hasDegreeNegTwo_single {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {Λ : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hΛ : HasDegreeNegTwo Λ) (j : Fin (2 * d + 1)) (v : V j) :
    (∀ h : 2 ≤ j.1,
      Λ (Pi.single j v) = Pi.single ⟨j.1 - 2, by omega⟩ (Λ (Pi.single j v) ⟨j.1 - 2, by omega⟩)) ∧
    (j.1 < 2 → Λ (Pi.single j v) = 0) := by
  constructor
  · intro h
    ext i
    by_cases hi : i.1 = j.1 - 2
    · have hieq : i = ⟨j.1 - 2, by omega⟩ := Fin.ext hi
      rw [hieq]
      simp
    · have hi' : i.1 + 2 ≠ j.1 := by omega
      rw [hΛ j v i hi', Pi.single_eq_of_ne (fun h' => hi (congrArg Fin.val h'))]
  · intro h
    ext i
    have hi : i.1 + 2 ≠ j.1 := by omega
    simp [hΛ j v i hi]

lemma hasDegreeNegTwo_single_eq {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {Λ : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hΛ : HasDegreeNegTwo Λ) {j : Fin (2 * d + 1)} (v : V j) (h : 2 ≤ j.1) :
    Λ (Pi.single j v) = Pi.single ⟨j.1 - 2, by omega⟩ (Λ (Pi.single j v) ⟨j.1 - 2, by omega⟩) :=
  (hasDegreeNegTwo_single hΛ j v).1 h

lemma hasDegreeNegTwo_single_zero {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {Λ : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hΛ : HasDegreeNegTwo Λ) {j : Fin (2 * d + 1)} (v : V j) (h : j.1 < 2) :
    Λ (Pi.single j v) = 0 :=
  (hasDegreeNegTwo_single hΛ j v).2 h

lemma hasDegreeNegTwo_pow_single {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {Λ : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hΛ : HasDegreeNegTwo Λ) :
    ∀ (m : ℕ) (j : Fin (2 * d + 1)) (v : V j),
      (∀ h : 2 * m ≤ j.1,
        (Λ ^ m) (Pi.single j v) =
          Pi.single ⟨j.1 - 2 * m, by omega⟩ ((Λ ^ m) (Pi.single j v) ⟨j.1 - 2 * m, by omega⟩)) ∧
      (j.1 < 2 * m → (Λ ^ m) (Pi.single j v) = 0)
  | 0, j, v => by
    constructor
    · intro _; simp
    · intro h; exfalso; omega
  | m + 1, j, v => by
    have ih := hasDegreeNegTwo_pow_single hΛ m j v
    have hpow : (Λ ^ (m + 1)) (Pi.single j v) = Λ ((Λ ^ m) (Pi.single j v)) := by
      rw [pow_succ', Module.End.mul_apply]
    constructor
    · intro h
      have hm : 2 * m ≤ j.1 := by omega
      rw [hpow, ih.1 hm]
      have h1 := hasDegreeNegTwo_single_eq hΛ ((Λ ^ m) (Pi.single j v) ⟨j.1 - 2 * m, by omega⟩)
        (by dsimp only; omega)
      have heq : (⟨(⟨j.1 - 2 * m, by omega⟩ : Fin (2 * d + 1)).1 - 2, by dsimp only; omega⟩ :
          Fin (2 * d + 1)) = ⟨j.1 - 2 * (m + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [← heq]
      exact h1
    · intro h
      by_cases hm : 2 * m ≤ j.1
      · rw [hpow, ih.1 hm]
        exact hasDegreeNegTwo_single_zero hΛ _ (by dsimp only; omega)
      · rw [hpow, ih.2 (by omega), map_zero]

lemma hasDegreeNegTwo_pow_single_eq {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {Λ : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hΛ : HasDegreeNegTwo Λ) (m : ℕ) {j : Fin (2 * d + 1)} (v : V j) (h : 2 * m ≤ j.1) :
    (Λ ^ m) (Pi.single j v) =
      Pi.single ⟨j.1 - 2 * m, by omega⟩ ((Λ ^ m) (Pi.single j v) ⟨j.1 - 2 * m, by omega⟩) :=
  (hasDegreeNegTwo_pow_single hΛ m j v).1 h

lemma bracket_gradingOp_posTwo {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {L : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hL : HasDegreePosTwo L) :
    gradingOp K d V * L - L * gradingOp K d V = (2 : K) • L := by
  apply end_ext_single
  intro j v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
  rw [gradingOp_single j v, map_smul]
  by_cases hj : j.1 + 2 < 2 * d + 1
  · rw [hasDegreePosTwo_single_eq hL v hj, gradingOp_single]
    dsimp only
    rw [← sub_smul, show ((((j.1 + 2 : ℕ) : ℤ) - (d : ℤ) : ℤ) : K) -
      (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) = (2 : K) by push_cast; ring]
  · rw [hasDegreePosTwo_single_zero hL v (by omega)]
    simp

lemma bracket_gradingOp_negTwo {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {Λ : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hΛ : HasDegreeNegTwo Λ) :
    gradingOp K d V * Λ - Λ * gradingOp K d V = (-2 : K) • Λ := by
  apply end_ext_single
  intro j v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
  rw [gradingOp_single j v, map_smul]
  by_cases hj : 2 ≤ j.1
  · rw [hasDegreeNegTwo_single_eq hΛ v hj, gradingOp_single]
    dsimp only
    rw [← sub_smul, show ((((j.1 - 2 : ℕ) : ℤ) - (d : ℤ) : ℤ) : K) -
      (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) = (-2 : K) by rw [Nat.cast_sub hj]; push_cast; ring]
  · rw [hasDegreeNegTwo_single_zero hΛ v (by omega)]
    simp

end GradedHelpers

section HardLefschetzFromSl2

lemma sl2_F_E_succ {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {E F : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hE : HasDegreePosTwo E)
    (hEF : E * F - F * E = gradingOp K d V)
    {k : ℕ} (hk : k ≤ d) (v : V ⟨k, by omega⟩)
    (hFv : F (Pi.single ⟨k, by omega⟩ v) = 0) :
    ∀ r : ℕ, r + 1 ≤ d - k →
      F ((E ^ (r + 1)) (Pi.single ⟨k, by omega⟩ v)) =
        (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K) • (E ^ r) (Pi.single ⟨k, by omega⟩ v)
  | 0, _ => by
    have hFE : F * E = E * F - gradingOp K d V := eq_sub_of_add_eq' (by
      have := congrArg (fun T => T + F * E) hEF
      simpa [sub_add_cancel] using this.symm)
    rw [pow_one, pow_zero, Module.End.one_apply, ← Module.End.mul_apply, hFE,
      LinearMap.sub_apply, Module.End.mul_apply, hFv, map_zero, zero_sub,
      gradingOp_single]
    simp only [Int.ofNat_zero, zero_add, one_mul, sub_zero]
    rw [← neg_smul]
    congr 1
    push_cast
    ring
  | r + 1, hr => by
    have ih := sl2_F_E_succ hE hEF hk v hFv r (by omega)
    have hFE : F * E = E * F - gradingOp K d V := eq_sub_of_add_eq' (by
      have := congrArg (fun T => T + F * E) hEF
      simpa [sub_add_cancel] using this.symm)
    have hdeg : k + 2 * (r + 1) < 2 * d + 1 := by omega
    have hEr : (E ^ (r + 1)) (Pi.single ⟨k, by omega⟩ v) =
        Pi.single ⟨k + 2 * (r + 1), hdeg⟩ _ :=
      hasDegreePosTwo_pow_single_eq hE (r + 1) v hdeg
    calc F ((E ^ (r + 2)) (Pi.single ⟨k, by omega⟩ v))
        = (F * E) ((E ^ (r + 1)) (Pi.single ⟨k, by omega⟩ v)) := by
          rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      _ = E (F ((E ^ (r + 1)) (Pi.single ⟨k, by omega⟩ v))) -
            gradingOp K d V ((E ^ (r + 1)) (Pi.single ⟨k, by omega⟩ v)) := by
          rw [hFE, LinearMap.sub_apply, Module.End.mul_apply]
      _ = E ((((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K) •
            (E ^ r) (Pi.single ⟨k, by omega⟩ v)) -
          gradingOp K d V ((E ^ (r + 1)) (Pi.single ⟨k, by omega⟩ v)) := by
          rw [ih]
      _ = (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K) •
            (E ^ (r + 1)) (Pi.single ⟨k, by omega⟩ v) -
          ((((k + 2 * (r + 1) : ℕ) : ℤ) - (d : ℤ) : ℤ) : K) •
            (E ^ (r + 1)) (Pi.single ⟨k, by omega⟩ v) := by
          rw [map_smul, ← Module.End.mul_apply, ← pow_succ']
          conv_lhs =>
            rhs
            rw [hEr, gradingOp_single, ← hEr]
      _ = (((r + 1 + 1 : ℤ) * ((d : ℤ) - k - (r + 1 : ℕ)) : ℤ) : K) •
            (E ^ (r + 1)) (Pi.single ⟨k, by omega⟩ v) := by
          rw [← sub_smul]
          congr 1
          push_cast
          ring

lemma sl2_F_pow_E_pow {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {E F : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hE : HasDegreePosTwo E)
    (hEF : E * F - F * E = gradingOp K d V)
    {k : ℕ} (hk : k ≤ d) (v : V ⟨k, by omega⟩)
    (hFv : F (Pi.single ⟨k, by omega⟩ v) = 0) :
    ∀ m : ℕ, m ≤ d - k →
      (F ^ m) ((E ^ m) (Pi.single ⟨k, by omega⟩ v)) =
        (∏ r ∈ Finset.range m, (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K)) •
          Pi.single ⟨k, by omega⟩ v
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := sl2_F_pow_E_pow hE hEF hk v hFv m (by omega)
    have hstep := sl2_F_E_succ hE hEF hk v hFv m hm
    calc (F ^ (m + 1)) ((E ^ (m + 1)) (Pi.single ⟨k, by omega⟩ v))
        = (F ^ m) (F ((E ^ (m + 1)) (Pi.single ⟨k, by omega⟩ v))) := by
          rw [pow_succ, Module.End.mul_apply]
      _ = (((m + 1 : ℤ) * ((d : ℤ) - k - m) : ℤ) : K) •
            (F ^ m) ((E ^ m) (Pi.single ⟨k, by omega⟩ v)) := by
          rw [hstep, map_smul]
      _ = (∏ r ∈ Finset.range (m + 1), (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K)) •
            Pi.single (⟨k, by omega⟩ : Fin (2 * d + 1)) v := by
          rw [ih, smul_smul, Finset.prod_range_succ]
          congr 1
          ring

lemma sl2_E_F_succ {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {E F : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hF : HasDegreeNegTwo F)
    (hEF : E * F - F * E = gradingOp K d V)
    {k : ℕ} (hk : k ≤ d) (w : V ⟨2 * d - k, by omega⟩)
    (hEw : E (Pi.single ⟨2 * d - k, by omega⟩ w) = 0) :
    ∀ r : ℕ, r + 1 ≤ d - k →
      E ((F ^ (r + 1)) (Pi.single ⟨2 * d - k, by omega⟩ w)) =
        (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K) •
          (F ^ r) (Pi.single ⟨2 * d - k, by omega⟩ w)
  | 0, _ => by
    have hEF' : E * F = F * E + gradingOp K d V := by rw [← hEF]; abel
    rw [pow_one, pow_zero, Module.End.one_apply, ← Module.End.mul_apply, hEF',
      LinearMap.add_apply, Module.End.mul_apply, hEw, map_zero, zero_add,
      gradingOp_single]
    congr 1
    have hle : k ≤ 2 * d := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  | r + 1, hr => by
    have ih := sl2_E_F_succ hF hEF hk w hEw r (by omega)
    have hEF' : E * F = F * E + gradingOp K d V := by rw [← hEF]; abel
    have hdeg : 2 * (r + 1) ≤ 2 * d - k := by omega
    have hFr : (F ^ (r + 1)) (Pi.single ⟨2 * d - k, by omega⟩ w) =
        Pi.single ⟨2 * d - k - 2 * (r + 1), by omega⟩ _ :=
      hasDegreeNegTwo_pow_single_eq hF (r + 1) w hdeg
    calc E ((F ^ (r + 2)) (Pi.single ⟨2 * d - k, by omega⟩ w))
        = (E * F) ((F ^ (r + 1)) (Pi.single ⟨2 * d - k, by omega⟩ w)) := by
          rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      _ = F (E ((F ^ (r + 1)) (Pi.single ⟨2 * d - k, by omega⟩ w))) +
            gradingOp K d V ((F ^ (r + 1)) (Pi.single ⟨2 * d - k, by omega⟩ w)) := by
          rw [hEF', LinearMap.add_apply, Module.End.mul_apply]
      _ = (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K) •
            (F ^ (r + 1)) (Pi.single ⟨2 * d - k, by omega⟩ w) +
          ((((2 * d - k - 2 * (r + 1) : ℕ) : ℤ) - (d : ℤ) : ℤ) : K) •
            (F ^ (r + 1)) (Pi.single ⟨2 * d - k, by omega⟩ w) := by
          rw [ih, map_smul, ← Module.End.mul_apply, ← pow_succ']
          conv_lhs =>
            rhs
            rw [hFr, gradingOp_single, ← hFr]
      _ = (((r + 1 + 1 : ℤ) * ((d : ℤ) - k - (r + 1 : ℕ)) : ℤ) : K) •
            (F ^ (r + 1)) (Pi.single ⟨2 * d - k, by omega⟩ w) := by
          rw [← add_smul]
          congr 1
          rw [Nat.cast_sub (by omega : 2 * (r + 1) ≤ 2 * d - k),
            Nat.cast_sub (by omega : k ≤ 2 * d)]
          push_cast
          ring

lemma sl2_E_pow_F_pow {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {E F : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hF : HasDegreeNegTwo F)
    (hEF : E * F - F * E = gradingOp K d V)
    {k : ℕ} (hk : k ≤ d) (w : V ⟨2 * d - k, by omega⟩)
    (hEw : E (Pi.single ⟨2 * d - k, by omega⟩ w) = 0) :
    ∀ m : ℕ, m ≤ d - k →
      (E ^ m) ((F ^ m) (Pi.single ⟨2 * d - k, by omega⟩ w)) =
        (∏ r ∈ Finset.range m, (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K)) •
          Pi.single ⟨2 * d - k, by omega⟩ w
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := sl2_E_pow_F_pow hF hEF hk w hEw m (by omega)
    have hstep := sl2_E_F_succ hF hEF hk w hEw m hm
    calc (E ^ (m + 1)) ((F ^ (m + 1)) (Pi.single ⟨2 * d - k, by omega⟩ w))
        = (E ^ m) (E ((F ^ (m + 1)) (Pi.single ⟨2 * d - k, by omega⟩ w))) := by
          rw [pow_succ, Module.End.mul_apply]
      _ = (((m + 1 : ℤ) * ((d : ℤ) - k - m) : ℤ) : K) •
            (E ^ m) ((F ^ m) (Pi.single ⟨2 * d - k, by omega⟩ w)) := by
          rw [hstep, map_smul]
      _ = (∏ r ∈ Finset.range (m + 1), (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K)) •
            Pi.single (⟨2 * d - k, by omega⟩ : Fin (2 * d + 1)) w := by
          rw [ih, smul_smul, Finset.prod_range_succ]
          congr 1
          ring

lemma prod_range_ne_zero {K : Type u} [Field K] [CharZero K] {d k m : ℕ} (hm : m ≤ d - k) :
    (∏ r ∈ Finset.range m, (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro r hr
  rw [Finset.mem_range] at hr
  have hpos : (0 : ℤ) < (r + 1 : ℤ) * ((d : ℤ) - k - r) := by
    apply mul_pos <;> omega
  exact Int.cast_ne_zero.mpr hpos.ne'

lemma sl2_E_pow_F_comm {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {E F : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hE : HasDegreePosTwo E)
    (hEF : E * F - F * E = gradingOp K d V) :
    ∀ (m : ℕ) (k : ℕ) (hk : k ≤ 2 * d) (hm : k + 2 * (m - 1) ≤ 2 * d) (v : V ⟨k, by omega⟩),
      (E ^ m) (F (Pi.single ⟨k, by omega⟩ v)) =
        F ((E ^ m) (Pi.single ⟨k, by omega⟩ v)) +
        (((m : ℤ) * ((k : ℤ) - d + m - 1) : ℤ) : K) •
          (E ^ (m - 1)) (Pi.single ⟨k, by omega⟩ v)
  | 0, k, hk, _, v => by simp
  | m + 1, k, hk, hm, v => by
    have ih := sl2_E_pow_F_comm hE hEF m k hk (by omega) v
    have hEF' : E * F = F * E + gradingOp K d V := by rw [← hEF]; abel
    have hdeg : k + 2 * m < 2 * d + 1 := by
      change k + 2 * ((m + 1) - 1) ≤ 2 * d at hm
      omega
    have hEm : (E ^ m) (Pi.single ⟨k, by omega⟩ v) =
        Pi.single ⟨k + 2 * m, hdeg⟩ _ :=
      hasDegreePosTwo_pow_single_eq hE m v hdeg
    have hEm1 : E ((E ^ m) (Pi.single ⟨k, by omega⟩ v)) =
        (E ^ (m + 1)) (Pi.single ⟨k, by omega⟩ v) := by
      rw [← Module.End.mul_apply, ← pow_succ']
    calc (E ^ (m + 1)) (F (Pi.single ⟨k, by omega⟩ v))
        = E ((E ^ m) (F (Pi.single ⟨k, by omega⟩ v))) := by
          rw [pow_succ', Module.End.mul_apply]
      _ = E (F ((E ^ m) (Pi.single ⟨k, by omega⟩ v))) +
            (((m : ℤ) * ((k : ℤ) - d + m - 1) : ℤ) : K) •
              E ((E ^ (m - 1)) (Pi.single ⟨k, by omega⟩ v)) := by
          rw [ih, map_add, map_smul]
      _ = F ((E ^ (m + 1)) (Pi.single ⟨k, by omega⟩ v)) +
            gradingOp K d V ((E ^ m) (Pi.single ⟨k, by omega⟩ v)) +
            (((m : ℤ) * ((k : ℤ) - d + m - 1) : ℤ) : K) •
              E ((E ^ (m - 1)) (Pi.single ⟨k, by omega⟩ v)) := by
          rw [← Module.End.mul_apply, hEF', LinearMap.add_apply, Module.End.mul_apply, hEm1]
      _ = F ((E ^ (m + 1)) (Pi.single ⟨k, by omega⟩ v)) +
            ((((m + 1 : ℕ) : ℤ) * ((k : ℤ) - d + ((m + 1 : ℕ) : ℤ) - 1) : ℤ) : K) •
              (E ^ m) (Pi.single ⟨k, by omega⟩ v) := by
          cases m with
          | zero =>
            simp only [Nat.cast_zero, Int.cast_zero, zero_mul, zero_smul, add_zero, pow_zero,
              Module.End.one_apply, gradingOp_single]
            congr 2
            push_cast
            ring
          | succ m' =>
            have hEstep : E ((E ^ ((m' + 1) - 1)) (Pi.single ⟨k, by omega⟩ v)) =
                (E ^ (m' + 1)) (Pi.single ⟨k, by omega⟩ v) := by
              rw [Nat.add_sub_cancel, ← Module.End.mul_apply, ← pow_succ']
            rw [hEstep]
            conv_lhs =>
              lhs; rhs
              rw [hEm, gradingOp_single, ← hEm]
            rw [add_assoc, ← add_smul]
            congr 2
            push_cast
            ring

lemma hardLefschetz_of_sl2Rep {K : Type u} [Field K] [CharZero K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {E F : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hE : HasDegreePosTwo E) (hF : HasDegreeNegTwo F)
    (hEF : E * F - F * E = gradingOp K d V) :
    IsHardLefschetz E := by
  have hmain : ∀ (k : ℕ) (hk : k ≤ d),
      Function.Bijective
        (fun v : V ⟨k, by omega⟩ =>
          (E ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) ⟨2 * d - k, by omega⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      constructor
      · intro v₁ v₂ hv
        let v : V ⟨k, by omega⟩ := v₁ - v₂
        have hv0 : (E ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) ⟨2 * d - k, by omega⟩ = 0 := by
          have hlin : (E ^ (d - k)) (Pi.single ⟨k, by omega⟩ (v₁ - v₂)) =
              (E ^ (d - k)) (Pi.single ⟨k, by omega⟩ v₁) -
              (E ^ (d - k)) (Pi.single ⟨k, by omega⟩ v₂) := by
            rw [Pi.single_sub, map_sub]
          change ((E ^ (d - k)) (Pi.single ⟨k, by omega⟩ (v₁ - v₂))) ⟨2 * d - k, by omega⟩ = 0
          rw [hlin, Pi.sub_apply, sub_eq_zero]
          exact hv
        have hEv0 : (E ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) = 0 := by
          have hdeg : k + 2 * (d - k) < 2 * d + 1 := by omega
          rw [hasDegreePosTwo_pow_single_eq hE (d - k) v hdeg]
          have heq : (⟨k + 2 * (d - k), hdeg⟩ : Fin (2 * d + 1)) = ⟨2 * d - k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq, hv0, Pi.single_zero]
        have hFv : F (Pi.single ⟨k, by omega⟩ v) = 0 := by
          by_cases hk2 : k < 2
          · exact hasDegreeNegTwo_single_zero hF v hk2
          · have hk2' : 2 ≤ k := by omega
            have ih2 := (ih (k - 2) (by omega) (by omega)).1
            have hFdeg : F (Pi.single ⟨k, by omega⟩ v) =
                Pi.single ⟨k - 2, by omega⟩ (F (Pi.single ⟨k, by omega⟩ v) ⟨k - 2, by omega⟩) :=
              hasDegreeNegTwo_single_eq hF v hk2'
            have hcomm := sl2_E_pow_F_comm hE hEF (d - k + 2) k (by omega) (by omega) v
            have hEv1 : (E ^ (d - k + 1)) (Pi.single ⟨k, by omega⟩ v) = 0 := by
              rw [pow_succ', Module.End.mul_apply, hEv0, map_zero]
            have hEv2 : (E ^ (d - k + 2)) (Pi.single ⟨k, by omega⟩ v) = 0 := by
              rw [pow_succ', Module.End.mul_apply, hEv1, map_zero]
            rw [hEv2, map_zero, zero_add] at hcomm
            have hsub : d - k + 2 - 1 = d - k + 1 := by omega
            rw [hsub, hEv1, smul_zero] at hcomm
            have hpow0 : (E ^ (d - (k - 2)))
                (Pi.single ⟨k - 2, by omega⟩ (F (Pi.single ⟨k, by omega⟩ v) ⟨k - 2, by omega⟩)) = 0 := by
              have hm : d - (k - 2) = d - k + 2 := by omega
              rw [hm, ← hFdeg, hcomm]
            have hzero : F (Pi.single ⟨k, by omega⟩ v) ⟨k - 2, by omega⟩ = 0 :=
              ih2 (by simp [hpow0])
            rw [hFdeg, hzero, Pi.single_zero]
        have hFE := sl2_F_pow_E_pow hE hEF hk v hFv (d - k) le_rfl
        rw [hEv0, map_zero] at hFE
        have hzero_single :
            (∏ r ∈ Finset.range (d - k), (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K)) •
              Pi.single (⟨k, by omega⟩ : Fin (2 * d + 1)) v = 0 := hFE.symm
        have hv_zero : v = 0 := by
          have hpt := congrArg (fun f => f ⟨k, by omega⟩) hzero_single
          simp only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply] at hpt
          exact (smul_eq_zero.mp hpt).resolve_left (prod_range_ne_zero le_rfl)
        exact sub_eq_zero.mp hv_zero
      · intro w
        by_cases hk2 : k < 2
        · have hEw : E (Pi.single ⟨2 * d - k, by omega⟩ w) = 0 :=
            hasDegreePosTwo_single_zero hE w (by dsimp only; omega)
          have hEFp := sl2_E_pow_F_pow hF hEF hk w hEw (d - k) le_rfl
          have hFdeg := hasDegreeNegTwo_pow_single_eq hF (d - k) w (by omega : 2 * (d - k) ≤ 2 * d - k)
          let c : K := ∏ r ∈ Finset.range (d - k), (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K)
          have hc : c ≠ 0 := prod_range_ne_zero le_rfl
          have heqidx : (⟨2 * d - k - 2 * (d - k), by omega⟩ : Fin (2 * d + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          let u : V ⟨k, by omega⟩ :=
            c⁻¹ • (heqidx ▸ ((F ^ (d - k)) (Pi.single ⟨2 * d - k, by omega⟩ w)
              ⟨2 * d - k - 2 * (d - k), by omega⟩))
          refine ⟨u, ?_⟩
          dsimp only
          have hsingle : Pi.single (⟨k, by omega⟩ : Fin (2 * d + 1)) u =
              c⁻¹ • (F ^ (d - k)) (Pi.single ⟨2 * d - k, by omega⟩ w) := by
            have hcast : ∀ (a b : Fin (2 * d + 1)) (hab : a = b) (x : V a),
                Pi.single b (hab ▸ x) = Pi.single a x := by
              intro a b hab x; subst hab; rfl
            rw [Pi.single_smul, hcast _ _ heqidx]
            congr 1
            exact hFdeg.symm
          rw [hsingle, map_smul, hEFp, smul_smul, inv_mul_cancel₀ hc, one_smul]
          simp
        · have hk2' : 2 ≤ k := by omega
          have ih2 := (ih (k - 2) (by omega) (by omega)).2
          have hEwdeg : E (Pi.single ⟨2 * d - k, by omega⟩ w) =
              Pi.single ⟨2 * d - (k - 2), by omega⟩
                (E (Pi.single ⟨2 * d - k, by omega⟩ w) ⟨2 * d - (k - 2), by omega⟩) := by
            have hlt : (2 * d - k) + 2 < 2 * d + 1 := by omega
            have h1 := hasDegreePosTwo_single_eq hE w hlt
            have heq : (⟨2 * d - k + 2, hlt⟩ : Fin (2 * d + 1)) = ⟨2 * d - (k - 2), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [← heq]
            exact h1
          obtain ⟨u, hu⟩ := ih2 (E (Pi.single ⟨2 * d - k, by omega⟩ w) ⟨2 * d - (k - 2), by omega⟩)
          have hEu_eq : (E ^ (d - k + 2)) (Pi.single ⟨k - 2, by omega⟩ u) =
              E (Pi.single ⟨2 * d - k, by omega⟩ w) := by
            have hm : d - (k - 2) = d - k + 2 := by omega
            have hlt : (k - 2) + 2 * (d - k + 2) < 2 * d + 1 := by omega
            have h1 := hasDegreePosTwo_pow_single_eq hE (d - k + 2) u hlt
            dsimp only at h1 hu
            rw [hm] at hu
            have heq : (⟨k - 2 + 2 * (d - k + 2), hlt⟩ : Fin (2 * d + 1)) =
                ⟨2 * d - (k - 2), by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, heq, hu, ← hEwdeg]
          have hEu1_deg : (k - 2) + 2 * (d - k + 1) < 2 * d + 1 := by omega
          have hEu1_eq : (E ^ (d - k + 1)) (Pi.single ⟨k - 2, by omega⟩ u) =
              Pi.single ⟨2 * d - k, by omega⟩
                ((E ^ (d - k + 1)) (Pi.single ⟨k - 2, by omega⟩ u) ⟨2 * d - k, by omega⟩) := by
            have h1 := hasDegreePosTwo_pow_single_eq hE (d - k + 1) u hEu1_deg
            have heq : (⟨k - 2 + 2 * (d - k + 1), hEu1_deg⟩ : Fin (2 * d + 1)) =
                ⟨2 * d - k, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [← heq]
            exact h1
          let u1 : V ⟨2 * d - k, by omega⟩ :=
            (E ^ (d - k + 1)) (Pi.single ⟨k - 2, by omega⟩ u) ⟨2 * d - k, by omega⟩
          let w0 : V ⟨2 * d - k, by omega⟩ := w - u1
          have hEw0 : E (Pi.single ⟨2 * d - k, by omega⟩ w0) = 0 := by
            rw [Pi.single_sub, map_sub, ← hEu1_eq, ← Module.End.mul_apply, ← pow_succ',
              show d - k + 1 + 1 = d - k + 2 by omega, hEu_eq, sub_self]
          have hEFp := sl2_E_pow_F_pow hF hEF hk w0 hEw0 (d - k) le_rfl
          have hFdeg := hasDegreeNegTwo_pow_single_eq hF (d - k) w0 (by omega : 2 * (d - k) ≤ 2 * d - k)
          let c : K := ∏ r ∈ Finset.range (d - k), (((r + 1 : ℤ) * ((d : ℤ) - k - r) : ℤ) : K)
          have hc : c ≠ 0 := prod_range_ne_zero le_rfl
          have heqidx : (⟨2 * d - k - 2 * (d - k), by omega⟩ : Fin (2 * d + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          let v0 : V ⟨k, by omega⟩ :=
            c⁻¹ • (heqidx ▸ ((F ^ (d - k)) (Pi.single ⟨2 * d - k, by omega⟩ w0)
              ⟨2 * d - k - 2 * (d - k), by omega⟩))
          have hv0 : (E ^ (d - k)) (Pi.single ⟨k, by omega⟩ v0) ⟨2 * d - k, by omega⟩ = w0 := by
            have hsingle : Pi.single (⟨k, by omega⟩ : Fin (2 * d + 1)) v0 =
                c⁻¹ • (F ^ (d - k)) (Pi.single ⟨2 * d - k, by omega⟩ w0) := by
              have hcast : ∀ (a b : Fin (2 * d + 1)) (hab : a = b) (x : V a),
                  Pi.single b (hab ▸ x) = Pi.single a x := by
                intro a b hab x; subst hab; rfl
              rw [Pi.single_smul, hcast _ _ heqidx]
              congr 1
              exact hFdeg.symm
            rw [hsingle, map_smul, hEFp, smul_smul, inv_mul_cancel₀ hc, one_smul]
            simp
          have hEu_step : E (Pi.single ⟨k - 2, by omega⟩ u) =
              Pi.single ⟨k, by omega⟩ (E (Pi.single ⟨k - 2, by omega⟩ u) ⟨k, by omega⟩) := by
            have hlt : (k - 2) + 2 < 2 * d + 1 := by omega
            have h1 := hasDegreePosTwo_single_eq hE u hlt
            have heq : (⟨k - 2 + 2, hlt⟩ : Fin (2 * d + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [← heq]
            exact h1
          let u2 : V ⟨k, by omega⟩ := E (Pi.single ⟨k - 2, by omega⟩ u) ⟨k, by omega⟩
          refine ⟨v0 + u2, ?_⟩
          dsimp only
          rw [Pi.single_add, map_add, Pi.add_apply, hv0]
          have hu2 : (E ^ (d - k)) (Pi.single ⟨k, by omega⟩ u2) =
              (E ^ (d - k + 1)) (Pi.single ⟨k - 2, by omega⟩ u) := by
            rw [← hEu_step, ← Module.End.mul_apply, ← pow_succ]
          rw [hu2]
          change w - u1 + u1 = w
          abel
  exact hmain

end HardLefschetzFromSl2

section Part1General

section Construction
variable {K : Type u} [Field K] {d : ℕ}
variable {V : Fin (2 * d + 1) → Type u}
variable [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
variable (L : Module.End K (∀ j : Fin (2 * d + 1), V j))

lemma cast_bijective {n : ℕ} {α : Fin n → Type u} {a b : Fin n} (h : a = b) :
    Function.Bijective (fun w : α b => h ▸ w) := by
  subst h
  exact Function.bijective_id

lemma cast_apply_eq {n : ℕ} {α : Fin n → Type u} {a b : Fin n} (h : a = b) (f : ∀ i, α i) :
    h ▸ f b = f a := by
  subst h
  rfl

noncomputable def hlEquivOfEq (hL_hl : IsHardLefschetz L) (k j : ℕ) (hk : k ≤ d) (hj : j ≤ 2 * d)
    (hjk : k + j = 2 * d) : V ⟨k, by omega⟩ ≃ₗ[K] V ⟨j, by omega⟩ :=
  LinearEquiv.ofBijective
    { toFun := fun v => (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) ⟨j, by omega⟩
      map_add' := fun v₁ v₂ => by rw [Pi.single_add, map_add, Pi.add_apply]
      map_smul' := fun c v => by rw [Pi.single_smul, map_smul, Pi.smul_apply, RingHom.id_apply] }
    (by
      have heq : (⟨j, by omega⟩ : Fin (2 * d + 1)) = ⟨2 * d - k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hb := hL_hl k hk
      let f1 : V ⟨k, by omega⟩ → V ⟨j, by omega⟩ :=
        fun v => (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) ⟨j, by omega⟩
      let f2 : V ⟨k, by omega⟩ → V ⟨2 * d - k, by omega⟩ :=
        fun v => (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) ⟨2 * d - k, by omega⟩
      have hfun : f1 = (fun w : V ⟨2 * d - k, by omega⟩ => heq ▸ w) ∘ f2 := by
        funext v
        exact (cast_apply_eq heq ((L ^ (d - k)) (Pi.single ⟨k, by omega⟩ v))).symm
      change Function.Bijective f1
      rw [hfun]
      exact (cast_bijective heq).comp hb)

lemma hlEquivOfEq_symm_single (hL_deg : HasDegreePosTwo L) (hL_hl : IsHardLefschetz L)
    (k j : ℕ) (hk : k ≤ d) (hj : j ≤ 2 * d) (hjk : k + j = 2 * d) (w : V ⟨j, by omega⟩) :
    (L ^ (d - k)) (Pi.single (⟨k, by omega⟩ : Fin (2 * d + 1))
      ((hlEquivOfEq L hL_hl k j hk hj hjk).symm w)) =
      Pi.single (⟨j, by omega⟩ : Fin (2 * d + 1)) w := by
  have hlt : k + 2 * (d - k) < 2 * d + 1 := by omega
  have h1 := hasDegreePosTwo_pow_single_eq hL_deg (d - k)
    ((hlEquivOfEq L hL_hl k j hk hj hjk).symm w) hlt
  have heq : (⟨k + 2 * (d - k), hlt⟩ : Fin (2 * d + 1)) = ⟨j, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [heq] at h1
  have h2 : (L ^ (d - k)) (Pi.single ⟨k, by omega⟩
      ((hlEquivOfEq L hL_hl k j hk hj hjk).symm w)) ⟨j, by omega⟩ = w :=
    (hlEquivOfEq L hL_hl k j hk hj hjk).apply_symm_apply w
  rw [h2] at h1
  exact h1

lemma hlEquivOfEq_symm_eq_single (hL_deg : HasDegreePosTwo L) (hL_hl : IsHardLefschetz L)
    {k₁ k₂ j₁ : ℕ} (hk₁ : k₁ ≤ d) (hj₁ : j₁ ≤ 2 * d) (hjk₁ : k₁ + j₁ = 2 * d)
    (hkeq : k₁ = k₂)
    (y : V ⟨j₁, by omega⟩) (v : V ⟨k₂, by omega⟩)
    (hy : (L ^ (d - k₂)) (Pi.single (⟨k₂, by omega⟩ : Fin (2 * d + 1)) v) =
      Pi.single (⟨j₁, by omega⟩ : Fin (2 * d + 1)) y) :
    Pi.single (⟨k₁, by omega⟩ : Fin (2 * d + 1))
        ((hlEquivOfEq L hL_hl k₁ j₁ hk₁ hj₁ hjk₁).symm y) =
      Pi.single (⟨k₂, by omega⟩ : Fin (2 * d + 1)) v := by
  subst hkeq
  have h1 : y = (L ^ (d - k₁)) (Pi.single ⟨k₁, by omega⟩ v) ⟨j₁, by omega⟩ := by
    have := congrArg (fun f => f ⟨j₁, by omega⟩) hy.symm
    simpa using this
  have h2 : (hlEquivOfEq L hL_hl k₁ j₁ hk₁ hj₁ hjk₁).symm y = v := by
    rw [h1]
    exact (hlEquivOfEq L hL_hl k₁ j₁ hk₁ hj₁ hjk₁).symm_apply_apply v
  rw [h2]

noncomputable def lamDegFun (hL_hl : IsHardLefschetz L) :
    ∀ (j : ℕ) (hj : j ≤ 2 * d), V ⟨j, by omega⟩ → (∀ i : Fin (2 * d + 1), V i)
  | j, hj, v =>
    if hjd : j ≤ d then
      if hj2 : 2 ≤ j then
        let w : V ⟨j - 2, by omega⟩ :=
          (hlEquivOfEq L hL_hl (j - 2) (2 * d - (j - 2)) (by omega) (by omega) (by omega)).symm
            ((L ^ (d - j + 1)) (Pi.single ⟨j, by omega⟩ v) ⟨2 * d - (j - 2), by omega⟩)
        L (lamDegFun hL_hl (j - 2) (by omega) w) +
          (((d - j + 2 : ℕ) : K) • Pi.single (⟨j - 2, by omega⟩ : Fin (2 * d + 1)) w)
      else 0
    else
      let k := 2 * d - j
      let m := j - d
      let u : V ⟨k, by omega⟩ :=
        (hlEquivOfEq L hL_hl k j (by omega) hj (by omega)).symm v
      (L ^ m) (lamDegFun hL_hl k (by omega) u) +
        ((m : K) • (L ^ (m - 1)) (Pi.single (⟨k, by omega⟩ : Fin (2 * d + 1)) u))
termination_by j => j

lemma lamDegFun_congr (hL_hl : IsHardLefschetz L) {j₁ j₂ : ℕ}
    (hj₁ : j₁ ≤ 2 * d) (hj₂ : j₂ ≤ 2 * d) (hjeq : j₁ = j₂)
    (v₁ : V ⟨j₁, by omega⟩) (v₂ : V ⟨j₂, by omega⟩)
    (hv : Pi.single (⟨j₁, by omega⟩ : Fin (2 * d + 1)) v₁ =
      Pi.single (⟨j₂, by omega⟩ : Fin (2 * d + 1)) v₂) :
    lamDegFun L hL_hl j₁ hj₁ v₁ = lamDegFun L hL_hl j₂ hj₂ v₂ := by
  subst hjeq
  have : v₁ = v₂ := by
    have := congrArg (fun f => f ⟨j₁, by omega⟩) hv
    simpa using this
  subst this
  rfl

lemma lamDegFun_props (hL_deg : HasDegreePosTwo L) (hL_hl : IsHardLefschetz L) :
    ∀ (j : ℕ) (hj : j ≤ 2 * d),
      (∀ v₁ v₂ : V ⟨j, Nat.lt_succ_of_le hj⟩,
        lamDegFun L hL_hl j hj (v₁ + v₂) =
          lamDegFun L hL_hl j hj v₁ + lamDegFun L hL_hl j hj v₂) ∧
      (∀ (c : K) (v : V ⟨j, Nat.lt_succ_of_le hj⟩),
        lamDegFun L hL_hl j hj (c • v) = c • lamDegFun L hL_hl j hj v) ∧
      (∀ (v : V ⟨j, Nat.lt_succ_of_le hj⟩) (i : Fin (2 * d + 1)),
        i.1 + 2 ≠ j → lamDegFun L hL_hl j hj v i = 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hjd : j ≤ d
    · by_cases hj2 : 2 ≤ j
      · have ih' := ih (j - 2) (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · intro v₁ v₂
          rw [lamDegFun, dif_pos hjd, dif_pos hj2]
          rw [lamDegFun, dif_pos hjd, dif_pos hj2]
          rw [lamDegFun, dif_pos hjd, dif_pos hj2]
          simp only [Pi.single_add, map_add, Pi.add_apply, ih'.1, smul_add]
          abel
        · intro c v
          rw [lamDegFun, dif_pos hjd, dif_pos hj2]
          rw [lamDegFun, dif_pos hjd, dif_pos hj2]
          simp only [Pi.single_smul, map_smul, Pi.smul_apply, ih'.2.1, smul_smul, mul_comm,
            smul_add]
        · intro v i hi
          rw [lamDegFun, dif_pos hjd, dif_pos hj2]
          simp only [Pi.add_apply, Pi.smul_apply]
          have hLterm : L (lamDegFun L hL_hl (j - 2) (by omega)
              ((hlEquivOfEq L hL_hl (j - 2) (2 * d - (j - 2)) (by omega) (by omega) (by omega)).symm
                ((L ^ (d - j + 1)) (Pi.single ⟨j, by omega⟩ v) ⟨2 * d - (j - 2), by omega⟩))) i = 0 := by
            by_cases hj4 : j < 4
            · have hzero : lamDegFun L hL_hl (j - 2) (by omega)
                ((hlEquivOfEq L hL_hl (j - 2) (2 * d - (j - 2)) (by omega) (by omega) (by omega)).symm
                  ((L ^ (d - j + 1)) (Pi.single ⟨j, by omega⟩ v) ⟨2 * d - (j - 2), by omega⟩)) = 0 := by
                ext r
                exact ih'.2.2 _ r (by omega)
              rw [hzero, map_zero, Pi.zero_apply]
            · have hj4' : 4 ≤ j := by omega
              have hsupp : lamDegFun L hL_hl (j - 2) (by omega)
                  ((hlEquivOfEq L hL_hl (j - 2) (2 * d - (j - 2)) (by omega) (by omega) (by omega)).symm
                    ((L ^ (d - j + 1)) (Pi.single ⟨j, by omega⟩ v) ⟨2 * d - (j - 2), by omega⟩)) =
                  Pi.single ⟨j - 4, by omega⟩
                    (lamDegFun L hL_hl (j - 2) (by omega)
                      ((hlEquivOfEq L hL_hl (j - 2) (2 * d - (j - 2)) (by omega) (by omega) (by omega)).symm
                        ((L ^ (d - j + 1)) (Pi.single ⟨j, by omega⟩ v) ⟨2 * d - (j - 2), by omega⟩))
                      ⟨j - 4, by omega⟩) := by
                ext r
                by_cases hr : r.1 = j - 4
                · have hreq : r = ⟨j - 4, by omega⟩ := Fin.ext hr
                  rw [hreq]; simp
                · rw [ih'.2.2 _ r (by omega), Pi.single_eq_of_ne (fun h => hr (congrArg Fin.val h))]
              rw [hsupp, hL_deg ⟨j - 4, by omega⟩ _ i (by dsimp only; omega)]
          have hsing : Pi.single (⟨j - 2, by omega⟩ : Fin (2 * d + 1))
              ((hlEquivOfEq L hL_hl (j - 2) (2 * d - (j - 2)) (by omega) (by omega) (by omega)).symm
                ((L ^ (d - j + 1)) (Pi.single ⟨j, by omega⟩ v) ⟨2 * d - (j - 2), by omega⟩)) i = 0 := by
            apply Pi.single_eq_of_ne
            intro h
            apply hi
            have := congrArg Fin.val h
            dsimp only at this
            omega
          rw [hLterm, hsing, smul_zero, add_zero]
      · refine ⟨?_, ?_, ?_⟩
        · intro v₁ v₂
          rw [lamDegFun, dif_pos hjd, dif_neg hj2]
          rw [lamDegFun, dif_pos hjd, dif_neg hj2]
          rw [lamDegFun, dif_pos hjd, dif_neg hj2]
          simp
        · intro c v
          rw [lamDegFun, dif_pos hjd, dif_neg hj2]
          rw [lamDegFun, dif_pos hjd, dif_neg hj2]
          simp
        · intro v i hi
          rw [lamDegFun, dif_pos hjd, dif_neg hj2]
          simp
    · have hklt : 2 * d - j < j := by omega
      have ih' := ih (2 * d - j) hklt (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro v₁ v₂
        rw [lamDegFun, dif_neg hjd]
        rw [lamDegFun, dif_neg hjd]
        rw [lamDegFun, dif_neg hjd]
        simp only [map_add, ih'.1, Pi.single_add, smul_add]
        abel
      · intro c v
        rw [lamDegFun, dif_neg hjd]
        rw [lamDegFun, dif_neg hjd]
        simp only [map_smul, ih'.2.1, Pi.single_smul, smul_smul, mul_comm, smul_add]
      · intro v i hi
        rw [lamDegFun, dif_neg hjd]
        simp only [Pi.add_apply, Pi.smul_apply]
        have hLpow : (L ^ (j - d)) (lamDegFun L hL_hl (2 * d - j) (by omega)
            ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) hj (by omega)).symm v)) i = 0 := by
          by_cases hk2 : 2 * d - j < 2
          · have hzero : lamDegFun L hL_hl (2 * d - j) (by omega)
                ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) hj (by omega)).symm v) = 0 := by
              ext r
              exact ih'.2.2 _ r (by omega)
            rw [hzero, map_zero, Pi.zero_apply]
          · have hk2' : 2 ≤ 2 * d - j := by omega
            have hsupp : lamDegFun L hL_hl (2 * d - j) (by omega)
                ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) hj (by omega)).symm v) =
                Pi.single ⟨2 * d - j - 2, by omega⟩
                  (lamDegFun L hL_hl (2 * d - j) (by omega)
                    ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) hj (by omega)).symm v)
                    ⟨2 * d - j - 2, by omega⟩) := by
              ext r
              by_cases hr : r.1 = 2 * d - j - 2
              · have hreq : r = ⟨2 * d - j - 2, by omega⟩ := Fin.ext hr
                rw [hreq]; simp
              · rw [ih'.2.2 _ r (by omega), Pi.single_eq_of_ne (fun h => hr (congrArg Fin.val h))]
            have hlt : (2 * d - j - 2) + 2 * (j - d) < 2 * d + 1 := by omega
            rw [hsupp, hasDegreePosTwo_pow_single_eq hL_deg (j - d) _ hlt]
            apply Pi.single_eq_of_ne
            intro h
            apply hi
            have := congrArg Fin.val h
            dsimp only at this
            omega
        have hsing : (L ^ (j - d - 1)) (Pi.single (⟨2 * d - j, by omega⟩ : Fin (2 * d + 1))
            ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) hj (by omega)).symm v)) i = 0 := by
          have hlt : (2 * d - j) + 2 * (j - d - 1) < 2 * d + 1 := by omega
          rw [hasDegreePosTwo_pow_single_eq hL_deg (j - d - 1) _ hlt]
          apply Pi.single_eq_of_ne
          intro h
          apply hi
          have := congrArg Fin.val h
          dsimp only at this
          omega
        rw [hLpow, hsing, smul_zero, add_zero]

noncomputable def lamDeg (hL_deg : HasDegreePosTwo L) (hL_hl : IsHardLefschetz L)
    (j : ℕ) (hj : j ≤ 2 * d) : V ⟨j, by omega⟩ →ₗ[K] (∀ i : Fin (2 * d + 1), V i) where
  toFun := lamDegFun L hL_hl j hj
  map_add' := (lamDegFun_props L hL_deg hL_hl j hj).1
  map_smul' := (lamDegFun_props L hL_deg hL_hl j hj).2.1

noncomputable def lamOp (hL_deg : HasDegreePosTwo L) (hL_hl : IsHardLefschetz L) :
    Module.End K (∀ j : Fin (2 * d + 1), V j) :=
  ∑ j : Fin (2 * d + 1), (lamDeg L hL_deg hL_hl j.1 (by omega)).comp (LinearMap.proj j)

lemma lamOp_single (hL_deg : HasDegreePosTwo L) (hL_hl : IsHardLefschetz L)
    (j : Fin (2 * d + 1)) (v : V j) :
    lamOp L hL_deg hL_hl (Pi.single j v) = lamDegFun L hL_hl j.1 (by omega) v := by
  simp only [lamOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single j]
  · simp [lamDeg]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, map_zero]
  · intro hjmem
    exact absurd (Finset.mem_univ j) hjmem

lemma lamOp_hasDegreeNegTwo (hL_deg : HasDegreePosTwo L) (hL_hl : IsHardLefschetz L) :
    HasDegreeNegTwo (lamOp L hL_deg hL_hl) := by
  intro j v i hi
  rw [lamOp_single]
  exact (lamDegFun_props L hL_deg hL_hl j.1 (by omega)).2.2 v i hi

lemma lamOp_bracket (hL_deg : HasDegreePosTwo L) (hL_hl : IsHardLefschetz L) :
    L * lamOp L hL_deg hL_hl - lamOp L hL_deg hL_hl * L = gradingOp K d V := by
  apply end_ext_single
  intro j v
  rcases j with ⟨j, hj⟩
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  rw [lamOp_single, gradingOp_single]
  dsimp only
  by_cases hjd : j ≤ d
  · by_cases hj_next : j + 2 ≤ d
    · have hLlt : j + 2 < 2 * d + 1 := by omega
      have hLv := hasDegreePosTwo_single_eq hL_deg v hLlt
      dsimp only at hLv
      rw [hLv, lamOp_single]
      conv_lhs => rhs; rw [lamDegFun, dif_pos hj_next, dif_pos (by omega : 2 ≤ j + 2)]; dsimp only
      have hpow_eq : (L ^ (d - (j + 2) + 1)) (Pi.single (⟨j + 2, hLlt⟩ : Fin (2 * d + 1))
          (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩)) =
          (L ^ (d - j)) (Pi.single ⟨j, hj⟩ v) := by
        rw [← hLv, ← Module.End.mul_apply, ← pow_succ]
        congr 2
        omega
      have hy_eq : Pi.single (⟨2 * d - (j + 2 - 2), by omega⟩ : Fin (2 * d + 1))
          ((L ^ (d - (j + 2) + 1)) (Pi.single ⟨j + 2, hLlt⟩
            (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩)) ⟨2 * d - (j + 2 - 2), by omega⟩) =
          (L ^ (d - j)) (Pi.single ⟨j, hj⟩ v) := by
        have hlt : j + 2 * (d - j) < 2 * d + 1 := by omega
        have h1 := hasDegreePosTwo_pow_single_eq hL_deg (d - j) v hlt
        dsimp only at h1
        have heq1 : (⟨j + 2 * (d - j), hlt⟩ : Fin (2 * d + 1)) =
            ⟨2 * d - (j + 2 - 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hpow_eq, ← heq1]
        exact h1.symm
      have hw_single :
          Pi.single (⟨j + 2 - 2, by omega⟩ : Fin (2 * d + 1))
            ((hlEquivOfEq L hL_hl (j + 2 - 2) (2 * d - (j + 2 - 2)) (by omega) (by omega) (by omega)).symm
              ((L ^ (d - (j + 2) + 1)) (Pi.single ⟨j + 2, hLlt⟩
                (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩))
                ⟨2 * d - (j + 2 - 2), by omega⟩)) =
          Pi.single (⟨j, hj⟩ : Fin (2 * d + 1)) v := by
        apply hlEquivOfEq_symm_eq_single L hL_deg hL_hl (by omega) (by omega) (by omega) (by omega)
        exact hy_eq.symm
      have hw_lam :
          lamDegFun L hL_hl (j + 2 - 2) (by omega)
            ((hlEquivOfEq L hL_hl (j + 2 - 2) (2 * d - (j + 2 - 2)) (by omega) (by omega) (by omega)).symm
              ((L ^ (d - (j + 2) + 1)) (Pi.single ⟨j + 2, hLlt⟩
                (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩))
                ⟨2 * d - (j + 2 - 2), by omega⟩)) =
          lamDegFun L hL_hl j (by omega) v :=
        lamDegFun_congr L hL_hl _ _ (by omega) _ _ hw_single
      rw [hw_lam, hw_single]
      have hc : (((d - (j + 2) + 2 : ℕ) : K)) = -(((j : ℤ) - (d : ℤ) : ℤ) : K) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : j + 2 ≤ d)]
        push_cast
        ring
      rw [hc, neg_smul]
      abel
    · by_cases hj_d1 : j + 1 = d
      · have hLlt : j + 2 < 2 * d + 1 := by omega
        have hLv := hasDegreePosTwo_single_eq hL_deg v hLlt
        dsimp only at hLv
        rw [hLv, lamOp_single]
        conv_lhs => rhs; rw [lamDegFun, dif_neg (by omega : ¬ j + 2 ≤ d)]; dsimp only
        have hu_single :
            Pi.single (⟨2 * d - (j + 2), by omega⟩ : Fin (2 * d + 1))
              ((hlEquivOfEq L hL_hl (2 * d - (j + 2)) (j + 2) (by omega) (by omega) (by omega)).symm
                (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩)) =
            Pi.single (⟨j, hj⟩ : Fin (2 * d + 1)) v := by
          apply hlEquivOfEq_symm_eq_single L hL_deg hL_hl (by omega) (by omega) (by omega) (by omega)
          have hsub : d - j = 1 := by omega
          rw [hsub, pow_one]
          exact hLv
        have hu_lam :
            lamDegFun L hL_hl (2 * d - (j + 2)) (by omega)
              ((hlEquivOfEq L hL_hl (2 * d - (j + 2)) (j + 2) (by omega) (by omega) (by omega)).symm
                (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩)) =
            lamDegFun L hL_hl j (by omega) v :=
          lamDegFun_congr L hL_hl _ _ (by omega) _ _ hu_single
        have hm1 : j + 2 - d = 1 := by omega
        rw [hu_lam, hu_single, hm1, pow_one, Nat.sub_self, pow_zero, Module.End.one_apply,
          Nat.cast_one, one_smul]
        have hc : (((j : ℤ) - (d : ℤ) : ℤ) : K) = -1 := by
          have : (j : ℤ) - (d : ℤ) = -1 := by omega
          rw [this, Int.cast_neg, Int.cast_one]
        rw [hc, neg_one_smul]
        abel
      · have hjd_eq : j = d := by omega
        subst hjd_eq
        by_cases hd2 : j < 2
        · have hL0 : L (Pi.single ⟨j, hj⟩ v) = 0 :=
            hasDegreePosTwo_single_zero hL_deg v (by dsimp only; omega)
          rw [hL0, map_zero, sub_zero]
          rw [lamDegFun, dif_pos le_rfl, dif_neg (by omega : ¬ 2 ≤ j), map_zero]
          simp
        · have hd2' : 2 ≤ j := by omega
          have hLlt : j + 2 < 2 * j + 1 := by omega
          have hLv := hasDegreePosTwo_single_eq hL_deg v hLlt
          dsimp only at hLv
          rw [hLv, lamOp_single]
          conv_lhs =>
            lhs; rhs
            rw [lamDegFun, dif_pos le_rfl, dif_pos hd2']
            dsimp only
          conv_lhs =>
            rhs
            rw [lamDegFun, dif_neg (by omega : ¬ j + 2 ≤ j)]
            dsimp only
          have hm2 : j + 2 - j = 2 := by omega
          have hpow1 : j - j + 1 = 1 := by omega
          have heq1 : (⟨2 * j - (j - 2), by omega⟩ : Fin (2 * j + 1)) = ⟨j + 2, hLlt⟩ :=
            Fin.ext (by dsimp only; omega)
          have hw_single :
              Pi.single (⟨j - 2, by omega⟩ : Fin (2 * j + 1))
                ((hlEquivOfEq L hL_hl (j - 2) (2 * j - (j - 2)) (by omega) (by omega) (by omega)).symm
                  ((L ^ (j - j + 1)) (Pi.single ⟨j, hj⟩ v) ⟨2 * j - (j - 2), by omega⟩)) =
              Pi.single (⟨2 * j - (j + 2), by omega⟩ : Fin (2 * j + 1))
                ((hlEquivOfEq L hL_hl (2 * j - (j + 2)) (j + 2) (by omega) (by omega) (by omega)).symm
                  (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩)) := by
            apply hlEquivOfEq_symm_eq_single L hL_deg hL_hl (by omega) (by omega) (by omega) (by omega)
            rw [hpow1, pow_one, heq1]
            exact hlEquivOfEq_symm_single L hL_deg hL_hl (2 * j - (j + 2)) (j + 2)
              (by omega) (by omega) (by omega) (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩)
          have hw_lam :
              lamDegFun L hL_hl (j - 2) (by omega)
                ((hlEquivOfEq L hL_hl (j - 2) (2 * j - (j - 2)) (by omega) (by omega) (by omega)).symm
                  ((L ^ (j - j + 1)) (Pi.single ⟨j, hj⟩ v) ⟨2 * j - (j - 2), by omega⟩)) =
              lamDegFun L hL_hl (2 * j - (j + 2)) (by omega)
                ((hlEquivOfEq L hL_hl (2 * j - (j + 2)) (j + 2) (by omega) (by omega) (by omega)).symm
                  (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩)) :=
            lamDegFun_congr L hL_hl _ _ (by omega) _ _ hw_single
          rw [hw_lam, hw_single, hm2, show j - j + 2 = 2 by omega,
            show (2 : ℕ) - 1 = 1 by rfl, pow_one, map_add, map_smul,
            ← Module.End.mul_apply, ← pow_two]
          simp
  · have hjd' : d < j := by omega
    conv_lhs => lhs; rhs; rw [lamDegFun, dif_neg hjd]
    rw [map_add, map_smul, ← Module.End.mul_apply, ← pow_succ',
      ← Module.End.mul_apply, ← pow_succ']
    have hm1 : j - d - 1 + 1 = j - d := by omega
    rw [hm1]
    have hpow_u := hlEquivOfEq_symm_single L hL_deg hL_hl (2 * d - j) j (by omega) (by omega) (by omega) v
    have hpow_eq : (L ^ (j - d)) (Pi.single (⟨2 * d - j, by omega⟩ : Fin (2 * d + 1))
        ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) (by omega) (by omega)).symm v)) =
        Pi.single ⟨j, hj⟩ v := by
      have heq1 : j - d = d - (2 * d - j) := by omega
      rw [heq1, hpow_u]
    rw [hpow_eq]
    by_cases hk2 : 2 * d - j < 2
    · have hL0 : L (Pi.single ⟨j, hj⟩ v) = 0 :=
        hasDegreePosTwo_single_zero hL_deg v (by dsimp only; omega)
      have hlam0 : lamDegFun L hL_hl (2 * d - j) (by omega)
          ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) (by omega) (by omega)).symm v) = 0 := by
        ext r
        exact (lamDegFun_props L hL_deg hL_hl (2 * d - j) (by omega)).2.2 _ r (by omega)
      rw [hL0, map_zero, sub_zero, hlam0, map_zero, zero_add]
      congr 1
      rw [Nat.cast_sub hjd'.le]
      push_cast
      rfl
    · have hk2' : 2 ≤ 2 * d - j := by omega
      have hLlt : j + 2 < 2 * d + 1 := by omega
      have hLv := hasDegreePosTwo_single_eq hL_deg v hLlt
      dsimp only at hLv
      rw [hLv, lamOp_single]
      conv_lhs => rhs; rw [lamDegFun, dif_neg (by omega : ¬ j + 2 ≤ d)]; dsimp only
      conv_lhs =>
        lhs; lhs
        dsimp only
        rw [show j - d + 1 = (j + 2 - d) - 1 by omega]
      have hlam_k :
          lamDegFun L hL_hl (2 * d - j) (by omega)
            ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) (by omega) (by omega)).symm v) =
          L (lamDegFun L hL_hl (2 * d - j - 2) (by omega)
              ((hlEquivOfEq L hL_hl (2 * d - j - 2) (2 * d - (2 * d - j - 2)) (by omega) (by omega) (by omega)).symm
                ((L ^ (d - (2 * d - j) + 1))
                  (Pi.single (⟨2 * d - j, by omega⟩ : Fin (2 * d + 1))
                    ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) (by omega) (by omega)).symm v))
                  ⟨2 * d - (2 * d - j - 2), by omega⟩))) +
            (((d - (2 * d - j) + 2 : ℕ) : K) •
              Pi.single (⟨2 * d - j - 2, by omega⟩ : Fin (2 * d + 1))
                ((hlEquivOfEq L hL_hl (2 * d - j - 2) (2 * d - (2 * d - j - 2)) (by omega) (by omega) (by omega)).symm
                  ((L ^ (d - (2 * d - j) + 1))
                    (Pi.single (⟨2 * d - j, by omega⟩ : Fin (2 * d + 1))
                      ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) (by omega) (by omega)).symm v))
                    ⟨2 * d - (2 * d - j - 2), by omega⟩))) := by
        conv_lhs => rw [lamDegFun, dif_pos (by omega : 2 * d - j ≤ d), dif_pos hk2']
      have hu'_single :
          Pi.single (⟨2 * d - j - 2, by omega⟩ : Fin (2 * d + 1))
            ((hlEquivOfEq L hL_hl (2 * d - j - 2) (2 * d - (2 * d - j - 2)) (by omega) (by omega) (by omega)).symm
              ((L ^ (d - (2 * d - j) + 1))
                (Pi.single (⟨2 * d - j, by omega⟩ : Fin (2 * d + 1))
                  ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) (by omega) (by omega)).symm v))
                ⟨2 * d - (2 * d - j - 2), by omega⟩)) =
          Pi.single (⟨2 * d - (j + 2), by omega⟩ : Fin (2 * d + 1))
            ((hlEquivOfEq L hL_hl (2 * d - (j + 2)) (j + 2) (by omega) (by omega) (by omega)).symm
              (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩)) := by
        apply hlEquivOfEq_symm_eq_single L hL_deg hL_hl (by omega) (by omega) (by omega) (by omega)
        have hpow_step : (L ^ (d - (2 * d - j) + 1))
            (Pi.single (⟨2 * d - j, by omega⟩ : Fin (2 * d + 1))
              ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) (by omega) (by omega)).symm v)) =
            L (Pi.single ⟨j, hj⟩ v) := by
          rw [show d - (2 * d - j) + 1 = (j - d) + 1 by omega, pow_succ',
            Module.End.mul_apply, hpow_eq]
        rw [hpow_step]
        have hsym := hlEquivOfEq_symm_single L hL_deg hL_hl (2 * d - (j + 2)) (j + 2)
          (by omega) (by omega) (by omega) (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩)
        rw [hsym]
        have heq1 : (⟨2 * d - (2 * d - j - 2), by omega⟩ : Fin (2 * d + 1)) = ⟨j + 2, hLlt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq1]
      have hu'_lam :
          lamDegFun L hL_hl (2 * d - j - 2) (by omega)
            ((hlEquivOfEq L hL_hl (2 * d - j - 2) (2 * d - (2 * d - j - 2)) (by omega) (by omega) (by omega)).symm
              ((L ^ (d - (2 * d - j) + 1))
                (Pi.single (⟨2 * d - j, by omega⟩ : Fin (2 * d + 1))
                  ((hlEquivOfEq L hL_hl (2 * d - j) j (by omega) (by omega) (by omega)).symm v))
                ⟨2 * d - (2 * d - j - 2), by omega⟩)) =
          lamDegFun L hL_hl (2 * d - (j + 2)) (by omega)
            ((hlEquivOfEq L hL_hl (2 * d - (j + 2)) (j + 2) (by omega) (by omega) (by omega)).symm
              (L (Pi.single ⟨j, hj⟩ v) ⟨j + 2, hLlt⟩)) :=
        lamDegFun_congr L hL_hl _ _ (by omega) _ _ hu'_single
      rw [hlam_k, hu'_lam, hu'_single, map_add, map_smul,
        ← Module.End.mul_apply, ← pow_succ,
        show j + 2 - d - 1 + 1 = j + 2 - d by omega,
        show d - (2 * d - j) + 2 = j + 2 - d by omega]
      have hc : ((j - d : ℕ) : K) = (((j : ℤ) - (d : ℤ) : ℤ) : K) := by
        rw [Nat.cast_sub hjd'.le]
        push_cast
        rfl
      rw [hc]
      abel

lemma uniqueness_delta_zero {K : Type u} [Field K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {L Δ : Module.End K (∀ j : Fin (2 * d + 1), V j)}
    (hL_deg : HasDegreePosTwo L) (hL_hl : IsHardLefschetz L)
    (hΔ_deg : HasDegreeNegTwo Δ) (hcomm : L * Δ = Δ * L) :
    Δ = 0 := by
  have hcomm_pow : ∀ m : ℕ, L ^ m * Δ = Δ * L ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc L ^ (m + 1) * Δ = L ^ m * L * Δ := by rw [pow_succ]
        _ = L ^ m * (L * Δ) := by rw [mul_assoc]
        _ = L ^ m * (Δ * L) := by rw [hcomm]
        _ = (L ^ m * Δ) * L := by rw [mul_assoc]
        _ = (Δ * L ^ m) * L := by rw [ih]
        _ = Δ * L ^ (m + 1) := by rw [mul_assoc, ← pow_succ]
  have hle_d : ∀ (k : ℕ) (hk : k ≤ d) (v : V ⟨k, by omega⟩), Δ (Pi.single ⟨k, by omega⟩ v) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk v
      by_cases hk2 : k < 2
      · exact hasDegreeNegTwo_single_zero hΔ_deg v hk2
      · have hk2' : 2 ≤ k := by omega
        let w : V ⟨k - 2, by omega⟩ :=
          (hlEquivOfEq L hL_hl (k - 2) (2 * d - (k - 2)) (by omega) (by omega) (by omega)).symm
            ((L ^ (d - k + 1)) (Pi.single ⟨k, by omega⟩ v) ⟨2 * d - (k - 2), by omega⟩)
        have hLw_lt : (k - 2) + 2 < 2 * d + 1 := by omega
        have hLw_eq : L (Pi.single (⟨k - 2, by omega⟩ : Fin (2 * d + 1)) w) =
            Pi.single (⟨k, by omega⟩ : Fin (2 * d + 1))
              (L (Pi.single ⟨k - 2, by omega⟩ w) ⟨k, by omega⟩) := by
          have h1 := hasDegreePosTwo_single_eq hL_deg w hLw_lt
          have heq : (⟨k - 2 + 2, hLw_lt⟩ : Fin (2 * d + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [← heq]
          exact h1
        let Lw_v : V ⟨k, by omega⟩ := L (Pi.single ⟨k - 2, by omega⟩ w) ⟨k, by omega⟩
        let p : V ⟨k, by omega⟩ := v - Lw_v
        have hLp : (L ^ (d - k + 1)) (Pi.single ⟨k, by omega⟩ p) = 0 := by
          have h1 : (L ^ (d - k + 1)) (Pi.single ⟨k, by omega⟩ Lw_v) =
              (L ^ (d - (k - 2))) (Pi.single ⟨k - 2, by omega⟩ w) := by
            rw [← hLw_eq, ← Module.End.mul_apply, ← pow_succ]
            congr 2
            omega
          have h2 : (L ^ (d - (k - 2))) (Pi.single ⟨k - 2, by omega⟩ w) =
              Pi.single (⟨2 * d - (k - 2), by omega⟩ : Fin (2 * d + 1))
                ((L ^ (d - k + 1)) (Pi.single ⟨k, by omega⟩ v) ⟨2 * d - (k - 2), by omega⟩) :=
            hlEquivOfEq_symm_single L hL_deg hL_hl (k - 2) (2 * d - (k - 2)) (by omega) (by omega)
              (by omega) _
          have h3 : (L ^ (d - k + 1)) (Pi.single ⟨k, by omega⟩ v) =
              Pi.single (⟨2 * d - (k - 2), by omega⟩ : Fin (2 * d + 1))
                ((L ^ (d - k + 1)) (Pi.single ⟨k, by omega⟩ v) ⟨2 * d - (k - 2), by omega⟩) := by
            have hlt : k + 2 * (d - k + 1) < 2 * d + 1 := by omega
            have h' := hasDegreePosTwo_pow_single_eq hL_deg (d - k + 1) v hlt
            have heq : (⟨k + 2 * (d - k + 1), hlt⟩ : Fin (2 * d + 1)) =
                ⟨2 * d - (k - 2), by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [← heq]
            exact h'
          rw [Pi.single_sub, map_sub, h1, h2, ← h3, sub_self]
        have hLp2 : (L ^ (d - k + 2)) (Pi.single ⟨k, by omega⟩ p) = 0 := by
          rw [pow_succ', Module.End.mul_apply, hLp, map_zero]
        have hΔp_deg : Δ (Pi.single ⟨k, by omega⟩ p) =
            Pi.single ⟨k - 2, by omega⟩ (Δ (Pi.single ⟨k, by omega⟩ p) ⟨k - 2, by omega⟩) :=
          hasDegreeNegTwo_single_eq hΔ_deg p hk2'
        have hΔp_pow : (L ^ (d - (k - 2)))
            (Pi.single ⟨k - 2, by omega⟩ (Δ (Pi.single ⟨k, by omega⟩ p) ⟨k - 2, by omega⟩)) = 0 := by
          rw [← hΔp_deg, show d - (k - 2) = d - k + 2 by omega,
            ← Module.End.mul_apply, hcomm_pow, Module.End.mul_apply, hLp2, map_zero]
        have hΔp_zero : Δ (Pi.single ⟨k, by omega⟩ p) ⟨k - 2, by omega⟩ = 0 := by
          apply (hlEquivOfEq L hL_hl (k - 2) (2 * d - (k - 2)) (by omega) (by omega) (by omega)).injective
          have h1 : hlEquivOfEq L hL_hl (k - 2) (2 * d - (k - 2)) (by omega) (by omega) (by omega)
              (Δ (Pi.single ⟨k, by omega⟩ p) ⟨k - 2, by omega⟩) = 0 := by
            change (L ^ (d - (k - 2)))
              (Pi.single ⟨k - 2, by omega⟩ (Δ (Pi.single ⟨k, by omega⟩ p) ⟨k - 2, by omega⟩))
              ⟨2 * d - (k - 2), by omega⟩ = 0
            rw [hΔp_pow]
            rfl
          rw [h1, map_zero]
        have hΔp : Δ (Pi.single ⟨k, by omega⟩ p) = 0 := by
          rw [hΔp_deg, hΔp_zero, Pi.single_zero]
        have hΔw : Δ (Pi.single ⟨k - 2, by omega⟩ w) = 0 :=
          ih (k - 2) (by omega) (by omega) w
        have hΔLw : Δ (Pi.single ⟨k, by omega⟩ Lw_v) = 0 := by
          rw [← hLw_eq, ← Module.End.mul_apply, ← hcomm, Module.End.mul_apply, hΔw, map_zero]
        calc Δ (Pi.single ⟨k, by omega⟩ v)
            = Δ (Pi.single ⟨k, by omega⟩ (p + Lw_v)) := by
              congr 2
              change v = (v - Lw_v) + Lw_v
              abel
          _ = Δ (Pi.single ⟨k, by omega⟩ p) + Δ (Pi.single ⟨k, by omega⟩ Lw_v) := by
              rw [Pi.single_add, map_add]
          _ = 0 := by rw [hΔp, hΔLw, add_zero]
  apply end_ext_single
  intro j v
  rcases j with ⟨j, hj⟩
  by_cases hjd : j ≤ d
  · exact hle_d j hjd v
  · have hlt : 2 * d - j ≤ d := by omega
    let u : V ⟨2 * d - j, by omega⟩ :=
      (hlEquivOfEq L hL_hl (2 * d - j) j hlt (by omega) (by omega)).symm v
    have hpow := hlEquivOfEq_symm_single L hL_deg hL_hl (2 * d - j) j hlt (by omega) (by omega) v
    rw [LinearMap.zero_apply, ← hpow, ← Module.End.mul_apply, ← hcomm_pow, Module.End.mul_apply,
      hle_d (2 * d - j) hlt u, map_zero]

lemma general_hard_lefschetz_sl2 (K : Type u) [Field K] [CharZero K]
    (d : ℕ) (V : Fin (2 * d + 1) → Type u)
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (L : Module.End K (∀ j : Fin (2 * d + 1), V j))
    (hL_deg : HasDegreePosTwo L) (hL_hl : IsHardLefschetz L) :
    ∃! ρ : Sl2Rep K (∀ j : Fin (2 * d + 1), V j),
      ρ (sl2E K) = L ∧
      ρ (sl2H K) = gradingOp K d V ∧
      HasDegreeNegTwo (ρ (sl2F K)) := by
  let Λ := lamOp L hL_deg hL_hl
  let ρ : Sl2Rep K (∀ j : Fin (2 * d + 1), V j) :=
    mkSl2Rep L (gradingOp K d V) Λ
      (bracket_gradingOp_posTwo hL_deg)
      (bracket_gradingOp_negTwo (lamOp_hasDegreeNegTwo L hL_deg hL_hl))
      (lamOp_bracket L hL_deg hL_hl)
  refine ⟨ρ, ⟨mkSl2Rep_apply_E _ _ _ _ _ _, mkSl2Rep_apply_H _ _ _ _ _ _, ?_⟩, ?_⟩
  · rw [mkSl2Rep_apply_F]
    exact lamOp_hasDegreeNegTwo L hL_deg hL_hl
  · intro ρ' ⟨hE', hH', hF'⟩
    apply sl2_rep_ext
    · rw [hE', mkSl2Rep_apply_E]
    · rw [hH', mkSl2Rep_apply_H]
    · rw [mkSl2Rep_apply_F]
      have hcomm : L * (ρ' (sl2F K) - Λ) = (ρ' (sl2F K) - Λ) * L := by
        let _ := LieRing.ofAssociativeRing (A := Module.End K (∀ j : Fin (2 * d + 1), V j))
        let _ := LieAlgebra.ofAssociativeAlgebra (R := K) (A := Module.End K (∀ j : Fin (2 * d + 1), V j))
        have h1 : ⁅ρ' (sl2E K), ρ' (sl2F K)⁆ = ρ' ⁅sl2E K, sl2F K⁆ := (ρ'.map_lie _ _).symm
        have hbr : ⁅sl2E K, sl2F K⁆ = sl2H K := by
          ext i j
          rw [sl_bracket]
          fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F, sl2H]
        rw [hbr, hE', hH'] at h1
        have h1' : L * ρ' (sl2F K) - ρ' (sl2F K) * L = gradingOp K d V := h1
        have h2 : L * Λ - Λ * L = gradingOp K d V := lamOp_bracket L hL_deg hL_hl
        have hsub : L * (ρ' (sl2F K) - Λ) - (ρ' (sl2F K) - Λ) * L = 0 := by
          calc L * (ρ' (sl2F K) - Λ) - (ρ' (sl2F K) - Λ) * L
              = (L * ρ' (sl2F K) - ρ' (sl2F K) * L) - (L * Λ - Λ * L) := by
                simp only [mul_sub, sub_mul]; abel
            _ = gradingOp K d V - gradingOp K d V := by rw [h1', h2]
            _ = 0 := sub_self _
        exact sub_eq_zero.mp hsub
      have hΔ_deg : HasDegreeNegTwo (ρ' (sl2F K) - Λ) := by
        intro j v i hi
        simp only [LinearMap.sub_apply, Pi.sub_apply]
        rw [hF' j v i hi, lamOp_hasDegreeNegTwo L hL_deg hL_hl j v i hi, sub_self]
      have hΔ0 := uniqueness_delta_zero hL_deg hL_hl hΔ_deg hcomm
      exact sub_eq_zero.mp hΔ0

end Construction

end Part1General

section Part2Grassmann

lemma sum_fin_val : ∀ k : ℕ, 2 * ∑ r : Fin k, r.1 = k * (k - 1)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rw [sum_fin_val k]
    cases k with
    | zero => simp
    | succ k' =>
      rw [Nat.add_sub_cancel]
      ring

lemma strictMono_ge {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) :
    ∀ (n : ℕ) (hn : n < k), n ≤ f ⟨n, hn⟩
  | 0, _ => Nat.zero_le _
  | n + 1, hn => by
    have ih := strictMono_ge hf n (by omega)
    have hlt : f ⟨n, by omega⟩ < f ⟨n + 1, hn⟩ := hf (by simp [Fin.lt_def])
    omega

lemma strictMono_le_upper {k m : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) (hm : ∀ r, f r < m) :
    ∀ (t : ℕ) (r : Fin k), k - 1 - r.1 = t → f r + t ≤ m - 1
  | 0, r, ht => by have := hm r; omega
  | t + 1, r, ht => by
    have hr1 : r.1 + 1 < k := by omega
    have ih := strictMono_le_upper hf hm t ⟨r.1 + 1, hr1⟩ (by dsimp; omega)
    have hlt : f r < f ⟨r.1 + 1, hr1⟩ := hf (by simp [Fin.lt_def])
    omega

lemma sum_kSubset_bounds {m k : ℕ} (hk : k ≤ m) (I : KSubset m k) :
    k * (k - 1) / 2 ≤ ∑ i ∈ I.1, i.1 ∧
    ∑ i ∈ I.1, i.1 ≤ k * (k - 1) / 2 + k * (m - k) := by
  let e : Fin k ↪o Fin m := I.1.orderEmbOfFin I.2
  let f : Fin k → ℕ := fun r => (e r).1
  have hf : StrictMono f := fun a b hab => e.strictMono hab
  have hsum : ∑ i ∈ I.1, i.1 = ∑ r : Fin k, f r := by
    have hmap : Finset.map e.toEmbedding Finset.univ = I.1 :=
      Finset.map_orderEmbOfFin_univ I.1 I.2
    rw [← hmap, Finset.sum_map]
    rfl
  have hhalf : ∑ r : Fin k, r.1 = k * (k - 1) / 2 := by
    have h2 := sum_fin_val k
    omega
  rw [hsum, ← hhalf]
  constructor
  · apply Finset.sum_le_sum
    intro r _
    exact strictMono_ge hf r.1 r.2
  · have hup : ∀ r : Fin k, f r ≤ m - k + r.1 := by
      intro r
      have h1 := strictMono_le_upper hf (fun s => (e s).2) (k - 1 - r.1) r rfl
      omega
    calc ∑ r : Fin k, f r
        ≤ ∑ r : Fin k, (m - k + r.1) := Finset.sum_le_sum (fun r _ => hup r)
      _ = (∑ _r : Fin k, (m - k)) + ∑ r : Fin k, r.1 := Finset.sum_add_distrib
      _ = k * (m - k) + ∑ r : Fin k, r.1 := by simp [Finset.sum_const]
      _ = ∑ r : Fin k, r.1 + k * (m - k) := Nat.add_comm _ _

lemma schubertDeg_lt {m k : ℕ} (hk : k ≤ m) (I : KSubset m k) :
    schubertDeg I < 2 * (k * (m - k)) + 1 := by
  have hb := sum_kSubset_bounds hk I
  unfold schubertDeg
  omega

lemma schubertDeg_sub_eq_principalHWeight {m k : ℕ} (hk : k ≤ m) (I : KSubset m k) :
    (schubertDeg I : ℤ) - ((k * (m - k) : ℕ) : ℤ) = principalHWeight I := by
  have hb := sum_kSubset_bounds hk I
  have heven : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have := sum_fin_val k
    omega
  have hcast : (schubertDeg I : ℤ) = 2 * ∑ i ∈ I.1, (i.1 : ℤ) - (k : ℤ) * ((k : ℤ) - 1) := by
    unfold schubertDeg
    have hsub : k * (k - 1) / 2 ≤ ∑ i ∈ I.1, i.1 := hb.1
    have hmul : (2 * ((∑ i ∈ I.1, i.1) - k * (k - 1) / 2) : ℕ) =
        2 * (∑ i ∈ I.1, i.1) - k * (k - 1) := by
      omega
    have hsub2 : k * (k - 1) ≤ 2 * ∑ i ∈ I.1, i.1 := by omega
    rw [hmul, Nat.cast_sub hsub2]
    have hsumZ : ((2 * ∑ i ∈ I.1, i.1 : ℕ) : ℤ) = 2 * ∑ i ∈ I.1, (i.1 : ℤ) := by
      push_cast; rfl
    have hkk : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      cases k with
      | zero => simp
      | succ k' =>
        rw [Nat.add_sub_cancel, Nat.cast_mul]
        push_cast
        ring
    rw [hsumZ, hkk]
  have hweight : principalHWeight I = 2 * ∑ i ∈ I.1, (i.1 : ℤ) - (k : ℤ) * ((m : ℤ) - 1) := by
    unfold principalHWeight
    rw [Finset.sum_sub_distrib, Finset.sum_const, I.2, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hcast, hweight, Nat.cast_mul, Nat.cast_sub hk]
  ring

def grassmannEquiv (K : Type u) [CommRing K] (m k : ℕ) (hk : k ≤ m) :
    (∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j) ≃ₗ[K]
      MinusculeSpace K m k where
  toFun v I := v ⟨schubertDeg I, schubertDeg_lt hk I⟩ ⟨I, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w j x := w x.1
  left_inv v := by
    ext j x
    rcases j with ⟨jval, hj⟩
    rcases x with ⟨I, hI⟩
    dsimp at hI
    subst hI
    rfl
  right_inv w := rfl

def stdBasis (K : Type u) [CommRing K] {m k : ℕ} (I : KSubset m k) :
    MinusculeSpace K m k :=
  fun J => if J = I then 1 else 0

lemma minusc_ext_basis {K : Type u} [CommRing K] {m k : ℕ}
    {A B : Module.End K (MinusculeSpace K m k)}
    (h : ∀ I : KSubset m k, A (stdBasis K I) = B (stdBasis K I)) :
    A = B := by
  apply LinearMap.ext
  intro v
  have hv : v = ∑ I : KSubset m k, v I • stdBasis K I := by
    ext X
    simp [stdBasis]
  rw [hv]
  simp only [map_sum, map_smul, h]

lemma principalE_stdBasis {K : Type u} [CommRing K] {m k : ℕ} (I J : KSubset m k) :
    principalE K m k (stdBasis K I) J = pieriMatrix K m k I J := by
  simp only [principalE, LinearMap.coe_mk, AddHom.coe_mk, stdBasis, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single I]
  · simp
  · intro X _ hXI
    simp [hXI]
  · intro hImem
    exact absurd (Finset.mem_univ I) hImem

lemma principalF_stdBasis {K : Type u} [CommRing K] {m k : ℕ} (I J : KSubset m k) :
    principalF K m k (stdBasis K I) J = principalFMatrix K m k I J := by
  simp only [principalF, LinearMap.coe_mk, AddHom.coe_mk, stdBasis, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single I]
  · simp
  · intro X _ hXI
    simp [hXI]
  · intro hImem
    exact absurd (Finset.mem_univ I) hImem

lemma principalH_stdBasis {K : Type u} [CommRing K] {m k : ℕ} (I J : KSubset m k) :
    principalH K m k (stdBasis K I) J =
      if J = I then (principalHWeight I : K) else 0 := by
  simp only [principalH, LinearMap.coe_mk, AddHom.coe_mk, stdBasis, smul_eq_mul]
  split_ifs with hJI
  · subst hJI; simp
  · simp

lemma card_insert_erase_up {m k : ℕ} (I : KSubset m k) {i : Fin m} (hi : i.1 + 1 < m)
    (hmem : i ∈ I.1) (hnot : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1) :
    (insert ⟨i.1 + 1, hi⟩ (I.1.erase i)).card = k := by
  have hnot_er : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1.erase i := fun h =>
    hnot (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hmem, I.2]
  have hpos : 0 < k := by
    rw [← I.2]
    exact Finset.card_pos.mpr ⟨i, hmem⟩
  omega

lemma card_insert_erase_down {m k : ℕ} (I : KSubset m k) {i : Fin m} (hi : 0 < i.1)
    (hmem : i ∈ I.1) (hnot : (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1) :
    (insert ⟨i.1 - 1, by omega⟩ (I.1.erase i)).card = k := by
  have hnot_er : (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1.erase i := fun h =>
    hnot (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hmem, I.2]
  have hpos : 0 < k := by
    rw [← I.2]
    exact Finset.card_pos.mpr ⟨i, hmem⟩
  omega

lemma sum_insert_erase_up {m k : ℕ} (I : KSubset m k) {i : Fin m} (hi : i.1 + 1 < m)
    (hmem : i ∈ I.1) (hnot : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1) :
    ∑ x ∈ insert ⟨i.1 + 1, hi⟩ (I.1.erase i), x.1 = (∑ x ∈ I.1, x.1) + 1 := by
  have hnot_er : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1.erase i := fun h =>
    hnot (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hnot_er]
  have hsum := Finset.add_sum_erase I.1 (fun x : Fin m => x.1) hmem
  dsimp at hsum ⊢
  omega

lemma sum_insert_erase_down {m k : ℕ} (I : KSubset m k) {i : Fin m} (hi : 0 < i.1)
    (hmem : i ∈ I.1) (hnot : (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1) :
    ∑ x ∈ insert ⟨i.1 - 1, by omega⟩ (I.1.erase i), x.1 + 1 = ∑ x ∈ I.1, x.1 := by
  have hnot_er : (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1.erase i := fun h =>
    hnot (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hnot_er]
  have hsum := Finset.add_sum_erase I.1 (fun x : Fin m => x.1) hmem
  dsimp at hsum ⊢
  omega

lemma pieriMatrix_schubertDeg {K : Type u} [CommRing K] {m k : ℕ} {I J : KSubset m k}
    (h : pieriMatrix K m k I J ≠ 0) :
    schubertDeg J = schubertDeg I + 2 ∧ principalHWeight J = principalHWeight I + 2 := by
  unfold pieriMatrix at h
  split_ifs at h with hex
  · obtain ⟨i, hi, hmem, hnot, hJ⟩ := hex
    have hsum : ∑ x ∈ J.1, x.1 = (∑ x ∈ I.1, x.1) + 1 := by
      rw [hJ]
      exact sum_insert_erase_up I hi hmem hnot
    have hk_pos : 0 < k := by rw [← I.2]; exact Finset.card_pos.mpr ⟨i, hmem⟩
    have hge : k * (k - 1) / 2 ≤ ∑ x ∈ I.1, x.1 := (sum_kSubset_bounds (by
      have := Finset.card_le_univ I.1
      rw [I.2, Fintype.card_fin] at this
      exact this) I).1
    constructor
    · unfold schubertDeg
      rw [hsum]
      omega
    · unfold principalHWeight
      rw [Finset.sum_sub_distrib, Finset.sum_const, J.2, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_sub_distrib, Finset.sum_const, I.2, nsmul_eq_mul, ← Finset.mul_sum]
      have hsumZ : ∑ x ∈ J.1, (x.1 : ℤ) = (∑ x ∈ I.1, (x.1 : ℤ)) + 1 := by
        have hz := congrArg (Nat.cast : ℕ → ℤ) hsum
        push_cast at hz
        exact hz
      rw [hsumZ]
      ring
  · exact absurd rfl h

lemma principalFMatrix_schubertDeg {K : Type u} [CommRing K] {m k : ℕ} {I J : KSubset m k}
    (h : principalFMatrix K m k I J ≠ 0) :
    schubertDeg J + 2 = schubertDeg I ∧ principalHWeight J = principalHWeight I - 2 := by
  unfold principalFMatrix at h
  obtain ⟨i, hi_mem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hterm with hi hcond
  · obtain ⟨hnot, hJ⟩ := hcond
    have hsum : (∑ x ∈ J.1, x.1) + 1 = ∑ x ∈ I.1, x.1 := by
      rw [hJ]
      exact sum_insert_erase_down I hi hi_mem hnot
    have hge : k * (k - 1) / 2 ≤ ∑ x ∈ J.1, x.1 := (sum_kSubset_bounds (by
      have := Finset.card_le_univ J.1
      rw [J.2, Fintype.card_fin] at this
      exact this) J).1
    constructor
    · unfold schubertDeg
      rw [← hsum]
      omega
    · unfold principalHWeight
      rw [Finset.sum_sub_distrib, Finset.sum_const, J.2, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_sub_distrib, Finset.sum_const, I.2, nsmul_eq_mul, ← Finset.mul_sum]
      have hsumZ : (∑ x ∈ J.1, (x.1 : ℤ)) + 1 = ∑ x ∈ I.1, (x.1 : ℤ) := by
        have hz := congrArg (Nat.cast : ℕ → ℤ) hsum
        push_cast at hz
        exact hz
      rw [← hsumZ]
      ring
  · exact absurd rfl hterm
  · exact absurd rfl hterm

lemma pieriMatrix_eq_sum {K : Type u} [CommRing K] {m k : ℕ} (I J : KSubset m k) :
    pieriMatrix K m k I J =
      ∑ i ∈ I.1,
        if hi : i.1 + 1 < m then
          if (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 ∧ J.1 = insert ⟨i.1 + 1, hi⟩ (I.1.erase i)
          then (1 : K) else 0
        else 0 := by
  unfold pieriMatrix
  split_ifs with hex
  · obtain ⟨i, hi, himem, hnot, hJ⟩ := hex
    rw [Finset.sum_eq_single i]
    · simp [hi, hnot, hJ]
    · intro x hxmem hxi
      split_ifs with hx hcond
      · exfalso
        have hi_in_J : i ∈ J.1 := by
          rw [hcond.2]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi.symm, himem⟩)
        rw [hJ, Finset.mem_insert] at hi_in_J
        rcases hi_in_J with h1 | h2
        · have : i.1 = i.1 + 1 := congrArg Fin.val h1
          omega
        · exact Finset.notMem_erase i I.1 h2
      · rfl
      · rfl
    · intro h; exact absurd himem h
  · rw [Finset.sum_eq_zero]
    intro x hxmem
    split_ifs with hx hcond
    · exfalso
      exact hex ⟨x, hx, hxmem, hcond.1, hcond.2⟩
    · rfl
    · rfl

lemma principalH_principalE (K : Type u) [CommRing K] (m k : ℕ) :
    principalH K m k * principalE K m k - principalE K m k * principalH K m k =
      (2 : K) • principalE K m k := by
  apply minusc_ext_basis
  intro I
  ext J
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : principalH K m k (principalE K m k (stdBasis K I)) J =
      (principalHWeight J : K) * pieriMatrix K m k I J := by
    simp [principalH, principalE_stdBasis]
  have h2 : principalE K m k (principalH K m k (stdBasis K I)) J =
      (principalHWeight I : K) * pieriMatrix K m k I J := by
    have hp : principalH K m k (stdBasis K I) = (principalHWeight I : K) • stdBasis K I := by
      ext X
      rw [principalH_stdBasis, Pi.smul_apply, stdBasis]
      split_ifs <;> simp
    rw [hp, map_smul, Pi.smul_apply, principalE_stdBasis, smul_eq_mul]
  rw [h1, h2, principalE_stdBasis]
  by_cases hp : pieriMatrix K m k I J = 0
  · simp [hp]
  · have hdeg := (pieriMatrix_schubertDeg hp).2
    rw [hdeg]
    push_cast
    ring

lemma principalH_principalF (K : Type u) [CommRing K] (m k : ℕ) :
    principalH K m k * principalF K m k - principalF K m k * principalH K m k =
      (-2 : K) • principalF K m k := by
  apply minusc_ext_basis
  intro I
  ext J
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : principalH K m k (principalF K m k (stdBasis K I)) J =
      (principalHWeight J : K) * principalFMatrix K m k I J := by
    simp [principalH, principalF_stdBasis]
  have h2 : principalF K m k (principalH K m k (stdBasis K I)) J =
      (principalHWeight I : K) * principalFMatrix K m k I J := by
    have hp : principalH K m k (stdBasis K I) = (principalHWeight I : K) • stdBasis K I := by
      ext X
      rw [principalH_stdBasis, Pi.smul_apply, stdBasis]
      split_ifs <;> simp
    rw [hp, map_smul, Pi.smul_apply, principalF_stdBasis, smul_eq_mul]
  rw [h1, h2, principalF_stdBasis]
  by_cases hp : principalFMatrix K m k I J = 0
  · simp [hp]
  · have hdeg := (principalFMatrix_schubertDeg hp).2
    rw [hdeg]
    push_cast
    ring

lemma principalHWeight_telescoping {K : Type u} [CommRing K] {m k : ℕ} (I : KSubset m k) :
    (∑ j ∈ I.1,
      if hj : 0 < j.1 then
        if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 then ((j.1 * (m - j.1) : ℕ) : K) else 0
      else 0) -
    (∑ i ∈ I.1,
      if hi : i.1 + 1 < m then
        if (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0
      else 0) =
    (principalHWeight I : K) := by
  have hweight : (principalHWeight I : K) =
      ∑ i ∈ I.1, (((i.1 * (m - i.1) : ℕ) : K) - (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K)) := by
    unfold principalHWeight
    push_cast
    rw [Finset.sum_congr rfl]
    intro i _
    have him : i.1 ≤ m := i.2.le
    by_cases hi1 : i.1 + 1 ≤ m
    · rw [Nat.cast_sub him, Nat.cast_sub hi1]
      push_cast
      ring
    · have himeq : i.1 = m := by omega
      -- impossible since i : Fin m!
      exact absurd i.2 (by omega)
  rw [hweight, Finset.sum_sub_distrib]
  have h1 :
      ∑ j ∈ I.1, ((j.1 * (m - j.1) : ℕ) : K) =
      (∑ j ∈ I.1,
        if hj : 0 < j.1 then
          if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 then ((j.1 * (m - j.1) : ℕ) : K) else 0
        else 0) +
      (∑ j ∈ I.1,
        if hj : 0 < j.1 then
          if (⟨j.1 - 1, by omega⟩ : Fin m) ∈ I.1 then ((j.1 * (m - j.1) : ℕ) : K) else 0
        else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 0 < j.1
    · split_ifs <;> simp
    · have hj0 : j.1 = 0 := by omega
      simp [hj0]
  have h2 :
      ∑ i ∈ I.1, (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) =
      (∑ i ∈ I.1,
        if hi : i.1 + 1 < m then
          if (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0
        else 0) +
      (∑ i ∈ I.1,
        if hi : i.1 + 1 < m then
          if (⟨i.1 + 1, hi⟩ : Fin m) ∈ I.1 then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0
        else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.1 + 1 < m
    · split_ifs <;> simp
    · have him : i.1 + 1 = m := by have := i.2; omega
      simp [him]
  have hcancel :
      (∑ j ∈ I.1,
        if hj : 0 < j.1 then
          if (⟨j.1 - 1, by omega⟩ : Fin m) ∈ I.1 then ((j.1 * (m - j.1) : ℕ) : K) else 0
        else 0) =
      (∑ i ∈ I.1,
        if hi : i.1 + 1 < m then
          if (⟨i.1 + 1, hi⟩ : Fin m) ∈ I.1 then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0
        else 0) := by
    -- Reindex via Finset.sum_bij' with i <-> i+1 on the matching filter subsets
    have hL :
        (∑ j ∈ I.1,
          if hj : 0 < j.1 then
            if (⟨j.1 - 1, by omega⟩ : Fin m) ∈ I.1 then ((j.1 * (m - j.1) : ℕ) : K) else 0
          else 0) =
        ∑ j ∈ I.1.filter (fun j : Fin m => ∃ hj : 0 < j.1, (⟨j.1 - 1, by omega⟩ : Fin m) ∈ I.1),
          ((j.1 * (m - j.1) : ℕ) : K) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with hj1 hmem <;> simp_all
    have hR :
        (∑ i ∈ I.1,
          if hi : i.1 + 1 < m then
            if (⟨i.1 + 1, hi⟩ : Fin m) ∈ I.1 then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0
          else 0) =
        ∑ i ∈ I.1.filter (fun i : Fin m => ∃ hi : i.1 + 1 < m, (⟨i.1 + 1, hi⟩ : Fin m) ∈ I.1),
          (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi1 hmem <;> simp_all
    rw [hL, hR]
    refine Finset.sum_bij'
      (fun j hj => ⟨j.1 - 1, by omega⟩)
      (fun i hi => ⟨i.1 + 1, by
        simp only [Finset.mem_filter] at hi
        exact hi.2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter] at hj
      obtain ⟨hjmem, hj0, hprev⟩ := hj
      simp only [Finset.mem_filter]
      refine ⟨hprev, ⟨by omega, ?_⟩⟩
      have heq : (⟨(⟨j.1 - 1, by omega⟩ : Fin m).1 + 1, by dsimp only; omega⟩ : Fin m) = j :=
        Fin.ext (by dsimp only; omega)
      rw [heq]
      exact hjmem
    · intro i hi
      simp only [Finset.mem_filter] at hi
      obtain ⟨himem, hi1, hnext⟩ := hi
      simp only [Finset.mem_filter]
      refine ⟨hnext, ⟨Nat.succ_pos _, ?_⟩⟩
      have heq : (⟨(⟨i.1 + 1, hi1⟩ : Fin m).1 - 1, by omega⟩ : Fin m) = i :=
        Fin.ext (by simp)
      rw [heq]
      exact himem
    · intro j hj
      simp only [Finset.mem_filter] at hj
      obtain ⟨_, hj0, _⟩ := hj
      exact Fin.ext (by dsimp only; omega)
    · intro i hi
      exact Fin.ext (by simp)
    · intro j hj
      simp only [Finset.mem_filter] at hj
      obtain ⟨_, hj0, _⟩ := hj
      have h1 : (⟨j.1 - 1, by omega⟩ : Fin m).1 + 1 = j.1 := by dsimp only; omega
      rw [h1]
  rw [h1, h2, hcancel]
  abel

lemma principalE_principalF (K : Type u) [CommRing K] (m k : ℕ) :
    principalE K m k * principalF K m k - principalF K m k * principalE K m k =
      principalH K m k := by
  apply minusc_ext_basis
  intro I
  ext J
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply]
  rw [principalH_stdBasis]
  have hEF_expand :
      principalE K m k (principalF K m k (stdBasis K I)) J =
        ∑ j ∈ I.1,
          if hj : 0 < j.1 then
            if hnj : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 then
              ((j.1 * (m - j.1) : ℕ) : K) *
                ((if J = I then (1 : K) else 0) +
                 ∑ i ∈ I.1,
                   if i = j then 0
                   else if hi : i.1 + 1 < m then
                     if (⟨i.1 + 1, hi⟩ : Fin m) ∉ insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j) ∧
                         J.1 = insert ⟨i.1 + 1, hi⟩
                           ((insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)).erase i)
                     then (1 : K) else 0
                   else 0)
            else 0
          else 0 := by
    change (∑ M : KSubset m k, pieriMatrix K m k M J * principalF K m k (stdBasis K I) M) = _
    simp_rw [principalF_stdBasis, principalFMatrix, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j hj_mem => ?_)
    by_cases hj : 0 < j.1
    · rw [dif_pos hj]
      by_cases hnj : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1
      · rw [dif_pos hnj]
        let Mj : KSubset m k :=
          ⟨insert ⟨j.1 - 1, by omega⟩ (I.1.erase j),
            card_insert_erase_down I hj hj_mem hnj⟩
        have hsumM :
            (∑ M : KSubset m k, pieriMatrix K m k M J *
              if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧
                  M.1 = insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)
              then ((j.1 * (m - j.1) : ℕ) : K) else 0) =
            ((j.1 * (m - j.1) : ℕ) : K) * pieriMatrix K m k Mj J := by
          rw [Finset.sum_eq_single Mj]
          · simp [Mj, hnj, mul_comm]
          · intro M _ hMMj
            have hne : M.1 ≠ insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j) := fun h =>
              hMMj (Subtype.ext h)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ Mj) hmem
        simp_rw [dif_pos hj]
        rw [hsumM]
        congr 1
        rw [pieriMatrix_eq_sum Mj J]
        have hnot_er : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1.erase j := fun h =>
          hnj (Finset.mem_of_mem_erase h)
        change (∑ i ∈ insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j),
          if hi : i.1 + 1 < m then
            if (⟨i.1 + 1, hi⟩ : Fin m) ∉ Mj.1 ∧ J.1 = insert ⟨i.1 + 1, hi⟩ (Mj.1.erase i)
            then (1 : K) else 0
          else 0) = _
        rw [Finset.sum_insert hnot_er]
        have hdiag :
            (if hi : (⟨j.1 - 1, by omega⟩ : Fin m).1 + 1 < m then
              if (⟨(⟨j.1 - 1, by omega⟩ : Fin m).1 + 1, hi⟩ : Fin m) ∉ Mj.1 ∧
                  J.1 = insert ⟨(⟨j.1 - 1, by omega⟩ : Fin m).1 + 1, hi⟩
                    (Mj.1.erase ⟨j.1 - 1, by omega⟩)
              then (1 : K) else 0
            else 0) = if J = I then (1 : K) else 0 := by
          have hjlt : (⟨j.1 - 1, by omega⟩ : Fin m).1 + 1 < m := by dsimp; omega
          rw [dif_pos hjlt]
          have hjeq : (⟨(⟨j.1 - 1, by omega⟩ : Fin m).1 + 1, hjlt⟩ : Fin m) = j := by
            ext; dsimp; omega
          have hnot_j : j ∉ Mj.1 := by
            change j ∉ insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)
            rw [Finset.mem_insert]
            rintro (h1 | h2)
            · have := congrArg Fin.val h1; dsimp at this; omega
            · exact Finset.notMem_erase j I.1 h2
          have hins : insert j (Mj.1.erase ⟨j.1 - 1, by omega⟩) = I.1 := by
            change insert j ((insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)).erase
              ⟨j.1 - 1, by omega⟩) = I.1
            rw [Finset.erase_insert hnot_er, Finset.insert_erase hj_mem]
          rw [hjeq, hins]
          have hJI : J.1 = I.1 ↔ J = I := Subtype.ext_iff.symm
          simp [hnot_j, hJI]
        rw [hdiag]
        congr 1
        have hsum_er :
            (∑ i ∈ I.1.erase j,
              if hi : i.1 + 1 < m then
                if (⟨i.1 + 1, hi⟩ : Fin m) ∉ Mj.1 ∧ J.1 = insert ⟨i.1 + 1, hi⟩ (Mj.1.erase i)
                then (1 : K) else 0
              else 0) =
            ∑ i ∈ I.1,
              if i = j then 0
              else if hi : i.1 + 1 < m then
                if (⟨i.1 + 1, hi⟩ : Fin m) ∉ insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j) ∧
                    J.1 = insert ⟨i.1 + 1, hi⟩
                      ((insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)).erase i)
                then (1 : K) else 0
              else 0 := by
          let f : Fin m → K := fun i =>
            if i = j then 0
            else if hi : i.1 + 1 < m then
              if (⟨i.1 + 1, hi⟩ : Fin m) ∉ insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j) ∧
                  J.1 = insert ⟨i.1 + 1, hi⟩
                    ((insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)).erase i)
              then (1 : K) else 0
            else 0
          have hadd := Finset.add_sum_erase I.1 f hj_mem
          have hfj : f j = 0 := if_pos rfl
          rw [hfj, zero_add] at hadd
          rw [← hadd]
          refine Finset.sum_congr rfl (fun i hi_er => ?_)
          have hij : i ≠ j := (Finset.mem_erase.mp hi_er).1
          simp only [f, hij, ↓reduceIte]
          rfl
        exact hsum_er
      · rw [dif_neg hnj]
        simp [hnj]
    · rw [dif_neg hj]
      simp [hj]
  have hFE_expand :
      principalF K m k (principalE K m k (stdBasis K I)) J =
        ∑ i ∈ I.1,
          if hi : i.1 + 1 < m then
            if hni : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 then
              (if J = I then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0) +
              ∑ j ∈ I.1,
                if j = i then 0
                else if hj : 0 < j.1 then
                  if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i) ∧
                      J.1 = insert ⟨j.1 - 1, by omega⟩
                        ((insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)).erase j)
                  then ((j.1 * (m - j.1) : ℕ) : K) else 0
                else 0
            else 0
          else 0 := by
    change (∑ M : KSubset m k, principalFMatrix K m k M J * principalE K m k (stdBasis K I) M) = _
    simp_rw [principalE_stdBasis, pieriMatrix_eq_sum I, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi_mem => ?_)
    by_cases hi : i.1 + 1 < m
    · rw [dif_pos hi]
      by_cases hni : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1
      · let Mi : KSubset m k :=
          ⟨insert ⟨i.1 + 1, hi⟩ (I.1.erase i), card_insert_erase_up I hi hi_mem hni⟩
        have hsumM :
            (∑ M : KSubset m k, principalFMatrix K m k M J *
              if (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 ∧
                  M.1 = insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)
              then (1 : K) else 0) =
            principalFMatrix K m k Mi J := by
          rw [Finset.sum_eq_single Mi]
          · simp [Mi, hni]
          · intro M _ hMMi
            have hne : M.1 ≠ insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i) := fun h =>
              hMMi (Subtype.ext h)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ Mi) hmem
        simp_rw [dif_pos hi]
        rw [dif_pos hni, hsumM]
        unfold principalFMatrix
        have hnot_er : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1.erase i := fun h =>
          hni (Finset.mem_of_mem_erase h)
        change (∑ j ∈ insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i),
          if hj : 0 < j.1 then
            if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ Mi.1 ∧ J.1 = insert ⟨j.1 - 1, by omega⟩ (Mi.1.erase j)
            then ((j.1 * (m - j.1) : ℕ) : K) else 0
          else 0) = _
        rw [Finset.sum_insert hnot_er]
        have hdiag :
            (if hj : 0 < (⟨i.1 + 1, hi⟩ : Fin m).1 then
              if (⟨(⟨i.1 + 1, hi⟩ : Fin m).1 - 1, by omega⟩ : Fin m) ∉ Mi.1 ∧
                  J.1 = insert ⟨(⟨i.1 + 1, hi⟩ : Fin m).1 - 1, by omega⟩
                    (Mi.1.erase ⟨i.1 + 1, hi⟩)
              then (((⟨i.1 + 1, hi⟩ : Fin m).1 * (m - (⟨i.1 + 1, hi⟩ : Fin m).1) : ℕ) : K) else 0
            else 0) = if J = I then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0 := by
          have hjpos : 0 < (⟨i.1 + 1, hi⟩ : Fin m).1 := by dsimp; omega
          rw [dif_pos hjpos]
          have hieq : (⟨(⟨i.1 + 1, hi⟩ : Fin m).1 - 1, by omega⟩ : Fin m) = i :=
            Fin.ext (by simp)
          have hnot_i : i ∉ Mi.1 := by
            change i ∉ insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)
            rw [Finset.mem_insert]
            rintro (h1 | h2)
            · have := congrArg Fin.val h1; dsimp at this; omega
            · exact Finset.notMem_erase i I.1 h2
          have hins : insert i (Mi.1.erase ⟨i.1 + 1, hi⟩) = I.1 := by
            change insert i ((insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)).erase
              ⟨i.1 + 1, hi⟩) = I.1
            rw [Finset.erase_insert hnot_er, Finset.insert_erase hi_mem]
          rw [hieq, hins]
          have hJI : J.1 = I.1 ↔ J = I := Subtype.ext_iff.symm
          simp [hnot_i, hJI]
        rw [hdiag]
        congr 1
        let g : Fin m → K := fun j =>
          if j = i then 0
          else if hj : 0 < j.1 then
            if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i) ∧
                J.1 = insert ⟨j.1 - 1, by omega⟩
                  ((insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)).erase j)
            then ((j.1 * (m - j.1) : ℕ) : K) else 0
          else 0
        have hadd := Finset.add_sum_erase I.1 g hi_mem
        have hgi : g i = 0 := if_pos rfl
        rw [hgi, zero_add] at hadd
        rw [← hadd]
        refine Finset.sum_congr rfl (fun j hj_er => ?_)
        have hji : j ≠ i := (Finset.mem_erase.mp hj_er).1
        simp only [g, hji, ↓reduceIte]
        rfl
      · rw [dif_neg hni]
        simp [hni]
    · rw [dif_neg hi]
      simp [hi]
  rw [hEF_expand, hFE_expand]
  by_cases hJI : J = I
  · subst J
    have hEF_off : ∀ j ∈ I.1, ∀ hj : 0 < j.1, ∀ hnj : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1,
        (∑ i ∈ I.1,
          if i = j then (0 : K)
          else if hi : i.1 + 1 < m then
            if (⟨i.1 + 1, hi⟩ : Fin m) ∉ insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j) ∧
                I.1 = insert ⟨i.1 + 1, hi⟩
                  ((insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)).erase i)
            then (1 : K) else 0
          else 0) = 0 := by
      intro j hj_mem hj hnj
      apply Finset.sum_eq_zero
      intro i hi_mem
      split_ifs with hij hi hcond
      · rfl
      · exfalso
        obtain ⟨hnot_i, heq⟩ := hcond
        have hi1_mem : (⟨i.1 + 1, hi⟩ : Fin m) ∈ I.1 := by
          rw [heq]
          exact Finset.mem_insert_self _ _
        have hnot_er : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1.erase j := fun h =>
          hnot_i (Finset.mem_insert_of_mem h)
        have hi1_eq_j : (⟨i.1 + 1, hi⟩ : Fin m) = j := by
          by_contra hne
          exact hnot_er (Finset.mem_erase.mpr ⟨hne, hi1_mem⟩)
        have hieq_jm1 : i = ⟨j.1 - 1, by omega⟩ := by
          ext; have := congrArg Fin.val hi1_eq_j; dsimp at this ⊢; omega
        rw [hieq_jm1] at hi_mem
        exact hnj hi_mem
      · rfl
      · rfl
    have hFE_off : ∀ i ∈ I.1, ∀ hi : i.1 + 1 < m, ∀ hni : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1,
        (∑ j ∈ I.1,
          if j = i then (0 : K)
          else if hj : 0 < j.1 then
            if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i) ∧
                I.1 = insert ⟨j.1 - 1, by omega⟩
                  ((insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)).erase j)
            then ((j.1 * (m - j.1) : ℕ) : K) else 0
          else 0) = 0 := by
      intro i hi_mem hi hni
      apply Finset.sum_eq_zero
      intro j hj_mem
      split_ifs with hji hj hcond
      · rfl
      · exfalso
        obtain ⟨hnot_j, heq⟩ := hcond
        have hj1_mem : (⟨j.1 - 1, by omega⟩ : Fin m) ∈ I.1 := by
          rw [heq]
          exact Finset.mem_insert_self _ _
        have hnot_er : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1.erase i := fun h =>
          hnot_j (Finset.mem_insert_of_mem h)
        have hj1_eq_i : (⟨j.1 - 1, by omega⟩ : Fin m) = i := by
          by_contra hne
          exact hnot_er (Finset.mem_erase.mpr ⟨hne, hj1_mem⟩)
        have hjeq_ip1 : j = ⟨i.1 + 1, hi⟩ := by
          ext; have := congrArg Fin.val hj1_eq_i; dsimp at this ⊢; omega
        rw [hjeq_ip1] at hj_mem
        exact hni hj_mem
      · rfl
      · rfl
    have hEF_diag :
        (∑ j ∈ I.1,
          if hj : 0 < j.1 then
            if hnj : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 then
              ((j.1 * (m - j.1) : ℕ) : K) *
                ((if I = I then (1 : K) else 0) +
                 ∑ i ∈ I.1,
                   if i = j then 0
                   else if hi : i.1 + 1 < m then
                     if (⟨i.1 + 1, hi⟩ : Fin m) ∉ insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j) ∧
                         I.1 = insert ⟨i.1 + 1, hi⟩
                           ((insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)).erase i)
                     then (1 : K) else 0
                   else 0)
            else 0
          else 0) =
        ∑ j ∈ I.1,
          if hj : 0 < j.1 then
            if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 then ((j.1 * (m - j.1) : ℕ) : K) else 0
          else 0 := by
      refine Finset.sum_congr rfl (fun j hj_mem => ?_)
      by_cases hj : 0 < j.1
      · by_cases hnj : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1
        · rw [dif_pos hj, dif_pos hnj, dif_pos hj, if_pos hnj, hEF_off j hj_mem hj hnj]
          simp
        · simp [hj, hnj]
      · simp [hj]
    have hFE_diag :
        (∑ i ∈ I.1,
          if hi : i.1 + 1 < m then
            if hni : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 then
              (if I = I then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0) +
              ∑ j ∈ I.1,
                if j = i then 0
                else if hj : 0 < j.1 then
                  if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i) ∧
                      I.1 = insert ⟨j.1 - 1, by omega⟩
                        ((insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)).erase j)
                  then ((j.1 * (m - j.1) : ℕ) : K) else 0
                else 0
            else 0
          else 0) =
        ∑ i ∈ I.1,
          if hi : i.1 + 1 < m then
            if (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0
          else 0 := by
      refine Finset.sum_congr rfl (fun i hi_mem => ?_)
      by_cases hi : i.1 + 1 < m
      · by_cases hni : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1
        · rw [dif_pos hi, dif_pos hni, dif_pos hi, if_pos hni, hFE_off i hi_mem hi hni]
          simp
        · simp [hi, hni]
      · simp [hi]
    rw [hEF_diag, hFE_diag, if_pos rfl]
    exact principalHWeight_telescoping I
  · have hEF_off :
        (∑ j ∈ I.1,
          if hj : 0 < j.1 then
            if hnj : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 then
              ((j.1 * (m - j.1) : ℕ) : K) *
                ((if J = I then (1 : K) else 0) +
                 ∑ i ∈ I.1,
                   if i = j then 0
                   else if hi : i.1 + 1 < m then
                     if (⟨i.1 + 1, hi⟩ : Fin m) ∉ insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j) ∧
                         J.1 = insert ⟨i.1 + 1, hi⟩
                           ((insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)).erase i)
                     then (1 : K) else 0
                   else 0)
            else 0
          else 0) =
        ∑ j ∈ I.1, ∑ i ∈ I.1,
          if i = j then 0
          else if hj : 0 < j.1 then
            if hi : i.1 + 1 < m then
              if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧
                 (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 ∧
                 i.1 + 2 ≠ j.1 ∧
                 J.1 = insert (⟨i.1 + 1, hi⟩ : Fin m)
                   (insert (⟨j.1 - 1, by omega⟩ : Fin m) ((I.1.erase j).erase i))
              then ((j.1 * (m - j.1) : ℕ) : K) else 0
            else 0
          else 0 := by
      refine Finset.sum_congr rfl (fun j hj_mem => ?_)
      by_cases hj : 0 < j.1
      · by_cases hnj : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1
        · rw [dif_pos hj, dif_pos hnj, if_neg hJI, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i hi_mem => ?_)
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg hij, if_neg hij, dif_pos hj]
            by_cases hi : i.1 + 1 < m
            · rw [dif_pos hi, dif_pos hi]
              have hnot_eq :
                  ((⟨i.1 + 1, hi⟩ : Fin m) ∉ insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)) ↔
                  ((⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 ∧ i.1 + 2 ≠ j.1) := by
                rw [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
                constructor
                · rintro ⟨hne, hner⟩
                  refine ⟨fun himem => ?_, fun heq => hne (by ext; dsimp; omega)⟩
                  have hne_j : (⟨i.1 + 1, hi⟩ : Fin m) ≠ j := by
                    intro heq
                    have hieq : i = ⟨j.1 - 1, by omega⟩ := by
                      ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega
                    rw [hieq] at hi_mem
                    exact hnj hi_mem
                  exact hner hne_j himem
                · rintro ⟨hni, hne2⟩
                  refine ⟨fun heq => hne2 (by have := congrArg Fin.val heq; dsimp at this; omega),
                    fun _ himem => hni himem⟩
              by_cases hni : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1
              · by_cases hne2 : i.1 + 2 ≠ j.1
                · have hnot_ins : (⟨i.1 + 1, hi⟩ : Fin m) ∉
                      insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j) :=
                    hnot_eq.mpr ⟨hni, hne2⟩
                  have hset : (insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)).erase i =
                      insert (⟨j.1 - 1, by omega⟩ : Fin m) ((I.1.erase j).erase i) := by
                    rw [Finset.erase_insert_of_ne]
                    intro heq
                    rw [← heq] at hi_mem
                    exact hnj hi_mem
                  rw [hset]
                  by_cases hJeq : J.1 = insert (⟨i.1 + 1, hi⟩ : Fin m)
                      (insert (⟨j.1 - 1, by omega⟩ : Fin m) ((I.1.erase j).erase i))
                  · rw [if_pos ⟨hnot_ins, hJeq⟩, if_pos ⟨hnj, hni, hne2, hJeq⟩, mul_one]
                  · rw [if_neg (fun h => hJeq h.2), if_neg (fun h => hJeq h.2.2.2), mul_zero]
                · have hnot_ins : ¬ ((⟨i.1 + 1, hi⟩ : Fin m) ∉
                      insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)) := by
                    rw [hnot_eq]; exact fun h => hne2 h.2
                  rw [if_neg (fun h => hnot_ins h.1), if_neg (fun h => hne2 h.2.2.1), mul_zero]
              · have hnot_ins : ¬ ((⟨i.1 + 1, hi⟩ : Fin m) ∉
                    insert (⟨j.1 - 1, by omega⟩ : Fin m) (I.1.erase j)) := by
                  rw [hnot_eq]; exact fun h => hni h.1
                rw [if_neg (fun h => hnot_ins h.1), if_neg (fun h => hni h.2.1), mul_zero]
            · rw [dif_neg hi, dif_neg hi, mul_zero]
        · rw [dif_pos hj, dif_neg hnj]
          rw [Finset.sum_eq_zero]
          intro i _
          by_cases hij : i = j
          · rw [if_pos hij]
          · rw [if_neg hij, dif_pos hj]
            by_cases hi : i.1 + 1 < m
            · rw [dif_pos hi, if_neg (fun h => hnj h.1)]
            · rw [dif_neg hi]
      · rw [dif_neg hj]
        rw [Finset.sum_eq_zero]
        intro i _
        by_cases hij : i = j
        · rw [if_pos hij]
        · rw [if_neg hij, dif_neg hj]
    have hFE_off :
        (∑ i ∈ I.1,
          if hi : i.1 + 1 < m then
            if hni : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 then
              (if J = I then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0) +
              ∑ j ∈ I.1,
                if j = i then 0
                else if hj : 0 < j.1 then
                  if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i) ∧
                      J.1 = insert ⟨j.1 - 1, by omega⟩
                        ((insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)).erase j)
                  then ((j.1 * (m - j.1) : ℕ) : K) else 0
                else 0
            else 0
          else 0) =
        ∑ j ∈ I.1, ∑ i ∈ I.1,
          if i = j then 0
          else if hj : 0 < j.1 then
            if hi : i.1 + 1 < m then
              if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧
                 (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 ∧
                 i.1 + 2 ≠ j.1 ∧
                 J.1 = insert (⟨i.1 + 1, hi⟩ : Fin m)
                   (insert (⟨j.1 - 1, by omega⟩ : Fin m) ((I.1.erase j).erase i))
              then ((j.1 * (m - j.1) : ℕ) : K) else 0
            else 0
          else 0 := by
      have hFE_inner :
          (∑ i ∈ I.1,
            if hi : i.1 + 1 < m then
              if hni : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 then
                (if J = I then (((i.1 + 1) * (m - (i.1 + 1)) : ℕ) : K) else 0) +
                ∑ j ∈ I.1,
                  if j = i then 0
                  else if hj : 0 < j.1 then
                    if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i) ∧
                        J.1 = insert ⟨j.1 - 1, by omega⟩
                          ((insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)).erase j)
                    then ((j.1 * (m - j.1) : ℕ) : K) else 0
                  else 0
              else 0
            else 0) =
          ∑ i ∈ I.1, ∑ j ∈ I.1,
            if i = j then 0
            else if hj : 0 < j.1 then
              if hi : i.1 + 1 < m then
                if (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧
                   (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 ∧
                   i.1 + 2 ≠ j.1 ∧
                   J.1 = insert (⟨i.1 + 1, hi⟩ : Fin m)
                     (insert (⟨j.1 - 1, by omega⟩ : Fin m) ((I.1.erase j).erase i))
                then ((j.1 * (m - j.1) : ℕ) : K) else 0
              else 0
            else 0 := by
        refine Finset.sum_congr rfl (fun i hi_mem => ?_)
        by_cases hi : i.1 + 1 < m
        · by_cases hni : (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1
          · rw [dif_pos hi, dif_pos hni, if_neg hJI, zero_add]
            refine Finset.sum_congr rfl (fun j hj_mem => ?_)
            by_cases hij : i = j
            · subst hij; simp
            · have hji : j ≠ i := Ne.symm hij
              rw [if_neg hij, if_neg hji]
              by_cases hj : 0 < j.1
              · rw [dif_pos hj, dif_pos hj, dif_pos hi]
                have hnot_eq :
                    ((⟨j.1 - 1, by omega⟩ : Fin m) ∉ insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)) ↔
                    ((⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧ i.1 + 2 ≠ j.1) := by
                  rw [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
                  constructor
                  · rintro ⟨hne, hner⟩
                    refine ⟨fun hjmem => ?_, fun heq => hne (by ext; dsimp; omega)⟩
                    have hne_i : (⟨j.1 - 1, by omega⟩ : Fin m) ≠ i := by
                      intro heq
                      have hjeq : j = ⟨i.1 + 1, hi⟩ := by
                        ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega
                      rw [hjeq] at hj_mem
                      exact hni hj_mem
                    exact hner hne_i hjmem
                  · rintro ⟨hnj, hne2⟩
                    refine ⟨fun heq => hne2 (by have := congrArg Fin.val heq; dsimp at this; omega),
                      fun _ hjmem => hnj hjmem⟩
                by_cases hnj : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ I.1
                · by_cases hne2 : i.1 + 2 ≠ j.1
                  · have hnot_ins : (⟨j.1 - 1, by omega⟩ : Fin m) ∉
                        insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i) :=
                      hnot_eq.mpr ⟨hnj, hne2⟩
                    have hset1 : (insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)).erase j =
                        insert (⟨i.1 + 1, hi⟩ : Fin m) ((I.1.erase i).erase j) := by
                      rw [Finset.erase_insert_of_ne]
                      intro heq
                      rw [← heq] at hj_mem
                      exact hni hj_mem
                    have hset2 :
                        insert (⟨j.1 - 1, by omega⟩ : Fin m)
                          (insert (⟨i.1 + 1, hi⟩ : Fin m) ((I.1.erase i).erase j)) =
                        insert (⟨i.1 + 1, hi⟩ : Fin m)
                          (insert (⟨j.1 - 1, by omega⟩ : Fin m) ((I.1.erase j).erase i)) := by
                      have her : (I.1.erase i).erase j = (I.1.erase j).erase i := by
                        ext x; simp; tauto
                      rw [Finset.insert_comm, her]
                    rw [hset1, hset2]
                    by_cases hJeq : J.1 = insert (⟨i.1 + 1, hi⟩ : Fin m)
                        (insert (⟨j.1 - 1, by omega⟩ : Fin m) ((I.1.erase j).erase i))
                    · rw [if_pos ⟨hnot_ins, hJeq⟩, if_pos ⟨hnj, hni, hne2, hJeq⟩]
                    · rw [if_neg (fun h => hJeq h.2), if_neg (fun h => hJeq h.2.2.2)]
                  · have hnot_ins : ¬ ((⟨j.1 - 1, by omega⟩ : Fin m) ∉
                        insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)) := by
                      rw [hnot_eq]; exact fun h => hne2 h.2
                    rw [if_neg (fun h => hnot_ins h.1), if_neg (fun h => hne2 h.2.2.1)]
                · have hnot_ins : ¬ ((⟨j.1 - 1, by omega⟩ : Fin m) ∉
                      insert (⟨i.1 + 1, hi⟩ : Fin m) (I.1.erase i)) := by
                    rw [hnot_eq]; exact fun h => hnj h.1
                  rw [if_neg (fun h => hnot_ins h.1), if_neg (fun h => hnj h.1)]
              · rw [dif_neg hj, dif_neg hj]
          · rw [dif_pos hi, dif_neg hni]
            rw [Finset.sum_eq_zero]
            intro j _
            by_cases hij : i = j
            · rw [if_pos hij]
            · rw [if_neg hij]
              by_cases hj : 0 < j.1
              · rw [dif_pos hj, dif_pos hi, if_neg (fun h => hni h.2.1)]
              · rw [dif_neg hj]
        · rw [dif_neg hi]
          rw [Finset.sum_eq_zero]
          intro j _
          by_cases hij : i = j
          · rw [if_pos hij]
          · rw [if_neg hij]
            by_cases hj : 0 < j.1
            · rw [dif_pos hj, dif_neg hi]
            · rw [dif_neg hj]
      rw [hFE_inner, Finset.sum_comm]
    rw [hEF_off, hFE_off, sub_self, if_neg hJI]

end Part2Grassmann

end OMA.P_mo_395301

theorem OMA.solution : type_of% @OMA.S_mo_395301.main := by
  intro K _ _
  constructor
  · exact OMA.P_mo_395301.general_hard_lefschetz_sl2 K
  · intro m k hk
    let Φ := OMA.P_mo_395301.grassmannEquiv K m k hk
    let conjOp : Module.End K (MinusculeSpace K m k) →
        Module.End K (∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j) :=
      fun T => Φ.symm.toLinearMap ∘ₗ T ∘ₗ Φ.toLinearMap
    have hconj_mul : ∀ A B, conjOp (A * B) = conjOp A * conjOp B := by
      intro A B
      ext v j x
      simp [conjOp, Φ.apply_symm_apply]
    have hconj_sub : ∀ A B, conjOp (A - B) = conjOp A - conjOp B := by
      intro A B
      ext v j x
      simp [conjOp]
    have hconj_smul : ∀ (c : K) A, conjOp (c • A) = c • conjOp A := by
      intro c A
      ext v j x
      simp [conjOp]
    let L := conjOp (principalE K m k)
    let H_op := conjOp (principalH K m k)
    let F_op := conjOp (principalF K m k)
    have hHE : H_op * L - L * H_op = (2 : K) • L := by
      rw [← hconj_mul, ← hconj_mul, ← hconj_sub, ← hconj_smul,
        OMA.P_mo_395301.principalH_principalE]
    have hHF : H_op * F_op - F_op * H_op = (-2 : K) • F_op := by
      rw [← hconj_mul, ← hconj_mul, ← hconj_sub, ← hconj_smul,
        OMA.P_mo_395301.principalH_principalF]
    have hEF : L * F_op - F_op * L = H_op := by
      rw [← hconj_mul, ← hconj_mul, ← hconj_sub,
        OMA.P_mo_395301.principalE_principalF]
    let ρ_lef := OMA.P_mo_395301.mkSl2Rep L H_op F_op hHE hHF hEF
    let ρ_prin := OMA.P_mo_395301.mkSl2Rep (principalE K m k) (principalH K m k)
      (principalF K m k) (OMA.P_mo_395301.principalH_principalE K m k)
      (OMA.P_mo_395301.principalH_principalF K m k)
      (OMA.P_mo_395301.principalE_principalF K m k)
    have hL_deg : HasDegreePosTwo L := by
      intro j v i hi
      ext ⟨J, hJ⟩
      simp only [L, conjOp, LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.zero_apply]
      change (principalE K m k (Φ (Pi.single j v))) J = 0
      simp only [principalE, LinearMap.coe_mk, AddHom.coe_mk]
      apply Finset.sum_eq_zero
      intro I _
      by_cases hp : pieriMatrix K m k I J = 0
      · simp [hp]
      · have hdeg := (OMA.P_mo_395301.pieriMatrix_schubertDeg hp).1
        have hne : (⟨schubertDeg I, OMA.P_mo_395301.schubertDeg_lt hk I⟩ :
            Fin (2 * (k * (m - k)) + 1)) ≠ j := by
          intro heq
          have h1 : schubertDeg I = j.1 := congrArg Fin.val heq
          apply hi
          rw [← hJ, hdeg, h1]
        have hzero : Φ (Pi.single j v) I = 0 := by
          change (Pi.single j v) ⟨schubertDeg I, OMA.P_mo_395301.schubertDeg_lt hk I⟩ ⟨I, rfl⟩ = 0
          rw [Pi.single_eq_of_ne hne]
          rfl
        rw [hzero, mul_zero]
    have hF_deg : HasDegreeNegTwo F_op := by
      intro j v i hi
      ext ⟨J, hJ⟩
      simp only [F_op, conjOp, LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.zero_apply]
      change (principalF K m k (Φ (Pi.single j v))) J = 0
      simp only [principalF, LinearMap.coe_mk, AddHom.coe_mk]
      apply Finset.sum_eq_zero
      intro I _
      by_cases hp : principalFMatrix K m k I J = 0
      · simp [hp]
      · have hdeg := (OMA.P_mo_395301.principalFMatrix_schubertDeg hp).1
        have hne : (⟨schubertDeg I, OMA.P_mo_395301.schubertDeg_lt hk I⟩ :
            Fin (2 * (k * (m - k)) + 1)) ≠ j := by
          intro heq
          have h1 : schubertDeg I = j.1 := congrArg Fin.val heq
          apply hi
          rw [← hJ, hdeg, h1]
        have hzero : Φ (Pi.single j v) I = 0 := by
          change (Pi.single j v) ⟨schubertDeg I, OMA.P_mo_395301.schubertDeg_lt hk I⟩ ⟨I, rfl⟩ = 0
          rw [Pi.single_eq_of_ne hne]
          rfl
        rw [hzero, mul_zero]
    have hHop_eq : H_op = gradingOp K (k * (m - k)) (GrassmannCohomDeg K m k) := by
      apply LinearMap.ext
      intro v
      funext j ⟨I, hI⟩
      rcases j with ⟨jval, hj⟩
      change schubertDeg I = jval at hI
      subst hI
      simp only [H_op, conjOp, LinearMap.comp_apply, LinearEquiv.coe_coe, gradingOp]
      change (principalH K m k (Φ v)) I =
        (((schubertDeg I : ℤ) - ((k * (m - k) : ℕ) : ℤ) : ℤ) : K) • v ⟨schubertDeg I, hj⟩ ⟨I, rfl⟩
      simp only [principalH, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      rw [OMA.P_mo_395301.schubertDeg_sub_eq_principalHWeight hk I]
      rfl
    have hL_hl : IsHardLefschetz L :=
      OMA.P_mo_395301.hardLefschetz_of_sl2Rep hL_deg hF_deg (hHop_eq ▸ hEF)
    refine ⟨L, ρ_lef, ρ_prin, Φ, hL_deg, hL_hl,
      OMA.P_mo_395301.mkSl2Rep_apply_E _ _ _ _ _ _, ?_, ?_,
      OMA.P_mo_395301.mkSl2Rep_apply_E _ _ _ _ _ _,
      OMA.P_mo_395301.mkSl2Rep_apply_H _ _ _ _ _ _,
      OMA.P_mo_395301.mkSl2Rep_apply_F _ _ _ _ _ _, ?_⟩
    · rw [OMA.P_mo_395301.mkSl2Rep_apply_H, hHop_eq]
    · rw [OMA.P_mo_395301.mkSl2Rep_apply_F]
      exact hF_deg
    · intro x v
      change Φ ((x.1 0 0 • H_op + x.1 0 1 • L + x.1 1 0 • F_op) v) =
        (x.1 0 0 • principalH K m k + x.1 0 1 • principalE K m k + x.1 1 0 • principalF K m k) (Φ v)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        H_op, L, F_op, conjOp, LinearMap.comp_apply, LinearEquiv.coe_coe, Φ.apply_symm_apply]
