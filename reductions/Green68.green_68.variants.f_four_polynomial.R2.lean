import FormalConjectures.GreensOpenProblems.«68»
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Reduction to caps of full affine span

A quotient by a line direction gives a quadratic bound for caps of proper affine span.
-/

-- Credit: @bigdegenenergy
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2

open Green68

/-- The hyperplane case, expressed using the properness of the affine span. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    MeetsLinesInAtMost 2 A → affineSpan (ZMod p) (A : Set (Fin 4 → ZMod p)) ≠ ⊤ →
    A.card ≤ 2 * p ^ 2

/-- Only the full-affine-span case requires an asymptotic estimate. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime]
    (A : Finset (Fin 4 → ZMod p)), MeetsLinesInAtMost 2 A →
    affineSpan (ZMod p) (A : Set (Fin 4 → ZMod p)) = ⊤ →
    (A.card : ℝ) ≤ C * (p : ℝ) ^ (2 + ε)

/-- Quotient the translated span by a one-dimensional direction. The fibers are
parallel affine lines, and the quotient has dimension at most two. -/
theorem hyperplane_bound : H1 := by
  classical
  intro p hp A hcap hproper
  have hp1 : 1 ≤ p := hp.out.one_le
  have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp1
  by_cases hsmall : A.card ≤ 1
  · omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  let S := affineSpan (ZMod p) (A : Set (Fin 4 → ZMod p))
  let W := S.direction
  have hmem (x) (hx : x ∈ A) : x ∈ S := subset_affineSpan (ZMod p) _ hx
  have hW : W ≠ ⊤ := fun h => hproper
    ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨a, hmem a ha⟩).mp h)
  have hdim : Module.finrank (ZMod p) W < 4 := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
    simpa [finrank_top, Module.finrank_pi] using h
  let u (x) (hx : x ∈ A) : W :=
    ⟨x - a, AffineSubspace.vsub_mem_direction (hmem x hx) (hmem a ha)⟩
  obtain ⟨v, hv⟩ : ∃ v : W, v ≠ 0 := by
    by_contra! hz
    apply hsmall
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx0 : x - a = 0 := congrArg Subtype.val (hz (u x hx))
    have hy0 : y - a = 0 := congrArg Subtype.val (hz (u y hy))
    exact (sub_eq_zero.mp hx0).trans (sub_eq_zero.mp hy0).symm
  let L : Submodule (ZMod p) W := Submodule.span (ZMod p) {v}
  letI : Fintype (W ⧸ L) := Fintype.ofFinite _
  have hL : Module.finrank (ZMod p) L = 1 := finrank_span_singleton hv
  have hQ : Module.finrank (ZMod p) (W ⧸ L) ≤ 2 := by
    have h := L.finrank_quotient_add_finrank
    omega
  let f (x : Fin 4 → ZMod p) : W ⧸ L := if hx : x ∈ A then L.mkQ (u x hx) else 0
  have hf (x) (hx : x ∈ A) : f x = L.mkQ (u x hx) := dif_pos hx
  have hfiber (b : W ⧸ L) : (A.filter fun x => f x = b).card ≤ 2 := by
    by_contra! h
    obtain ⟨T, hT, h3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (A.filter fun x => f x = b).card by omega)
    have hTA : T ⊆ A := fun x hx => (Finset.mem_filter.mp (hT hx)).1
    apply hcap T hTA h3
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    apply (collinear_iff_exists_forall_eq_smul_vadd _).2
    refine ⟨y, (v : Fin 4 → ZMod p), ?_⟩
    intro x hx
    have hb : f x = f y := (Finset.mem_filter.mp (hT hx)).2.trans
      (Finset.mem_filter.mp (hT hy)).2.symm
    rw [hf x (hTA hx), hf y (hTA hy), Submodule.mkQ_apply, Submodule.mkQ_apply] at hb
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq L).mp hb)
    refine ⟨c, ?_⟩
    have he : c • (v : Fin 4 → ZMod p) = (x - a) - (y - a) := congrArg Subtype.val hc
    change x = c • (v : Fin 4 → ZMod p) + y
    rw [he]
    abel
  calc
    A.card ≤ 2 * (A.image f).card := Finset.card_le_mul_card_image A 2 (fun b _ => hfiber b)
    _ ≤ 2 * Fintype.card (W ⧸ L) := Nat.mul_le_mul_left _ (Finset.card_le_univ _)
    _ ≤ 2 * p ^ 2 := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
      exact Nat.mul_le_mul_left _ (pow_le_pow_right' hp1 hQ)

/-- Apply the relevant bound to a cap attaining the supremum. -/
theorem main : H1 → H2 → type_of% @Green68.green_68.variants.f_four_polynomial := by
  intro h1 h2 ε hε
  obtain ⟨C, hC⟩ := h2 ε hε
  refine ⟨max 2 C, ?_⟩
  intro p hp
  let sizes : Set ℕ := {k | ∃ A : Finset (Fin 4 → ZMod p), A.card = k ∧ MeetsLinesInAtMost 2 A}
  have hne : sizes.Nonempty := ⟨0, ∅, rfl, meetsLinesInAtMost_of_card_le (by simp)⟩
  have hbd : BddAbove sizes := by
    refine ⟨Fintype.card (Fin 4 → ZMod p), ?_⟩
    rintro k ⟨A, rfl, _⟩
    exact Finset.card_le_univ A
  obtain ⟨A, hA, hcap⟩ := Nat.sSup_mem hne hbd
  change ((sSup sizes : ℕ) : ℝ) ≤ _
  rw [← hA]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hnonneg : 0 ≤ (p : ℝ) ^ (2 + ε) := Real.rpow_nonneg (by positivity) _
  by_cases hs : affineSpan (ZMod p) (A : Set (Fin 4 → ZMod p)) = ⊤
  · exact (hC p A hcap hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg)
  · have hcard : (A.card : ℝ) ≤ 2 * (p : ℝ) ^ (2 : ℕ) := by
      exact_mod_cast h1 p A hcap hs
    have hpw : (p : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ (2 + ε) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hp1
      simpa using hε.le
    exact hcard.trans ((mul_le_mul_of_nonneg_left hpw (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg))

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2
