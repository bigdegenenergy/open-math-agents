import OMAStatements.S_mo_486107
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.DFinsupp.Module
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic

open OMA.S_mo_486107

namespace OMA.P_mo_486107

section PolySum

/-- Every univariate rational polynomial is a forward difference of another polynomial. -/
lemma exists_poly_fwd_diff (p : Polynomial ℚ) :
    ∃ q : Polynomial ℚ, q.comp (Polynomial.X + 1) - q = p := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases hp : p = 0
    · refine ⟨0, by simp [hp]⟩
    · set c : ℚ := p.leadingCoeff
      set q₁ : Polynomial ℚ := Polynomial.C (c / ((d : ℚ) + 1)) * Polynomial.X ^ (d + 1)
      have hd1_ne : ((d : ℚ) + 1) ≠ 0 := by positivity
      have hdiff : q₁.comp (Polynomial.X + 1) - q₁ =
          Polynomial.C (c / ((d : ℚ) + 1)) *
            ((Polynomial.X + 1) ^ (d + 1) - Polynomial.X ^ (d + 1)) := by
        simp [q₁, mul_sub]
      have hbinom : (Polynomial.X + 1 : Polynomial ℚ) ^ (d + 1) - Polynomial.X ^ (d + 1) =
          ∑ k ∈ Finset.range (d + 1),
            Polynomial.C ((Nat.choose (d + 1) k : ℚ)) * Polynomial.X ^ k := by
        rw [add_pow, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, Polynomial.C_eq_natCast]
      have hcoeff_d : (q₁.comp (Polynomial.X + 1) - q₁).coeff d = c := by
        rw [hdiff, hbinom, Finset.mul_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single d]
        · simp only [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, ite_true, mul_one]
          rw [Nat.choose_succ_self_right]
          push_cast
          field_simp [hd1_ne]
        · intro k _ hkd
          simp only [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, if_neg hkd.symm, mul_zero]
        · intro h
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
      have hcoeff_gt : ∀ n, d < n → (q₁.comp (Polynomial.X + 1) - q₁).coeff n = 0 := by
        intro n hn
        rw [hdiff, hbinom, Finset.mul_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkn : k ≠ n := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_of_lt hn))
        simp only [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, if_neg hkn.symm, mul_zero]
      set r : Polynomial ℚ := p - (q₁.comp (Polynomial.X + 1) - q₁)
      by_cases hr : r = 0
      · refine ⟨q₁, ?_⟩
        exact sub_eq_zero.mp hr |>.symm
      · have hr_deg : r.natDegree < d := by
          rw [Polynomial.natDegree_lt_iff_degree_lt hr]
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro n hn
          rw [Polynomial.coeff_sub]
          rcases eq_or_lt_of_le hn with rfl | hlt
          · rw [hcoeff_d, ← hd, Polynomial.coeff_natDegree, sub_self]
          · rw [hcoeff_gt n hlt, sub_zero]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (hd ▸ hlt)
        obtain ⟨q₂, hq₂⟩ := ih r.natDegree hr_deg r rfl
        refine ⟨q₁ + q₂, ?_⟩
        rw [Polynomial.add_comp]
        calc
          q₁.comp (Polynomial.X + 1) + q₂.comp (Polynomial.X + 1) - (q₁ + q₂)
              = (q₁.comp (Polynomial.X + 1) - q₁) + (q₂.comp (Polynomial.X + 1) - q₂) := by ring
          _ = (q₁.comp (Polynomial.X + 1) - q₁) + r := by rw [hq₂]
          _ = p := by simp [r]

lemma sum_Ico_eval_eq_poly (d N₀ : ℕ) :
    ∃ q : Polynomial ℚ, ∀ m : ℕ, N₀ ≤ m →
      q.eval (m : ℚ) = ∑ t ∈ Finset.Ico N₀ m, (t : ℚ) ^ d := by
  obtain ⟨q, hq⟩ := exists_poly_fwd_diff (Polynomial.X ^ d)
  refine ⟨q - Polynomial.C (q.eval (N₀ : ℚ)), fun m hm => ?_⟩
  have hstep : ∀ t : ℕ, q.eval ((t + 1 : ℕ) : ℚ) - q.eval (t : ℚ) = (t : ℚ) ^ d := by
    intro t
    have := congr_arg (Polynomial.eval (t : ℚ)) hq
    simpa [Polynomial.eval_comp, Nat.cast_add, Nat.cast_one] using this
  have hsum : ∀ k : ℕ, q.eval ((N₀ + k : ℕ) : ℚ) - q.eval (N₀ : ℚ) =
      ∑ t ∈ Finset.Ico N₀ (N₀ + k), (t : ℚ) ^ d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right N₀ k), ← ih, ← hstep (N₀ + k)]
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa using hsum k

lemma eval_aeval_X {ι : Type} [DecidableEq ι] (k : ι) (u : ι → ℕ) (q : Polynomial ℚ) :
    MvPolynomial.eval (fun i => (u i : ℚ))
      (Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℚ) q) = q.eval (u k : ℚ) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, Polynomial.eval_add, hp₁, hp₂]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

/-- Summation of a multivariate rational polynomial along one coordinate is a polynomial. -/
lemma exists_mvpoly_sum_Ico {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ι) (N₀ : ℕ) (Q : MvPolynomial ι ℚ) :
    ∃ S : MvPolynomial ι ℚ, ∀ u : ι → ℕ, N₀ ≤ u k →
      MvPolynomial.eval (fun i => (u i : ℚ)) S =
        ∑ t ∈ Finset.Ico N₀ (u k),
          MvPolynomial.eval (fun i => ((Function.update u k t) i : ℚ)) Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial s c =>
    obtain ⟨q, hq⟩ := sum_Ico_eval_eq_poly (s k) N₀
    let rest : MvPolynomial ι ℚ :=
      MvPolynomial.C c * ∏ i ∈ Finset.univ.erase k, MvPolynomial.X i ^ (s i)
    refine ⟨rest * Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℚ) q, fun u hu => ?_⟩
    rw [map_mul, eval_aeval_X, hq (u k) hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [rest, map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_monomial]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hprod : ∏ i ∈ Finset.univ.erase k, ((Function.update u k t i : ℕ) : ℚ) ^ s i =
        ∏ i ∈ Finset.univ.erase k, (u i : ℚ) ^ s i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod, Function.update_self]
    ring
  | add p₁ p₂ hp₁ hp₂ =>
    obtain ⟨S₁, hS₁⟩ := hp₁
    obtain ⟨S₂, hS₂⟩ := hp₂
    refine ⟨S₁ + S₂, fun u hu => ?_⟩
    simp [map_add, hS₁ u hu, hS₂ u hu, Finset.sum_add_distrib]

end PolySum

section ArtinianQuotient

lemma isArtinianRing_quotient_of_radical_eq_maximalIdeal
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (hI : I.radical = IsLocalRing.maximalIdeal A) :
    IsArtinianRing (A ⧸ I) := by
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have : (⊤ : Ideal A) = IsLocalRing.maximalIdeal A := by
      rw [← hI, htop, Ideal.radical_top]
    exact IsLocalRing.maximalIdeal.isMaximal A |>.ne_top this.symm
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  haveI : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
  have hm_fg : (IsLocalRing.maximalIdeal A).FG := IsNoetherian.noetherian _
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI.symm.le hm_fg
  refine ⟨k, ?_⟩
  rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective]
  rw [← Ideal.map_pow, Ideal.zero_eq_bot, eq_bot_iff, Ideal.map_le_iff_le_comap]
  intro x hx
  simp only [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  exact hk hx

end ArtinianQuotient

section GradedHilbert

/-- Multidegree of a monomial `d : σ →₀ ℕ` under variable coloring `col : σ → ι`. -/
def mdeg {ι σ : Type} [Fintype σ] [DecidableEq ι] (col : σ → ι) (d : σ →₀ ℕ) : ι → ℕ :=
  fun i => ∑ s : σ, if col s = i then d s else 0

@[simp]
lemma mdeg_zero {ι σ : Type} [Fintype σ] [DecidableEq ι] (col : σ → ι) :
    mdeg col 0 = 0 := by
  ext i
  simp [mdeg]

lemma mdeg_add {ι σ : Type} [Fintype σ] [DecidableEq ι] (col : σ → ι) (d₁ d₂ : σ →₀ ℕ) :
    mdeg col (d₁ + d₂) = mdeg col d₁ + mdeg col d₂ := by
  ext i
  simp only [mdeg, Finsupp.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

lemma mdeg_single {ι σ : Type} [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (col : σ → ι) (s : σ) (n : ℕ) :
    mdeg col (Finsupp.single s n) = Pi.single (col s) n := by
  ext i
  simp only [mdeg, Finsupp.single_apply]
  rw [Finset.sum_eq_single s]
  · by_cases h : col s = i
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne (Ne.symm h)]
  · intro t _ hts
    simp [hts.symm]
  · intro h
    exact absurd (Finset.mem_univ s) h

lemma le_mdeg_col {ι σ : Type} [Fintype σ] [DecidableEq ι]
    (col : σ → ι) (d : σ →₀ ℕ) (s : σ) :
    d s ≤ mdeg col d (col s) := by
  unfold mdeg
  calc
    d s = (if col s = col s then d s else 0) := by simp
    _ ≤ ∑ t : σ, if col t = col s then d t else 0 :=
      Finset.single_le_sum (f := fun t => if col t = col s then d t else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

/-- A finitely generated `ℕ^ι`-graded module over `MvPolynomial σ B` with variable degrees `col`. -/
structure GradedMod (B : Type*) [CommRing B]
    {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (col : σ → ι) (M : Type*) [AddCommGroup M]
    [Module (MvPolynomial σ B) M] [Module B M] [IsScalarTower B (MvPolynomial σ B) M] where
  piece : (ι → ℕ) → Submodule B M
  decomp : M →ₗ[B] ((ι → ℕ) →₀ M)
  decomp_mem : ∀ x u, decomp x u ∈ piece u
  decomp_of_mem : ∀ u x, x ∈ piece u → decomp x = Finsupp.single u x
  sum_decomp : ∀ x, (decomp x).sum (fun _ y => y) = x
  X_smul_mem : ∀ s u x, x ∈ piece u →
    (MvPolynomial.X s : MvPolynomial σ B) • x ∈ piece (u + Pi.single (col s) 1)
  finite : Module.Finite (MvPolynomial σ B) M

variable {B : Type*} [CommRing B]
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable {col : σ → ι} {M : Type*} [AddCommGroup M]
variable [Module (MvPolynomial σ B) M] [Module B M] [IsScalarTower B (MvPolynomial σ B) M]

lemma GradedMod.decomp_apply_of_mem (G : GradedMod B col M) {u v : ι → ℕ} {x : M}
    (hx : x ∈ G.piece u) :
    G.decomp x v = if u = v then x else 0 := by
  rw [G.decomp_of_mem u x hx, Finsupp.single_apply]

lemma GradedMod.monomial_smul_mem (G : GradedMod B col M) (d : σ →₀ ℕ) (b : B)
    {u : ι → ℕ} {x : M} (hx : x ∈ G.piece u) :
    (MvPolynomial.monomial d b : MvPolynomial σ B) • x ∈ G.piece (u + mdeg col d) := by
  have hC : (MvPolynomial.monomial d b : MvPolynomial σ B) =
      MvPolynomial.C b * MvPolynomial.monomial d 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hC, mul_smul, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  apply Submodule.smul_mem
  clear hC
  induction d using Finsupp.induction generalizing u x with
  | zero =>
    simpa [mdeg_zero] using hx
  | single_add s n d _ _ ih =>
    have hm : (MvPolynomial.monomial (Finsupp.single s n + d) (1 : B) : MvPolynomial σ B) =
        (MvPolynomial.X s) ^ n * MvPolynomial.monomial d 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    rw [hm, mul_smul, mdeg_add, mdeg_single, ← add_assoc]
    have h1 := ih hx
    suffices ∀ m (w : ι → ℕ) (y : M), y ∈ G.piece w →
        ((MvPolynomial.X s : MvPolynomial σ B) ^ m) • y ∈ G.piece (w + Pi.single (col s) m) by
      convert this n (u + mdeg col d) _ h1 using 2
      abel
    intro m
    induction m with
    | zero =>
      intro w y hy
      simpa using hy
    | succ m ihm =>
      intro w y hy
      rw [pow_succ', mul_smul]
      have hstep := G.X_smul_mem s (w + Pi.single (col s) m) _ (ihm w y hy)
      convert hstep using 2
      ext i
      by_cases hi : i = col s
      · subst hi; simp [Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne hi]

lemma GradedMod.decomp_X_smul_add (G : GradedMod B col M) (s : σ) (x : M) (u : ι → ℕ) :
    G.decomp ((MvPolynomial.X s : MvPolynomial σ B) • x) (u + Pi.single (col s) 1) =
      (MvPolynomial.X s : MvPolynomial σ B) • G.decomp x u := by
  have hx : x = (G.decomp x).sum (fun _ y => y) := (G.sum_decomp x).symm
  conv_lhs => rw [hx, Finsupp.sum, Finset.smul_sum, map_sum, Finsupp.finset_sum_apply]
  have hterm : ∀ v : ι → ℕ,
      G.decomp ((MvPolynomial.X s : MvPolynomial σ B) • G.decomp x v) (u + Pi.single (col s) 1) =
        if v = u then (MvPolynomial.X s : MvPolynomial σ B) • G.decomp x v else 0 := by
    intro v
    rw [G.decomp_apply_of_mem (G.X_smul_mem s v _ (G.decomp_mem x v))]
    have heq : (v + Pi.single (col s) 1 = u + Pi.single (col s) 1) ↔ v = u :=
      add_left_inj (Pi.single (col s) 1)
    simp [heq]
  simp_rw [hterm]
  by_cases hu : u ∈ (G.decomp x).support
  · rw [Finset.sum_ite_eq' _ u, if_pos hu]
  · rw [Finset.sum_ite_eq' _ u, if_neg hu]
    simp [Finsupp.notMem_support_iff.mp hu]

lemma GradedMod.decomp_X_smul_zero (G : GradedMod B col M) (s : σ) (x : M) (v : ι → ℕ)
    (hv : v (col s) = 0) :
    G.decomp ((MvPolynomial.X s : MvPolynomial σ B) • x) v = 0 := by
  have hx : x = (G.decomp x).sum (fun _ y => y) := (G.sum_decomp x).symm
  conv_lhs => rw [hx, Finsupp.sum, Finset.smul_sum, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [G.decomp_apply_of_mem (G.X_smul_mem s u _ (G.decomp_mem x u))]
  split_ifs with h
  · exfalso
    have := congr_fun h (col s)
    simp [hv] at this
  · rfl

lemma GradedMod.decomp_monomial_smul (G : GradedMod B col M) (d : σ →₀ ℕ) (b : B)
    (h : M) (u₀ u : ι → ℕ) (hh : h ∈ G.piece u₀) :
    G.decomp ((MvPolynomial.monomial d b : MvPolynomial σ B) • h) u =
      if u₀ + mdeg col d = u then (MvPolynomial.monomial d b : MvPolynomial σ B) • h else 0 :=
  G.decomp_apply_of_mem (G.monomial_smul_mem d b hh)

/-- Finite set of exponent vectors `d : σ →₀ ℕ` bounded coordinatewise by `bound : σ → ℕ`. -/
noncomputable def boundedFinsupps {σ : Type} [Fintype σ] [DecidableEq σ] (bound : σ → ℕ) :
    Finset (σ →₀ ℕ) :=
  (Finset.univ : Finset (∀ s : σ, Fin (bound s + 1))).image
    (fun f => Finsupp.equivFunOnFinite.symm (fun s => (f s : ℕ)))

lemma mem_boundedFinsupps {σ : Type} [Fintype σ] [DecidableEq σ] (bound : σ → ℕ) (d : σ →₀ ℕ)
    (hd : ∀ s, d s ≤ bound s) : d ∈ boundedFinsupps bound := by
  unfold boundedFinsupps
  rw [Finset.mem_image]
  refine ⟨fun s => ⟨d s, Nat.lt_succ_of_le (hd s)⟩, Finset.mem_univ _, ?_⟩
  ext s
  simp

/-- Every homogeneous piece of a `GradedMod` is a finitely generated `B`-module. -/
lemma GradedMod.piece_finite (G : GradedMod B col M) (u : ι → ℕ) :
    Module.Finite B (G.piece u) := by
  classical
  haveI := G.finite
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := MvPolynomial σ B) (M := M)
  let H : Finset ((ι → ℕ) × M) :=
    S.biUnion fun g => (G.decomp g).support.image fun d => (d, G.decomp g d)
  let D : Finset (σ →₀ ℕ) := boundedFinsupps (fun s => u (col s))
  let gens : Finset M :=
    (H ×ˢ D).image fun p => G.decomp ((MvPolynomial.monomial p.2 (1 : B)) • p.1.2) u
  have hgens_mem : ∀ x ∈ gens, x ∈ G.piece u := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact G.decomp_mem _ u
  have hle : G.piece u ≤ Submodule.span B (gens : Set M) := by
    intro y hy
    have hy_top : y ∈ (⊤ : Submodule (MvPolynomial σ B) M) := trivial
    rw [← hS, Submodule.mem_span_finset] at hy_top
    obtain ⟨c, _, hc⟩ := hy_top
    have hy_decomp : y = G.decomp y u := by
      rw [G.decomp_apply_of_mem hy, if_pos rfl]
    rw [hy_decomp, ← hc, map_sum, Finsupp.finset_sum_apply]
    refine Submodule.sum_mem _ fun g hg => ?_
    have hsum_g : ∑ d₀ ∈ (G.decomp g).support, G.decomp g d₀ = g := G.sum_decomp g
    have hcg_sum : c g • g = ∑ d₀ ∈ (G.decomp g).support, c g • G.decomp g d₀ := by
      rw [← Finset.smul_sum, hsum_g]
    rw [hcg_sum, map_sum, Finsupp.finsetSum_apply]
    refine Submodule.sum_mem _ fun d₀ hd₀ => ?_
    have hp_sum : c g = ∑ e ∈ (c g).support, MvPolynomial.monomial e ((c g).coeff e) :=
      MvPolynomial.as_sum (c g)
    rw [hp_sum, Finset.sum_smul, map_sum, Finsupp.finsetSum_apply]
    refine Submodule.sum_mem _ fun e _ => ?_
    have h1 : (MvPolynomial.monomial e ((c g).coeff e) : MvPolynomial σ B) • G.decomp g d₀ =
        ((c g).coeff e) • ((MvPolynomial.monomial e (1 : B) : MvPolynomial σ B) • G.decomp g d₀) := by
      conv_lhs =>
        rw [← mul_one ((c g).coeff e), ← MvPolynomial.C_mul_monomial, mul_smul,
          ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    rw [h1, LinearMap.map_smul, Finsupp.smul_apply]
    by_cases hdeg : d₀ + mdeg col e = u
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨((d₀, G.decomp g d₀), e), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨d₀, hd₀, rfl⟩⟩
      · apply mem_boundedFinsupps
        intro s
        have hle1 : e s ≤ mdeg col e (col s) := le_mdeg_col col e s
        have hle2 : mdeg col e (col s) ≤ (d₀ + mdeg col e) (col s) := Nat.le_add_left _ _
        rw [hdeg] at hle2
        exact hle1.trans hle2
    · rw [G.decomp_monomial_smul e 1 (G.decomp g d₀) d₀ u (G.decomp_mem g d₀), if_neg hdeg,
        smul_zero]
      exact Submodule.zero_mem _
  rw [Module.Finite.iff_fg]
  exact ⟨gens, le_antisymm (Submodule.span_le.mpr hgens_mem) hle⟩

lemma GradedMod.length_ne_top [IsArtinianRing B] [IsNoetherianRing B]
    (G : GradedMod B col M) (u : ι → ℕ) :
    Module.length B (G.piece u) ≠ ⊤ := by
  haveI := G.piece_finite u
  exact Module.length_ne_top

lemma compHom_smul {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module S M]
    (f : R →+* S) (r : R) (x : M) :
    letI := Module.compHom M f
    r • x = f r • x := rfl

/-- Helper: a module over `MvPolynomial σ B` annihilated by `X s₀` is finite over
`MvPolynomial {s // s ≠ s₀} B`. -/
lemma finite_of_annihilated_X
    {N : Type*} [AddCommGroup N] [Module (MvPolynomial σ B) N] [Module B N]
    [IsScalarTower B (MvPolynomial σ B) N] [Module.Finite (MvPolynomial σ B) N]
    (s₀ : σ) (hann : ∀ y : N, (MvPolynomial.X s₀ : MvPolynomial σ B) • y = 0) :
    letI : Module (MvPolynomial {s : σ // s ≠ s₀} B) N :=
      Module.compHom N (MvPolynomial.rename Subtype.val).toRingHom
    Module.Finite (MvPolynomial {s : σ // s ≠ s₀} B) N := by
  letI : Module (MvPolynomial {s : σ // s ≠ s₀} B) N :=
    Module.compHom N (MvPolynomial.rename Subtype.val).toRingHom
  let kill : MvPolynomial σ B →ₐ[B] MvPolynomial {s : σ // s ≠ s₀} B :=
    MvPolynomial.aeval fun s => if h : s = s₀ then 0 else MvPolynomial.X ⟨s, h⟩
  have hkill_smul : ∀ (p : MvPolynomial σ B) (y : N),
      p • y = (MvPolynomial.rename Subtype.val (kill p)) • y := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C b =>
      intro y
      simp [kill]
    | add p q hp hq =>
      intro y
      simp [add_smul, hp, hq]
    | mul_X p s hp =>
      intro y
      rw [mul_smul, map_mul, map_mul, mul_smul]
      by_cases hs : s = s₀
      · subst hs
        simp [kill, hann]
      · simp only [kill, MvPolynomial.aeval_X, dif_neg hs, MvPolynomial.rename_X]
        exact hp _
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := MvPolynomial σ B) (M := N)
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ Submodule.span (MvPolynomial σ B) (S : Set N) := by rw [hS]; trivial
  rw [Submodule.mem_span_finset] at hy ⊢
  obtain ⟨f, hf_supp, hf⟩ := hy
  refine ⟨fun z => kill (f z), ?_, ?_⟩
  · intro z hz
    apply hf_supp
    intro h0
    apply hz
    simp [h0]
  · rw [← hf]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (hkill_smul (f z) z).symm

/-- Extend a multi-index on `{i // i ≠ k}` to `ι` by inserting `val` at `k`. -/
def extendIdx {ι : Type} [DecidableEq ι] (k : ι) (val : ℕ) (v : {i : ι // i ≠ k} → ℕ) : ι → ℕ :=
  fun i => if h : i = k then val else v ⟨i, h⟩

@[simp]
lemma extendIdx_self {ι : Type} [DecidableEq ι] (k : ι) (val : ℕ) (v : {i : ι // i ≠ k} → ℕ) :
    extendIdx k val v k = val := by
  simp [extendIdx]

@[simp]
lemma extendIdx_ne {ι : Type} [DecidableEq ι] (k : ι) (val : ℕ) (v : {i : ι // i ≠ k} → ℕ)
    {i : ι} (hi : i ≠ k) :
    extendIdx k val v i = v ⟨i, hi⟩ := by
  simp [extendIdx, hi]

lemma extendIdx_injective {ι : Type} [DecidableEq ι] (k : ι) (val : ℕ) :
    Function.Injective (extendIdx k val) := by
  intro v₁ v₂ h
  ext ⟨i, hi⟩
  have := congr_fun h i
  simpa [extendIdx, hi] using this

lemma extendIdx_add_single {ι : Type} [DecidableEq ι] (k : ι) (val : ℕ)
    (v : {i : ι // i ≠ k} → ℕ) (j : {i : ι // i ≠ k}) :
    extendIdx k val (v + Pi.single j 1) = extendIdx k val v + Pi.single j.1 1 := by
  ext i
  by_cases hik : i = k
  · subst hik
    simp [extendIdx, Pi.single_eq_of_ne j.2.symm]
  · by_cases hij : i = j.1
    · subst hij
      simp [extendIdx, hik, Pi.single_eq_same]
    · have hne : (⟨i, hik⟩ : {i : ι // i ≠ k}) ≠ j := fun h => hij (congr_arg Subtype.val h)
      simp [extendIdx, hik, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hne]

lemma extendIdx_restrict {ι : Type} [DecidableEq ι] (k : ι) (val : ℕ) (u : ι → ℕ) :
    extendIdx k val (fun i : {i : ι // i ≠ k} => u i.1) = Function.update u k val := by
  ext i
  by_cases hik : i = k
  · subst hik; simp [extendIdx]
  · simp [extendIdx, hik]

/-- Main induction: Hilbert polynomial theorem for finitely generated multigraded modules
over `MvPolynomial σ B` where `B` is Artinian and Noetherian. -/
theorem exists_hilbert_poly [IsArtinianRing B] [IsNoetherianRing B] (m : ℕ) :
    ∀ {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      (col : σ → ι) (_ : Fintype.card σ ≤ m)
      {M : Type*} [AddCommGroup M] [Module (MvPolynomial σ B) M]
      [Module B M] [IsScalarTower B (MvPolynomial σ B) M]
      (G : GradedMod B col M),
    ∃ (P : MvPolynomial ι ℚ) (N : ℕ),
      ∀ u : ι → ℕ, (∀ i : ι, N ≤ u i) →
        ((Module.length B (G.piece u)).toNat : ℚ) =
          MvPolynomial.eval (fun i => (u i : ℚ)) P := by
  classical
  induction m with
  | zero =>
    intro ι σ _ _ _ _ col hcard M _ _ _ _ G
    haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard)
    by_cases hι : IsEmpty ι
    · let u₀ : ι → ℕ := isEmptyElim
      refine ⟨MvPolynomial.C ((Module.length B (G.piece u₀)).toNat : ℚ), 0, fun u _ => ?_⟩
      have hu : u = u₀ := by ext i; exact hι.elim i
      subst hu
      simp
    · rw [not_isEmpty_iff] at hι
      let i₀ : ι := Classical.arbitrary ι
      haveI := G.finite
      obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := MvPolynomial σ B) (M := M)
      let D : Finset (ι → ℕ) := S.biUnion fun g => (G.decomp g).support
      let N : ℕ := 1 + D.sup (fun d => d i₀)
      refine ⟨0, N, fun u hu => ?_⟩
      have hsub : Subsingleton (G.piece u) := by
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
        suffices ∀ z ∈ G.piece u, z = 0 by
          exact Subtype.ext ((this x hx).trans (this y hy).symm)
        intro z hz
        have hz_top : z ∈ (⊤ : Submodule (MvPolynomial σ B) M) := trivial
        rw [← hS, Submodule.mem_span_finset] at hz_top
        obtain ⟨c, _, hc⟩ := hz_top
        have hz_d : z = G.decomp z u := by rw [G.decomp_apply_of_mem hz, if_pos rfl]
        rw [hz_d, ← hc, map_sum, Finsupp.finset_sum_apply]
        refine Finset.sum_eq_zero fun g hg => ?_
        have hsum_g : ∑ d ∈ (G.decomp g).support, G.decomp g d = g := G.sum_decomp g
        have hcg_sum : c g • g = ∑ d ∈ (G.decomp g).support, c g • G.decomp g d := by
          rw [← Finset.smul_sum, hsum_g]
        rw [hcg_sum, map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hcg : c g = MvPolynomial.C ((c g).coeff 0) := by
          conv_lhs => rw [MvPolynomial.as_sum (c g)]
          have hsupp : (c g).support ⊆ {0} := by
            intro e _
            rw [Finset.mem_singleton]
            ext s
            exact isEmptyElim s
          rw [Finset.sum_subset hsupp (fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he, map_zero])]
          rw [Finset.sum_singleton, MvPolynomial.monomial_zero']
        rw [hcg, ← MvPolynomial.algebraMap_eq, algebraMap_smul, LinearMap.map_smul, Finsupp.smul_apply]
        rw [G.decomp_apply_of_mem (G.decomp_mem g d)]
        have hdu : d ≠ u := by
          intro heq
          have hd_mem : d ∈ D := Finset.mem_biUnion.mpr ⟨g, hg, hd⟩
          have hle : d i₀ ≤ D.sup (fun d => d i₀) := Finset.le_sup (f := fun d => d i₀) hd_mem
          have hge : N ≤ u i₀ := hu i₀
          rw [← heq] at hge
          omega
        simp [hdu]
      simp [Module.length_eq_zero]
  | succ m ih =>
    intro ι σ _ _ _ _ col hcard M _ _ _ _ G
    by_cases hle : Fintype.card σ ≤ m
    · exact ih col hle G
    · have hpos : 0 < Fintype.card σ := by omega
      haveI : Nonempty σ := Fintype.card_pos_iff.mp hpos
      let s₀ : σ := Classical.arbitrary σ
      let k : ι := col s₀
      let x : MvPolynomial σ B := MvPolynomial.X s₀
      let σ₁ := {s : σ // s ≠ s₀}
      let col₁ : σ₁ → ι := fun s => col s.1
      have hcard₁ : Fintype.card σ₁ ≤ m := by
        have h1 : Fintype.card σ₁ = Fintype.card σ - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      let mulX : M →ₗ[MvPolynomial σ B] M := x • LinearMap.id
      -- Step 1: Kernel K = ker(· x)
      let K : Submodule (MvPolynomial σ B) M := LinearMap.ker mulX
      haveI : Module.Finite (MvPolynomial σ B) M := G.finite
      haveI : Module.Finite (MvPolynomial σ B) K :=
        IsNoetherian.noetherian K |> Module.Finite.iff_fg.mpr
      letI modK : Module (MvPolynomial σ₁ B) K :=
        Module.compHom K (MvPolynomial.rename Subtype.val).toRingHom
      haveI towerK : IsScalarTower B (MvPolynomial σ₁ B) K :=
        ⟨fun b p y => by
          show (MvPolynomial.rename Subtype.val (b • p)) • y = b • ((MvPolynomial.rename Subtype.val p) • y)
          rw [map_smul, smul_assoc]⟩
      have hK_ann : ∀ y : K, x • y = 0 := by
        intro ⟨y, hy⟩
        ext
        exact hy
      haveI finK : Module.Finite (MvPolynomial σ₁ B) K := finite_of_annihilated_X s₀ hK_ann
      have hK_decomp_mem : ∀ y : K, ∀ u, G.decomp y.1 u ∈ K := by
        intro ⟨y, hy⟩ u
        show x • G.decomp y u = 0
        rw [← G.decomp_X_smul_add s₀ y u]
        have hxy : x • y = 0 := hy
        rw [hxy, map_zero, Finsupp.zero_apply]
      let decompK : K →ₗ[B] ((ι → ℕ) →₀ K) :=
        { toFun := fun y =>
            Finsupp.onFinset (G.decomp y.1).support
              (fun u => ⟨G.decomp y.1 u, hK_decomp_mem y u⟩)
              (fun u hu => by
                rw [Finsupp.mem_support_iff]
                intro h0
                apply hu
                ext
                exact h0)
          map_add' := fun y₁ y₂ => by
            ext u
            simp [Finsupp.onFinset_apply]
          map_smul' := fun b y => by
            ext u
            simp [Finsupp.onFinset_apply] }
      let GK : GradedMod B col₁ K :=
        { piece := fun u => (G.piece u).comap (K.subtype.restrictScalars B)
          decomp := decompK
          decomp_mem := fun y u => G.decomp_mem y.1 u
          decomp_of_mem := fun u y hy => by
            ext v
            simp only [decompK, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply,
              Finsupp.single_apply]
            have h1 := G.decomp_apply_of_mem (u := u) (v := v) hy
            split_ifs with h
            · subst h
              simpa [Submodule.coe_subtype] using h1
            · simpa [Submodule.coe_subtype, h] using h1
          sum_decomp := fun y => by
            apply Subtype.ext
            rw [Finsupp.sum, Submodule.coe_sum]
            have hsupp : (decompK y).support = (G.decomp y.1).support := by
              ext u
              simp [decompK, Finsupp.onFinset_apply, Subtype.ext_iff]
            rw [hsupp]
            have := G.sum_decomp y.1
            simpa [decompK, Finsupp.onFinset_apply, Finsupp.sum] using this
          X_smul_mem := fun s u y hy => by
            simp only [Submodule.mem_comap, LinearMap.restrictScalars_apply, Submodule.coe_subtype]
            change (MvPolynomial.rename Subtype.val (MvPolynomial.X s)) • y.1 ∈
              G.piece (u + Pi.single (col s.1) 1)
            rw [MvPolynomial.rename_X]
            exact G.X_smul_mem s.1 u y.1 hy
          finite := finK }
      obtain ⟨PK, NK, hPK⟩ := ih col₁ hcard₁ GK
      -- Step 2: Cokernel C = M / (x • M)
      let Nsub : Submodule (MvPolynomial σ B) M := LinearMap.range mulX
      let C := M ⧸ Nsub
      haveI : Module.Finite (MvPolynomial σ B) C := Module.Finite.of_surjective Nsub.mkQ Nsub.mkQ_surjective
      letI modC : Module (MvPolynomial σ₁ B) C :=
        Module.compHom C (MvPolynomial.rename Subtype.val).toRingHom
      haveI towerC : IsScalarTower B (MvPolynomial σ₁ B) C :=
        ⟨fun b p y => by
          show (MvPolynomial.rename Subtype.val (b • p)) • y = b • ((MvPolynomial.rename Subtype.val p) • y)
          rw [map_smul, smul_assoc]⟩
      have hC_ann : ∀ y : C, x • y = 0 := by
        intro y
        obtain ⟨z, rfl⟩ := Nsub.mkQ_surjective y
        rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨z, rfl⟩
      haveI finC : Module.Finite (MvPolynomial σ₁ B) C := finite_of_annihilated_X s₀ hC_ann
      have hN_decomp : ∀ y ∈ Nsub, ∀ u, G.decomp y u ∈ Nsub := by
        intro y hy u
        rcases hy with ⟨z, rfl⟩
        change G.decomp (x • z) u ∈ Nsub
        by_cases huk : u k = 0
        · rw [G.decomp_X_smul_zero s₀ z u huk]
          exact Nsub.zero_mem
        · let u' : ι → ℕ := Function.update u k (u k - 1)
          have hu' : u = u' + Pi.single k 1 := by
            ext i
            by_cases hi : i = k
            · subst hi; simp [u']; omega
            · simp [u', hi]
          rw [hu', G.decomp_X_smul_add s₀ z u']
          exact ⟨G.decomp z u', rfl⟩
      let mkQB : M →ₗ[B] C := Nsub.mkQ.restrictScalars B
      let decompC_raw : M →ₗ[B] ((ι → ℕ) →₀ C) :=
        (Finsupp.mapRange.linearMap mkQB).comp G.decomp
      have hdecompC_ker : Nsub.restrictScalars B ≤ LinearMap.ker decompC_raw := by
        intro y hy
        rw [LinearMap.mem_ker]
        ext u
        simp only [decompC_raw, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply,
          Finsupp.mapRange_apply, mkQB, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
          Finsupp.zero_apply]
        exact (Submodule.Quotient.mk_eq_zero Nsub).mpr (hN_decomp y hy u)
      let decompC : C →ₗ[B] ((ι → ℕ) →₀ C) :=
        Submodule.liftQ (Nsub.restrictScalars B) decompC_raw hdecompC_ker
      let GC : GradedMod B col₁ C :=
        { piece := fun u => (G.piece u).map mkQB
          decomp := decompC
          decomp_mem := fun y u => by
            obtain ⟨z, rfl⟩ := Nsub.mkQ_surjective y
            refine ⟨G.decomp z u, G.decomp_mem z u, ?_⟩
            rfl
          decomp_of_mem := fun u y hy => by
            rcases hy with ⟨z, hz, rfl⟩
            ext v
            change mkQB (G.decomp z v) = Finsupp.single u (mkQB z) v
            rw [G.decomp_apply_of_mem hz, Finsupp.single_apply]
            split_ifs <;> simp
          sum_decomp := fun y => by
            obtain ⟨z, rfl⟩ := Nsub.mkQ_surjective y
            change (Finsupp.mapRange mkQB (map_zero mkQB) (G.decomp z)).sum (fun _ w => w) = mkQB z
            rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
            calc
              (G.decomp z).sum (fun _ w => mkQB w) = mkQB ((G.decomp z).sum (fun _ w => w)) :=
                (map_finsuppSum mkQB _ _).symm
              _ = mkQB z := by rw [G.sum_decomp z]
          X_smul_mem := fun s u y hy => by
            rcases hy with ⟨z, hz, rfl⟩
            refine ⟨(MvPolynomial.X s.1 : MvPolynomial σ B) • z, G.X_smul_mem s.1 u z hz, ?_⟩
            dsimp only [mkQB, LinearMap.restrictScalars_apply]
            rw [LinearMap.map_smul, compHom_smul (MvPolynomial.rename Subtype.val).toRingHom]
            simp [MvPolynomial.rename_X]
          finite := finC }
      obtain ⟨PC, NC, hPC⟩ := ih col₁ hcard₁ GC
      -- Step 3: Exact sequence at each u gives length(u + e_k) - length(u) = Q(u)
      let N₀ : ℕ := max NK NC
      have hdiff_len : ∀ u : ι → ℕ, (∀ i, N₀ ≤ u i) →
          ((Module.length B (G.piece (u + Pi.single k 1))).toNat : ℚ) -
            ((Module.length B (G.piece u)).toNat : ℚ) =
          MvPolynomial.eval (fun i => (((u + Pi.single k 1 : ι → ℕ) i : ℕ) : ℚ)) PC -
            MvPolynomial.eval (fun i => (u i : ℚ)) PK := by
        intro u hu
        let f : G.piece u →ₗ[B] G.piece (u + Pi.single k 1) :=
          { toFun := fun z => ⟨x • z.1, G.X_smul_mem s₀ u z.1 z.2⟩
            map_add' := fun z₁ z₂ => by ext; simp [smul_add]
            map_smul' := fun b z => by
              apply Subtype.ext
              show x • (b • z.1) = b • (x • z.1)
              rw [← algebraMap_smul (MvPolynomial σ B) b z.1,
                ← algebraMap_smul (MvPolynomial σ B) b (x • z.1), smul_smul, smul_smul, mul_comm] }
        let iK : GK.piece u →ₗ[B] G.piece u :=
          { toFun := fun z => ⟨z.1.1, z.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hiK_inj : Function.Injective iK := by
          intro a b hab
          have hval : a.1.1 = b.1.1 := congr_arg (fun z : G.piece u => z.1) hab
          exact Subtype.ext (Subtype.ext hval)
        let pIm : G.piece u →ₗ[B] LinearMap.range f := f.rangeRestrict
        have hpIm_surj : Function.Surjective pIm := LinearMap.surjective_rangeRestrict f
        have hex1 : Function.Exact iK pIm := by
          rw [LinearMap.exact_iff]
          ext z
          simp only [LinearMap.mem_ker, LinearMap.mem_range, pIm]
          constructor
          · intro hz
            have hxz : x • z.1 = 0 := congr_arg Subtype.val (congr_arg Subtype.val hz)
            exact ⟨⟨⟨z.1, hxz⟩, z.2⟩, rfl⟩
          · rintro ⟨⟨⟨w, hw⟩, _⟩, rfl⟩
            exact Subtype.ext (Subtype.ext hw)
        have hlen1 : Module.length B (G.piece u) =
            Module.length B (GK.piece u) + Module.length B (LinearMap.range f) :=
          Module.length_eq_add_of_exact iK pIm hiK_inj hpIm_surj hex1
        let jIm : LinearMap.range f →ₗ[B] G.piece (u + Pi.single k 1) := (LinearMap.range f).subtype
        have hjIm_inj : Function.Injective jIm := Submodule.subtype_injective _
        let qC : G.piece (u + Pi.single k 1) →ₗ[B] GC.piece (u + Pi.single k 1) :=
          { toFun := fun z => ⟨mkQB z.1, ⟨z.1, z.2, rfl⟩⟩
            map_add' := fun _ _ => by ext; exact map_add mkQB _ _
            map_smul' := fun b _ => by ext; exact map_smul mkQB b _ }
        have hqC_surj : Function.Surjective qC := by
          rintro ⟨_, ⟨z, hz, rfl⟩⟩
          exact ⟨⟨z, hz⟩, rfl⟩
        have hex2 : Function.Exact jIm qC := by
          rw [LinearMap.exact_iff]
          ext z
          simp only [LinearMap.mem_ker, LinearMap.mem_range, jIm, qC, LinearMap.coe_mk,
            AddHom.coe_mk, Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.coe_subtype,
            mkQB, LinearMap.restrictScalars_apply, Submodule.mkQ_apply]
          rw [Submodule.Quotient.mk_eq_zero]
          constructor
          · rintro ⟨w, hw⟩
            have hzw : z.1 = x • G.decomp w u := by
              have h1 : z.1 = G.decomp z.1 (u + Pi.single k 1) := by
                rw [G.decomp_apply_of_mem z.2, if_pos rfl]
              rw [h1, ← hw]
              exact G.decomp_X_smul_add s₀ w u
            refine ⟨⟨z, ⟨⟨G.decomp w u, G.decomp_mem w u⟩, ?_⟩⟩, rfl⟩
            exact Subtype.ext hzw.symm
          · rintro ⟨⟨y, ⟨w, hw⟩⟩, hyz⟩
            exact ⟨w.1, (congr_arg Subtype.val hw).trans hyz⟩
        have hlen2 : Module.length B (G.piece (u + Pi.single k 1)) =
            Module.length B (LinearMap.range f) + Module.length B (GC.piece (u + Pi.single k 1)) :=
          Module.length_eq_add_of_exact jIm qC hjIm_inj hqC_surj hex2
        have hfin_u : Module.length B (G.piece u) ≠ ⊤ := G.length_ne_top u
        have hfin_u1 : Module.length B (G.piece (u + Pi.single k 1)) ≠ ⊤ :=
          G.length_ne_top (u + Pi.single k 1)
        have hfin_K : Module.length B (GK.piece u) ≠ ⊤ := GK.length_ne_top u
        have hfin_C : Module.length B (GC.piece (u + Pi.single k 1)) ≠ ⊤ :=
          GC.length_ne_top (u + Pi.single k 1)
        have hfin_im : Module.length B (LinearMap.range f) ≠ ⊤ := by
          intro htop
          rw [htop, add_top] at hlen1
          exact hfin_u hlen1
        have hnat1 : (Module.length B (G.piece u)).toNat =
            (Module.length B (GK.piece u)).toNat + (Module.length B (LinearMap.range f)).toNat := by
          rw [hlen1, ENat.toNat_add hfin_K hfin_im]
        have hnat2 : (Module.length B (G.piece (u + Pi.single k 1))).toNat =
            (Module.length B (LinearMap.range f)).toNat +
              (Module.length B (GC.piece (u + Pi.single k 1))).toNat := by
          rw [hlen2, ENat.toNat_add hfin_im hfin_C]
        have huK : ∀ i, NK ≤ u i := fun i => (le_max_left NK NC).trans (hu i)
        have huC : ∀ i, NC ≤ (u + Pi.single k 1 : ι → ℕ) i := fun i =>
          ((le_max_right NK NC).trans (hu i)).trans (Nat.le_add_right _ _)
        rw [← hPC (u + Pi.single k 1) huC, ← hPK u huK]
        have hq1 : ((Module.length B (G.piece u)).toNat : ℚ) =
            ((Module.length B (GK.piece u)).toNat : ℚ) +
              ((Module.length B (LinearMap.range f)).toNat : ℚ) := by exact_mod_cast hnat1
        have hq2 : ((Module.length B (G.piece (u + Pi.single k 1))).toNat : ℚ) =
            ((Module.length B (LinearMap.range f)).toNat : ℚ) +
              ((Module.length B (GC.piece (u + Pi.single k 1))).toNat : ℚ) := by exact_mod_cast hnat2
        linarith
      -- Step 4: Slice M₀ = ⨁_{u : u k = N₀} piece u over σ₂ = {s // col s ≠ k}, ι₂ = {i // i ≠ k}
      let σ₂ := {s : σ // col s ≠ k}
      let ι₂ := {i : ι // i ≠ k}
      let col₂ : σ₂ → ι₂ := fun s => ⟨col s.1, s.2⟩
      have hcard₂ : Fintype.card σ₂ ≤ m := by
        have hlt : Fintype.card σ₂ < Fintype.card σ := by
          apply Fintype.card_subtype_lt
          intro h
          exact h rfl
        omega
      letI modM2 : Module (MvPolynomial σ₂ B) M :=
        Module.compHom M (MvPolynomial.rename Subtype.val).toRingHom
      haveI towerM2 : IsScalarTower B (MvPolynomial σ₂ B) M :=
        ⟨fun b p y => by
          show (MvPolynomial.rename Subtype.val (b • p)) • y = b • ((MvPolynomial.rename Subtype.val p) • y)
          rw [map_smul, smul_assoc]⟩
      let M₀ : Submodule (MvPolynomial σ₂ B) M :=
        { carrier := {y : M | ∀ u : ι → ℕ, G.decomp y u ≠ 0 → u k = N₀}
          add_mem' := fun {y₁ y₂} hy₁ hy₂ u hu => by
            rw [map_add, Finsupp.add_apply] at hu
            by_cases h1 : G.decomp y₁ u = 0
            · rw [h1, zero_add] at hu
              exact hy₂ u hu
            · exact hy₁ u h1
          zero_mem' := fun u hu => by simp at hu
          smul_mem' := fun p {y} hy => by
            induction p using MvPolynomial.induction_on with
            | C b =>
              intro u hu
              have : (MvPolynomial.rename (Subtype.val : σ₂ → σ) (MvPolynomial.C b : MvPolynomial σ₂ B)) • y = b • y := by
                rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
              change G.decomp ((MvPolynomial.rename (Subtype.val : σ₂ → σ) (MvPolynomial.C b : MvPolynomial σ₂ B)) • y) u ≠ 0 at hu
              rw [this, LinearMap.map_smul, Finsupp.smul_apply] at hu
              exact hy u (fun h0 => hu (by rw [h0, smul_zero]))
            | add p₁ p₂ hp₁ hp₂ =>
              intro u hu
              change G.decomp ((MvPolynomial.rename Subtype.val (p₁ + p₂)) • y) u ≠ 0 at hu
              rw [map_add, add_smul, map_add, Finsupp.add_apply] at hu
              by_cases h1 : G.decomp ((MvPolynomial.rename Subtype.val p₁) • y) u = 0
              · rw [h1, zero_add] at hu
                exact hp₂ u hu
              · exact hp₁ u h1
            | mul_X p s hp =>
              intro u hu
              change G.decomp ((MvPolynomial.rename Subtype.val (p * MvPolynomial.X s)) • y) u ≠ 0 at hu
              rw [map_mul, MvPolynomial.rename_X, mul_comm, mul_smul] at hu
              set z := (MvPolynomial.rename Subtype.val p) • y
              by_cases hus : u (col s.1) = 0
              · exact absurd (G.decomp_X_smul_zero s.1 z u hus) hu
              · let u' : ι → ℕ := Function.update u (col s.1) (u (col s.1) - 1)
                have hu' : u = u' + Pi.single (col s.1) 1 := by
                  ext i
                  by_cases hi : i = col s.1
                  · subst hi; simp [u']; omega
                  · simp [u', hi]
                rw [hu', G.decomp_X_smul_add s.1 z u'] at hu
                have hzu' : G.decomp z u' ≠ 0 := fun h0 => hu (by rw [h0, smul_zero])
                have hu'k : u' k = N₀ := hp u' hzu'
                rw [hu', Pi.add_apply, hu'k, Pi.single_eq_of_ne s.2.symm, add_zero] }
      have hM₀_fin : Module.Finite (MvPolynomial σ₂ B) M₀ := by
        obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := MvPolynomial σ B) (M := M)
        let H : Finset ((ι → ℕ) × M) :=
          S.biUnion fun g => (G.decomp g).support.image fun d => (d, G.decomp g d)
        let Dk : Finset (σ →₀ ℕ) :=
          boundedFinsupps (fun s => if col s = k then N₀ else 0)
        let rawGens : Finset M :=
          (H ×ˢ Dk).filter (fun p => p.1.1 k + mdeg col p.2 k = N₀) |>.image
            fun p => (MvPolynomial.monomial p.2 (1 : B) : MvPolynomial σ B) • p.1.2
        have hraw_mem : ∀ z ∈ rawGens, z ∈ M₀ := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨⟨⟨d₀, h⟩, ek⟩, hp, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product] at hp
          rcases Finset.mem_biUnion.mp hp.1.1 with ⟨g, _, hdh⟩
          rcases Finset.mem_image.mp hdh with ⟨d', _, hpair⟩
          cases hpair
          have hmem : (MvPolynomial.monomial ek (1 : B) : MvPolynomial σ B) • G.decomp g d₀ ∈
              G.piece (d₀ + mdeg col ek) := G.monomial_smul_mem ek 1 (G.decomp_mem g d₀)
          intro u hu
          rw [G.decomp_apply_of_mem hmem] at hu
          split_ifs at hu with heq
          · subst heq
            exact hp.2
          · exact absurd rfl hu
        rw [Module.Finite.iff_fg]
        refine ⟨rawGens, le_antisymm (Submodule.span_le.mpr hraw_mem) ?_⟩
        intro y hy
        have hy_top : y ∈ (⊤ : Submodule (MvPolynomial σ B) M) := trivial
        rw [← hS, Submodule.mem_span_finset] at hy_top
        obtain ⟨c, _, hc⟩ := hy_top
        have hy_sum : y = ∑ u ∈ (G.decomp y).support, G.decomp y u := (G.sum_decomp y).symm
        rw [hy_sum]
        refine Submodule.sum_mem _ fun u hu => ?_
        have huk : u k = N₀ := hy u (Finsupp.mem_support_iff.mp hu)
        rw [← hc, map_sum, Finsupp.finset_sum_apply]
        refine Submodule.sum_mem _ fun g hg => ?_
        have hsum_g : ∑ d₀ ∈ (G.decomp g).support, G.decomp g d₀ = g := G.sum_decomp g
        have hcg_sum : c g • g = ∑ d₀ ∈ (G.decomp g).support, c g • G.decomp g d₀ := by
          rw [← Finset.smul_sum, hsum_g]
        rw [hcg_sum, map_sum, Finsupp.finsetSum_apply]
        refine Submodule.sum_mem _ fun d₀ hd₀ => ?_
        have hp_sum : c g = ∑ e ∈ (c g).support, MvPolynomial.monomial e ((c g).coeff e) :=
          MvPolynomial.as_sum (c g)
        rw [hp_sum, Finset.sum_smul, map_sum, Finsupp.finsetSum_apply]
        refine Submodule.sum_mem _ fun e _ => ?_
        rw [G.decomp_monomial_smul e ((c g).coeff e) (G.decomp g d₀) d₀ u (G.decomp_mem g d₀)]
        split_ifs with hdeg
        · let ek : σ →₀ ℕ := e.filter (fun s => col s = k)
          let er : σ →₀ ℕ := e.filter (fun s => col s ≠ k)
          have he_split : er + ek = e := by
            ext s
            by_cases hs : col s = k <;> simp [ek, er, hs]
          let er₂ : σ₂ →₀ ℕ := Finsupp.comapDomain Subtype.val er Subtype.val_injective.injOn
          have hren : MvPolynomial.rename Subtype.val (MvPolynomial.monomial er₂ ((c g).coeff e)) =
              MvPolynomial.monomial er ((c g).coeff e) := by
            rw [MvPolynomial.rename_monomial]
            apply congr_arg (fun d => MvPolynomial.monomial d ((c g).coeff e))
            ext s
            by_cases hs : col s ≠ k
            · change (Finsupp.mapDomain Subtype.val er₂) (Subtype.val (⟨s, hs⟩ : σ₂)) = er s
              rw [Finsupp.mapDomain_apply Subtype.val_injective]
              simp [er₂, er, hs]
            · push_neg at hs
              have hnot : s ∉ Set.range (Subtype.val : σ₂ → σ) := by
                rintro ⟨⟨t, ht⟩, rfl⟩
                exact ht hs
              rw [Finsupp.mapDomain_notin_range _ _ hnot]
              simp [er, hs]
          have hmon : (MvPolynomial.monomial e ((c g).coeff e) : MvPolynomial σ B) • G.decomp g d₀ =
              (MvPolynomial.monomial er₂ ((c g).coeff e) : MvPolynomial σ₂ B) •
                ((MvPolynomial.monomial ek (1 : B) : MvPolynomial σ B) • G.decomp g d₀) := by
            change (MvPolynomial.monomial e ((c g).coeff e) : MvPolynomial σ B) • G.decomp g d₀ =
              (MvPolynomial.rename Subtype.val).toRingHom (MvPolynomial.monomial er₂ ((c g).coeff e)) •
                ((MvPolynomial.monomial ek (1 : B) : MvPolynomial σ B) • G.decomp g d₀)
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hren, smul_smul,
              MvPolynomial.monomial_mul, mul_one, he_split]
          rw [hmon]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨((d₀, G.decomp g d₀), ek), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
          · exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨d₀, hd₀, rfl⟩⟩
          · apply mem_boundedFinsupps
            intro s
            by_cases hs : col s = k
            · simp only [if_pos hs]
              have h1 : ek s ≤ mdeg col e (col s) := by
                have : ek s = e s := by simp [ek, hs]
                rw [this]
                exact le_mdeg_col col e s
              have h2 : mdeg col e k ≤ (d₀ + mdeg col e) k := Nat.le_add_left _ _
              rw [hs] at h1
              rw [hdeg, huk] at h2
              exact h1.trans h2
            · simp [ek, hs]
          · have hmdeg_ek : mdeg col ek k = mdeg col e k := by
              unfold mdeg
              refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hs : col s = k <;> simp [ek, hs]
            rw [hmdeg_ek]
            have := congr_fun hdeg k
            simpa [huk] using this
        · exact Submodule.zero_mem _
      haveI : Module.Finite (MvPolynomial σ₂ B) M₀ := hM₀_fin
      have hM₀_decomp_mem : ∀ y : M₀, ∀ v : ι₂ → ℕ, G.decomp y.1 (extendIdx k N₀ v) ∈ M₀ := by
        intro y v u hu
        rw [G.decomp_apply_of_mem (G.decomp_mem y.1 (extendIdx k N₀ v))] at hu
        split_ifs at hu with heq
        · subst heq; simp
        · exact absurd rfl hu
      let restrictIdx : (ι → ℕ) → (ι₂ → ℕ) := fun u i => u i.1
      let decompM₀ : M₀ →ₗ[B] ((ι₂ → ℕ) →₀ M₀) :=
        { toFun := fun y =>
            Finsupp.onFinset ((G.decomp y.1).support.image restrictIdx)
              (fun v => ⟨G.decomp y.1 (extendIdx k N₀ v), hM₀_decomp_mem y v⟩)
              (fun v hv => by
                rw [Finset.mem_image]
                refine ⟨extendIdx k N₀ v, ?_, ?_⟩
                · rw [Finsupp.mem_support_iff]
                  intro h0
                  apply hv
                  ext
                  exact h0
                · ext ⟨i, hi⟩
                  simp [restrictIdx, hi])
          map_add' := fun y₁ y₂ => by
            ext v
            simp [Finsupp.onFinset_apply]
          map_smul' := fun b y => by
            ext v
            simp [Finsupp.onFinset_apply] }
      let GM₀ : GradedMod B col₂ M₀ :=
        { piece := fun v => (G.piece (extendIdx k N₀ v)).comap (M₀.subtype.restrictScalars B)
          decomp := decompM₀
          decomp_mem := fun y v => G.decomp_mem y.1 (extendIdx k N₀ v)
          decomp_of_mem := fun v y hy => by
            ext w
            simp only [decompM₀, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply,
              Finsupp.single_apply]
            have h1 := G.decomp_apply_of_mem (u := extendIdx k N₀ v) (v := extendIdx k N₀ w) hy
            by_cases hvw : v = w
            · subst hvw
              simpa [Submodule.coe_subtype] using h1
            · have hne : extendIdx k N₀ v ≠ extendIdx k N₀ w :=
                fun h => hvw (extendIdx_injective k N₀ h)
              simpa [Submodule.coe_subtype, hvw, hne] using h1
          sum_decomp := fun y => by
            apply Subtype.ext
            rw [Finsupp.sum, Submodule.coe_sum]
            have hsum_eq : (∑ v ∈ (decompM₀ y).support, (decompM₀ y v).1) =
                ∑ u ∈ (G.decomp y.1).support, G.decomp y.1 u := by
              refine Finset.sum_nbij (extendIdx k N₀) ?_ ?_ ?_ ?_
              · intro v hv
                rw [Finsupp.mem_support_iff] at hv ⊢
                intro h0
                apply hv
                exact Subtype.ext (by simpa [decompM₀, Finsupp.onFinset_apply] using h0)
              · intro v₁ _ v₂ _ h
                exact extendIdx_injective k N₀ h
              · intro u hu
                rw [Finset.mem_coe] at hu
                have huk : u k = N₀ := y.2 u (Finsupp.mem_support_iff.mp hu)
                refine ⟨restrictIdx u, ?_, ?_⟩
                · rw [Finset.mem_coe, Finsupp.mem_support_iff]
                  intro h0
                  have h1 : G.decomp y.1 (extendIdx k N₀ (restrictIdx u)) = 0 :=
                    congr_arg Subtype.val h0
                  have hu_eq : extendIdx k N₀ (restrictIdx u) = u := by
                    ext i
                    by_cases hi : i = k
                    · subst hi; simp [huk]
                    · simp [restrictIdx, hi]
                  rw [hu_eq] at h1
                  exact Finsupp.mem_support_iff.mp hu h1
                · ext i
                  by_cases hi : i = k
                  · subst hi; simp [huk]
                  · simp [restrictIdx, hi]
              · intro v _
                simp [decompM₀, Finsupp.onFinset_apply]
            rw [hsum_eq]
            exact G.sum_decomp y.1
          X_smul_mem := fun s v y hy => by
            simp only [Submodule.mem_comap, LinearMap.restrictScalars_apply, Submodule.coe_subtype,
              Submodule.coe_smul]
            rw [compHom_smul (MvPolynomial.rename Subtype.val).toRingHom]
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
            rw [extendIdx_add_single]
            exact G.X_smul_mem s.1 (extendIdx k N₀ v) y.1 hy
          finite := hM₀_fin }
      obtain ⟨P₀, N₁, hP₀⟩ := ih col₂ hcard₂ GM₀
      have hM₀_piece_len : ∀ v : ι₂ → ℕ,
          Module.length B (GM₀.piece v) = Module.length B (G.piece (extendIdx k N₀ v)) := by
        intro v
        let e : GM₀.piece v ≃ₗ[B] G.piece (extendIdx k N₀ v) :=
          { toFun := fun z => ⟨z.1.1, z.2⟩
            invFun := fun z => ⟨⟨z.1, fun u hu => by
              rw [G.decomp_apply_of_mem z.2] at hu
              split_ifs at hu with heq
              · subst heq; simp
              · exact absurd rfl hu⟩, z.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact e.length_eq
      -- Step 5: Combine boundary polynomial P₀ and summed difference polynomial S_Q
      let Q : MvPolynomial ι ℚ :=
        MvPolynomial.aeval (fun i => if i = k then MvPolynomial.X k + 1 else MvPolynomial.X i) PC - PK
      have hQ_eval : ∀ u : ι → ℕ,
          MvPolynomial.eval (fun i => (u i : ℚ)) Q =
            MvPolynomial.eval (fun i => (((u + Pi.single k 1 : ι → ℕ) i : ℕ) : ℚ)) PC -
              MvPolynomial.eval (fun i => (u i : ℚ)) PK := by
        intro u
        simp only [Q, map_sub]
        congr 1
        have hshift : ∀ R : MvPolynomial ι ℚ,
            MvPolynomial.eval (fun i => (u i : ℚ))
              (MvPolynomial.aeval (fun i => if i = k then MvPolynomial.X k + 1 else MvPolynomial.X i) R) =
            MvPolynomial.eval (fun i => (((u + Pi.single k 1 : ι → ℕ) i : ℕ) : ℚ)) R := by
          intro R
          induction R using MvPolynomial.induction_on with
          | C a => simp
          | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
          | mul_X p i hp =>
            rw [map_mul, map_mul, map_mul, hp]
            congr 1
            simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X]
            by_cases hi : i = k
            · subst hi
              simp only [ite_true, map_add, MvPolynomial.eval_X, map_one, Pi.add_apply,
                Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
            · simp only [if_neg hi, MvPolynomial.eval_X, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
        exact hshift PC
      obtain ⟨SQ, hSQ⟩ := exists_mvpoly_sum_Ico k N₀ Q
      let P : MvPolynomial ι ℚ := MvPolynomial.rename Subtype.val P₀ + SQ
      let N : ℕ := max N₀ N₁
      refine ⟨P, N, fun u hu => ?_⟩
      have hu_ge_N₀ : ∀ i, N₀ ≤ u i := fun i => (le_max_left N₀ N₁).trans (hu i)
      have hu_ge_N₁ : ∀ i, N₁ ≤ u i := fun i => (le_max_right N₀ N₁).trans (hu i)
      have htelescope : ∀ t : ℕ, N₀ ≤ t →
          ((Module.length B (G.piece (Function.update u k t))).toNat : ℚ) =
            ((Module.length B (G.piece (Function.update u k N₀))).toNat : ℚ) +
              ∑ j ∈ Finset.Ico N₀ t,
                MvPolynomial.eval (fun i => ((Function.update u k j) i : ℚ)) Q := by
        intro t ht
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        clear ht
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [← add_assoc N₀ d 1, Finset.sum_Ico_succ_top (Nat.le_add_right N₀ d), ← add_assoc, ← ihd]
          have hupd : Function.update u k (N₀ + d + 1) =
              Function.update u k (N₀ + d) + Pi.single k 1 := by
            ext i
            by_cases hi : i = k
            · subst hi; simp [Pi.add_apply, Pi.single_eq_same]
            · simp [hi, Pi.add_apply, Pi.single_eq_of_ne hi]
          have hge : ∀ i, N₀ ≤ Function.update u k (N₀ + d) i := by
            intro i
            by_cases hi : i = k
            · subst hi; rw [Function.update_self]; exact Nat.le_add_right N₀ d
            · rw [Function.update_of_ne hi]; exact hu_ge_N₀ i
          have hstep := hdiff_len (Function.update u k (N₀ + d)) hge
          rw [← hQ_eval, ← hupd] at hstep
          linarith
      have hspec := htelescope (u k) (hu_ge_N₀ k)
      rw [Function.update_eq_self] at hspec
      rw [hspec]
      simp only [P, map_add]
      congr 1
      · rw [← extendIdx_restrict k N₀ u, ← hM₀_piece_len (restrictIdx u),
          hP₀ (restrictIdx u) (fun i => hu_ge_N₁ i.1)]
        rw [MvPolynomial.eval_rename]
        rfl
      · exact (hSQ u (hu_ge_N₀ k)).symm

end GradedHilbert

section IdealQuotBridge

variable {A : Type*} [CommRing A]

/-- Indexed family of ideals `K 0 = I`, `K (i.succ) = J i`. -/
def idealFam {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A) : Fin (n + 1) → Ideal A :=
  Fin.cases I J

lemma idealProd_eq_prod {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A) (u : Fin (n + 1) → ℕ) :
    idealProd I J u = ∏ k : Fin (n + 1), (idealFam I J k) ^ (u k) := by
  unfold idealProd idealFam
  rw [Fin.prod_univ_succ]
  simp

lemma idealProd_zero {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A) :
    idealProd I J 0 = ⊤ := by
  rw [idealProd_eq_prod]
  simp [Ideal.one_eq_top]

lemma idealProd_add {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A) (u v : Fin (n + 1) → ℕ) :
    idealProd I J (u + v) = idealProd I J u * idealProd I J v := by
  simp only [idealProd_eq_prod, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma idealProd_single {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A) (k : Fin (n + 1)) :
    idealProd I J (Pi.single k 1) = idealFam I J k := by
  rw [idealProd_eq_prod, Finset.prod_eq_single k]
  · simp
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro h
    exact absurd (Finset.mem_univ k) h

lemma idealProd_update_zero {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A) (u : Fin (n + 1) → ℕ) :
    idealProd I J (Function.update u 0 (u 0 + 1)) = I * idealProd I J u := by
  have h : Function.update u 0 (u 0 + 1) = Pi.single 0 1 + u := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp [add_comm]
    · simp [hk, Pi.single_eq_of_ne hk]
  rw [h, idealProd_add, idealProd_single]
  rfl

lemma mul_mem_idealProd_add {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A)
    {u v : Fin (n + 1) → ℕ} {a x : A}
    (ha : a ∈ idealProd I J v) (hx : x ∈ idealProd I J u) :
    a * x ∈ idealProd I J (u + v) := by
  rw [idealProd_add, mul_comm]
  exact Ideal.mul_mem_mul ha hx

lemma mul_mem_idealProd_update {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A)
    {u v : Fin (n + 1) → ℕ} {a x : A}
    (ha : a ∈ idealProd I J v) (hx : x ∈ idealProd I J (Function.update u 0 (u 0 + 1))) :
    a * x ∈ idealProd I J (Function.update (u + v) 0 ((u + v) 0 + 1)) := by
  have h : Function.update (u + v) 0 ((u + v) 0 + 1) =
      Function.update u 0 (u 0 + 1) + v := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp; omega
    · simp [hk]
  rw [h]
  exact mul_mem_idealProd_add I J ha hx

/-- `A ⧸ I` acts on `idealQuot I J u`. -/
noncomputable def quotEndHom {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A) (u : Fin (n + 1) → ℕ) :
    A ⧸ I →+* Module.End A (idealQuot I J u) :=
  Ideal.Quotient.lift I
    { toFun := fun a => a • LinearMap.id
      map_one' := by ext x; simp [Module.End.one_apply]
      map_mul' := fun a b => by
        apply LinearMap.ext; intro x
        change (a * b) • x = a • (b • x)
        exact mul_smul a b x
      map_zero' := by ext x; simp
      map_add' := fun a b => by ext x; simp [add_smul] }
    (fun a ha => by
      apply LinearMap.ext; intro x
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ x
      change a • (Submodule.Quotient.mk ⟨y, hy⟩ : idealQuot I J u) = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.coe_subtype, SetLike.val_smul, smul_eq_mul, idealProd_update_zero]
      exact Ideal.mul_mem_mul ha hy)

noncomputable def idealQuotModule {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A)
    (u : Fin (n + 1) → ℕ) : Module (A ⧸ I) (idealQuot I J u) where
  smul q x := quotEndHom I J u q x
  one_smul x := by change quotEndHom I J u 1 x = x; simp
  mul_smul q₁ q₂ x := by change quotEndHom I J u (q₁ * q₂) x = quotEndHom I J u q₁ (quotEndHom I J u q₂ x); simp [map_mul]
  smul_zero q := map_zero _
  smul_add q x y := map_add _ x y
  add_smul q₁ q₂ x := by change quotEndHom I J u (q₁ + q₂) x = quotEndHom I J u q₁ x + quotEndHom I J u q₂ x; simp [map_add]
  zero_smul x := by change quotEndHom I J u 0 x = 0; simp

lemma idealQuot_isScalarTower {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A)
    (u : Fin (n + 1) → ℕ) :
    letI := idealQuotModule I J u
    IsScalarTower A (A ⧸ I) (idealQuot I J u) := by
  letI := idealQuotModule I J u
  refine ⟨fun a q x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  change quotEndHom I J u (Ideal.Quotient.mk I (a * b)) x =
    a • (quotEndHom I J u (Ideal.Quotient.mk I b) x)
  simp only [quotEndHom, Ideal.Quotient.lift_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply, mul_smul]

/-- Multiplication by `a ∈ idealProd I J v` shifts `idealQuot I J u` to `idealQuot I J (u + v)`. -/
noncomputable def mulShiftPieceA {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A)
    (v : Fin (n + 1) → ℕ) (a : A) (ha : a ∈ idealProd I J v) (u : Fin (n + 1) → ℕ) :
    idealQuot I J u →ₗ[A] idealQuot I J (u + v) :=
  Submodule.liftQ _
    ((Submodule.mkQ _).comp
      ({ toFun := fun x => ⟨a * x.1, mul_mem_idealProd_add I J ha x.2⟩
         map_add' := fun x y => by ext; simp [mul_add]
         map_smul' := fun r x => by
           apply Subtype.ext
           change a * (r * x.1) = r * (a * x.1)
           ring } : idealProd I J u →ₗ[A] idealProd I J (u + v)))
    (fun x hx => by
      change (Submodule.mkQ _ ⟨a * x.1, mul_mem_idealProd_add I J ha x.2⟩ : idealQuot I J (u + v)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact mul_mem_idealProd_update I J ha hx)

noncomputable def mulShiftPiece {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A)
    (v : Fin (n + 1) → ℕ) (a : A) (ha : a ∈ idealProd I J v) (u : Fin (n + 1) → ℕ) :
    letI := idealQuotModule I J u
    letI := idealQuotModule I J (u + v)
    idealQuot I J u →ₗ[A ⧸ I] idealQuot I J (u + v) :=
  letI := idealQuotModule I J u
  letI := idealQuotModule I J (u + v)
  { toFun := mulShiftPieceA I J v a ha u
    map_add' := (mulShiftPieceA I J v a ha u).map_add
    map_smul' := fun q x => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      change mulShiftPieceA I J v a ha u (quotEndHom I J u (Ideal.Quotient.mk I b) x) =
        quotEndHom I J (u + v) (Ideal.Quotient.mk I b) (mulShiftPieceA I J v a ha u x)
      simp only [quotEndHom, Ideal.Quotient.lift_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply]
      exact (mulShiftPieceA I J v a ha u).map_smul b x }

lemma mulShiftPiece_mk {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A)
    (v : Fin (n + 1) → ℕ) (a : A) (ha : a ∈ idealProd I J v) (u : Fin (n + 1) → ℕ)
    (x : idealProd I J u) :
    mulShiftPiece I J v a ha u (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨a * x.1, mul_mem_idealProd_add I J ha x.2⟩ := by
  change mulShiftPieceA I J v a ha u (Submodule.Quotient.mk x) = _
  rw [mulShiftPieceA, Submodule.liftQ_apply]
  rfl

lemma mulShiftPiece_zero_one {n : ℕ} (I : Ideal A) (J : Fin n → Ideal A)
    (h1 : (1 : A) ∈ idealProd I J 0) (u : Fin (n + 1) → ℕ) (x : idealQuot I J u) :
    mulShiftPiece I J 0 1 h1 u x = Eq.ndrec (motive := fun w => idealQuot I J w) x (add_zero u).symm := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  change mulShiftPiece I J 0 1 h1 u (Submodule.Quotient.mk y) =
    Eq.ndrec (motive := fun w => idealQuot I J w) (Submodule.Quotient.mk y) (add_zero u).symm
  have hcast : ∀ (w : Fin (n + 1) → ℕ) (hw : u = w) (z : idealProd I J u),
      Eq.ndrec (motive := fun w => idealQuot I J w) (Submodule.Quotient.mk z) hw =
        Submodule.Quotient.mk ⟨z.1, hw ▸ z.2⟩ := by
    rintro _ rfl z; rfl
  rw [hcast (u + 0) (add_zero u).symm y, mulShiftPiece_mk]
  congr 1
  ext
  simp

end IdealQuotBridge

end OMA.P_mo_486107

theorem OMA.solution : type_of% @OMA.S_mo_486107.main := by
  classical
  intro A _ _ _ n I J hI
  open OMA.P_mo_486107 in
  haveI : IsArtinianRing (A ⧸ I) := isArtinianRing_quotient_of_radical_eq_maximalIdeal I hI
  let B := A ⧸ I
  letI : ∀ u : Fin (n + 1) → ℕ, Module B (idealQuot I J u) := fun u => idealQuotModule I J u
  haveI : ∀ u : Fin (n + 1) → ℕ, IsScalarTower A B (idealQuot I J u) :=
    fun u => idealQuot_isScalarTower I J u
  -- Choose finite generating sets for each idealFam I J k
  have hfg : ∀ k : Fin (n + 1), ∃ (d : ℕ) (g : Fin d → A),
      (∀ j, g j ∈ idealFam I J k) ∧ idealFam I J k = Ideal.span (Set.range g) := by
    intro k
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian (idealFam I J k)
    refine ⟨S.card, fun j => (S.equivFin.symm j).1, fun j => ?_, ?_⟩
    · rw [← hS]
      exact Submodule.subset_span (S.equivFin.symm j).2
    · rw [← hS]
      congr 1
      ext a
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · intro ha
        exact ⟨S.equivFin ⟨a, ha⟩, by simp⟩
      · rintro ⟨j, rfl⟩
        exact (S.equivFin.symm j).2
  choose deg gen hgen_mem hgen_span using hfg
  let σ : Type := Σ k : Fin (n + 1), Fin (deg k)
  let col : σ → Fin (n + 1) := Sigma.fst
  let genVal : σ → A := fun s => gen s.1 s.2
  have hgenVal_mem : ∀ s : σ, genVal s ∈ idealFam I J (col s) := fun s => hgen_mem s.1 s.2
  let monomVal : (σ →₀ ℕ) → A := fun d => d.prod (fun s k => (genVal s) ^ k)
  have hmonom_zero : monomVal 0 = 1 := by simp [monomVal]
  have hmonom_add : ∀ d₁ d₂ : σ →₀ ℕ, monomVal (d₁ + d₂) = monomVal d₁ * monomVal d₂ := by
    intro d₁ d₂
    simp only [monomVal]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  have hmonom_single : ∀ s : σ, monomVal (Finsupp.single s 1) = genVal s := by
    intro s
    have h0 : (fun s k => (genVal s) ^ k) s 0 = 1 := pow_zero _
    change (Finsupp.single s 1).prod (fun s k => (genVal s) ^ k) = genVal s
    rw [@Finsupp.prod_single_index _ _ _ _ _ s 1 (fun s k => (genVal s) ^ k) h0, pow_one]
  have hmonom_mem : ∀ d : σ →₀ ℕ, monomVal d ∈ idealProd I J (mdeg col d) := by
    intro d
    induction d using Finsupp.induction with
    | zero =>
      rw [hmonom_zero, mdeg_zero, idealProd_zero]
      trivial
    | single_add s m d' _ hm_ne ih =>
      rw [hmonom_add, mdeg_add, add_comm (mdeg col (Finsupp.single s m))]
      apply mul_mem_idealProd_add I J _ ih
      rw [mdeg_single]
      have hsm : monomVal (Finsupp.single s m) = (genVal s) ^ m := by
        have h0 : (fun s k => (genVal s) ^ k) s 0 = 1 := pow_zero _
        change (Finsupp.single s m).prod (fun s k => (genVal s) ^ k) = (genVal s) ^ m
        rw [@Finsupp.prod_single_index _ _ _ _ _ s m (fun s k => (genVal s) ^ k) h0]
      rw [hsm]
      clear hsm hm_ne ih
      induction m with
      | zero =>
        simp [idealProd_zero]
      | succ m ihm =>
        rw [pow_succ']
        have hsing : (Pi.single (col s) (m + 1) : Fin (n + 1) → ℕ) =
            Pi.single (col s) m + Pi.single (col s) 1 := by
          ext k
          by_cases hk : k = col s
          · subst hk; simp
          · simp [Pi.single_eq_of_ne hk]
        rw [hsing]
        apply mul_mem_idealProd_add I J _ ihm
        rw [idealProd_single]
        exact hgenVal_mem s
  -- Define the direct sum module M = Π₀ u, idealQuot I J u
  let M := Π₀ u : Fin (n + 1) → ℕ, idealQuot I J u
  letI : AddCommGroup M := inferInstanceAs (AddCommGroup (Π₀ u : Fin (n + 1) → ℕ, idealQuot I J u))
  letI : Module B M := inferInstanceAs (Module B (Π₀ u : Fin (n + 1) → ℕ, idealQuot I J u))
  let mulShiftM : ∀ (v : Fin (n + 1) → ℕ) (a : A) (_ : a ∈ idealProd I J v), M →ₗ[B] M :=
    fun v a ha =>
      DFinsupp.lsum B fun u => (DFinsupp.lsingle (u + v)).comp (mulShiftPiece I J v a ha u)
  have hmulShiftM_single : ∀ (v : Fin (n + 1) → ℕ) (a : A) (ha : a ∈ idealProd I J v)
      (u : Fin (n + 1) → ℕ) (x : idealQuot I J u),
      mulShiftM v a ha (DFinsupp.single u x) =
        DFinsupp.single (u + v) (mulShiftPiece I J v a ha u x) := by
    intro v a ha u x
    dsimp only [mulShiftM]
    rw [DFinsupp.lsum_single]
    rfl
  have hmulShiftM_zero : ∀ (h1 : (1 : A) ∈ idealProd I J 0) (m : M),
      mulShiftM 0 1 h1 m = m := by
    intro h1 m
    induction m using DFinsupp.induction with
    | h0 => simp
    | ha u x m _ _ ih =>
      rw [map_add, ih, hmulShiftM_single]
      congr 1
      rw [mulShiftPiece_zero_one]
      have hcast : ∀ (w : Fin (n + 1) → ℕ) (hw : u = w),
          DFinsupp.single w (Eq.ndrec (motive := fun w => idealQuot I J w) x hw) =
            DFinsupp.single u x := by
        rintro _ rfl; rfl
      exact hcast (u + 0) (add_zero u).symm
  have hmulShiftM_comp : ∀ (v₁ v₂ : Fin (n + 1) → ℕ) (a₁ a₂ : A)
      (h₁ : a₁ ∈ idealProd I J v₁) (h₂ : a₂ ∈ idealProd I J v₂)
      (h₁₂ : a₁ * a₂ ∈ idealProd I J (v₁ + v₂)) (m : M),
      mulShiftM (v₁ + v₂) (a₁ * a₂) h₁₂ m = mulShiftM v₁ a₁ h₁ (mulShiftM v₂ a₂ h₂ m) := by
    intro v₁ v₂ a₁ a₂ h₁ h₂ h₁₂ m
    induction m using DFinsupp.induction with
    | h0 => simp
    | ha u x m _ _ ih =>
      rw [map_add, map_add, map_add, ih]
      congr 1
      rw [hmulShiftM_single, hmulShiftM_single, hmulShiftM_single]
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      change DFinsupp.single (u + (v₁ + v₂))
          (mulShiftPiece I J (v₁ + v₂) (a₁ * a₂) h₁₂ u (Submodule.Quotient.mk y)) =
        DFinsupp.single (u + v₂ + v₁)
          (mulShiftPiece I J v₁ a₁ h₁ (u + v₂)
            (mulShiftPiece I J v₂ a₂ h₂ u (Submodule.Quotient.mk y)))
      rw [mulShiftPiece_mk, mulShiftPiece_mk, mulShiftPiece_mk]
      have hcast : ∀ (w₁ w₂ : Fin (n + 1) → ℕ) (hw : w₁ = w₂)
          (z₁ : idealProd I J w₁) (z₂ : idealProd I J w₂) (_ : z₁.1 = z₂.1),
          DFinsupp.single (β := fun w => idealQuot I J w) w₁ (Submodule.Quotient.mk z₁) =
            DFinsupp.single (β := fun w => idealQuot I J w) w₂ (Submodule.Quotient.mk z₂) := by
        intro w₁ w₂ hw
        subst hw
        intro z₁ z₂ hz
        have : z₁ = z₂ := Subtype.ext hz
        rw [this]
      exact hcast (u + (v₁ + v₂)) (u + v₂ + v₁) (by abel) _ _ (by ring)
  -- Define Module (MvPolynomial σ B) M
  let polySmul : MvPolynomial σ B → M → M := fun p m =>
    ∑ d ∈ p.support, p.coeff d • mulShiftM (mdeg col d) (monomVal d) (hmonom_mem d) m
  have hpolySmul_monomial : ∀ (d : σ →₀ ℕ) (b : B) (m : M),
      polySmul (MvPolynomial.monomial d b) m =
        b • mulShiftM (mdeg col d) (monomVal d) (hmonom_mem d) m := by
    intro d b m
    by_cases hb : b = 0
    · subst hb; simp [polySmul]
    · simp [polySmul, MvPolynomial.support_monomial, hb]
  have hpolySmul_add_left : ∀ (p q : MvPolynomial σ B) (m : M),
      polySmul (p + q) m = polySmul p m + polySmul q m := by
    intro p q m
    simp only [polySmul]
    have hsub : ∀ (f : MvPolynomial σ B) (S : Finset (σ →₀ ℕ)), f.support ⊆ S →
        ∑ d ∈ f.support, f.coeff d • mulShiftM (mdeg col d) (monomVal d) (hmonom_mem d) m =
          ∑ d ∈ S, f.coeff d • mulShiftM (mdeg col d) (monomVal d) (hmonom_mem d) m := by
      intro f S hS
      refine Finset.sum_subset hS fun d _ hd => ?_
      have h0 : f.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      simp [h0]
    rw [hsub (p + q) (p.support ∪ q.support) MvPolynomial.support_add,
      hsub p (p.support ∪ q.support) Finset.subset_union_left,
      hsub q (p.support ∪ q.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.coeff_add, add_smul]
  have hpolySmul_add_right : ∀ (p : MvPolynomial σ B) (m₁ m₂ : M),
      polySmul p (m₁ + m₂) = polySmul p m₁ + polySmul p m₂ := by
    intro p m₁ m₂
    simp only [polySmul, map_add, smul_add, Finset.sum_add_distrib]
  letI modM : Module (MvPolynomial σ B) M :=
    { smul := polySmul
      one_smul := fun m => by
        show polySmul 1 m = m
        have h1poly : (1 : MvPolynomial σ B) = MvPolynomial.monomial 0 (1 : B) := by
          rw [MvPolynomial.monomial_zero', map_one]
        rw [h1poly, hpolySmul_monomial, one_smul]
        have h0 : mdeg col 0 = 0 := mdeg_zero col
        have h1 : monomVal 0 = 1 := hmonom_zero
        have : ∀ (v : Fin (n + 1) → ℕ) (a : A) (hv : v = 0) (ha : a = 1)
            (hmem : a ∈ idealProd I J v), mulShiftM v a hmem m = m := by
          rintro _ _ rfl rfl hmem
          exact hmulShiftM_zero hmem m
        exact this _ _ h0 h1 _
      mul_smul := fun p q m => by
        induction p using MvPolynomial.induction_on' with
        | monomial d₁ b₁ =>
          induction q using MvPolynomial.induction_on' with
          | monomial d₂ b₂ =>
            show polySmul (MvPolynomial.monomial d₁ b₁ * MvPolynomial.monomial d₂ b₂) m =
              polySmul (MvPolynomial.monomial d₁ b₁) (polySmul (MvPolynomial.monomial d₂ b₂) m)
            rw [MvPolynomial.monomial_mul, hpolySmul_monomial, hpolySmul_monomial,
              hpolySmul_monomial, map_smul, smul_smul]
            congr 1
            have : ∀ (v : Fin (n + 1) → ℕ) (a : A)
                (hv : v = mdeg col d₁ + mdeg col d₂) (ha : a = monomVal d₁ * monomVal d₂)
                (hmem : a ∈ idealProd I J v),
                mulShiftM v a hmem m =
                  mulShiftM (mdeg col d₁) (monomVal d₁) (hmonom_mem d₁)
                    (mulShiftM (mdeg col d₂) (monomVal d₂) (hmonom_mem d₂) m) := by
              rintro _ _ rfl rfl hmem
              exact hmulShiftM_comp _ _ _ _ _ _ hmem m
            exact this _ _ (mdeg_add col d₁ d₂) (hmonom_add d₁ d₂) _
          | add q₁ q₂ hq₁ hq₂ =>
            show polySmul (MvPolynomial.monomial d₁ b₁ * (q₁ + q₂)) m =
              polySmul (MvPolynomial.monomial d₁ b₁) (polySmul (q₁ + q₂) m)
            rw [mul_add, hpolySmul_add_left, hpolySmul_add_left, hpolySmul_add_right]
            exact congr_arg₂ (· + ·) hq₁ hq₂
        | add p₁ p₂ hp₁ hp₂ =>
          show polySmul ((p₁ + p₂) * q) m = polySmul (p₁ + p₂) (polySmul q m)
          rw [add_mul, hpolySmul_add_left, hpolySmul_add_left]
          exact congr_arg₂ (· + ·) hp₁ hp₂
      smul_zero := fun p => by show polySmul p 0 = 0; simp [polySmul]
      smul_add := hpolySmul_add_right
      add_smul := hpolySmul_add_left
      zero_smul := fun m => by show polySmul 0 m = 0; simp [polySmul] }
  haveI towerM : IsScalarTower B (MvPolynomial σ B) M :=
    ⟨fun b p m => by
      show polySmul (b • p) m = b • polySmul p m
      induction p using MvPolynomial.induction_on' with
      | monomial d c =>
        have : b • (MvPolynomial.monomial d c : MvPolynomial σ B) = MvPolynomial.monomial d (b * c) := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul]
        rw [this, hpolySmul_monomial, hpolySmul_monomial, mul_smul]
      | add p₁ p₂ hp₁ hp₂ =>
        rw [smul_add, hpolySmul_add_left, hpolySmul_add_left, smul_add, hp₁, hp₂]⟩
  -- Show M is cyclic over MvPolynomial σ B, generated by 1 in degree 0
  have h1_mem0 : (1 : A) ∈ idealProd I J 0 := by rw [idealProd_zero]; trivial
  let gen0 : M := DFinsupp.single 0 (Submodule.Quotient.mk ⟨1, h1_mem0⟩)
  have hM_fin : Module.Finite (MvPolynomial σ B) M := by
    have hspan_prod : ∀ (u : Fin (n + 1) → ℕ),
        idealProd I J u ≤ Ideal.span {a : A | ∃ d : σ →₀ ℕ, mdeg col d = u ∧ monomVal d = a} := by
      intro u
      induction hs : (∑ k : Fin (n + 1), u k) using Nat.strong_induction_on generalizing u with
      | h s ih =>
        by_cases h0 : s = 0
        · have hu0 : u = 0 := by
            ext k
            have hle := Finset.single_le_sum (f := fun k => u k) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ k)
            have hle0 : u k ≤ 0 := by rw [← h0, ← hs]; exact hle
            exact Nat.eq_zero_of_le_zero hle0
          subst hu0
          intro a _
          rw [← mul_one a]
          refine Ideal.mul_mem_left _ a (Ideal.subset_span ⟨0, mdeg_zero col, hmonom_zero⟩)
        · have hex : ∃ k : Fin (n + 1), 0 < u k := by
            by_contra hall
            push_neg at hall
            have : ∑ k : Fin (n + 1), u k = 0 :=
              Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (hall k)
            omega
          obtain ⟨k, hk⟩ := hex
          let u' : Fin (n + 1) → ℕ := Function.update u k (u k - 1)
          have hu_eq : u = Pi.single k 1 + u' := by
            ext i
            by_cases hi : i = k
            · subst hi; simp [u']; omega
            · simp [u', hi, Pi.single_eq_of_ne hi]
          have hs' : ∑ i : Fin (n + 1), u' i < s := by
            have : ∑ i : Fin (n + 1), u i = 1 + ∑ i : Fin (n + 1), u' i := by
              conv_lhs => rw [hu_eq]
              simp only [Pi.add_apply, Finset.sum_add_distrib]
              rw [Finset.sum_eq_single k (fun i _ hi => Pi.single_eq_of_ne hi 1)
                (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same]
            omega
          have hih := ih (∑ i, u' i) hs' u' rfl
          rw [hu_eq, idealProd_add, idealProd_single]
          intro a ha
          refine Submodule.mul_induction_on ha (fun r hr y hy => ?_) (fun _ _ hx hy => Ideal.add_mem _ hx hy)
          rw [hgen_span k] at hr
          have hy' := hih hy
          refine Submodule.span_induction (p := fun r _ => r * y ∈ Ideal.span _)
            (fun r hr => ?_) (by simp) (fun r₁ r₂ _ _ h₁ h₂ => by rw [add_mul]; exact Ideal.add_mem _ h₁ h₂)
            (fun c r _ h => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c h) hr
          rcases hr with ⟨j, rfl⟩
          refine Submodule.span_induction (p := fun y _ => gen k j * y ∈ Ideal.span _)
            (fun y hy => ?_) (by simp) (fun y₁ y₂ _ _ h₁ h₂ => by rw [mul_add]; exact Ideal.add_mem _ h₁ h₂)
            (fun c y _ h => by rw [smul_eq_mul, ← mul_assoc, mul_comm (gen k j) c, mul_assoc]; exact Ideal.mul_mem_left _ c h) hy'
          rcases hy with ⟨d, hd, rfl⟩
          apply Ideal.subset_span
          refine ⟨Finsupp.single ⟨k, j⟩ 1 + d, ?_, ?_⟩
          · rw [mdeg_add, mdeg_single, hd]
          · rw [hmonom_add, hmonom_single]
    refine ⟨⟨{gen0}, ?_⟩⟩
    rw [eq_top_iff]
    intro m hm_top
    clear hm_top
    induction m using DFinsupp.induction with
    | h0 => exact Submodule.zero_mem _
    | ha u x m _ _ ih =>
      refine Submodule.add_mem _ ?_ ih
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ x
      have ha' := hspan_prod u ha
      have hsub : Ideal.span {a : A | ∃ d : σ →₀ ℕ, mdeg col d = u ∧ monomVal d = a} ≤
          idealProd I J u := by
        rw [Ideal.span_le]
        rintro _ ⟨d, rfl, rfl⟩
        exact hmonom_mem d
      have hmem_span : ∀ a (ha_span : a ∈ Ideal.span {a : A | ∃ d : σ →₀ ℕ, mdeg col d = u ∧ monomVal d = a}),
          DFinsupp.single (β := fun w => idealQuot I J w) u (Submodule.Quotient.mk ⟨a, hsub ha_span⟩) ∈
            Submodule.span (MvPolynomial σ B) ({gen0} : Set M) := by
        intro a ha_span
        refine Submodule.span_induction
          (p := fun a ha_span =>
            DFinsupp.single (β := fun w => idealQuot I J w) u (Submodule.Quotient.mk ⟨a, hsub ha_span⟩) ∈
              Submodule.span (MvPolynomial σ B) ({gen0} : Set M))
          (fun a ha_set => ?_)
          (by
            have : (Submodule.Quotient.mk ⟨0, hsub (Submodule.zero_mem _)⟩ : idealQuot I J u) = 0 := rfl
            rw [this, DFinsupp.single_zero]
            exact Submodule.zero_mem _)
          (fun a₁ a₂ ha₁ ha₂ h₁ h₂ => by
            have hadd : (Submodule.Quotient.mk ⟨a₁ + a₂, hsub (Submodule.add_mem _ ha₁ ha₂)⟩ : idealQuot I J u) =
                Submodule.Quotient.mk ⟨a₁, hsub ha₁⟩ + Submodule.Quotient.mk ⟨a₂, hsub ha₂⟩ := rfl
            rw [hadd, DFinsupp.single_add]
            exact Submodule.add_mem _ h₁ h₂)
          (fun c a ha_s h => by
            have hsmul : DFinsupp.single (β := fun w => idealQuot I J w) u
                (Submodule.Quotient.mk ⟨c • a, hsub (Submodule.smul_mem _ c ha_s)⟩) =
                (MvPolynomial.C (Ideal.Quotient.mk I c) : MvPolynomial σ B) •
                  DFinsupp.single (β := fun w => idealQuot I J w) u (Submodule.Quotient.mk ⟨a, hsub ha_s⟩) := by
              rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, ← DFinsupp.single_smul]
              congr 1
            rw [hsmul]
            exact Submodule.smul_mem _ _ h)
          ha_span
        rcases ha_set with ⟨d, hd, rfl⟩
        have hsmul : (MvPolynomial.monomial d (1 : B) : MvPolynomial σ B) • gen0 =
            DFinsupp.single (β := fun w => idealQuot I J w) u
              (Submodule.Quotient.mk ⟨monomVal d, hsub (Ideal.subset_span ⟨d, hd, rfl⟩)⟩) := by
          show polySmul (MvPolynomial.monomial d 1) gen0 = _
          rw [hpolySmul_monomial, one_smul, hmulShiftM_single, mulShiftPiece_mk]
          have hcast : ∀ (w : Fin (n + 1) → ℕ) (hw : w = u)
              (z₁ : idealProd I J w) (z₂ : idealProd I J u) (_ : z₁.1 = z₂.1),
              DFinsupp.single (β := fun w => idealQuot I J w) w (Submodule.Quotient.mk z₁) =
                DFinsupp.single (β := fun w => idealQuot I J w) u (Submodule.Quotient.mk z₂) := by
            intro w hw; subst hw; intro z₁ z₂ hz
            have : z₁ = z₂ := Subtype.ext hz
            rw [this]
          exact hcast (0 + mdeg col d) (by rw [zero_add, hd]) _ _ (mul_one _)
        rw [← hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton gen0))
      simpa using hmem_span a ha'
  -- Build GradedMod B col M
  let decompM : M →ₗ[B] ((Fin (n + 1) → ℕ) →₀ M) :=
    { toFun := fun m =>
        Finsupp.onFinset m.support (fun u => DFinsupp.single u (m u))
          (fun u hu => by
            rw [DFinsupp.mem_support_toFun]
            intro h0
            apply hu
            rw [h0, DFinsupp.single_zero])
      map_add' := fun m₁ m₂ => Finsupp.ext fun u => by
        change DFinsupp.single u ((m₁ + m₂) u) = DFinsupp.single u (m₁ u) + DFinsupp.single u (m₂ u)
        rw [DFinsupp.add_apply, DFinsupp.single_add]
      map_smul' := fun b m => Finsupp.ext fun u => by
        change DFinsupp.single u ((b • m) u) = b • DFinsupp.single u (m u)
        rw [DFinsupp.smul_apply, ← DFinsupp.single_smul] }
  let GM : GradedMod B col M :=
    { piece := fun u => LinearMap.range (DFinsupp.lsingle (R := B) u)
      decomp := decompM
      decomp_mem := fun m u => ⟨m u, rfl⟩
      decomp_of_mem := fun u x hx => by
        rcases hx with ⟨y, rfl⟩
        refine Finsupp.ext fun v => ?_
        change DFinsupp.single v ((DFinsupp.single u y) v) = Finsupp.single u (DFinsupp.single u y) v
        rw [Finsupp.single_apply]
        by_cases huv : u = v
        · subst huv; rw [if_pos rfl, DFinsupp.single_eq_same]
        · rw [if_neg huv, DFinsupp.single_eq_of_ne (Ne.symm huv), DFinsupp.single_zero]
      sum_decomp := fun m => by
        rw [Finsupp.sum]
        have hsupp : (decompM m).support = m.support := by
          ext u
          rw [Finsupp.mem_support_iff, DFinsupp.mem_support_toFun]
          change DFinsupp.single u (m u) ≠ 0 ↔ m u ≠ 0
          simp
        rw [hsupp]
        exact DFinsupp.sum_single (f := m)
      X_smul_mem := fun s u x hx => by
        rcases hx with ⟨y, rfl⟩
        show polySmul (MvPolynomial.X s) (DFinsupp.single u y) ∈ _
        rw [MvPolynomial.X, hpolySmul_monomial, one_smul, hmulShiftM_single]
        have hdeg : mdeg col (Finsupp.single s 1) = Pi.single (col s) 1 := mdeg_single col s 1
        refine ⟨Eq.ndrec (motive := fun w => idealQuot I J w)
          (mulShiftPiece I J (mdeg col (Finsupp.single s 1)) (monomVal (Finsupp.single s 1))
            (hmonom_mem (Finsupp.single s 1)) u y) (congr_arg (u + ·) hdeg), ?_⟩
        have hcast : ∀ (w₁ w₂ : Fin (n + 1) → ℕ) (hw : w₁ = w₂) (z : idealQuot I J w₁),
            DFinsupp.single w₂ (Eq.ndrec (motive := fun w => idealQuot I J w) z hw) =
              DFinsupp.single w₁ z := by
          rintro _ _ rfl _; rfl
        exact hcast _ _ (congr_arg (u + ·) hdeg) _
      finite := hM_fin }
  obtain ⟨P, N, hP⟩ := exists_hilbert_poly (Fintype.card σ) col le_rfl GM
  refine ⟨P, N, fun u hu => ?_⟩
  have hlen_eq : Module.length A (idealQuot I J u) = Module.length B (GM.piece u) := by
    rw [Module.length_eq_of_surjective (R := B) Ideal.Quotient.mk_surjective]
    let e : idealQuot I J u ≃ₗ[B] GM.piece u :=
      LinearEquiv.ofInjective (DFinsupp.lsingle (R := B) u) DFinsupp.single_injective
    exact e.length_eq
  rw [hlen_eq]
  exact ⟨GM.length_ne_top u, hP u hu⟩
