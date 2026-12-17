import OMAStatements.S_mo_458407

open OMA.S_mo_458407

namespace OMA.P_mo_458407

open CliffordAlgebra

open scoped Pointwise

noncomputable section

abbrev Q3 : QuadraticForm ℝ (Fin 3 → ℝ) := euclideanForm 3

abbrev A3 := CliffordAlgebra Q3

instance inv2 : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

def e (i : Fin 3) : A3 := ι Q3 (Pi.single i 1)

lemma Q3_apply (v : Fin 3 → ℝ) : Q3 v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
  simp [Q3, euclideanForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]

lemma ι_expand (v : Fin 3 → ℝ) : ι Q3 v = v 0 • e 0 + v 1 • e 1 + v 2 • e 2 := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [e, map_add, map_smul]

lemma e_sq (i : Fin 3) : e i * e i = 1 := by
  rw [e, ι_sq_scalar, Q3_apply]; fin_cases i <;> simp

lemma e_anti (i j : Fin 3) (h : i ≠ j) : e i * e j = -(e j * e i) := by
  have hs := ι_mul_ι_add_swap (Q := Q3) (Pi.single i 1) (Pi.single j 1)
  rw [QuadraticMap.polar, Q3_apply, Q3_apply, Q3_apply] at hs
  rw [eq_neg_iff_add_eq_zero, e, e, hs]
  have h0 : ∀ k : Fin 3, Pi.single (M := fun _ => ℝ) i 1 k * Pi.single (M := fun _ => ℝ) j 1 k = 0 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [Pi.single_apply, Ne.symm h]
    · simp [Pi.single_apply, hk]
  have h1 := h0 0
  have h2 := h0 1
  have h3 := h0 2
  simp only [Pi.add_apply] at h1 h2 h3 ⊢
  convert map_zero (algebraMap ℝ A3) using 2
  linear_combination 2 * h1 + 2 * h2 + 2 * h3

lemma s0 : e 0 * e 0 = 1 := e_sq 0
lemma s1 : e 1 * e 1 = 1 := e_sq 1
lemma s2 : e 2 * e 2 = 1 := e_sq 2
lemma a10 : e 1 * e 0 = -(e 0 * e 1) := e_anti 1 0 (by decide)
lemma a20 : e 2 * e 0 = -(e 0 * e 2) := e_anti 2 0 (by decide)
lemma a21 : e 2 * e 1 = -(e 1 * e 2) := e_anti 2 1 (by decide)
lemma s0' (x : A3) : x * e 0 * e 0 = x := by rw [mul_assoc, s0, mul_one]
lemma s1' (x : A3) : x * e 1 * e 1 = x := by rw [mul_assoc, s1, mul_one]
lemma s2' (x : A3) : x * e 2 * e 2 = x := by rw [mul_assoc, s2, mul_one]
lemma a10' (x : A3) : x * e 1 * e 0 = -(x * e 0 * e 1) := by
  rw [mul_assoc, a10, mul_neg, ← mul_assoc]
lemma a20' (x : A3) : x * e 2 * e 0 = -(x * e 0 * e 2) := by
  rw [mul_assoc, a20, mul_neg, ← mul_assoc]
lemma a21' (x : A3) : x * e 2 * e 1 = -(x * e 1 * e 2) := by
  rw [mul_assoc, a21, mul_neg, ← mul_assoc]

def ψ (a b c d : ℝ) : A3 := a • (1 : A3) + b • (e 0 * e 1) + c • (e 0 * e 2) + d • (e 1 * e 2)

def ω (a b c d : ℝ) : A3 := a • e 0 + b • e 1 + c • e 2 + d • (e 0 * e 1 * e 2)

lemma ψ_congr {a b c d a' b' c' d' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    ψ a b c d = ψ a' b' c' d' := by subst h1 h2 h3 h4; rfl

lemma mulψ (w : Fin 3 → ℝ) (a b c d : ℝ) : ι Q3 w * ψ a b c d =
    ω (w 0 * a - w 1 * b - w 2 * c) (w 0 * b + w 1 * a - w 2 * d) (w 0 * c + w 1 * d + w 2 * a)
      (w 0 * d - w 1 * c + w 2 * b) := by
  rw [ι_expand]
  simp only [ψ, ω, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    ← mul_assoc, one_mul, mul_one, neg_mul, mul_neg, smul_neg, neg_neg,
    s0, s1, s2, a10, a20, a21, s0', s1', s2', a10', a20', a21']
  module

lemma mulω (w : Fin 3 → ℝ) (a b c d : ℝ) : ι Q3 w * ω a b c d =
    ψ (w 0 * a + w 1 * b + w 2 * c) (w 0 * b - w 1 * a + w 2 * d) (w 0 * c - w 1 * d - w 2 * a)
      (w 0 * d + w 1 * c - w 2 * b) := by
  rw [ι_expand]
  simp only [ψ, ω, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    ← mul_assoc, one_mul, mul_one, neg_mul, mul_neg, smul_neg, neg_neg,
    s0, s1, s2, a10, a20, a21, s0', s1', s2', a10', a20', a21']
  module

lemma ιι (u w : Fin 3 → ℝ) : ι Q3 u * ι Q3 w =
    ψ (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) (u 0 * w 1 - u 1 * w 0) (u 0 * w 2 - u 2 * w 0)
      (u 1 * w 2 - u 2 * w 1) := by
  rw [ι_expand, ι_expand]
  simp only [ψ, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    ← mul_assoc, one_mul, mul_one, neg_mul, mul_neg, smul_neg, neg_neg,
    s0, s1, s2, a10, a20, a21, s0', s1', s2', a10', a20', a21']
  module

lemma normψ (a b c d : ℝ) : ψ a b c d * ψ a (-b) (-c) (-d) = (a*a+b*b+c*c+d*d) • (1 : A3) := by
  simp only [ψ, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    ← mul_assoc, one_mul, mul_one, neg_mul, mul_neg, smul_neg, neg_neg, neg_smul,
    s0, s1, s2, a10, a20, a21, s0', s1', s2', a10', a20', a21']
  module

lemma involute_e (i : Fin 3) : involute (e i) = -e i := involute_ι _

lemma reverse_e (i : Fin 3) : reverse (e i) = e i := reverse_ι _

lemma involute_ω (a b c d : ℝ) : involute (ω a b c d) = -ω a b c d := by
  simp only [ω, map_add, map_smul, map_mul, involute_e, neg_mul, mul_neg, neg_neg]
  module

lemma involute_ψ (a b c d : ℝ) : involute (ψ a b c d) = ψ a b c d := by
  simp only [ψ, map_add, map_smul, map_mul, map_one, involute_e, neg_mul, mul_neg, neg_neg]

lemma star_ψ (a b c d : ℝ) : star (ψ a b c d) = ψ a (-b) (-c) (-d) := by
  rw [star_def, involute_ψ]
  simp only [ψ, map_add, map_smul, reverse.map_mul, reverse.map_one, reverse_e, a10, a20, a21]
  module

lemma inv_vec (x : A3ˣ) (v : Fin 3 → ℝ) (hv : ι Q3 v = x) :
    ∃ w, ι Q3 w = ((x⁻¹ : A3ˣ) : A3) := by
  have hsq : (x : A3) * x = algebraMap ℝ A3 (Q3 v) := by rw [← hv, ι_sq_scalar]
  have hQ : Q3 v ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hsq
    have h1 : (x : A3) = x * x * ((x⁻¹ : A3ˣ) : A3) := by rw [Units.mul_inv_cancel_right]
    rw [hsq, zero_mul] at h1
    exact x.ne_zero h1
  refine ⟨(Q3 v)⁻¹ • v, ?_⟩
  rw [map_smul, hv]
  apply Units.eq_inv_of_mul_eq_one_left
  first
  | rw [smul_mul_assoc, hsq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hQ, map_one]
  | rw [mul_smul_comm, hsq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hQ, map_one]

lemma lip_form (g : A3ˣ) (hg : g ∈ lipschitzGroup Q3) :
    (∃ a b c d, (g : A3) = ψ a b c d) ∨ (∃ a b c d, (g : A3) = ω a b c d) := by
  unfold lipschitzGroup at hg
  induction hg using Subgroup.closure_induction_left with
  | one => left; exact ⟨1, 0, 0, 0, by simp [ψ]⟩
  | mul_left x hx y hy ih =>
    obtain ⟨v, hv⟩ := hx
    rw [Units.val_mul, ← hv]
    rcases ih with ⟨a, b, c, d, h⟩ | ⟨a, b, c, d, h⟩
    · right; rw [h, mulψ]; exact ⟨_, _, _, _, rfl⟩
    · left; rw [h, mulω]; exact ⟨_, _, _, _, rfl⟩
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := inv_vec x v hv
    rw [Units.val_mul, ← hw]
    rcases ih with ⟨a, b, c, d, h⟩ | ⟨a, b, c, d, h⟩
    · right; rw [h, mulψ]; exact ⟨_, _, _, _, rfl⟩
    · left; rw [h, mulω]; exact ⟨_, _, _, _, rfl⟩

lemma norm_one {N : ℝ} (h : N • (1 : A3) = 1) : N = 1 := by
  have h2 : (N - 1) • (1 : A3) = 0 := by rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 one_ne_zero

lemma spin_form (x : A3) (hx : x ∈ spinGroup Q3) :
    ∃ a b c d : ℝ, x = ψ a b c d ∧ a*a+b*b+c*c+d*d = 1 := by
  obtain ⟨g, hg, hgx⟩ := Submonoid.mem_map.mp ((spinGroup.mem_iff.mp hx).1).1
  simp only [Units.coeHom_apply] at hgx
  rcases lip_form g hg with ⟨a, b, c, d, h⟩ | ⟨a, b, c, d, h⟩
  · refine ⟨a, b, c, d, by rw [← hgx, h], ?_⟩
    have hu := spinGroup.mul_star_self_of_mem hx
    rw [← hgx, h, star_ψ, normψ] at hu
    exact norm_one hu
  · exfalso
    have hi := spinGroup.involute_eq hx
    rw [← hgx, h, involute_ω] at hi
    have h0 : ω a b c d = 0 := by
      have h2 : (2 : ℝ) • ω a b c d = 0 := by
        rw [two_smul]; nth_rewrite 1 [← hi]; exact neg_add_cancel _
      rcases smul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    exact g.ne_zero (h.trans h0)

lemma vec_unit (v : Fin 3 → ℝ) (hv : Q3 v ≠ 0) :
    ∃ g : A3ˣ, g ∈ lipschitzGroup Q3 ∧ (g : A3) = ι Q3 v := by
  refine ⟨⟨ι Q3 v, (Q3 v)⁻¹ • ι Q3 v, ?_, ?_⟩, Subgroup.subset_closure ⟨v, rfl⟩, rfl⟩
  · rw [mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hv, map_one]
  · rw [smul_mul_assoc, ι_sq_scalar, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hv, map_one]

lemma ψ_lip (a b c d : ℝ) (hN : a*a+b*b+c*c+d*d = 1) :
    ∃ g : A3ˣ, g ∈ lipschitzGroup Q3 ∧ (g : A3) = ψ a b c d := by
  suffices h : ∃ u w : Fin 3 → ℝ, Q3 u ≠ 0 ∧ Q3 w ≠ 0 ∧ ι Q3 u * ι Q3 w = ψ a b c d by
    obtain ⟨u, w, hu, hw, huw⟩ := h
    obtain ⟨g1, hg1, h1⟩ := vec_unit u hu
    obtain ⟨g2, hg2, h2⟩ := vec_unit w hw
    exact ⟨g1 * g2, mul_mem hg1 hg2, by rw [Units.val_mul, h1, h2, huw]⟩
  by_cases hcd : c = 0 ∧ d = 0
  · obtain ⟨rfl, rfl⟩ := hcd
    refine ⟨![1, 0, 0], ![a, b, 0], ?_, ?_, ?_⟩
    · rw [Q3_apply]; simp
    · rw [Q3_apply]; simp; linarith
    · rw [ιι]; apply ψ_congr <;> simp
  · have hs : c*c+d*d ≠ 0 := by
      intro h0; apply hcd; constructor <;> nlinarith [mul_self_nonneg c, mul_self_nonneg d]
    have hs2 : c^2 + d^2 ≠ 0 := by simpa [sq] using hs
    refine ⟨![(c*c+d*d)⁻¹ * c, (c*c+d*d)⁻¹ * d, 0], ![a*c-b*d, a*d+b*c, c*c+d*d], ?_, ?_, ?_⟩
    · rw [Q3_apply]
      have e1 : ∀ v : Fin 3 → ℝ, v = ![(c*c+d*d)⁻¹ * c, (c*c+d*d)⁻¹ * d, 0] →
          v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = (c*c+d*d)⁻¹ := by
        rintro v rfl; simp; field_simp
      rw [e1 _ rfl]; exact inv_ne_zero hs
    · rw [Q3_apply]; simp
      have : (a*c-b*d)*(a*c-b*d) + (a*d+b*c)*(a*d+b*c) + (c*c+d*d)*(c*c+d*d) = c*c+d*d := by
        linear_combination (c*c+d*d) * hN
      rw [this]; exact hs
    · rw [ιι]; apply ψ_congr <;> simp <;> field_simp <;> ring

lemma ψ_mem_spin (a b c d : ℝ) (hN : a*a+b*b+c*c+d*d = 1) : ψ a b c d ∈ spinGroup Q3 := by
  refine spinGroup.mem_iff.mpr ⟨pinGroup.mem_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨g, hg, hgv⟩ := ψ_lip a b c d hN
    exact Submonoid.mem_map.mpr ⟨g, hg, hgv⟩
  · rw [Unitary.mem_iff, star_ψ, normψ, hN, one_smul]
    refine ⟨?_, rfl⟩
    have := normψ a (-b) (-c) (-d)
    simp only [neg_neg, neg_mul_neg] at this
    rw [this, hN, one_smul]
  · have hev : ∀ i j, e i * e j ∈ even Q3 := fun i j => by
      have := ι_mul_ι_mem_evenOdd_zero Q3 (Pi.single i 1) (Pi.single j 1)
      rw [← even_toSubmodule] at this
      exact this
    simp only [ψ]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Subalgebra.smul_mem _ (one_mem _) _
    · exact Subalgebra.smul_mem _ (hev 0 1) _
    · exact Subalgebra.smul_mem _ (hev 0 2) _
    · exact Subalgebra.smul_mem _ (hev 1 2) _

lemma unip (a b c d : ℝ) (h : IsNilpotent (ψ a b c d - 1)) :
    a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨k, hk⟩ := h
  have hy : ψ a b c d - 1 = ψ (a-1) b c d := by
    simp only [ψ, sub_smul, one_smul]; abel
  rw [hy] at hk
  have h1 := normψ (a-1) b c d
  have h2 := normψ (a-1) (-b) (-c) (-d)
  simp only [neg_neg, neg_mul_neg] at h2
  have hc : Commute (ψ (a-1) b c d) (ψ (a-1) (-b) (-c) (-d)) := h1.trans h2.symm
  have h3 := hc.mul_pow k
  rw [hk, zero_mul, h1, smul_pow, one_pow] at h3
  rcases smul_eq_zero.mp h3 with h4 | h4
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_self_nonneg (a-1), mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d,
        eq_zero_of_pow_eq_zero h4]
  · exact absurd h4 one_ne_zero

lemma range_eq : Set.range (fun x : (spinGroup Q3).units => ((x : A3ˣ) : A3)) =
    (fun q : Fin 4 → ℝ => ψ (q 0) (q 1) (q 2) (q 3)) ''
      {q | q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3 = 1} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, b, c, d, h1, h2⟩ := spin_form _ ((Submonoid.mem_units_iff _ _).mp x.2).1
    exact ⟨![a, b, c, d], by simpa using h2, by simpa using h1.symm⟩
  · rintro ⟨q, hq, rfl⟩
    have hm := ψ_mem_spin _ _ _ _ hq
    exact ⟨⟨spinGroup.toUnits ⟨_, hm⟩,
      (Submonoid.mem_units_iff _ _).mpr ⟨hm, (⟨_, hm⟩⁻¹ : spinGroup Q3).2⟩⟩, rfl⟩

lemma sphere_compact : IsCompact {q : Fin 4 → ℝ | q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3 = 1} := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun (_ : Fin 4) => isCompact_Icc (a := (-1:ℝ)) (b := 1)))
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro q hq
    simp only [Set.mem_setOf_eq] at hq
    rw [Set.mem_univ_pi]
    intro i
    have key : ∀ t : ℝ, t * t ≤ 1 → t ∈ Set.Icc (-1:ℝ) 1 := fun t ht =>
      ⟨by nlinarith [mul_self_nonneg (t + 1)], by nlinarith [mul_self_nonneg (t - 1)]⟩
    apply key
    have p0 := mul_self_nonneg (q 0)
    have p1 := mul_self_nonneg (q 1)
    have p2 := mul_self_nonneg (q 2)
    have p3 := mul_self_nonneg (q 3)
    match i with
    | 0 => linarith
    | 1 => linarith
    | 2 => linarith
    | 3 => linarith

def Lψ : (Fin 4 → ℝ) →ₗ[ℝ] A3 where
  toFun q := ψ (q 0) (q 1) (q 2) (q 3)
  map_add' x y := by simp only [ψ, Pi.add_apply]; module
  map_smul' r x := by simp only [ψ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module

lemma ψ_cont : @Continuous (Fin 4 → ℝ) A3 _ (moduleTopology ℝ A3)
    (fun q => ψ (q 0) (q 1) (q 2) (q 3)) := by
  letI : TopologicalSpace A3 := moduleTopology ℝ A3
  haveI : ContinuousAdd A3 := ModuleTopology.continuousAdd ℝ A3
  haveI : ContinuousSMul ℝ A3 := ModuleTopology.continuousSMul ℝ A3
  exact IsModuleTopology.continuous_of_linearMap Lψ

open Complex in
def fP : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := !![(v 2 : ℂ), (v 0 : ℂ) - (v 1 : ℂ) * I; (v 0 : ℂ) + (v 1 : ℂ) * I, -(v 2 : ℂ)]
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> (try refine ⟨?_, ?_⟩) <;> ring

lemma fP_sq (v : Fin 3 → ℝ) : fP v * fP v = algebraMap ℝ _ (Q3 v) := by
  rw [Algebra.algebraMap_eq_smul_one, Q3_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fP, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> (try refine ⟨?_, ?_⟩) <;> ring

def φ : A3 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := CliffordAlgebra.lift Q3 ⟨fP, fP_sq⟩

lemma φ_e (i : Fin 3) : φ (e i) = fP (Pi.single i 1) := by
  rw [e, φ, CliffordAlgebra.lift_ι_apply]

lemma φψ00 (a b c d : ℝ) : (φ (ψ a b c d) 0 0).re = a := by
  simp only [ψ, map_add, map_smul, map_mul, map_one, φ_e]
  simp [fP, Matrix.mul_apply, Fin.sum_univ_two, Pi.single_apply]

lemma φ_cont : @Continuous A3 (Matrix (Fin 2) (Fin 2) ℂ) (moduleTopology ℝ A3) _ φ := by
  letI : TopologicalSpace A3 := moduleTopology ℝ A3
  haveI : IsModuleTopology ℝ A3 := ⟨rfl⟩
  exact IsModuleTopology.continuous_of_linearMap φ.toLinearMap

theorem key : ¬ orbitClosureProperty (spinGroup Q3) := by
  intro h
  unfold orbitClosureProperty at h
  letI tA : TopologicalSpace A3 := moduleTopology ℝ A3
  letI tG : TopologicalSpace (spinGroup Q3).units :=
    TopologicalSpace.induced (fun x : (spinGroup Q3).units => x.val.val) (moduleTopology ℝ A3)
  have hind : Topology.IsInducing (fun x : (spinGroup Q3).units => x.val.val) :=
    Topology.IsInducing.induced _
  haveI hcpt : CompactSpace (spinGroup Q3).units := by
    rw [← isCompact_univ_iff, hind.isCompact_iff, Set.image_univ]
    rw [range_eq]
    exact sphere_compact.image ψ_cont
  have h1 : DiscreteTopology (⊥ : Subgroup (spinGroup Q3).units) := inferInstance
  have h2 : CompactSpace ((spinGroup Q3).units ⧸ (⊥ : Subgroup (spinGroup Q3).units)) :=
    inferInstance
  have h3 : Maximal (abelianUnipotent (spinGroup Q3)) ⊥ := by
    refine ⟨⟨fun x hx => ?_, fun x hx y hy => ?_⟩, fun U hU _ => ?_⟩
    · rw [Subgroup.mem_bot] at hx; subst hx; simp
    · rw [Subgroup.mem_bot] at hx hy; subst hx; subst hy; exact Commute.refl 1
    · intro x hx
      rw [Subgroup.mem_bot]
      obtain ⟨a, b, c, d, hx1, hN⟩ := spin_form _ ((Submonoid.mem_units_iff _ _).mp x.2).1
      have hn := hU.1 x hx
      rw [hx1] at hn
      obtain ⟨rfl, rfl, rfl, rfl⟩ := unip a b c d hn
      apply Subtype.ext; apply Units.ext
      rw [hx1]; simp [ψ]
  have h4 : IsClosed ((⊥ : Subgroup (spinGroup Q3).units) : Set (spinGroup Q3).units) := by
    rw [Subgroup.coe_bot, isClosed_induced_iff]
    refine ⟨φ ⁻¹' {1}, isClosed_singleton.preimage φ_cont, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨a, b, c, d, hx1, hN⟩ := spin_form _ ((Submonoid.mem_units_iff _ _).mp x.2).1
      have ha := φψ00 a b c d
      rw [← hx1, hx] at ha
      simp at ha
      subst ha
      have hb : b = 0 := by nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
      have hc : c = 0 := by nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
      have hd : d = 0 := by nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
      subst hb hc hd
      apply Subtype.ext; apply Units.ext
      rw [hx1]; simp [ψ]
    · intro hx; subst hx; simp
  have h5 : closure (((⊥ : Subgroup (spinGroup Q3).units) : Set (spinGroup Q3).units) *
      ((⊥ : Subgroup (spinGroup Q3).units) : Set (spinGroup Q3).units)) =
      ((⊥ : Subgroup (spinGroup Q3).units) : Set (spinGroup Q3).units) *
      ((⊥ : Subgroup (spinGroup Q3).units) : Set (spinGroup Q3).units) := by
    have h4' := h4
    rw [Subgroup.coe_bot] at h4' ⊢
    rw [Set.singleton_mul_singleton, one_mul, h4'.closure_eq]
  have hbt := h ⊥ ⊥ ⊥ h1 h2 h3 h4 h5
  obtain ⟨x, hx⟩ : ∃ x : (spinGroup Q3).units, ((x : A3ˣ) : A3) = ψ (-1) 0 0 0 := by
    have hr : ψ (-1) 0 0 0 ∈ Set.range (fun x : (spinGroup Q3).units => ((x : A3ˣ) : A3)) := by
      rw [range_eq]; exact ⟨![-1, 0, 0, 0], by simp, by simp⟩
    exact hr
  have hx1 : x ∈ (⊥ : Subgroup (spinGroup Q3).units) := hbt ▸ Subgroup.mem_top x
  rw [Subgroup.mem_bot] at hx1
  subst hx1
  simp only [OneMemClass.coe_one, Units.val_one, ψ, neg_smul, one_smul, zero_smul,
    add_zero] at hx
  have h2' : (2 : ℝ) • (1 : A3) = 0 := by
    rw [two_smul]; nth_rewrite 1 [hx]; exact neg_add_cancel 1
  rcases smul_eq_zero.mp h2' with h6 | h6
  · norm_num at h6
  · exact one_ne_zero h6

end

end OMA.P_mo_458407

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458407.main) := by
  intro h
  exact OMA.P_mo_458407.key ((h 3).2.2 (by norm_num))
