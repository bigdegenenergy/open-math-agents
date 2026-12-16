import OMAStatements.S_mo_321330
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

open OMA.S_mo_321330

namespace OMA.P_mo_321330

open Filter Topology

section BasicWeight

lemma laurentWeight_ge_one {n : ℕ} {s : ℝ} (hs : 1 ≤ s) (α : Fin n → ℤ) :
    1 ≤ laurentWeight s α :=
  one_le_pow₀ hs

lemma laurentWeight_pos {n : ℕ} {s : ℝ} (hs : 1 ≤ s) (α : Fin n → ℤ) :
    0 < laurentWeight s α :=
  lt_of_lt_of_le one_pos (laurentWeight_ge_one hs α)

lemma laurentWeight_nonneg {n : ℕ} {s : ℝ} (hs : 1 ≤ s) (α : Fin n → ℤ) :
    0 ≤ laurentWeight s α :=
  (laurentWeight_pos hs α).le

@[simp]
lemma laurentWeight_zero {n : ℕ} (s : ℝ) :
    laurentWeight s (0 : Fin n → ℤ) = 1 := by
  simp [laurentWeight]

lemma laurentWeight_add_le {n : ℕ} {s : ℝ} (hs : 1 ≤ s) (α β : Fin n → ℤ) :
    laurentWeight s (α + β) ≤ laurentWeight s α * laurentWeight s β := by
  unfold laurentWeight
  rw [← pow_add]
  apply pow_le_pow_right₀ hs
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [Pi.add_apply] using Int.natAbs_add_le (α i) (β i)

lemma laurentWeight_mono {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (α : Fin n → ℤ) :
    laurentWeight s α ≤ laurentWeight t α :=
  pow_le_pow_left₀ hs hst _

end BasicWeight

section SeriesAlgebra

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable {n : ℕ} {s : ℝ}

lemma poly_ext {f g : PolyannulusSeries K n s} (h : ∀ α, f.coeff α = g.coeff α) : f = g := by
  cases f
  cases g
  simp only [PolyannulusSeries.mk.injEq]
  exact funext h

lemma poly_bddAbove (f : PolyannulusSeries K n s) :
    BddAbove (Set.range fun α => ‖f.coeff α‖ * laurentWeight s α) :=
  f.tendsto_zero.bddAbove_range_of_cofinite

lemma term_le_gaussNorm (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    ‖f.coeff α‖ * laurentWeight s α ≤ gaussNorm f :=
  le_ciSup (poly_bddAbove f) α

lemma coeff_norm_le_gaussNorm (hs : 1 ≤ s) (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    ‖f.coeff α‖ ≤ gaussNorm f := by
  have h1 : ‖f.coeff α‖ ≤ ‖f.coeff α‖ * laurentWeight s α :=
    le_mul_of_one_le_right (norm_nonneg _) (laurentWeight_ge_one hs α)
  exact h1.trans (term_le_gaussNorm f α)

lemma gaussNorm_nonneg (hs : 1 ≤ s) (f : PolyannulusSeries K n s) : 0 ≤ gaussNorm f :=
  le_trans (mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs 0)) (term_le_gaussNorm f 0)

lemma gaussNorm_eq_zero_iff (hs : 1 ≤ s) (f : PolyannulusSeries K n s) :
    gaussNorm f = 0 ↔ f.coeff = 0 := by
  constructor
  · intro hf
    ext α
    have hle : ‖f.coeff α‖ * laurentWeight s α ≤ 0 := hf ▸ term_le_gaussNorm f α
    have hge : 0 ≤ ‖f.coeff α‖ * laurentWeight s α :=
      mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs α)
    have heq : ‖f.coeff α‖ * laurentWeight s α = 0 := le_antisymm hle hge
    rcases mul_eq_zero.mp heq with h0 | h0
    · exact norm_eq_zero.mp h0
    · exact absurd h0 (laurentWeight_pos hs α).ne'
  · intro hf
    have hle : gaussNorm f ≤ 0 := by
      unfold gaussNorm
      refine ciSup_le fun α => ?_
      simp [hf]
    exact le_antisymm hle (gaussNorm_nonneg hs f)

lemma coeff_tendsto_zero (hs : 1 ≤ s) (f : PolyannulusSeries K n s) :
    Tendsto f.coeff cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds f.tendsto_zero
    (fun _ => norm_nonneg _) (fun α => ?_)
  exact le_mul_of_one_le_right (norm_nonneg _) (laurentWeight_ge_one hs α)

lemma coeff_summable (hs : 1 ≤ s) (f : PolyannulusSeries K n s) :
    Summable f.coeff :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (coeff_tendsto_zero hs f)

noncomputable def polyZero (K : Type*) [NontriviallyNormedField K] (n : ℕ) (s : ℝ) :
    PolyannulusSeries K n s where
  coeff := 0
  tendsto_zero := by
    simp only [Pi.zero_apply, norm_zero, zero_mul]
    exact tendsto_const_nhds

noncomputable def polyOne (K : Type*) [NontriviallyNormedField K] (n : ℕ) (s : ℝ) :
    PolyannulusSeries K n s where
  coeff α := if α = 0 then 1 else 0
  tendsto_zero := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_cofinite_ne (0 : Fin n → ℤ)] with α hα
    simp [hα]

noncomputable def polySingle (K : Type*) [NontriviallyNormedField K] (n : ℕ) (s : ℝ)
    (α : Fin n → ℤ) (a : K) : PolyannulusSeries K n s where
  coeff β := if β = α then a else 0
  tendsto_zero := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_cofinite_ne α] with β hβ
    simp [hβ]

noncomputable def polyAdd (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) :
    PolyannulusSeries K n s where
  coeff α := f.coeff α + g.coeff α
  tendsto_zero := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((f.tendsto_zero.add g.tendsto_zero).trans_eq (congrArg 𝓝 (add_zero 0)))
      (fun α => mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs α))
      (fun α => ?_)
    dsimp only
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (laurentWeight_nonneg hs α)

noncomputable def polyNeg (f : PolyannulusSeries K n s) : PolyannulusSeries K n s where
  coeff α := -f.coeff α
  tendsto_zero := by
    simpa only [norm_neg] using f.tendsto_zero

noncomputable def polySub (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) :
    PolyannulusSeries K n s where
  coeff α := f.coeff α - g.coeff α
  tendsto_zero := by
    have h := (polyAdd hs f (polyNeg g)).tendsto_zero
    simpa only [polyAdd, polyNeg, ← sub_eq_add_neg] using h

noncomputable def polySmul (c : K) (f : PolyannulusSeries K n s) :
    PolyannulusSeries K n s where
  coeff α := c * f.coeff α
  tendsto_zero := by
    have h : Tendsto (fun α => ‖c‖ * (‖f.coeff α‖ * laurentWeight s α)) cofinite (𝓝 (‖c‖ * 0)) :=
      tendsto_const_nhds.mul f.tendsto_zero
    rw [mul_zero] at h
    simpa only [norm_mul, mul_assoc] using h

@[simp]
lemma polyOne_coeff (α : Fin n → ℤ) :
    (polyOne K n s).coeff α = if α = 0 then (1 : K) else 0 := rfl

@[simp]
lemma polySmul_coeff (c : K) (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    (polySmul c f).coeff α = c * f.coeff α := rfl

lemma mulTerm_summable (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) (γ : Fin n → ℤ) :
    Summable (fun α => f.coeff α * g.coeff (γ - α)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun α => ‖f.coeff α‖ * gaussNorm g) cofinite (𝓝 (0 * gaussNorm g)) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp (coeff_tendsto_zero hs f)).mul_const _
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) (fun α => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (coeff_norm_le_gaussNorm hs g (γ - α)) (norm_nonneg _)

lemma mulCoeff_tendsto_zero (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) :
    Tendsto (fun γ => ‖∑' α : Fin n → ℤ, f.coeff α * g.coeff (γ - α)‖ * laurentWeight s γ)
      cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M := max (gaussNorm f) (gaussNorm g) + 1
  have hM : 0 < M := by
    have := gaussNorm_nonneg hs f
    linarith [le_max_left (gaussNorm f) (gaussNorm g)]
  have hfM : gaussNorm f < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hgM : gaussNorm g < M := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  set δ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hS1 : {α : Fin n → ℤ | δ ≤ ‖f.coeff α‖ * laurentWeight s α}.Finite := by
    have h1 := (Metric.tendsto_nhds.mp f.tendsto_zero) δ hδ
    rw [Filter.eventually_cofinite] at h1
    refine h1.subset fun α hα => ?_
    simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, not_lt]
    rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs α))]
  have hS2 : {β : Fin n → ℤ | δ ≤ ‖g.coeff β‖ * laurentWeight s β}.Finite := by
    have h2 := (Metric.tendsto_nhds.mp g.tendsto_zero) δ hδ
    rw [Filter.eventually_cofinite] at h2
    refine h2.subset fun β hβ => ?_
    simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, not_lt]
    rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs β))]
  have hS : (Set.image2 (· + ·)
      {α : Fin n → ℤ | δ ≤ ‖f.coeff α‖ * laurentWeight s α}
      {β : Fin n → ℤ | δ ≤ ‖g.coeff β‖ * laurentWeight s β}).Finite :=
    hS1.image2 _ hS2
  rw [Filter.eventually_cofinite]
  refine hS.subset fun γ hγ₀ => ?_
  by_contra hγ
  simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, not_lt] at hγ₀
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs γ))] at hγ₀
  have hbound : ∀ α : Fin n → ℤ,
      ‖f.coeff α * g.coeff (γ - α)‖ * laurentWeight s γ ≤ ε / 2 := by
    intro α
    have hw : laurentWeight s γ ≤ laurentWeight s α * laurentWeight s (γ - α) := by
      have := laurentWeight_add_le hs α (γ - α)
      rwa [add_sub_cancel] at this
    have h1 : ‖f.coeff α * g.coeff (γ - α)‖ * laurentWeight s γ ≤
        (‖f.coeff α‖ * laurentWeight s α) * (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α)) := by
      rw [norm_mul]
      calc ‖f.coeff α‖ * ‖g.coeff (γ - α)‖ * laurentWeight s γ
          ≤ ‖f.coeff α‖ * ‖g.coeff (γ - α)‖ * (laurentWeight s α * laurentWeight s (γ - α)) :=
            mul_le_mul_of_nonneg_left hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (‖f.coeff α‖ * laurentWeight s α) * (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α)) := by
            ring
    by_cases hα1 : δ ≤ ‖f.coeff α‖ * laurentWeight s α
    · by_cases hα2 : δ ≤ ‖g.coeff (γ - α)‖ * laurentWeight s (γ - α)
      · exact False.elim (hγ ⟨α, hα1, γ - α, hα2, add_sub_cancel α γ⟩)
      · push_neg at hα2
        refine h1.trans ?_
        calc (‖f.coeff α‖ * laurentWeight s α) * (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α))
            ≤ M * δ := mul_le_mul ((term_le_gaussNorm f α).trans hfM.le) hα2.le
              (mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs (γ - α))) hM.le
          _ = ε / 2 := by dsimp [δ]; field_simp
    · push_neg at hα1
      refine h1.trans ?_
      calc (‖f.coeff α‖ * laurentWeight s α) * (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α))
          ≤ δ * M := mul_le_mul hα1.le ((term_le_gaussNorm g (γ - α)).trans hgM.le)
            (mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs (γ - α))) hδ.le
        _ = ε / 2 := by dsimp [δ]; field_simp
  have htsum : ‖∑' α : Fin n → ℤ, f.coeff α * g.coeff (γ - α)‖ ≤
      (ε / 2) / laurentWeight s γ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun α => ?_
    rw [le_div_iff₀ (laurentWeight_pos hs γ)]
    exact hbound α
  have hfinal : ‖∑' α : Fin n → ℤ, f.coeff α * g.coeff (γ - α)‖ * laurentWeight s γ ≤ ε / 2 :=
    (le_div_iff₀ (laurentWeight_pos hs γ)).mp htsum
  linarith

noncomputable def polyMul (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) :
    PolyannulusSeries K n s where
  coeff γ := ∑' α : Fin n → ℤ, f.coeff α * g.coeff (γ - α)
  tendsto_zero := mulCoeff_tendsto_zero hs f g

lemma gaussNorm_add_le_max (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) :
    gaussNorm (polyAdd hs f g) ≤ max (gaussNorm f) (gaussNorm g) := by
  unfold gaussNorm
  refine ciSup_le fun α => ?_
  have h1 : ‖f.coeff α + g.coeff α‖ ≤ max ‖f.coeff α‖ ‖g.coeff α‖ :=
    IsUltrametricDist.norm_add_le_max _ _
  have h2 : ‖f.coeff α + g.coeff α‖ * laurentWeight s α ≤
      max (‖f.coeff α‖ * laurentWeight s α) (‖g.coeff α‖ * laurentWeight s α) := by
    calc ‖f.coeff α + g.coeff α‖ * laurentWeight s α
        ≤ max ‖f.coeff α‖ ‖g.coeff α‖ * laurentWeight s α :=
          mul_le_mul_of_nonneg_right h1 (laurentWeight_nonneg hs α)
      _ = max (‖f.coeff α‖ * laurentWeight s α) (‖g.coeff α‖ * laurentWeight s α) :=
          max_mul_of_nonneg _ _ (laurentWeight_nonneg hs α)
  exact h2.trans (max_le_max (term_le_gaussNorm f α) (term_le_gaussNorm g α))

lemma gaussNorm_mul_le (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) :
    gaussNorm (polyMul hs f g) ≤ gaussNorm f * gaussNorm g := by
  unfold gaussNorm
  refine ciSup_le fun γ => ?_
  have hwpos := laurentWeight_pos hs γ
  rw [← le_div_iff₀ hwpos]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun α => ?_
  rw [le_div_iff₀ hwpos, norm_mul]
  have hw : laurentWeight s γ ≤ laurentWeight s α * laurentWeight s (γ - α) := by
    have := laurentWeight_add_le hs α (γ - α)
    rwa [add_sub_cancel] at this
  calc ‖f.coeff α‖ * ‖g.coeff (γ - α)‖ * laurentWeight s γ
      ≤ ‖f.coeff α‖ * ‖g.coeff (γ - α)‖ * (laurentWeight s α * laurentWeight s (γ - α)) :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖f.coeff α‖ * laurentWeight s α) * (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α)) := by
        ring
    _ ≤ gaussNorm f * gaussNorm g :=
        mul_le_mul (term_le_gaussNorm f α) (term_le_gaussNorm g (γ - α))
          (mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs (γ - α))) (gaussNorm_nonneg hs f)

lemma gaussNorm_smul (hs : 1 ≤ s) (c : K) (f : PolyannulusSeries K n s) :
    gaussNorm (polySmul c f) = ‖c‖ * gaussNorm f := by
  by_cases hc : c = 0
  · subst hc
    have h0 : polySmul (0 : K) f = polyZero K n s := by
      apply poly_ext
      intro α
      simp [polySmul, polyZero]
    rw [h0, norm_zero, zero_mul]
    exact (gaussNorm_eq_zero_iff hs _).mpr rfl
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm ?_ ?_
    · unfold gaussNorm
      refine ciSup_le fun α => ?_
      dsimp only [polySmul]
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (term_le_gaussNorm f α) hcpos.le
    · rw [← le_div_iff₀' hcpos]
      conv_lhs => unfold gaussNorm
      refine ciSup_le fun α => ?_
      rw [le_div_iff₀' hcpos]
      have hterm := term_le_gaussNorm (polySmul c f) α
      simpa only [polySmul, norm_mul, mul_assoc] using hterm

lemma prod_coeff_summable (hs : 1 ≤ s) (f g h : PolyannulusSeries K n s) (δ : Fin n → ℤ) :
    Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      f.coeff p.1 * g.coeff p.2 * h.coeff (δ - (p.1 + p.2))) := by
  haveI : NonarchimedeanRing K :=
    { is_nonarchimedean := IsUltrametricDist.nonarchimedeanAddGroup.is_nonarchimedean }
  have hfg : Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) => f.coeff p.1 * g.coeff p.2) :=
    (coeff_summable hs f).mul_of_nonarchimedean (coeff_summable hs g)
  have hfg0 : Tendsto (fun p : (Fin n → ℤ) × (Fin n → ℤ) => f.coeff p.1 * g.coeff p.2)
      cofinite (𝓝 0) := hfg.tendsto_cofinite_zero
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      ‖f.coeff p.1 * g.coeff p.2‖ * gaussNorm h) cofinite (𝓝 (0 * gaussNorm h)) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hfg0).mul_const _
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) (fun p => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (coeff_norm_le_gaussNorm hs h (δ - (p.1 + p.2))) (norm_nonneg _)

lemma polyMul_assoc (hs : 1 ≤ s) (f g h : PolyannulusSeries K n s) :
    polyMul hs (polyMul hs f g) h = polyMul hs f (polyMul hs g h) := by
  apply poly_ext
  intro δ
  dsimp only [polyMul]
  have hsum := prod_coeff_summable hs f g h δ
  have h1 : (∑' γ : Fin n → ℤ, (∑' α : Fin n → ℤ, f.coeff α * g.coeff (γ - α)) * h.coeff (δ - γ)) =
      ∑' γ : Fin n → ℤ, ∑' α : Fin n → ℤ, f.coeff α * g.coeff (γ - α) * h.coeff (δ - γ) := by
    refine tsum_congr fun γ => ?_
    exact ((mulTerm_summable hs f g γ).tsum_mul_right _).symm
  have h2 : (∑' α : Fin n → ℤ, f.coeff α * ∑' β : Fin n → ℤ, g.coeff β * h.coeff (δ - α - β)) =
      ∑' α : Fin n → ℤ, ∑' β : Fin n → ℤ, f.coeff α * g.coeff β * h.coeff (δ - (α + β)) := by
    refine tsum_congr fun α => ?_
    rw [← (mulTerm_summable hs g h (δ - α)).tsum_mul_left]
    refine tsum_congr fun β => ?_
    rw [mul_assoc, sub_sub]
  rw [h1, h2]
  let e : (Fin n → ℤ) × (Fin n → ℤ) ≃ (Fin n → ℤ) × (Fin n → ℤ) :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun q => (q.2, q.1 - q.2)
      left_inv := fun ⟨α, β⟩ => by simp
      right_inv := fun ⟨γ, α⟩ => by simp }
  have hsum' : Summable (fun q : (Fin n → ℤ) × (Fin n → ℤ) =>
      f.coeff q.2 * g.coeff (q.1 - q.2) * h.coeff (δ - q.1)) := by
    refine (e.summable_iff).mp ?_
    convert hsum using 1
    ext ⟨α, β⟩
    simp [e]
  have hprod1 : (∑' q : (Fin n → ℤ) × (Fin n → ℤ),
      f.coeff q.2 * g.coeff (q.1 - q.2) * h.coeff (δ - q.1)) =
      ∑' γ : Fin n → ℤ, ∑' α : Fin n → ℤ, f.coeff α * g.coeff (γ - α) * h.coeff (δ - γ) :=
    hsum'.tsum_prod' (fun γ => hsum'.comp_injective (fun _ _ h => (Prod.ext_iff.mp h).2))
  have hprod2 : (∑' p : (Fin n → ℤ) × (Fin n → ℤ),
      f.coeff p.1 * g.coeff p.2 * h.coeff (δ - (p.1 + p.2))) =
      ∑' α : Fin n → ℤ, ∑' β : Fin n → ℤ, f.coeff α * g.coeff β * h.coeff (δ - (α + β)) :=
    hsum.tsum_prod' (fun α => hsum.comp_injective (fun _ _ h => (Prod.ext_iff.mp h).2))
  rw [← hprod1, ← hprod2]
  refine (e.tsum_eq fun q => f.coeff q.2 * g.coeff (q.1 - q.2) * h.coeff (δ - q.1)).symm.trans
    (tsum_congr fun p => ?_)
  dsimp [e]
  rw [add_sub_cancel_left]

noncomputable def polyAddCommGroup (hs : 1 ≤ s) : AddCommGroup (PolyannulusSeries K n s) :=
  letI : Zero (PolyannulusSeries K n s) := ⟨polyZero K n s⟩
  letI : Add (PolyannulusSeries K n s) := ⟨polyAdd hs⟩
  letI : Neg (PolyannulusSeries K n s) := ⟨polyNeg⟩
  { add := polyAdd hs
    add_assoc := fun f g h => poly_ext fun α => add_assoc _ _ _
    zero := polyZero K n s
    zero_add := fun f => poly_ext fun α => zero_add _
    add_zero := fun f => poly_ext fun α => add_zero _
    nsmul := nsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    neg := polyNeg
    zsmul := zsmulRec nsmulRec
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := fun f => poly_ext fun α => neg_add_cancel _
    add_comm := fun f g => poly_ext fun α => add_comm _ _ }

noncomputable def polyCommRing (hs : 1 ≤ s) : CommRing (PolyannulusSeries K n s) :=
  { polyAddCommGroup hs with
    mul := polyMul hs
    mul_assoc := polyMul_assoc hs
    one := polyOne K n s
    one_mul := fun f => by
      apply poly_ext
      intro γ
      change (∑' α, (if α = 0 then (1 : K) else 0) * f.coeff (γ - α)) = f.coeff γ
      have h : (fun α : Fin n → ℤ => (if α = 0 then (1 : K) else 0) * f.coeff (γ - α)) =
          fun α => if α = 0 then f.coeff γ else 0 := by
        ext α
        split_ifs with h0 <;> simp [h0]
      rw [h, tsum_ite_eq]
    mul_one := fun f => by
      apply poly_ext
      intro γ
      change (∑' α, f.coeff α * (if γ - α = 0 then (1 : K) else 0)) = f.coeff γ
      have h : (fun α : Fin n → ℤ => f.coeff α * (if γ - α = 0 then (1 : K) else 0)) =
          fun α => if α = γ then f.coeff γ else 0 := by
        ext α
        by_cases h0 : α = γ
        · subst h0; simp
        · have hne : γ - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
          simp [h0, hne]
      rw [h, tsum_ite_eq]
    zero_mul := fun f => by
      apply poly_ext
      intro γ
      change (∑' α, (0 : K) * f.coeff (γ - α)) = 0
      simp
    mul_zero := fun f => by
      apply poly_ext
      intro γ
      change (∑' α, f.coeff α * (0 : K)) = 0
      simp
    left_distrib := fun f g h => by
      apply poly_ext
      intro γ
      change (∑' α, f.coeff α * (g.coeff (γ - α) + h.coeff (γ - α))) =
        (∑' α, f.coeff α * g.coeff (γ - α)) + (∑' α, f.coeff α * h.coeff (γ - α))
      simp_rw [mul_add]
      exact (mulTerm_summable hs f g γ).tsum_add (mulTerm_summable hs f h γ)
    right_distrib := fun f g h => by
      apply poly_ext
      intro γ
      change (∑' α, (f.coeff α + g.coeff α) * h.coeff (γ - α)) =
        (∑' α, f.coeff α * h.coeff (γ - α)) + (∑' α, g.coeff α * h.coeff (γ - α))
      simp_rw [add_mul]
      exact (mulTerm_summable hs f h γ).tsum_add (mulTerm_summable hs g h γ)
    mul_comm := fun f g => by
      apply poly_ext
      intro γ
      change (∑' α, f.coeff α * g.coeff (γ - α)) = ∑' α, g.coeff α * f.coeff (γ - α)
      rw [← (Equiv.subLeft γ).tsum_eq]
      refine tsum_congr fun α => ?_
      simp [Equiv.subLeft, mul_comm] }

noncomputable def polyModule (hs : 1 ≤ s) :
    @Module K (PolyannulusSeries K n s) inferInstance
      (polyAddCommGroup (K := K) (n := n) hs).toAddCommMonoid :=
  letI : AddCommGroup (PolyannulusSeries K n s) := polyAddCommGroup hs
  { smul := polySmul
    one_smul := fun f => poly_ext fun α => one_mul (f.coeff α)
    mul_smul := fun c d f => poly_ext fun α => mul_assoc c d (f.coeff α)
    smul_zero := fun c => poly_ext fun _ => mul_zero c
    smul_add := fun c f g => poly_ext fun α => mul_add c (f.coeff α) (g.coeff α)
    add_smul := fun c d f => poly_ext fun α => add_mul c d (f.coeff α)
    zero_smul := fun f => poly_ext fun α => zero_mul (f.coeff α) }

noncomputable def polyNormedAddCommGroup (hs : 1 ≤ s) :
    NormedAddCommGroup (PolyannulusSeries K n s) :=
  letI : AddCommGroup (PolyannulusSeries K n s) := polyAddCommGroup hs
  letI : Module K (PolyannulusSeries K n s) := polyModule hs
  letI : Norm (PolyannulusSeries K n s) := ⟨gaussNorm⟩
  NormedAddCommGroup.ofCore
    { norm_nonneg := gaussNorm_nonneg hs
      norm_smul := fun (c : K) f => by
        change gaussNorm (polySmul c f) = ‖c‖ * gaussNorm f
        exact gaussNorm_smul hs c f
      norm_triangle := fun f g => (gaussNorm_add_le_max hs f g).trans
        (max_le_add_of_nonneg (gaussNorm_nonneg hs f) (gaussNorm_nonneg hs g))
      norm_eq_zero_iff := fun f => by
        change gaussNorm f = 0 ↔ f = 0
        rw [gaussNorm_eq_zero_iff hs f]
        exact ⟨fun h => poly_ext fun α => by simp [h]; rfl, fun h => by subst h; rfl⟩ }

end SeriesAlgebra

section SeriesInstances

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable {n : ℕ}

noncomputable def polyNormedCommRing (s : ℝ) (hs : 1 ≤ s) :
    NormedCommRing (PolyannulusSeries K n s) :=
  letI := polyNormedAddCommGroup (s := s) hs
  letI := polyCommRing (s := s) hs
  { ‹NormedAddCommGroup (PolyannulusSeries K n s)›, ‹CommRing (PolyannulusSeries K n s)› with
    norm_mul_le := fun f g => by
      change gaussNorm (polyMul hs f g) ≤ gaussNorm f * gaussNorm g
      exact gaussNorm_mul_le hs f g }

lemma polyNormedCommRing_norm (s : ℝ) (hs : 1 ≤ s) (f : PolyannulusSeries K n s) :
    @Norm.norm _ (polyNormedCommRing (K := K) (n := n) s hs).toNorm f = gaussNorm f := rfl

lemma polyNormedCommRing_mul_coeff (s : ℝ) (hs : 1 ≤ s) (f g : PolyannulusSeries K n s)
    (γ : Fin n → ℤ) :
    (@HMul.hMul _ _ _ (@instHMul _ (polyNormedCommRing (K := K) (n := n) s hs).toMul) f g).coeff γ =
      ∑' α : Fin n → ℤ, f.coeff α * g.coeff (γ - α) := rfl

lemma polyNormedCommRing_add_coeff (s : ℝ) (hs : 1 ≤ s) (f g : PolyannulusSeries K n s)
    (α : Fin n → ℤ) :
    (@HAdd.hAdd _ _ _ (@instHAdd _ (polyNormedCommRing (K := K) (n := n) s hs).toAdd) f g).coeff α =
      f.coeff α + g.coeff α := rfl

lemma polyNormedCommRing_zero_coeff (s : ℝ) (hs : 1 ≤ s) (α : Fin n → ℤ) :
    (@OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (polyNormedCommRing (K := K) (n := n) s hs).toZero)).coeff α =
      0 := by
  let := polyNormedCommRing (K := K) (n := n) s hs
  have h : ((0 : PolyannulusSeries K n s) + 0).coeff α =
      (0 : PolyannulusSeries K n s).coeff α := by
    rw [zero_add]
  erw [polyNormedCommRing_add_coeff (K := K) (n := n) s hs] at h
  simpa using h.symm

lemma polyNormedCommRing_neg_coeff (s : ℝ) (hs : 1 ≤ s) (f : PolyannulusSeries K n s)
    (α : Fin n → ℤ) :
    (@Neg.neg _ (polyNormedCommRing (K := K) (n := n) s hs).toNeg f).coeff α =
      -f.coeff α := by
  let := polyNormedCommRing (K := K) (n := n) s hs
  have h : (f + -f).coeff α = (0 : PolyannulusSeries K n s).coeff α := by
    rw [add_neg_cancel]
  erw [polyNormedCommRing_add_coeff (K := K) (n := n) s hs,
    polyNormedCommRing_zero_coeff (K := K) (n := n) s hs] at h
  exact eq_neg_of_add_eq_zero_right h

lemma polyNormedCommRing_sub_coeff (s : ℝ) (hs : 1 ≤ s) (f g : PolyannulusSeries K n s)
    (α : Fin n → ℤ) :
    (@HSub.hSub _ _ _ (@instHSub _ (polyNormedCommRing (K := K) (n := n) s hs).toSub) f g).coeff α =
      f.coeff α - g.coeff α := by
  let := polyNormedCommRing (K := K) (n := n) s hs
  rw [sub_eq_add_neg]
  erw [polyNormedCommRing_add_coeff (K := K) (n := n) s hs,
    polyNormedCommRing_neg_coeff (K := K) (n := n) s hs]
  rw [← sub_eq_add_neg]

lemma polyNormedCommRing_one_coeff (s : ℝ) (hs : 1 ≤ s) (α : Fin n → ℤ) :
    (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (polyNormedCommRing (K := K) (n := n) s hs).toOne)).coeff α =
      if α = 0 then 1 else 0 := by
  let := polyNormedCommRing (K := K) (n := n) s hs
  have hone : polyOne K n s = (1 : PolyannulusSeries K n s) := by
    have hmul : polyOne K n s * (1 : PolyannulusSeries K n s) = 1 := by
      apply poly_ext
      intro γ
      erw [polyNormedCommRing_mul_coeff (K := K) (n := n) s hs]
      have h1 : (fun β : Fin n → ℤ => (polyOne K n s).coeff β * (1 : PolyannulusSeries K n s).coeff (γ - β)) =
          fun β => if β = 0 then (1 : PolyannulusSeries K n s).coeff γ else 0 := by
        ext β
        rw [polyOne_coeff]
        by_cases hβ : β = 0
        · subst hβ; simp
        · simp [hβ]
      rw [h1, tsum_ite_eq]
    rw [mul_one] at hmul
    exact hmul
  rw [← hone]
  exact polyOne_coeff α

noncomputable def polyNormedAlgebra (s : ℝ) (hs : 1 ≤ s) :
    @NormedAlgebra K (PolyannulusSeries K n s) _
      (polyNormedCommRing s hs).toSeminormedCommRing.toSeminormedRing :=
  letI : NormedCommRing (PolyannulusSeries K n s) := polyNormedCommRing s hs
  letI : Module K (PolyannulusSeries K n s) := polyModule (s := s) hs
  { smul := polySmul
    algebraMap :=
      { toFun := fun c => polySmul c (polyOne K n s)
        map_one' := poly_ext fun α => by
          have hlhs : (polySmul (1 : K) (polyOne K n s)).coeff α =
              if α = 0 then (1 : K) else 0 := by
            rw [polySmul_coeff, polyOne_coeff]
            split_ifs <;> simp
          have hrhs : (@OfNat.ofNat _ 1
              (@One.toOfNat1 _ (polyNormedCommRing (K := K) (n := n) s hs).toOne)).coeff α =
              if α = 0 then (1 : K) else 0 :=
            polyNormedCommRing_one_coeff (K := K) (n := n) s hs α
          exact hlhs.trans hrhs.symm
        map_mul' := fun c d => poly_ext fun α => by
          have hlhs : (polySmul (c * d) (polyOne K n s)).coeff α =
              if α = 0 then c * d else 0 := by
            rw [polySmul_coeff, polyOne_coeff]
            split_ifs <;> simp
          have hrhs : (polySmul c (polyOne K n s) * polySmul d (polyOne K n s)).coeff α =
              if α = 0 then c * d else 0 := by
            erw [polyNormedCommRing_mul_coeff (K := K) (n := n) s hs]
            have h1 : (fun β : Fin n → ℤ =>
                (polySmul c (polyOne K n s)).coeff β *
                  (polySmul d (polyOne K n s)).coeff (α - β)) =
                fun β => if β = 0 then (if α = 0 then c * d else 0) else 0 := by
              ext β
              rw [polySmul_coeff, polyOne_coeff, polySmul_coeff, polyOne_coeff]
              by_cases hβ : β = 0
              · subst hβ; simp
              · simp [hβ]
            rw [h1, tsum_ite_eq]
          exact hlhs.trans hrhs.symm
        map_zero' := poly_ext fun α => by
          have hlhs : (polySmul (0 : K) (polyOne K n s)).coeff α = 0 := by
            rw [polySmul_coeff, zero_mul]
          have hrhs : (@OfNat.ofNat _ 0
              (@Zero.toOfNat0 _ (polyNormedCommRing (K := K) (n := n) s hs).toZero)).coeff α = 0 :=
            polyNormedCommRing_zero_coeff (K := K) (n := n) s hs α
          exact hlhs.trans hrhs.symm
        map_add' := fun c d => poly_ext fun α => by
          have hlhs : (polySmul (c + d) (polyOne K n s)).coeff α =
              if α = 0 then c + d else 0 := by
            rw [polySmul_coeff, polyOne_coeff]
            split_ifs <;> simp
          have hrhs : (polySmul c (polyOne K n s) + polySmul d (polyOne K n s)).coeff α =
              if α = 0 then c + d else 0 := by
            erw [polyNormedCommRing_add_coeff (K := K) (n := n) s hs]
            rw [polySmul_coeff, polyOne_coeff, polySmul_coeff, polyOne_coeff]
            split_ifs <;> simp
          exact hlhs.trans hrhs.symm }
    commutes' := fun c f => mul_comm _ _
    smul_def' := fun c f => poly_ext fun α => by
      have hlhs : (polySmul c f).coeff α = c * f.coeff α := polySmul_coeff c f α
      have hrhs : (polySmul c (polyOne K n s) * f).coeff α = c * f.coeff α := by
        erw [polyNormedCommRing_mul_coeff (K := K) (n := n) s hs]
        have h1 : (fun β : Fin n → ℤ => (polySmul c (polyOne K n s)).coeff β * f.coeff (α - β)) =
            fun β => if β = 0 then c * f.coeff α else 0 := by
          ext β
          rw [polySmul_coeff, polyOne_coeff]
          by_cases hβ : β = 0
          · subst hβ; simp
          · simp [hβ]
        rw [h1, tsum_ite_eq]
      exact hlhs.trans hrhs.symm
    norm_smul_le := fun c f => by
      erw [polyNormedCommRing_norm (K := K) (n := n) s hs,
        polyNormedCommRing_norm (K := K) (n := n) s hs]
      exact (gaussNorm_smul hs c f).le }

lemma polyNormedAlgebra_smul_coeff (s : ℝ) (hs : 1 ≤ s) (c : K)
    (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    (@HSMul.hSMul _ _ _
      (@instHSMul _ _ (polyNormedAlgebra (K := K) (n := n) s hs).toAlgebra.toSMul) c f).coeff α =
      c * f.coeff α := rfl

lemma polyNormedAlgebra_algebraMap_coeff (s : ℝ) (hs : 1 ≤ s) (c : K) (α : Fin n → ℤ) :
    (@algebraMap K (PolyannulusSeries K n s) _
      (polyNormedCommRing (K := K) (n := n) s hs).toSeminormedCommRing.toSeminormedRing.toSemiring
      (polyNormedAlgebra (K := K) (n := n) s hs).toAlgebra c).coeff α =
      if α = 0 then c else 0 := by
  rw [@Algebra.algebraMap_eq_smul_one K (PolyannulusSeries K n s) _
    (polyNormedCommRing (K := K) (n := n) s hs).toSeminormedCommRing.toSeminormedRing.toSemiring
    (polyNormedAlgebra (K := K) (n := n) s hs).toAlgebra c]
  erw [polyNormedAlgebra_smul_coeff (K := K) (n := n) s hs,
    polyNormedCommRing_one_coeff (K := K) (n := n) s hs]
  split_ifs <;> simp

lemma polyNormedCommRing_dist (s : ℝ) (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) :
    @dist (PolyannulusSeries K n s) (polyNormedCommRing (K := K) (n := n) s hs).toDist f g =
      gaussNorm (@HSub.hSub _ _ _
        (@instHSub _ (polyNormedCommRing (K := K) (n := n) s hs).toSub) f g) := by
  let := polyNormedCommRing (K := K) (n := n) s hs
  rw [dist_eq_norm, polyNormedCommRing_norm]

lemma poly_isUltrametricDist (s : ℝ) (hs : 1 ≤ s) :
    @IsUltrametricDist (PolyannulusSeries K n s) (polyNormedCommRing s hs).toDist := by
  let : NormedCommRing (PolyannulusSeries K n s) := polyNormedCommRing s hs
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun f g => ?_
  have hadd : (@HAdd.hAdd _ _ _
      (@instHAdd _ (polyNormedCommRing (K := K) (n := n) s hs).toAdd) f g) =
      polyAdd hs f g :=
    poly_ext fun α => by erw [polyNormedCommRing_add_coeff]
  rw [polyNormedCommRing_norm, polyNormedCommRing_norm, polyNormedCommRing_norm, hadd]
  exact gaussNorm_add_le_max hs f g

lemma poly_completeSpace (s : ℝ) (hs : 1 ≤ s) :
    @CompleteSpace (PolyannulusSeries K n s) (polyNormedCommRing s hs).toUniformSpace := by
  let : NormedCommRing (PolyannulusSeries K n s) := polyNormedCommRing s hs
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcoord : ∀ α : Fin n → ℤ, CauchySeq (fun m => (u m).coeff α) := by
    intro α
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk => ?_⟩
    have hd : dist (u m) (u k) < ε := hN m hm k hk
    have hle : ‖(u m).coeff α - (u k).coeff α‖ ≤ dist (u m) (u k) := by
      rw [polyNormedCommRing_dist]
      have hsub : ‖(u m).coeff α - (u k).coeff α‖ = ‖(u m - u k).coeff α‖ := by
        erw [polyNormedCommRing_sub_coeff]
      rw [hsub]
      exact coeff_norm_le_gaussNorm hs (u m - u k) α
    rw [dist_eq_norm]
    exact hle.trans_lt hd
  choose c hc using fun α => cauchySeq_tendsto_of_complete (hcoord α)
  have hlim_bound : ∀ {m : ℕ} {ε : ℝ}, (∀ k ≥ m, dist (u k) (u m) ≤ ε) →
      ∀ α : Fin n → ℤ, ‖c α - (u m).coeff α‖ * laurentWeight s α ≤ ε := by
    intro m ε hε α
    have htend : Tendsto (fun k => ‖(u k).coeff α - (u m).coeff α‖ * laurentWeight s α)
        atTop (𝓝 (‖c α - (u m).coeff α‖ * laurentWeight s α)) :=
      ((hc α).sub_const _).norm.mul_const _
    refine le_of_tendsto htend ?_
    rw [eventually_atTop]
    refine ⟨m, fun k hk => ?_⟩
    have hsub : ‖(u k).coeff α - (u m).coeff α‖ = ‖(u k - u m).coeff α‖ := by
      erw [polyNormedCommRing_sub_coeff]
    rw [hsub]
    have h1 : ‖(u k - u m).coeff α‖ * laurentWeight s α ≤ gaussNorm (u k - u m) :=
      term_le_gaussNorm (u k - u m) α
    have h2 : gaussNorm (u k - u m) = dist (u k) (u m) :=
      (polyNormedCommRing_dist (K := K) (n := n) s hs (u k) (u m)).symm
    exact h1.trans (h2 ▸ hε k hk)
  have hc_tendsto : Tendsto (fun α => ‖c α‖ * laurentWeight s α) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    have hN' : ∀ k ≥ N, dist (u k) (u N) ≤ ε / 2 := fun k hk => (hN k hk N le_rfl).le
    have hfin := Metric.tendsto_nhds.mp (u N).tendsto_zero (ε / 2) (half_pos hε)
    filter_upwards [hfin] with α hα
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs α))] at hα ⊢
    have htri : ‖c α‖ ≤ ‖c α - (u N).coeff α‖ + ‖(u N).coeff α‖ := by
      calc ‖c α‖ = ‖(c α - (u N).coeff α) + (u N).coeff α‖ := by simp
        _ ≤ ‖c α - (u N).coeff α‖ + ‖(u N).coeff α‖ := norm_add_le _ _
    have hmul : ‖c α‖ * laurentWeight s α ≤
        ‖c α - (u N).coeff α‖ * laurentWeight s α + ‖(u N).coeff α‖ * laurentWeight s α := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right htri (laurentWeight_nonneg hs α)
    have hb := hlim_bound hN' α
    linarith
  let f : PolyannulusSeries K n s := ⟨c, hc_tendsto⟩
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  have hle : dist (u m) f ≤ ε / 2 := by
    rw [polyNormedCommRing_dist]
    unfold gaussNorm
    refine ciSup_le fun α => ?_
    have hsub : (u m - f).coeff α = (u m).coeff α - c α := by
      erw [polyNormedCommRing_sub_coeff]
    rw [hsub, ← norm_neg, neg_sub]
    exact hlim_bound (fun k hk => (hN k (hm.trans hk) m hm).le) α
  linarith

end SeriesInstances

section MapsAndDense

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable {n : ℕ}

noncomputable def polySingleMonHom (s : ℝ) (hs : 1 ≤ s) :
    @MonoidHom (Multiplicative (Fin n → ℤ)) (PolyannulusSeries K n s) _
      (polyNormedCommRing s hs).toCommRing.toMonoid.toMulOneClass.toMulOne :=
  letI := polyNormedCommRing (K := K) (n := n) s hs
  { toFun := fun α => polySingle K n s α.toAdd 1
    map_one' := by
      apply poly_ext
      intro β
      erw [polyNormedCommRing_one_coeff (K := K) (n := n) s hs]
    map_mul' := fun α β => by
      apply poly_ext
      intro γ
      erw [polyNormedCommRing_mul_coeff (K := K) (n := n) s hs]
      dsimp only [polySingle]
      have h : (fun δ : Fin n → ℤ =>
          (if δ = α.toAdd then (1 : K) else 0) * (if γ - δ = β.toAdd then (1 : K) else 0)) =
          fun δ => if δ = α.toAdd then (if γ = α.toAdd + β.toAdd then (1 : K) else 0) else 0 := by
        ext δ
        by_cases hδ : δ = α.toAdd
        · by_cases hγ : γ = α.toAdd + β.toAdd
          · have hγ' : γ - δ = β.toAdd := by rw [hδ, hγ, add_sub_cancel_left]
            rw [hγ']
            simp [hδ, hγ]
          · have hne : γ - δ ≠ β.toAdd := fun h => hγ (by rw [← h, ← hδ, add_sub_cancel])
            rw [hδ] at hne
            simp [hδ, hγ, hne]
        · simp [hδ]
      rw [h, tsum_ite_eq]
      rfl }

lemma polySingleMonHom_apply (s : ℝ) (hs : 1 ≤ s) (α : Multiplicative (Fin n → ℤ))
    (β : Fin n → ℤ) :
    (polySingleMonHom s hs α).coeff β =
      if β = α.toAdd then (1 : K) else 0 := rfl

noncomputable def polySingleAlgHom (s : ℝ) (hs : 1 ≤ s) :
    @AlgHom K (TorusCoordRing K n) (PolyannulusSeries K n s) _ _
      (polyNormedCommRing s hs).toCommRing.toSemiring _ (polyNormedAlgebra s hs).toAlgebra :=
  letI := polyNormedCommRing (K := K) (n := n) s hs
  letI := polyNormedAlgebra (K := K) (n := n) s hs
  AddMonoidAlgebra.lift K (PolyannulusSeries K n s) (Fin n → ℤ)
    (polySingleMonHom s hs)

lemma polySingleAlgHom_single (s : ℝ) (hs : 1 ≤ s) (α : Fin n → ℤ) (a : K) (β : Fin n → ℤ) :
    (polySingleAlgHom (K := K) (n := n) s hs (AddMonoidAlgebra.single α a)).coeff β =
      if β = α then a else 0 := by
  let := polyNormedCommRing (K := K) (n := n) s hs
  let := polyNormedAlgebra (K := K) (n := n) s hs
  unfold polySingleAlgHom
  rw [AddMonoidAlgebra.lift_single]
  erw [polyNormedAlgebra_smul_coeff (K := K) (n := n) s hs]
  rw [polySingleMonHom_apply]
  change a * (if β = α then (1 : K) else 0) = if β = α then a else 0
  split_ifs <;> simp

lemma polySingleAlgHom_approx (s : ℝ) (hs : 1 ≤ s) (f : PolyannulusSeries K n s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : TorusCoordRing K n,
      @dist (PolyannulusSeries K n s) (polyNormedCommRing s hs).toDist
        (polySingleAlgHom (K := K) (n := n) s hs p) f < ε := by
  let := polyNormedCommRing (K := K) (n := n) s hs
  let := polyNormedAlgebra (K := K) (n := n) s hs
  have hfin : {α : Fin n → ℤ | ε / 2 ≤ ‖f.coeff α‖ * laurentWeight s α}.Finite := by
    have h1 := Metric.tendsto_nhds.mp f.tendsto_zero (ε / 2) (half_pos hε)
    rw [Filter.eventually_cofinite] at h1
    refine h1.subset fun α hα => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt]
    rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs α))]
  let S : Finset (Fin n → ℤ) := hfin.toFinset
  let p : TorusCoordRing K n := ∑ α ∈ S, AddMonoidAlgebra.single α (f.coeff α)
  refine ⟨p, ?_⟩
  have hp_coeff : ∀ β : Fin n → ℤ,
      (polySingleAlgHom (K := K) (n := n) s hs p).coeff β = if β ∈ S then f.coeff β else 0 := by
    intro β
    dsimp only [p]
    rw [map_sum]
    have hsum : ∀ (T : Finset (Fin n → ℤ)),
        (∑ α ∈ T, polySingleAlgHom (K := K) (n := n) s hs
          (AddMonoidAlgebra.single α (f.coeff α))).coeff β =
          ∑ α ∈ T, (polySingleAlgHom (K := K) (n := n) s hs
            (AddMonoidAlgebra.single α (f.coeff α))).coeff β := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        erw [polyNormedCommRing_zero_coeff]
      | @insert a T ha IH =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        erw [polyNormedCommRing_add_coeff]
        rw [IH]
    rw [hsum S]
    simp_rw [polySingleAlgHom_single, eq_comm (a := β)]
    rw [Finset.sum_ite_eq']
  have hd : dist (polySingleAlgHom (K := K) (n := n) s hs p) f ≤ ε / 2 := by
    rw [dist_eq_norm, polyNormedCommRing_norm]
    unfold gaussNorm
    refine ciSup_le fun β => ?_
    have hcoeff : (polySingleAlgHom (K := K) (n := n) s hs p - f).coeff β =
        if β ∈ S then 0 else -f.coeff β := by
      erw [polyNormedCommRing_sub_coeff]
      rw [hp_coeff β]
      split_ifs <;> simp
    rw [hcoeff]
    split_ifs with hβ
    · simpa using (half_pos hε).le
    · rw [norm_neg]
      have hnot : β ∉ {α : Fin n → ℤ | ε / 2 ≤ ‖f.coeff α‖ * laurentWeight s α} := by
        simpa [S] using hβ
      exact le_of_not_ge hnot
  exact hd.trans_lt (half_lt_self hε)

noncomputable def polyRes {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    @AlgHom K (PolyannulusSeries K n t) (PolyannulusSeries K n s) _
      (polyNormedCommRing t (hs.trans hst)).toCommRing.toSemiring
      (polyNormedCommRing s hs).toCommRing.toSemiring
      (polyNormedAlgebra t (hs.trans hst)).toAlgebra
      (polyNormedAlgebra s hs).toAlgebra :=
  let ht := hs.trans hst
  letI := polyNormedCommRing (K := K) (n := n) s hs
  letI := polyNormedCommRing (K := K) (n := n) t ht
  letI := polyNormedAlgebra (K := K) (n := n) s hs
  letI := polyNormedAlgebra (K := K) (n := n) t ht
  let toSeries : PolyannulusSeries K n t → PolyannulusSeries K n s := fun f =>
    ⟨f.coeff, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds f.tendsto_zero
      (fun α => mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs α))
      (fun α => mul_le_mul_of_nonneg_left (laurentWeight_mono (by linarith) hst α) (norm_nonneg _))⟩
  { toFun := toSeries
    map_one' := poly_ext fun α => rfl
    map_mul' := fun f g => poly_ext fun γ => rfl
    map_zero' := poly_ext fun α => rfl
    map_add' := fun f g => poly_ext fun α => rfl
    commutes' := fun c => poly_ext fun α => by
      erw [polyNormedAlgebra_algebraMap_coeff (K := K) (n := n) s hs] }

lemma polyRes_coeff {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t)
    (f : PolyannulusSeries K n t) (α : Fin n → ℤ) :
    (polyRes (K := K) (n := n) hs hst f).coeff α = f.coeff α := rfl

lemma polyRes_continuous {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    @Continuous (PolyannulusSeries K n t) (PolyannulusSeries K n s)
      (polyNormedCommRing t (hs.trans hst)).toUniformSpace.toTopologicalSpace
      (polyNormedCommRing s hs).toUniformSpace.toTopologicalSpace
      (polyRes hs hst) := by
  let ht := hs.trans hst
  let := polyNormedCommRing (K := K) (n := n) s hs
  let := polyNormedCommRing (K := K) (n := n) t ht
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hg => ?_⟩
  have hle : @dist (PolyannulusSeries K n s) (polyNormedCommRing s hs).toDist
      (polyRes hs hst g) (polyRes hs hst f) ≤
      @dist (PolyannulusSeries K n t) (polyNormedCommRing t ht).toDist g f := by
    rw [polyNormedCommRing_dist (K := K) (n := n) s hs,
      polyNormedCommRing_dist (K := K) (n := n) t ht]
    unfold gaussNorm
    refine ciSup_le fun α => ?_
    have hc : (@HSub.hSub _ _ _ (@instHSub _ (polyNormedCommRing (K := K) (n := n) s hs).toSub)
        (polyRes hs hst g) (polyRes hs hst f)).coeff α =
        (@HSub.hSub _ _ _ (@instHSub _ (polyNormedCommRing (K := K) (n := n) t ht).toSub)
          g f).coeff α := by
      rw [polyNormedCommRing_sub_coeff, polyNormedCommRing_sub_coeff, polyRes_coeff, polyRes_coeff]
    rw [hc]
    exact (mul_le_mul_of_nonneg_left (laurentWeight_mono (by linarith) hst α) (norm_nonneg _)).trans
      (term_le_gaussNorm
        (@HSub.hSub _ _ _ (@instHSub _ (polyNormedCommRing (K := K) (n := n) t ht).toSub) g f) α)
  exact hle.trans_lt hg

lemma polyRes_comp_single {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (p : TorusCoordRing K n) :
    polyRes (K := K) (n := n) hs hst (polySingleAlgHom t (hs.trans hst) p) =
      polySingleAlgHom s hs p := by
  let ht := hs.trans hst
  let := polyNormedCommRing (K := K) (n := n) s hs
  let := polyNormedCommRing (K := K) (n := n) t ht
  let := polyNormedAlgebra (K := K) (n := n) s hs
  let := polyNormedAlgebra (K := K) (n := n) t ht
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single α a =>
    apply poly_ext
    intro β
    rw [polyRes_coeff, polySingleAlgHom_single, polySingleAlgHom_single]

end MapsAndDense

section TorusMonomials

variable {K : Type u} [CommRing K]
variable {n : ℕ}

noncomputable def torusVarInv (K : Type*) [Semiring K] {n : ℕ} (i : Fin n) :
    TorusCoordRing K n :=
  AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) (1 : K)

lemma torusVar_mul_torusVarInv (i : Fin n) :
    torusVar K i * torusVarInv K i = 1 := by
  unfold torusVar torusVarInv
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  have h0 : Pi.single i (1 : ℤ) + Pi.single i (-1 : ℤ) = (0 : Fin n → ℤ) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [h0]
  rfl

lemma single_one_eq_prod (α : Fin n → ℤ) :
    AddMonoidAlgebra.single α (1 : K) =
      ∏ i : Fin n, (if 0 ≤ α i then (torusVar K i) ^ (α i).natAbs
        else (torusVarInv K i) ^ (α i).natAbs) := by
  have hsingle : ∀ (i : Fin n) (z : ℤ),
      AddMonoidAlgebra.single (Pi.single i z) (1 : K) =
        if 0 ≤ z then (torusVar K i) ^ z.natAbs else (torusVarInv K i) ^ z.natAbs := by
    intro i z
    by_cases hz : 0 ≤ z
    · rw [if_pos hz]
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      simp only [Int.natAbs_natCast]
      clear hz
      induction m with
      | zero =>
        simp only [Nat.cast_zero, Pi.single_zero, pow_zero]
        rfl
      | succ m hm =>
        rw [pow_succ, ← hm, torusVar, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
        ext j
        by_cases hj : j = i <;> simp [hj]
    · rw [if_neg hz]
      have hz' : 0 ≤ -z := by omega
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hz'
      have hzn : z = -(m : ℤ) := by omega
      rw [hzn, Int.natAbs_neg, Int.natAbs_natCast]
      clear hz hz' hm hzn
      induction m with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, Pi.single_zero, pow_zero]
        rfl
      | succ m hm =>
        rw [pow_succ, ← hm, torusVarInv, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
        ext j
        by_cases hj : j = i <;> simp [hj, add_comm]
  have hprod : ∀ (S : Finset (Fin n)),
      AddMonoidAlgebra.single (∑ i ∈ S, Pi.single i (α i)) (1 : K) =
        ∏ i ∈ S, AddMonoidAlgebra.single (Pi.single i (α i)) (1 : K) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      rfl
    | @insert a S ha IH =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← IH, AddMonoidAlgebra.single_mul_single,
        one_mul]
  calc AddMonoidAlgebra.single α (1 : K)
      = AddMonoidAlgebra.single (∑ i : Fin n, Pi.single i (α i)) (1 : K) := by
          rw [Finset.univ_sum_single]
    _ = ∏ i : Fin n, AddMonoidAlgebra.single (Pi.single i (α i)) (1 : K) := hprod Finset.univ
    _ = ∏ i : Fin n, (if 0 ≤ α i then (torusVar K i) ^ (α i).natAbs
          else (torusVarInv K i) ^ (α i).natAbs) := by
          refine Finset.prod_congr rfl fun i _ => hsingle i (α i)

end TorusMonomials

section UniversalProperty

lemma algHom_single_norm_le {K : Type u} [NontriviallyNormedField K] {n : ℕ}
    {B : Type u} [NormedCommRing B] [NormedAlgebra K B]
    (φ : TorusCoordRing K n →ₐ[K] B) {s : ℝ} (hs : 1 ≤ s)
    (hb : ∀ i : Fin n, ‖φ (torusVar K i)‖ ≤ s ∧ ‖φ (torusVarInv K i)‖ ≤ s)
    (α : Fin n → ℤ) (a : K) :
    ‖φ (AddMonoidAlgebra.single α a)‖ ≤
      (max 1 ‖(1 : B)‖) ^ (n + 1) * (‖a‖ * laurentWeight s α) := by
  set C1 := max 1 ‖(1 : B)‖
  have hC1 : 1 ≤ C1 := le_max_left _ _
  have h1C1 : ‖(1 : B)‖ ≤ C1 := le_max_right _ _
  have hs0 : 0 ≤ s := by linarith
  have hcoord : ∀ i : Fin n,
      ‖φ (if 0 ≤ α i then (torusVar K i) ^ (α i).natAbs
        else (torusVarInv K i) ^ (α i).natAbs)‖ ≤ C1 * s ^ (α i).natAbs := by
    intro i
    by_cases hm : (α i).natAbs = 0
    · rw [hm]
      split_ifs <;> (simp only [pow_zero, map_one, mul_one]; exact h1C1)
    · have hmpos : 0 < (α i).natAbs := Nat.pos_of_ne_zero hm
      split_ifs
      · rw [map_pow]
        calc ‖φ (torusVar K i) ^ (α i).natAbs‖
            ≤ ‖φ (torusVar K i)‖ ^ (α i).natAbs := norm_pow_le' _ hmpos
          _ ≤ s ^ (α i).natAbs := pow_le_pow_left₀ (norm_nonneg _) (hb i).1 _
          _ ≤ C1 * s ^ (α i).natAbs := le_mul_of_one_le_left (pow_nonneg hs0 _) hC1
      · rw [map_pow]
        calc ‖φ (torusVarInv K i) ^ (α i).natAbs‖
            ≤ ‖φ (torusVarInv K i)‖ ^ (α i).natAbs := norm_pow_le' _ hmpos
          _ ≤ s ^ (α i).natAbs := pow_le_pow_left₀ (norm_nonneg _) (hb i).2 _
          _ ≤ C1 * s ^ (α i).natAbs := le_mul_of_one_le_left (pow_nonneg hs0 _) hC1
  have hmono1 : ‖φ (AddMonoidAlgebra.single α 1)‖ ≤ C1 ^ (n + 1) * laurentWeight s α := by
    rw [single_one_eq_prod, map_prod]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, zero_add, pow_one,
        laurentWeight, Finset.sum_empty, pow_zero, mul_one]
      exact h1C1
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      calc ‖∏ i : Fin n, φ (if 0 ≤ α i then (torusVar K i) ^ (α i).natAbs
              else (torusVarInv K i) ^ (α i).natAbs)‖
          ≤ ∏ i : Fin n, ‖φ (if 0 ≤ α i then (torusVar K i) ^ (α i).natAbs
              else (torusVarInv K i) ^ (α i).natAbs)‖ := Finset.norm_prod_le' _ hne _
        _ ≤ ∏ i : Fin n, (C1 * s ^ (α i).natAbs) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hcoord i)
        _ = C1 ^ n * s ^ (∑ i : Fin n, (α i).natAbs) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
        _ ≤ C1 ^ (n + 1) * laurentWeight s α := by
            unfold laurentWeight
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs0 _)
            exact pow_le_pow_right₀ hC1 (Nat.le_succ n)
  have hsmul : AddMonoidAlgebra.single α a = a • AddMonoidAlgebra.single α (1 : K) := by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, map_smul]
  calc ‖a • φ (AddMonoidAlgebra.single α 1)‖
      ≤ ‖a‖ * ‖φ (AddMonoidAlgebra.single α 1)‖ := norm_smul_le _ _
    _ ≤ ‖a‖ * (C1 ^ (n + 1) * laurentWeight s α) :=
        mul_le_mul_of_nonneg_left hmono1 (norm_nonneg a)
    _ = C1 ^ (n + 1) * (‖a‖ * laurentWeight s α) := by ring

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable {n : ℕ}

lemma polyExtend_exists {B : Type u} [NormedCommRing B] [NormedAlgebra K B]
    [IsUltrametricDist B] [CompleteSpace B]
    (φ : TorusCoordRing K n →ₐ[K] B) {s : ℝ} (hs : 1 ≤ s)
    (hb : ∀ i : Fin n, ‖φ (torusVar K i)‖ ≤ s ∧ ‖φ (torusVarInv K i)‖ ≤ s) :
    ∃ Φ : @AlgHom K (PolyannulusSeries K n s) B _
        (polyNormedCommRing s hs).toCommRing.toSemiring _ (polyNormedAlgebra s hs).toAlgebra _,
      @Continuous _ _ (polyNormedCommRing s hs).toUniformSpace.toTopologicalSpace _ Φ ∧
      ∀ p : TorusCoordRing K n,
        Φ (polySingleAlgHom (K := K) (n := n) s hs p) = φ p := by
  let := polyNormedCommRing (K := K) (n := n) s hs
  let := polyNormedAlgebra (K := K) (n := n) s hs
  have : NonarchimedeanRing B :=
    { is_nonarchimedean := IsUltrametricDist.nonarchimedeanAddGroup.is_nonarchimedean }
  set C := (max 1 ‖(1 : B)‖) ^ (n + 1)
  have hC : 0 ≤ C := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hterm_bound : ∀ (f : PolyannulusSeries K n s) (α : Fin n → ℤ),
      ‖φ (AddMonoidAlgebra.single α (f.coeff α))‖ ≤ C * (‖f.coeff α‖ * laurentWeight s α) :=
    fun f α => algHom_single_norm_le φ hs hb α (f.coeff α)
  have hterm_summable : ∀ f : PolyannulusSeries K n s,
      Summable (fun α : Fin n → ℤ => φ (AddMonoidAlgebra.single α (f.coeff α))) := by
    intro f
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun α => C * (‖f.coeff α‖ * laurentWeight s α)) cofinite (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul f.tendsto_zero
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => norm_nonneg _) (fun α => hterm_bound f α)
  have hdouble_summable : ∀ f g : PolyannulusSeries K n s,
      Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
        φ (AddMonoidAlgebra.single (p.1 + p.2) (f.coeff p.1 * g.coeff p.2))) := by
    intro f g
    have h1 := (hterm_summable f).mul_of_nonarchimedean (hterm_summable g)
    convert h1 using 1
    ext ⟨α, β⟩
    rw [← map_mul, AddMonoidAlgebra.single_mul_single]
  let Φfun : PolyannulusSeries K n s → B :=
    fun f => ∑' α : Fin n → ℤ, φ (AddMonoidAlgebra.single α (f.coeff α))
  let Φ : PolyannulusSeries K n s →ₐ[K] B :=
    { toFun := Φfun
      map_one' := by
        dsimp [Φfun]
        have h : (fun α : Fin n → ℤ => φ (AddMonoidAlgebra.single α ((1 : PolyannulusSeries K n s).coeff α))) =
            fun α => if α = 0 then (1 : B) else 0 := by
          ext α
          rw [polyNormedCommRing_one_coeff]
          split_ifs with h0
          · subst h0
            change φ 1 = 1
            exact map_one φ
          · simp
        rw [h, tsum_ite_eq]
      map_mul' := fun f g => by
        dsimp [Φfun]
        have hrhs : (∑' α, φ (AddMonoidAlgebra.single α (f.coeff α))) *
            (∑' β, φ (AddMonoidAlgebra.single β (g.coeff β))) =
            ∑' p : (Fin n → ℤ) × (Fin n → ℤ),
              φ (AddMonoidAlgebra.single (p.1 + p.2) (f.coeff p.1 * g.coeff p.2)) := by
          rw [tsum_mul_tsum_of_nonarchimedean (hterm_summable f) (hterm_summable g)]
          refine tsum_congr fun p => ?_
          rw [← map_mul, AddMonoidAlgebra.single_mul_single]
        rw [hrhs]
        have hlhs : ∀ γ : Fin n → ℤ,
            φ (AddMonoidAlgebra.single γ ((f * g).coeff γ)) =
              ∑' α : Fin n → ℤ, φ (AddMonoidAlgebra.single γ (f.coeff α * g.coeff (γ - α))) := by
          intro γ
          rw [polyNormedCommRing_mul_coeff]
          have hs1 : ∀ a : K, φ (AddMonoidAlgebra.single γ a) = a • φ (AddMonoidAlgebra.single γ 1) := by
            intro a
            rw [← map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hs1]
          have heq_sum : (∑' α : Fin n → ℤ, f.coeff α * g.coeff (γ - α)) •
              φ (AddMonoidAlgebra.single γ 1) =
              ∑' α : Fin n → ℤ, (f.coeff α * g.coeff (γ - α)) • φ (AddMonoidAlgebra.single γ 1) :=
            ((mulTerm_summable hs f g γ).hasSum.smul_const _).tsum_eq.symm
          rw [heq_sum]
          refine tsum_congr fun α => (hs1 _).symm
        simp_rw [hlhs]
        let e : (Fin n → ℤ) × (Fin n → ℤ) ≃ (Fin n → ℤ) × (Fin n → ℤ) :=
          { toFun := fun p => (p.1 + p.2, p.1)
            invFun := fun q => (q.2, q.1 - q.2)
            left_inv := fun ⟨α, β⟩ => by simp
            right_inv := fun ⟨γ, α⟩ => by simp }
        have hd' : Summable (fun q : (Fin n → ℤ) × (Fin n → ℤ) =>
            φ (AddMonoidAlgebra.single q.1 (f.coeff q.2 * g.coeff (q.1 - q.2)))) := by
          refine (e.summable_iff).mp ?_
          convert hdouble_summable f g using 1
          ext ⟨α, β⟩
          simp [e]
        have heq_prod : (∑' p : (Fin n → ℤ) × (Fin n → ℤ),
            φ (AddMonoidAlgebra.single (p.1 + p.2) (f.coeff p.1 * g.coeff p.2))) =
            ∑' q : (Fin n → ℤ) × (Fin n → ℤ),
              φ (AddMonoidAlgebra.single q.1 (f.coeff q.2 * g.coeff (q.1 - q.2))) := by
          refine (tsum_congr fun p => ?_).trans (e.tsum_eq fun q =>
            φ (AddMonoidAlgebra.single q.1 (f.coeff q.2 * g.coeff (q.1 - q.2))))
          dsimp [e]
          rw [add_sub_cancel_left]
        rw [← hd'.tsum_prod' (fun b => hd'.comp_injective (fun _ _ h => (Prod.ext_iff.mp h).2)),
          heq_prod]
      map_zero' := by
        dsimp [Φfun]
        have h : (fun α : Fin n → ℤ => φ (AddMonoidAlgebra.single α ((0 : PolyannulusSeries K n s).coeff α))) =
            fun _ => (0 : B) := by
          ext α
          rw [polyNormedCommRing_zero_coeff]
          simp
        rw [h, tsum_zero]
      map_add' := fun f g => by
        dsimp [Φfun]
        have h : (fun α : Fin n → ℤ => φ (AddMonoidAlgebra.single α ((f + g).coeff α))) =
            fun α => φ (AddMonoidAlgebra.single α (f.coeff α)) +
              φ (AddMonoidAlgebra.single α (g.coeff α)) := by
          ext α
          rw [polyNormedCommRing_add_coeff, AddMonoidAlgebra.single_add, map_add]
        rw [h]
        exact (hterm_summable f).tsum_add (hterm_summable g)
      commutes' := fun c => by
        dsimp [Φfun]
        have h : (fun α : Fin n → ℤ =>
            φ (AddMonoidAlgebra.single α ((algebraMap K (PolyannulusSeries K n s) c).coeff α))) =
            fun α => if α = 0 then algebraMap K B c else 0 := by
          ext α
          erw [polyNormedAlgebra_algebraMap_coeff (K := K) (n := n) s hs]
          split_ifs with h0
          · subst h0
            have h1 : AddMonoidAlgebra.single (0 : Fin n → ℤ) c = c • (1 : TorusCoordRing K n) := by
              change AddMonoidAlgebra.single (0 : Fin n → ℤ) c =
                c • AddMonoidAlgebra.single (0 : Fin n → ℤ) (1 : K)
              rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [h1, map_smul, map_one, Algebra.algebraMap_eq_smul_one]
          · simp
        rw [h, tsum_ite_eq] }
  refine ⟨Φ, ?_, ?_⟩
  · rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun g hg => ?_⟩
    have hnorm : ‖Φ (g - f)‖ ≤ C * ‖g - f‖ := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le fun α => ?_
      exact (hterm_bound (g - f) α).trans
        (mul_le_mul_of_nonneg_left
          ((term_le_gaussNorm (g - f) α).trans_eq (polyNormedCommRing_norm s hs (g - f)).symm) hC)
    rw [dist_eq_norm, ← map_sub]
    calc ‖Φ (g - f)‖ ≤ C * ‖g - f‖ := hnorm
      _ ≤ (C + 1) * ‖g - f‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := by
          refine mul_lt_mul_of_pos_left ?_ (by linarith)
          simpa [dist_eq_norm, norm_neg, ← sub_eq_add_neg] using hg
      _ = ε := by field_simp
  · intro p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single α a =>
      change Φ (polySingleAlgHom s hs (AddMonoidAlgebra.single α a)) =
        φ (AddMonoidAlgebra.single α a)
      dsimp [Φ, Φfun]
      have h : (fun β : Fin n → ℤ =>
          φ (AddMonoidAlgebra.single β
            ((polySingleAlgHom s hs (AddMonoidAlgebra.single α a)).coeff β))) =
          fun β => if β = α then φ (AddMonoidAlgebra.single α a) else 0 := by
        ext β
        rw [polySingleAlgHom_single]
        split_ifs with hβ
        · subst hβ; rfl
        · simp
      rw [h, tsum_ite_eq]

lemma polyExtend_unique {B : Type u} [NormedCommRing B] [NormedAlgebra K B]
    (s : ℝ) (hs : 1 ≤ s)
    (Φ₁ Φ₂ : @AlgHom K (PolyannulusSeries K n s) B _
      (polyNormedCommRing s hs).toCommRing.toSemiring _ (polyNormedAlgebra s hs).toAlgebra _)
    (h1 : @Continuous _ _ (polyNormedCommRing s hs).toUniformSpace.toTopologicalSpace _ Φ₁)
    (h2 : @Continuous _ _ (polyNormedCommRing s hs).toUniformSpace.toTopologicalSpace _ Φ₂)
    (heq : ∀ p : TorusCoordRing K n,
      Φ₁ (polySingleAlgHom (K := K) (n := n) s hs p) =
      Φ₂ (polySingleAlgHom (K := K) (n := n) s hs p)) :
    Φ₁ = Φ₂ := by
  let := polyNormedCommRing (K := K) (n := n) s hs
  let := polyNormedAlgebra (K := K) (n := n) s hs
  apply DFunLike.coe_injective
  ext f
  by_contra hne
  have hdpos : 0 < dist (Φ₁ f) (Φ₂ f) := dist_pos.mpr hne
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := (Metric.continuous_iff.mp h1) f (dist (Φ₁ f) (Φ₂ f) / 2) (half_pos hdpos)
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := (Metric.continuous_iff.mp h2) f (dist (Φ₁ f) (Φ₂ f) / 2) (half_pos hdpos)
  have hδpos : 0 < min δ₁ δ₂ := lt_min hδ₁pos hδ₂pos
  obtain ⟨p, hp⟩ := polySingleAlgHom_approx (K := K) (n := n) s hs f hδpos
  have hp1 : dist (polySingleAlgHom (K := K) (n := n) s hs p) f < δ₁ :=
    hp.trans_le (min_le_left _ _)
  have hp2 : dist (polySingleAlgHom (K := K) (n := n) s hs p) f < δ₂ :=
    hp.trans_le (min_le_right _ _)
  have h1' := hδ₁ _ hp1
  have h2' := hδ₂ _ hp2
  have heqp := heq p
  have htri : dist (Φ₁ f) (Φ₂ f) ≤
      dist (Φ₁ ((polySingleAlgHom (K := K) (n := n) s hs) p)) (Φ₁ f) +
      dist (Φ₂ ((polySingleAlgHom (K := K) (n := n) s hs) p)) (Φ₂ f) := by
    calc dist (Φ₁ f) (Φ₂ f)
        ≤ dist (Φ₁ f) (Φ₁ ((polySingleAlgHom (K := K) (n := n) s hs) p)) +
          dist (Φ₁ ((polySingleAlgHom (K := K) (n := n) s hs) p)) (Φ₂ f) := dist_triangle _ _ _
      _ = dist (Φ₁ ((polySingleAlgHom (K := K) (n := n) s hs) p)) (Φ₁ f) +
          dist (Φ₂ ((polySingleAlgHom (K := K) (n := n) s hs) p)) (Φ₂ f) := by
          rw [dist_comm (Φ₁ f), heqp]
  linarith

end UniversalProperty

section PointsAndFailure

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable {n : ℕ}

lemma poly_hom_to_field_norm_le {r : ℝ} (hr : 1 < r) (k : ℕ)
    (φ : TorusCoordRing K n →ₐ[K] K)
    (Φ : @AlgHom K (PolyannulusSeries K n (r ^ k)) K _
      (polyNormedCommRing (r ^ k) (one_le_pow₀ hr.le)).toCommRing.toSemiring _
      (polyNormedAlgebra (r ^ k) (one_le_pow₀ hr.le)).toAlgebra _)
    (hcont : @Continuous _ _ (polyNormedCommRing (r ^ k) (one_le_pow₀ hr.le)).toUniformSpace.toTopologicalSpace _ Φ)
    (hcomp : ∀ p : TorusCoordRing K n,
      Φ (polySingleAlgHom (K := K) (n := n) (r ^ k) (one_le_pow₀ hr.le) p) = φ p)
    (α : Fin n → ℤ) :
    ‖φ (AddMonoidAlgebra.single α 1)‖ ≤ laurentWeight (r ^ k) α := by
  let s := r ^ k
  have hs : 1 ≤ s := one_le_pow₀ hr.le
  let := polyNormedCommRing (K := K) (n := n) s hs
  let := polyNormedAlgebra (K := K) (n := n) s hs
  by_contra hnot
  push Not at hnot
  set v := φ (AddMonoidAlgebra.single α 1)
  set w := laurentWeight s α
  have hw1 : 1 ≤ w := laurentWeight_ge_one hs α
  have hv1 : 1 < ‖v‖ := lt_of_le_of_lt hw1 hnot
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; linarith
  have hcpow : Tendsto (fun e : ℕ => ‖c‖ ^ e) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hc
  have hex : ∀ j : ℕ, ∃ e : ℕ, ‖v‖ ^ j < ‖c‖ ^ (e + 1) ∧ ‖c‖ ^ e ≤ ‖v‖ ^ j := by
    intro j
    have hevent := (tendsto_atTop.mp hcpow) (‖v‖ ^ j + 1)
    rw [eventually_atTop] at hevent
    obtain ⟨E, hE⟩ := hevent
    have hE' : ∃ e : ℕ, ‖v‖ ^ j < ‖c‖ ^ (e + 1) :=
      ⟨E, lt_of_lt_of_le (lt_add_one _) (hE (E + 1) (Nat.le_succ E))⟩
    classical
    refine ⟨Nat.find hE', Nat.find_spec hE', ?_⟩
    cases heq : Nat.find hE' with
    | zero =>
      simp only [pow_zero]
      exact one_le_pow₀ hv1.le
    | succ e' =>
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hE' (heq ▸ Nat.lt_succ_self e') hlt
  choose e he1 he2 using hex
  let a : ℕ → K := fun j => (c ^ e j)⁻¹
  let f : ℕ → PolyannulusSeries K n s :=
    fun j => a j • (polySingleAlgHom (K := K) (n := n) s hs (AddMonoidAlgebra.single α 1)) ^ j
  have hf_tendsto : Tendsto f atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hratio_lt : w / ‖v‖ < 1 := (div_lt_one (by linarith)).mpr hnot
    have hratio_nonneg : 0 ≤ w / ‖v‖ := div_nonneg (by linarith) (by linarith)
    have ht0 : Tendsto (fun j : ℕ => ‖c‖ * (w / ‖v‖) ^ j) atTop (𝓝 (‖c‖ * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt)
    rw [mul_zero] at ht0
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp ht0) ε hε
    refine ⟨J, fun j hj => ?_⟩
    have hnorm : ‖f j‖ ≤ ‖c‖ * (w / ‖v‖) ^ j := by
      have hfj : f j = polySingle K n s (j • α) (a j) := by
        apply poly_ext
        intro β
        dsimp [f, polySingle]
        have hpow : (polySingleAlgHom (K := K) (n := n) s hs (AddMonoidAlgebra.single α (1 : K))) ^ j =
            polySingleAlgHom (K := K) (n := n) s hs ((AddMonoidAlgebra.single α (1 : K)) ^ j) := by
          rw [map_pow]
        have hpow2 : (AddMonoidAlgebra.single α (1 : K)) ^ j =
            AddMonoidAlgebra.single (j • α) (1 : K) := by
          clear hj hpow
          induction j with
          | zero => simp; rfl
          | succ m hm =>
            rw [pow_succ, hm, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
        rw [hpow, hpow2]
        erw [polyNormedAlgebra_smul_coeff (K := K) (n := n) s hs]
        rw [polySingleAlgHom_single]
        split_ifs <;> simp
      rw [hfj, polyNormedCommRing_norm]
      have hgn : gaussNorm (polySingle K n s (j • α) (a j)) =
          ‖a j‖ * laurentWeight s (j • α) := by
        unfold gaussNorm
        refine le_antisymm (ciSup_le fun β => ?_) (le_ciSup (poly_bddAbove _) (j • α) |>.trans_eq' ?_)
        · dsimp [polySingle]
          split_ifs with hβ
          · subst hβ; rfl
          · simp; exact mul_nonneg (norm_nonneg _) (laurentWeight_nonneg hs (j • α))
        · simp [polySingle]
      rw [hgn]
      have hwt : laurentWeight s (j • α) = w ^ j := by
        have hcoord : ∀ i : Fin n, ((j • α) i).natAbs = j * (α i).natAbs := by
          intro i
          change (j • α i).natAbs = j * (α i).natAbs
          rw [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
        calc laurentWeight s (j • α)
            = s ^ ∑ i : Fin n, ((j • α) i).natAbs := rfl
          _ = s ^ ((∑ i : Fin n, (α i).natAbs) * j) := by
                rw [Finset.sum_congr rfl fun i _ => hcoord i, ← Finset.mul_sum, mul_comm j]
          _ = (s ^ ∑ i : Fin n, (α i).natAbs) ^ j := pow_mul _ _ _
      rw [hwt]
      have ha_norm : ‖a j‖ = (‖c‖ ^ e j)⁻¹ := by simp [a]
      rw [ha_norm]
      have hcp : 0 < ‖c‖ ^ e j := pow_pos (by linarith) _
      have hv_ne : ‖v‖ ^ j ≠ 0 := (pow_pos (by linarith) _).ne'
      calc (‖c‖ ^ e j)⁻¹ * w ^ j
          = (‖v‖ ^ j / ‖c‖ ^ e j) * (w / ‖v‖) ^ j := by
              rw [div_pow]; field_simp
        _ ≤ ‖c‖ * (w / ‖v‖) ^ j := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hratio_nonneg _)
              rw [div_le_iff₀ hcp]
              simpa [pow_succ'] using (he1 j).le
    have hJ' := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by linarith) (pow_nonneg hratio_nonneg _))] at hJ'
    rw [dist_zero_right]
    exact hnorm.trans_lt hJ'
  have hΦ_tendsto : Tendsto (fun j => Φ (f j)) atTop (𝓝 0) := by
    simpa [Function.comp_def, map_zero] using (hcont.tendsto 0).comp hf_tendsto
  have hΦ_ge : ∀ j : ℕ, 1 ≤ ‖Φ (f j)‖ := by
    intro j
    have hval : Φ (f j) = a j * v ^ j := by
      dsimp [f]
      rw [map_smul, map_pow]
      have hcomp' : Φ (polySingleAlgHom (K := K) (n := n) s hs (AddMonoidAlgebra.single α 1)) = v :=
        hcomp (AddMonoidAlgebra.single α 1)
      rw [hcomp', smul_eq_mul]
    rw [hval, norm_mul, norm_pow]
    have ha_norm : ‖a j‖ = (‖c‖ ^ e j)⁻¹ := by simp [a]
    rw [ha_norm]
    have hcp : 0 < ‖c‖ ^ e j := pow_pos (by linarith) _
    rw [inv_mul_eq_div, one_le_div hcp]
    exact he2 j
  have hlim_norm : Tendsto (fun j => ‖Φ (f j)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hΦ_tendsto
  have h1le0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim_norm (Eventually.of_forall hΦ_ge)
  linarith

end PointsAndFailure

section PointsOnly

variable {K : Type u} [NontriviallyNormedField K]
variable {n : ℕ}

lemma polyannulus_exhaustion (r : ℝ) (hr : 1 < r) :
    (⋃ k : ℕ, polyannulusPoints K n r k) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  rw [Set.mem_iUnion]
  have hrpow : Tendsto (fun k : ℕ => r ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  have hex : ∀ i : Fin n, ∃ k : ℕ, max ‖(x i : K)‖ ‖((x i)⁻¹ : K)‖ ≤ r ^ k := by
    intro i
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp hrpow) (max ‖(x i : K)‖ ‖((x i)⁻¹ : K)‖) |>.exists
    exact ⟨k, hk⟩
  choose ki hki using hex
  let k : ℕ := Finset.univ.sup ki
  refine ⟨k, fun i => ?_⟩
  have hle_k : ki i ≤ k := Finset.le_sup (Finset.mem_univ i)
  have hpow_mono : r ^ ki i ≤ r ^ k := pow_le_pow_right₀ hr.le hle_k
  have hmax : max ‖(x i : K)‖ ‖((x i)⁻¹ : K)‖ ≤ r ^ k := (hki i).trans hpow_mono
  have h1 : ‖(x i : K)‖ ≤ r ^ k := (le_max_left _ _).trans hmax
  have h2 : ‖((x i)⁻¹ : K)‖ ≤ r ^ k := (le_max_right _ _).trans hmax
  have hmul : ‖(x i : K)‖ * ‖((x i)⁻¹ : K)‖ = 1 := by
    rw [← norm_mul]
    simp
  have hxpos : 0 < ‖(x i : K)‖ := norm_pos_iff.mpr (Units.ne_zero (x i))
  have hrpos : 0 < r ^ k := pow_pos (by linarith) k
  have hlow : r ^ (-(k : ℤ)) ≤ ‖(x i : K)‖ := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_iff₀' hrpos, mul_comm]
    calc 1 = ‖(x i : K)‖ * ‖((x i)⁻¹ : K)‖ := hmul.symm
      _ ≤ ‖(x i : K)‖ * r ^ k := mul_le_mul_of_nonneg_left h2 hxpos.le
  exact ⟨hlow, h1⟩

lemma sphere_points_failure (r : ℝ) (hr : 1 < r) (hn : 1 ≤ n) :
    (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → Disjoint (spherePoints K n r k₁) (spherePoints K n r k₂)) ∧
    (⋃ k : ℕ, spherePoints K n r k) ≠ Set.univ := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hnorm_eq : ∀ (k : ℕ) (x : Fin n → Kˣ), x ∈ spherePoints K n r k →
      ‖(x i₀ : K)‖ = r ^ k := by
    intro k x hx
    obtain ⟨h1, h2⟩ := hx i₀
    have hmul : ‖(x i₀ : K)‖ * ‖((x i₀)⁻¹ : K)‖ = 1 := by
      rw [← norm_mul]
      simp
    have hxpos : 0 < ‖(x i₀ : K)‖ := norm_pos_iff.mpr (Units.ne_zero (x i₀))
    have hrpos : 0 < r ^ k := pow_pos (by linarith) k
    have h2' : ‖((x i₀)⁻¹ : K)‖ ≤ (r ^ k)⁻¹ := by simpa [zpow_neg, zpow_natCast] using h2
    have hlow : r ^ k ≤ ‖(x i₀ : K)‖ := by
      have : 1 ≤ ‖(x i₀ : K)‖ * (r ^ k)⁻¹ := by
        calc 1 = ‖(x i₀ : K)‖ * ‖((x i₀)⁻¹ : K)‖ := hmul.symm
          _ ≤ ‖(x i₀ : K)‖ * (r ^ k)⁻¹ := mul_le_mul_of_nonneg_left h2' hxpos.le
      rwa [← div_eq_mul_inv, one_le_div hrpos] at this
    exact le_antisymm h1 hlow
  refine ⟨?_, ?_⟩
  · intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have heq : r ^ k₁ = r ^ k₂ := (hnorm_eq k₁ x hx1).symm.trans (hnorm_eq k₂ x hx2)
    exact hne ((pow_right_strictMono₀ hr).injective heq)
  · intro huniv
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
    have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; linarith
    let u : Kˣ := (Units.mk0 c hc0)⁻¹
    have hu : ‖(u : K)‖ < 1 := by
      change ‖c⁻¹‖ < 1
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hc
    let x : Fin n → Kˣ := fun _ => u
    have hx : x ∈ ⋃ k : ℕ, spherePoints K n r k := by
      rw [huniv]
      trivial
    rw [Set.mem_iUnion] at hx
    obtain ⟨k, hk⟩ := hx
    have heq := hnorm_eq k x hk
    have hrge : 1 ≤ r ^ k := one_le_pow₀ hr.le
    change ‖(u : K)‖ = r ^ k at heq
    linarith

end PointsOnly

end OMA.P_mo_321330

theorem OMA.solution : type_of% @OMA.S_mo_321330.main := by
  intro K _ _ _ n r hr
  have hs : ∀ k : ℕ, 1 ≤ r ^ k := fun k => one_le_pow₀ hr.le
  let instRing : ∀ k : ℕ, NormedCommRing (PolyannulusSeries K n (r ^ k)) :=
    fun k => OMA.P_mo_321330.polyNormedCommRing (r ^ k) (hs k)
  let instAlg : ∀ k : ℕ, @NormedAlgebra K (PolyannulusSeries K n (r ^ k)) _
      (instRing k).toSeminormedCommRing.toSeminormedRing :=
    fun k => OMA.P_mo_321330.polyNormedAlgebra (r ^ k) (hs k)
  have instUltra : ∀ k : ℕ,
      @IsUltrametricDist (PolyannulusSeries K n (r ^ k)) (instRing k).toDist :=
    fun k => OMA.P_mo_321330.poly_isUltrametricDist (r ^ k) (hs k)
  have instCompl : ∀ k : ℕ,
      @CompleteSpace (PolyannulusSeries K n (r ^ k)) (instRing k).toUniformSpace :=
    fun k => OMA.P_mo_321330.poly_completeSpace (r ^ k) (hs k)
  let ι : ∀ k : ℕ, @AlgHom K (TorusCoordRing K n) (PolyannulusSeries K n (r ^ k)) _ _
      (instRing k).toCommRing.toSemiring _ (instAlg k).toAlgebra :=
    fun k => OMA.P_mo_321330.polySingleAlgHom (K := K) (n := n) (r ^ k) (hs k)
  let res : ∀ {k m : ℕ}, k ≤ m →
      @AlgHom K (PolyannulusSeries K n (r ^ m)) (PolyannulusSeries K n (r ^ k)) _
        (instRing m).toCommRing.toSemiring (instRing k).toCommRing.toSemiring
        (instAlg m).toAlgebra (instAlg k).toAlgebra :=
    fun {k m} hkm => OMA.P_mo_321330.polyRes (K := K) (n := n) (hs k) (pow_le_pow_right₀ hr.le hkm)
  refine ⟨instRing, instAlg, instUltra, instCompl, ι, res, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k f
    exact OMA.P_mo_321330.polyNormedCommRing_norm (r ^ k) (hs k) f
  · intro k f g γ
    exact OMA.P_mo_321330.polyNormedCommRing_mul_coeff (r ^ k) (hs k) f g γ
  · intro k α a β
    exact OMA.P_mo_321330.polySingleAlgHom_single (r ^ k) (hs k) α a β
  · intro k m hkm
    refine ⟨OMA.P_mo_321330.polyRes_continuous (hs k) (pow_le_pow_right₀ hr.le hkm),
      fun f α => OMA.P_mo_321330.polyRes_coeff (hs k) (pow_le_pow_right₀ hr.le hkm) f α,
      fun p => OMA.P_mo_321330.polyRes_comp_single (hs k) (pow_le_pow_right₀ hr.le hkm) p⟩
  · intro B _ _ _ _ φ
    have hrpow : Filter.Tendsto (fun k : ℕ => r ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hr
    have hex : ∀ i : Fin n, ∃ k : ℕ,
        max ‖φ (torusVar K i)‖ ‖φ (OMA.P_mo_321330.torusVarInv K i)‖ ≤ r ^ k := by
      intro i
      obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hrpow)
        (max ‖φ (torusVar K i)‖ ‖φ (OMA.P_mo_321330.torusVarInv K i)‖) |>.exists
      exact ⟨k, hk⟩
    choose ki hki using hex
    let k₀ : ℕ := Finset.univ.sup ki
    refine ⟨k₀, ?_, ?_⟩
    · intro k hk
      have hb : ∀ i : Fin n, ‖φ (torusVar K i)‖ ≤ r ^ k ∧
          ‖φ (OMA.P_mo_321330.torusVarInv K i)‖ ≤ r ^ k := by
        intro i
        have hle : ki i ≤ k := (Finset.le_sup (Finset.mem_univ i)).trans hk
        have hm := (hki i).trans (pow_le_pow_right₀ hr.le hle)
        exact ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
      obtain ⟨Φ, hcont, hcomp⟩ := OMA.P_mo_321330.polyExtend_exists φ (hs k) hb
      refine ⟨Φ, ⟨hcont, AlgHom.ext hcomp⟩, ?_⟩
      intro Ψ ⟨hΨcont, hΨcomp⟩
      exact OMA.P_mo_321330.polyExtend_unique (r ^ k) (hs k) Ψ Φ hΨcont hcont
        (fun p => (AlgHom.congr_fun hΨcomp p).trans (hcomp p).symm)
    · intro k m hkm Φk Φm hΦk hΦk_comp hΦm hΦm_comp
      have hcomp_eq : ∀ p : TorusCoordRing K n,
          (Φk.comp (res hkm)) (ι m p) = Φm (ι m p) := by
        intro p
        change Φk (res hkm (ι m p)) = Φm (ι m p)
        rw [OMA.P_mo_321330.polyRes_comp_single (hs k) (pow_le_pow_right₀ hr.le hkm) p]
        exact (AlgHom.congr_fun hΦk_comp p).trans (AlgHom.congr_fun hΦm_comp p).symm
      have hcont_comp : @Continuous _ _ (instRing m).toUniformSpace.toTopologicalSpace _
          (Φk.comp (res hkm)) :=
        hΦk.comp (OMA.P_mo_321330.polyRes_continuous (hs k) (pow_le_pow_right₀ hr.le hkm))
      exact OMA.P_mo_321330.polyExtend_unique (r ^ m) (hs m) (Φk.comp (res hkm)) Φm hcont_comp hΦm hcomp_eq
  · intro k φ
    constructor
    · rintro ⟨Φ, hcont, hcomp⟩ i
      have h1 : ‖φ (torusVar K i)‖ ≤ r ^ k := by
        have hle := OMA.P_mo_321330.poly_hom_to_field_norm_le hr k φ Φ hcont
          (fun p => AlgHom.congr_fun hcomp p) (Pi.single i 1)
        have hwt : laurentWeight (r ^ k) (Pi.single i (1 : ℤ)) = r ^ k := by
          simp [laurentWeight, Pi.single_apply, apply_ite Int.natAbs]
        simpa [torusVar, hwt] using hle
      have h2 : ‖φ (OMA.P_mo_321330.torusVarInv K i)‖ ≤ r ^ k := by
        have hle := OMA.P_mo_321330.poly_hom_to_field_norm_le hr k φ Φ hcont
          (fun p => AlgHom.congr_fun hcomp p) (Pi.single i (-1))
        have hwt : laurentWeight (r ^ k) (Pi.single i (-1 : ℤ)) = r ^ k := by
          simp [laurentWeight, Pi.single_apply, apply_ite Int.natAbs]
        simpa [OMA.P_mo_321330.torusVarInv, hwt] using hle
      have hmul : φ (torusVar K i) * φ (OMA.P_mo_321330.torusVarInv K i) = 1 := by
        rw [← map_mul, OMA.P_mo_321330.torusVar_mul_torusVarInv, map_one]
      have hnorm_mul : ‖φ (torusVar K i)‖ * ‖φ (OMA.P_mo_321330.torusVarInv K i)‖ = 1 := by
        rw [← norm_mul, hmul, norm_one]
      have hpos : 0 < ‖φ (torusVar K i)‖ := by
        by_contra h0
        have h0' : ‖φ (torusVar K i)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
        rw [h0', zero_mul] at hnorm_mul
        norm_num at hnorm_mul
      have hrpos : 0 < r ^ k := pow_pos (by linarith) k
      have hlow : r ^ (-(k : ℤ)) ≤ ‖φ (torusVar K i)‖ := by
        rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_iff₀' hrpos, mul_comm]
        calc 1 = ‖φ (torusVar K i)‖ * ‖φ (OMA.P_mo_321330.torusVarInv K i)‖ := hnorm_mul.symm
          _ ≤ ‖φ (torusVar K i)‖ * r ^ k := mul_le_mul_of_nonneg_left h2 hpos.le
      exact ⟨hlow, h1⟩
    · intro h
      have hb : ∀ i : Fin n, ‖φ (torusVar K i)‖ ≤ r ^ k ∧
          ‖φ (OMA.P_mo_321330.torusVarInv K i)‖ ≤ r ^ k := by
        intro i
        have hmul : φ (torusVar K i) * φ (OMA.P_mo_321330.torusVarInv K i) = 1 := by
          rw [← map_mul, OMA.P_mo_321330.torusVar_mul_torusVarInv, map_one]
        have hnorm_mul : ‖φ (torusVar K i)‖ * ‖φ (OMA.P_mo_321330.torusVarInv K i)‖ = 1 := by
          rw [← norm_mul, hmul, norm_one]
        have hrpos : 0 < r ^ k := pow_pos (by linarith) k
        have hlow : (r ^ k)⁻¹ ≤ ‖φ (torusVar K i)‖ := by
          simpa [zpow_neg, zpow_natCast] using (h i).1
        have hinv : ‖φ (OMA.P_mo_321330.torusVarInv K i)‖ ≤ r ^ k := by
          have hxpos : 0 < ‖φ (torusVar K i)‖ := lt_of_lt_of_le (inv_pos.mpr hrpos) hlow
          have heq_inv : ‖φ (OMA.P_mo_321330.torusVarInv K i)‖ = (‖φ (torusVar K i)‖)⁻¹ :=
            eq_inv_of_mul_eq_one_right hnorm_mul
          rw [heq_inv, inv_eq_one_div, div_le_iff₀ hxpos]
          calc 1 = r ^ k * (r ^ k)⁻¹ := (mul_inv_cancel₀ hrpos.ne').symm
            _ ≤ r ^ k * ‖φ (torusVar K i)‖ := mul_le_mul_of_nonneg_left hlow hrpos.le
        exact ⟨(h i).2, hinv⟩
      obtain ⟨Φ, hcont, hcomp⟩ := OMA.P_mo_321330.polyExtend_exists (B := K) φ (hs k) hb
      exact ⟨Φ, hcont, AlgHom.ext hcomp⟩
  · exact OMA.P_mo_321330.polyannulus_exhaustion r hr
  · exact OMA.P_mo_321330.sphere_points_failure r hr
