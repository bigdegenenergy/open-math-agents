import OMAStatements.S_mo_344331
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_344331
open Filter Complex
open scoped Topology ComplexConjugate

namespace OMA.P_mo_344331

lemma hadamard_eq (a b : ℂ) (F : Finset ℂ) (s : ℂ) :
    hadamardTrunc a b F s = truncLambda a (b + ∑ ρ ∈ F, ρ⁻¹) F s := by
  unfold hadamardTrunc truncLambda
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, add_mul, Complex.exp_add, Finset.sum_mul]
  simp only [div_eq_mul_inv, mul_comm s]
  ring

lemma trunc_deriv (a c : ℂ) (F : Finset ℂ) (s : ℂ)
    (h0 : ∀ ρ ∈ F, ρ ≠ 0) (hs : ∀ ρ ∈ F, s ≠ ρ) :
    HasDerivAt (truncLambda a c F) (truncLambda a c F s * logDerivSum c F s) s := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    unfold truncLambda logDerivSum
    simpa [mul_assoc] using
      (((hasDerivAt_const_mul (x := s) c).cexp).const_mul a)
  | insert r F hr ih =>
    have hd := ih (fun ρ hρ => h0 ρ (Finset.mem_insert_of_mem hρ))
      (fun ρ hρ => hs ρ (Finset.mem_insert_of_mem hρ))
    have hd' : HasDerivAt (fun z : ℂ => 1 - z / r) (-(1 / r)) s := by
      simpa using (hasDerivAt_const s (1 : ℂ)).fun_sub ((hasDerivAt_id' s).div_const r)
    have hfactor : -(1 / r) = (1 - s / r) * (s - r)⁻¹ := by
      have hr0 := h0 r (Finset.mem_insert_self r F)
      have hsr := sub_ne_zero.mpr (hs r (Finset.mem_insert_self r F))
      field_simp
      ring
    unfold truncLambda logDerivSum at *
    simp only [Finset.prod_insert hr, Finset.sum_insert hr]
    have hfun :
        (fun z => a * Complex.exp (c * z) * ((1 - z / r) * ∏ ρ ∈ F, (1 - z / ρ))) =
          (fun z => (a * Complex.exp (c * z) * ∏ ρ ∈ F, (1 - z / ρ)) * (1 - z / r)) := by
      funext z
      ring
    rw [hfun]
    refine (hd.fun_mul hd').congr_deriv ?_
    rw [hfactor]
    ring

lemma reflection (k : ℝ) (c : ℂ) (F : Finset ℂ) (s : ℂ)
    (hF : ∀ ρ ∈ F, (k : ℂ) - conj ρ ∈ F) :
    conj (logDerivSum c F (conj s)) + logDerivSum c F ((k : ℂ) - s) =
      (2 * c.re : ℂ) := by
  have hsum : (∑ ρ ∈ F, conj ((conj s - ρ)⁻¹)) =
      ∑ ρ ∈ F, -(((k : ℂ) - s - ρ)⁻¹) := by
    let f : ℂ → ℂ := fun ρ => (k : ℂ) - conj ρ
    have hf (ρ : ℂ) : f (f ρ) = ρ := by simp [f]
    refine Finset.sum_nbij' f f hF hF (fun ρ _ => hf ρ) (fun ρ _ => hf ρ) ?_
    intro ρ _
    have harg : (k : ℂ) - s - f ρ = -(s - conj ρ) := by dsimp [f]; ring
    rw [harg, inv_neg, neg_neg]
    simp
  unfold logDerivSum
  rw [map_add, map_sum, hsum, Finset.sum_neg_distrib]
  calc
    _ = c + conj c := by ring
    _ = _ := by simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.add_conj c

lemma im_limit (c : ℂ) (F : Finset ℂ) :
    Tendsto (fun σ : ℝ => (logDerivSum c F (σ : ℂ)).im) atTop (𝓝 c.im) := by
  have h (ρ : ℂ) : Tendsto (fun σ : ℝ => ((σ : ℂ) - ρ)⁻¹) atTop (𝓝 (0 : ℂ)) :=
    Filter.tendsto_inv₀_cobounded.comp <|
      (tendsto_sub_const_cobounded ρ).comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
  have hsum : Tendsto (fun σ : ℝ => ∑ ρ ∈ F, ((σ : ℂ) - ρ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa using tendsto_finsetSum F (fun ρ _ => h ρ)
  exact continuous_im.continuousAt.tendsto.comp
    (show Tendsto (fun σ : ℝ => logDerivSum c F σ) atTop (𝓝 c) by
      simpa [logDerivSum] using tendsto_const_nhds.add hsum)

lemma twist (θ k : ℝ) (z : ℂ) :
    Complex.exp (I * (θ : ℂ) * ((k : ℂ) - z)) =
      Complex.exp (I * (θ : ℂ) * (k : ℂ)) * conj (Complex.exp (I * (θ : ℂ) * conj z)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp
  ring

end OMA.P_mo_344331

open OMA.P_mo_344331

theorem OMA.solution : type_of% @OMA.S_mo_344331.main := by
  refine ⟨⟨hadamard_eq, trunc_deriv⟩, ⟨reflection, ?_⟩, ⟨im_limit, ?_⟩, ?_, ?_⟩
  · intro Λ k ω c s L₁ L₂ F hω hΛ hFE h₁ h₂ hF ht₁ ht₂
    have hd₁ : HasDerivAt (fun z => ω * conj (Λ (conj z))) (ω * conj L₁) s := by
      simpa [Function.comp_def] using h₁.conj_conj.const_mul ω
    have hin : HasDerivAt (fun z : ℂ => (k : ℂ) - z) (-1) s := by
      simpa using (hasDerivAt_const s (k : ℂ)).fun_sub (hasDerivAt_id' s)
    have hd₂ : HasDerivAt (fun z => Λ ((k : ℂ) - z)) (-L₂) s := by
      simpa [Function.comp_def] using h₂.comp s hin
    have heq : -L₂ = ω * conj L₁ := hd₂.unique ((funext hFE).symm ▸ hd₁)
    have hratio : conj (L₁ / Λ (conj s)) + L₂ / Λ ((k : ℂ) - s) = 0 := by
      rw [hFE, map_div₀, ← neg_neg L₂, heq, neg_div, mul_div_mul_left _ _ hω]
      simp
    have ht := (continuous_conj.continuousAt.tendsto.comp ht₁).add ht₂
    have hlim : Tendsto (fun _ : ℕ => (2 * c.re : ℂ)) atTop
        (𝓝 (conj (L₁ / Λ (conj s)) + L₂ / Λ ((k : ℂ) - s))) := by
      convert ht using 1
      funext n
      exact (reflection k c (F n) s (hF n)).symm
    have hzero := tendsto_nhds_unique tendsto_const_nhds hlim
    rw [hratio] at hzero
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by norm_num))
  · intro c F hr hi
    exact Complex.ext hr (tendsto_nhds_unique (im_limit c F) hi)
  · intro Λ k θ ω hFE
    dsimp
    constructor
    · intro z
      rw [hFE, twist, map_mul]
      ring
    · rw [norm_mul, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  · intro k θ hθ
    dsimp
    refine ⟨by simp [Complex.mul_re], mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ), ?_⟩
    intro z
    simpa [truncLambda] using twist θ k z
