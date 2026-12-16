import OMAStatements.S_mo_139449

open OMA.S_mo_139449
open Set Filter
open scoped Topology

namespace OMA.P_mo_139449

private theorem secondLimit {f : ℝ → ℝ → ℝ} {g₀ g₁ : ℝ → ℝ}
    (h : IsMixedSolution f g₀ g₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (deriv (deriv (fun x => f x t))) (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 t)) := by
  have sliceContinuous : ContinuousOn (fun x => f x t) (Icc (-1 : ℝ) 1) :=
    h.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx, ht⟩)
  have atZero : ContinuousAt (fun x => f x t) 0 :=
    sliceContinuous.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨limit, hlimit⟩ := (h.2.2.1 t ht).2
  have hidentity : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsum := (hlimit.mul hidentity).add (atZero.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [mul_zero, zero_add] at hsum
  apply hsum.congr'
  have nonzero : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x ≠ 0 := self_mem_nhdsWithin
  filter_upwards [nonzero] with x hx
  change (deriv (deriv (fun y => f y t)) x - f x t) / x * x + f x t =
    deriv (deriv (fun y => f y t)) x
  rw [div_mul_cancel₀ _ hx, sub_add_cancel]

private theorem secondTraceEq {u g : ℝ → ℝ} {a b x : ℝ}
    (h : ∀ y ∈ Icc a b, u y = g y) (hx : x ∈ Ioo a b) :
    deriv (deriv u) x = deriv (deriv g) x := by
  have localEq : u =ᶠ[𝓝 x] g := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact h y (Ioo_subset_Icc_self hy)
  exact localEq.deriv.deriv_eq

theorem compatibleTraces {f : ℝ → ℝ → ℝ} {g₀ g₁ : ℝ → ℝ}
    (h : IsMixedSolution f g₀ g₁) :
    Tendsto (deriv (deriv g₀)) (𝓝[>] (0 : ℝ)) (𝓝 (g₀ 0)) ∧
    Tendsto (deriv (deriv g₁)) (𝓝[<] (0 : ℝ)) (𝓝 (g₁ 0)) := by
  have initial : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have final : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  constructor
  · rw [← h.2.2.2.1 0 initial]
    apply ((secondLimit h initial).mono_left (nhdsGT_le_nhdsNE 0)).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact secondTraceEq h.2.2.2.1 hx
  · rw [← h.2.2.2.2 0 (by norm_num : (0 : ℝ) ∈ Icc (-1) 0)]
    apply ((secondLimit h final).mono_left (nhdsLT_le_nhdsNE 0)).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact secondTraceEq h.2.2.2.2 hx

end OMA.P_mo_139449

theorem OMA.solution : type_of% @OMA.S_mo_139449.main := by
  refine ⟨fun _ _ _ h => OMA.P_mo_139449.compatibleTraces h, ?_⟩
  rintro g₀ ⟨f, h⟩
  have hlimit : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    simpa only [deriv_const'] using (OMA.P_mo_139449.compatibleTraces h).2
  exact zero_ne_one (tendsto_const_nhds_iff.mp hlimit)
