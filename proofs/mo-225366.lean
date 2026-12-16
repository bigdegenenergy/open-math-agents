import OMAStatements.S_mo_225366

open Filter Function OMA.S_mo_225366
open scoped ContDiff Manifold Topology

namespace OMA.P_mo_225366

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]

private noncomputable abbrev I (n : ℕ) := 𝓘(ℝ, Euc n)

lemma slice_differentiable (φ : LocalFlow n M) {t : ℝ} {x : M}
    (ht : (t, x) ∈ φ.domain) :
    MDifferentiableAt (I n) (I n) (φ.toFun t) x := by
  have hs := φ.smooth.contMDiffAt (φ.isOpen_domain.mem_nhds ht)
  have hi : ContMDiffAt (I n) (𝓘(ℝ, ℝ).prod (I n)) ∞ (fun y : M => (t, y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact (hs.comp x hi).mdifferentiableAt (by simp)

lemma pullback_shift (φ : LocalFlow n M) (a : TensorEval n M)
    {t : ℝ} {x : M} (u v : TangentSpace (I n) x) (ht : (t, x) ∈ φ.domain) :
    (fun s => pullbackAt φ a x u v (s + t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => pullbackAt φ a (φ.toFun t x)
        (mfderiv (I n) (I n) (φ.toFun t) x u)
        (mfderiv (I n) (I n) (φ.toFun t) x v) s) := by
  have htDiff := slice_differentiable φ ht
  have hnext : ∀ᶠ s : ℝ in 𝓝 0, (s, φ.toFun t x) ∈ φ.domain := by
    have hc : ContinuousAt (fun s : ℝ => (s, φ.toFun t x)) 0 := by fun_prop
    exact hc.eventually_mem (φ.isOpen_domain.mem_nhds (φ.mem_zero _))
  have hsum : ∀ᶠ s : ℝ in 𝓝 0, (s + t, x) ∈ φ.domain := by
    have hc : ContinuousAt (fun s : ℝ => (s + t, x)) 0 := by fun_prop
    apply hc.eventually_mem
    simpa only [zero_add] using φ.isOpen_domain.mem_nhds ht
  filter_upwards [hnext, hsum] with s hs hst
  have hsDiff := slice_differentiable φ hs
  have hsame : φ.toFun (s + t) =ᶠ[𝓝 x] (φ.toFun s ∘ φ.toFun t) := by
    have first : ContinuousAt (fun y : M => (t, y)) x := by fun_prop
    have second : ContinuousAt (fun y : M => (s, φ.toFun t y)) x :=
      continuousAt_const.prodMk htDiff.continuousAt
    have sum : ContinuousAt (fun y : M => (s + t, y)) x := by fun_prop
    filter_upwards [first.eventually_mem (φ.isOpen_domain.mem_nhds ht),
      second.eventually_mem (φ.isOpen_domain.mem_nhds hs),
      sum.eventually_mem (φ.isOpen_domain.mem_nhds hst)] with y hy hy' hy''
    exact φ.map_add hy hy' hy''
  have hd := hsame.mfderiv_eq (I := I n) (I' := I n)
  have hx := hsame.eq_of_nhds
  simp only [pullbackAt, hd, mfderiv_comp x hsDiff htDiff]
  exact congrArg (fun y : M => a y
    (mfderiv (I n) (I n) (φ.toFun s) (φ.toFun t x)
      (mfderiv (I n) (I n) (φ.toFun t) x u))
    (mfderiv (I n) (I n) (φ.toFun s) (φ.toFun t x)
      (mfderiv (I n) (I n) (φ.toFun t) x v))) hx

lemma deriv_pullback (φ : LocalFlow n M) (a : TensorEval n M)
    {t : ℝ} {x : M} (u v : TangentSpace (I n) x) (ht : (t, x) ∈ φ.domain) :
    deriv (pullbackAt φ a x u v) t = pullbackAt φ (lieDerivative φ a) x u v t := by
  have h := (pullback_shift φ a u v ht).deriv_eq
  rw [deriv_comp_add_const, zero_add] at h
  exact h

lemma lieDerivative_twice (φ : LocalFlow n M) (a : TensorEval n M)
    (x : M) (u v : TangentSpace (I n) x) :
    lieDerivative φ (lieDerivative φ a) x u v =
      deriv (deriv (pullbackAt φ a x u v)) 0 := by
  have ht : ∀ᶠ t : ℝ in 𝓝 0, (t, x) ∈ φ.domain := by
    have hc : ContinuousAt (fun t : ℝ => (t, x)) 0 := by fun_prop
    exact hc.eventually_mem (φ.isOpen_domain.mem_nhds (φ.mem_zero x))
  have h : pullbackAt φ (lieDerivative φ a) x u v =ᶠ[𝓝 (0 : ℝ)]
      deriv (pullbackAt φ a x u v) := by
    filter_upwards [ht] with t ht
    exact (deriv_pullback φ a u v ht).symm
  exact h.deriv_eq

end OMA.P_mo_225366

theorem OMA.solution : type_of% @OMA.S_mo_225366.main := by
  intro n M _ _ _ φ g
  have h := OMA.P_mo_225366.lieDerivative_twice φ (metricEval g)
  refine ⟨h, ?_⟩
  simp_rw [← h]
