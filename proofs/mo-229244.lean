import OMAStatements.S_mo_229244

open OMA.S_mo_229244
open MeasureTheory Set

namespace OMA.P_mo_229244

end OMA.P_mo_229244

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_229244.main := by
  intro m hm u hu hc hs
  let S : Set ((Fin m → ℝ) × ℝ) := {p | 0 < p.2}
  let v : ((Fin m → ℝ) × ℝ) := (0, 1)
  let d : ((Fin m → ℝ) × ℝ) → ℝ := fun p => fderiv ℝ u p v
  let w (k : ℤ) (p : ((Fin m → ℝ) × ℝ)) := p.2 ^ k
  let A : ((Fin m → ℝ) × ℝ) → ℝ := fun p => w (-((m : ℤ) + 1)) p * u p ^ 2
  let B : ((Fin m → ℝ) × ℝ) → ℝ := fun p => w (-(m : ℤ)) p * (u p * d p)
  let D : ((Fin m → ℝ) × ℝ) → ℝ := fun p => w (1 - (m : ℤ)) p *
    ((∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2) + d p ^ 2)
  have uz : ∀ p ∉ tsupport u, u p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  have dz : ∀ p ∉ tsupport u, fderiv ℝ u p = 0 :=
    fun p hp => fderiv_of_notMem_tsupport ℝ hp
  have wi (k : ℤ) : ContinuousOn (w k) S :=
    continuous_snd.continuousOn.zpow₀ k (fun p hp => Or.inl (ne_of_gt hp))
  have du : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have dd : Continuous d := du.clm_apply continuous_const
  have integ (f : ((Fin m → ℝ) × ℝ) → ℝ) (hf : ContinuousOn f S)
      (hz : ∀ p ∉ tsupport u, f p = 0) : Integrable f := by
    exact (hf.mono hs |>.integrableOn_compact hc).integrable_of_forall_notMem_eq_zero hz
  have Az : ∀ p ∉ tsupport u, A p = 0 := by
    intro p hp
    simp [A, uz p hp]
  have Bz : ∀ p ∉ tsupport u, B p = 0 := by
    intro p hp
    simp [B, uz p hp]
  have Dz : ∀ p ∉ tsupport u, D p = 0 := by
    intro p hp
    simp [D, d, dz p hp]
  have Ai : Integrable A := integ A ((wi _).mul (hu.continuous.continuousOn.pow 2)) Az
  have Bi : Integrable B := integ B ((wi _).mul ((hu.continuous.mul dd).continuousOn)) Bz
  have Di : Integrable D := by
    apply integ D _ Dz
    apply (wi _).mul
    apply Continuous.continuousOn
    apply Continuous.add _ (dd.pow 2)
    fun_prop
  let g : ((Fin m → ℝ) × ℝ) → ℝ := fun p => u p ^ 2
  have gs : tsupport g ⊆ tsupport u := by
    apply closure_mono
    intro p hp
    change u p ^ 2 ≠ 0 at hp
    exact fun he => hp (by simp [he])
  have cross : (2 : ℝ) * (∫ p, B p) = (m : ℝ) * (∫ p, A p) := by
    have h1 : Integrable (fun p : ((Fin m → ℝ) × ℝ) => (-(m : ℝ) * w (-((m : ℤ) + 1)) p) * g p) := by
      convert Ai.const_mul (-(m : ℝ)) using 1
      ext p
      simp only [A, g]
      ring
    have h2 : Integrable (fun p : ((Fin m → ℝ) × ℝ) => w (-(m : ℤ)) p * (2 * u p * d p)) := by
      convert Bi.const_mul 2 using 1
      ext p
      simp only [B]
      ring
    have h3 : Integrable (fun p : ((Fin m → ℝ) × ℝ) => w (-(m : ℤ)) p * g p) :=
      integ _ ((wi _).mul (hu.continuous.continuousOn.pow 2)) (by
        intro p hp
        simp [g, uz p hp])
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable_aux1
      (μ := (volume : Measure (Fin m → ℝ))) (B := ContinuousLinearMap.mul ℝ ℝ) (f := w (-(m : ℤ))) (g := g)
      (f' := fun p => -(m : ℝ) * w (-((m : ℤ) + 1)) p)
      (g' := fun p => 2 * u p * d p)
      (by simp only [ContinuousLinearMap.mul_apply']; exact h1) (by simp only [ContinuousLinearMap.mul_apply']; exact h2) (by simp only [ContinuousLinearMap.mul_apply']; exact h3)
      (by
        intro p hp
        have hp' : 0 < p.2 := hs (gs hp)
        have hh := (hasDerivAt_zpow (-(m : ℤ)) p.2 (Or.inl (ne_of_gt hp'))).comp_hasFDerivAt p
          (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
        simpa [v, w, Function.comp_def, show -(m : ℤ) - 1 = -((m : ℤ) + 1) by omega]
          using hh.hasLineDerivAt v)
      (by
        intro p hp
        have hh := ((hu.differentiable (by norm_num) p).hasFDerivAt.pow 2).hasLineDerivAt v
        simpa [g, d, v, two_mul, mul_assoc, mul_left_comm, mul_comm] using hh)
    simp only [ContinuousLinearMap.mul_apply'] at h
    have eq1 : (fun p : ((Fin m → ℝ) × ℝ) => w (-(m : ℤ)) p * (2 * u p * d p)) = fun p => 2 * B p := by
      ext p
      simp [B]
      ring
    have eq2 : (fun p : ((Fin m → ℝ) × ℝ) => (-(m : ℝ) * w (-((m : ℤ) + 1)) p) * g p) =
        fun p => -(m : ℝ) * A p := by
      ext p
      simp [A, g]
      ring
    rw [eq1, eq2, integral_const_mul, integral_const_mul] at h
    change (2 : ℝ) * (∫ p, B p) = - (-(m : ℝ) * (∫ p, A p)) at h
    linarith
  let c : ℝ := (m : ℝ)^2 / 4
  have pointwise (p : ((Fin m → ℝ) × ℝ)) : (m : ℝ) * B p - c * A p ≤ D p := by
    by_cases hp : p ∈ tsupport u
    · have hy : 0 < p.2 := hs hp
      have he1 : w (-(m : ℤ)) p = w (-((m : ℤ) + 1)) p * p.2 := by
        dsimp [w]
        calc
          p.2 ^ (-(m : ℤ)) = p.2 ^ (-((m : ℤ) + 1) + 1) := by congr 1; omega
          _ = _ := by rw [zpow_add₀ (ne_of_gt hy), zpow_one]
      have he2 : w (1 - (m : ℤ)) p = w (-((m : ℤ) + 1)) p * p.2 ^ 2 := by
        dsimp [w]
        calc
          p.2 ^ (1 - (m : ℤ)) = p.2 ^ (-((m : ℤ) + 1) + 2) := by congr 1; omega
          _ = _ := by rw [zpow_add₀ (ne_of_gt hy)]; norm_num
      have hw : 0 ≤ w (-((m : ℤ) + 1)) p := zpow_nonneg hy.le _
      have hn : 0 ≤ ∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      dsimp [A, B, D, c]
      rw [he1, he2]
      have hsq := mul_nonneg hw (sq_nonneg (p.2 * d p - (m : ℝ) / 2 * u p))
      have hsum := mul_nonneg (mul_nonneg hw (sq_nonneg p.2)) hn
      nlinarith only [hsq, hsum]
    · simp [Az p hp, Bz p hp, Dz p hp]
  have hi := integral_mono ((Bi.const_mul (m : ℝ)).sub (Ai.const_mul c)) Di pointwise
  change (∫ p, (m : ℝ) * B p - c * A p) ≤ ∫ p, D p at hi
  rw [integral_sub (Bi.const_mul (m : ℝ)) (Ai.const_mul c), integral_const_mul, integral_const_mul] at hi
  change c * (∫ p in S, A p) ≤ ∫ p in S, D p
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => Az p (fun h => hp (hs h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => Dz p (fun h => hp (hs h)))]
  dsimp [c] at hi ⊢
  nlinarith only [hi, congrArg (fun x : ℝ => (m : ℝ) * x) cross]
