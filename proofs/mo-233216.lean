import OMAStatements.S_mo_233216

-- Credit: @bigdegenenergy.

open MeasureTheory Metric Set MvPolynomial
open OMA.S_mo_233216

namespace OMA.Mo233216Proof

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Space := Plane × ℝ

private instance : (volume : Measure Space).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private noncomputable def coords : Space ≃L[ℝ] (Fin 3 → ℝ) :=
  (((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).prodCongr (LinearEquiv.refl ℝ ℝ)).trans
    ((LinearEquiv.prodComm ℝ (Fin 2 → ℝ) ℝ).trans
      (Fin.consLinearEquiv ℝ (fun _ : Fin 3 => ℝ)))).toContinuousLinearEquiv

private noncomputable def family (t : ℝ) : Form 3 2 :=
  ⟨X 1 ^ 2 + X 2 ^ 2 + C t * X 0 ^ 2,
    ((isHomogeneous_X_pow 1 2).add (isHomogeneous_X_pow 2 2)).add
      (isHomogeneous_C_mul_X_pow t 0 2)⟩

private noncomputable def q (t : ℝ) (x : Space) : ℝ := ‖x.1‖ ^ 2 + t * x.2 ^ 2

private lemma eval_family (t : ℝ) : (fun x => MvPolynomial.eval (coords x) (family t).val) = q t := by
  funext x
  have h0 : coords x 0 = x.2 := rfl
  have h1 : coords x 1 = x.1 0 := rfl
  have h2 : coords x 2 = x.1 1 := rfl
  simp [family, q, h0, h1, h2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) (a : ℝ) :
    IntegrableOn (fun x : E => ‖x‖ ^ a) (ball 0 r) μ ↔
      - (Module.finrank ℝ E : ℝ) < a := by
  rw [integrableOn_fun_norm_addHaar μ (f := fun x : ℝ => x ^ a)]
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have heq : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) • y ^ a)
      (fun y => y ^ ((Module.finrank ℝ E : ℝ) - 1 + a)) (Ioo 0 r) := by
    intro y hy
    dsimp
    rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one,
      ← Real.rpow_add hy.1]
  rw [integrableOn_congr_fun heq measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  constructor <;> intro h <;> linarith

private lemma plane_integrable {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IntegrableOn (fun x : Space => |q 0 x| ^ (-s)) (ball 0 r) volume ↔ s < 1 := by
  have heq : (fun x : Space => |q 0 x| ^ (-s)) = fun x : Space => ‖x.1‖ ^ (2 * -s) := by
    funext x
    simp only [q, zero_mul, add_zero]
    rw [abs_of_nonneg (sq_nonneg ‖x.1‖), Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  rw [heq]
  have hb : ball (0 : Space) r = ball (0 : Plane) r ×ˢ ball (0 : ℝ) r :=
    (ball_prod_same _ _ _).symm
  rw [hb, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hn : (volume : Measure ℝ).restrict (ball 0 r) ≠ 0 := by
    intro h
    have h' := congrArg (fun μ : Measure ℝ => μ Set.univ) h
    simp at h'
    exact (not_le_of_gt hr) h'
  have hd : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hrad := radial (volume : Measure Plane) hr (2 * -s)
  rw [hd, Nat.cast_ofNat] at hrad
  constructor
  · intro h
    have := hrad.mp (h.of_comp_fst hn)
    linarith
  · intro h
    have hf := hrad.mpr (by linarith : -(2 : ℝ) < 2 * -s)
    have hg : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (ball 0 r) volume :=
      integrableOn_const (measure_ball_lt_top.ne)
    simpa using (Integrable.mul_prod hf hg)

private lemma plane_null (r : ℝ) : volume (ball (0 : Space) r ∩ q 0 ⁻¹' {0}) = 0 := by
  have hsub : ball (0 : Space) r ∩ q 0 ⁻¹' {0} ⊆ ({0} : Set Plane) ×ˢ (univ : Set ℝ) := by
    intro x hx
    have h : q 0 x = 0 := hx.2
    simpa [q, pow_eq_zero_iff] using h
  apply measure_mono_null hsub
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

private lemma lub_zero : IsLUB {s | admissible volume (q 0) s} 1 := by
  have heq : {s | admissible volume (q 0) s} = Ioo 0 1 := by
    ext s
    constructor
    · rintro ⟨hs, r, hr, _, hi⟩
      exact ⟨hs, (plane_integrable hr s).mp hi⟩
    · rintro ⟨hs, hs'⟩
      exact ⟨hs, 1, zero_lt_one, plane_null 1, (plane_integrable zero_lt_one s).mpr hs'⟩
  rw [heq]
  exact isLUB_Ioo zero_lt_one

private lemma admissible_pos {t : ℝ} (ht : 0 < t) : admissible volume (q t) (5 / 4) := by
  let c := min 1 t
  have hc : 0 < c := lt_min zero_lt_one ht
  have hbound (x : Space) : c * ‖x‖ ^ 2 ≤ q t x := by
    have h1 : c * ‖x.1‖ ^ 2 ≤ ‖x.1‖ ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 t) (sq_nonneg ‖x.1‖)
    have h2 : c * x.2 ^ 2 ≤ t * x.2 ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right 1 t) (sq_nonneg x.2)
    change c * (max ‖x.1‖ ‖x.2‖) ^ 2 ≤ _
    rcases le_total ‖x.1‖ ‖x.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
      exact h2.trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [max_eq_left h]
      exact h1.trans (le_add_of_nonneg_right (mul_nonneg ht.le (sq_nonneg _)))
  have hq (x : Space) : 0 ≤ q t x := (mul_nonneg hc.le (sq_nonneg _)).trans (hbound x)
  refine ⟨by norm_num, 1, zero_lt_one, ?_, ?_⟩
  · apply measure_mono_null (t := ({0} : Set Space)) _ (measure_singleton 0)
    intro x hx
    have h : q t x = 0 := hx.2
    have hx' := hbound x
    rw [h] at hx'
    have : ‖x‖ = 0 := by
      by_contra hn
      exact (not_lt_of_ge hx') (mul_pos hc (sq_pos_of_ne_zero hn))
    simpa using this
  · have hd : Module.finrank ℝ Space = 3 := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    have hi := (radial (volume : Measure Space) zero_lt_one (2 * -(5 / 4))).mpr (by rw [hd]; norm_num)
    refine (hi.const_mul (c ^ (-(5 / 4) : ℝ))).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (show Measurable fun x : Space => |q t x| ^ (-(5 / 4) : ℝ) by unfold q; fun_prop).aestronglyMeasurable
    · change ‖|q t x| ^ (-(5 / 4) : ℝ)‖ ≤ c ^ (-(5 / 4) : ℝ) * ‖x‖ ^ (2 * -(5 / 4) : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (hq x), abs_of_nonneg (Real.rpow_nonneg (hq x) _)]
      by_cases hx : x = 0
      · subst x
        norm_num [q, Real.zero_rpow]
      · have hp : 0 < c * ‖x‖ ^ 2 := mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
        calc
          _ ≤ (c * ‖x‖ ^ 2) ^ (-(5 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos hp (hbound x) (by norm_num)
          _ = _ := by rw [Real.mul_rpow hc.le (sq_nonneg _), Real.rpow_mul (norm_nonneg _), Real.rpow_two]

private lemma not_open : ¬ @IsOpen (Form 3 2) (coeffTopology 3 2)
    {p | IsLUB {s | admissible (volume : Measure Space) (fun x => MvPolynomial.eval (coords x) p.val) s} 1} := by
  letI : TopologicalSpace (Form 3 2) := coeffTopology 3 2
  intro h
  have hf : Continuous family := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro d
    change Continuous (fun t : ℝ => coeff d (X 1 ^ 2 + X 2 ^ 2 + C t * X 0 ^ 2))
    simp only [coeff_add, coeff_C_mul]
    fun_prop
  have ha := h.preimage hf
  have hzero : (0 : ℝ) ∈ family ⁻¹' {p | IsLUB {s | admissible (volume : Measure Space) (fun x => MvPolynomial.eval (coords x) p.val) s} 1} := by
    simpa only [Set.mem_preimage, Set.mem_setOf_eq, eval_family] using lub_zero
  have hh := ha.mem_nhds hzero
  have hcl : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact self_mem_Ici
  obtain ⟨t, ht, hp⟩ := mem_closure_iff_nhds.mp hcl _ hh
  have hl : IsLUB {s | admissible volume (q t) s} 1 := by
    simpa only [Set.mem_preimage, Set.mem_setOf_eq, eval_family] using ht
  have hh' : (5 / 4 : ℝ) ≤ 1 := hl.1 (admissible_pos hp)
  norm_num at hh'

end OMA.Mo233216Proof

 theorem OMA.solution : type_of% @OMA.S_mo_233216.main := by
  intro h
  exact OMA.Mo233216Proof.not_open (h 3 2 _ OMA.Mo233216Proof.coords volume)
