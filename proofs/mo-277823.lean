import OMAStatements.S_mo_277823

open OMA.S_mo_277823
open scoped RealInnerProductSpace Topology

namespace OMA.P_mo_277823

/-- At a horizontal velocity, the ambient and base squared speeds touch as
functions of position, with the velocity held fixed. -/
lemma position_derivative {n k d : ℕ} {U : Set (Space n × Space k)} (hU : IsOpen U)
    {p v : Space n × Space k} (hp : p ∈ U)
    {F : Space n × Space k → Space d} {g : Space n → Metric n}
    (hF : ContDiffAt ℝ 2 F p) (hg : ContDiffAt ℝ 1 g p.1)
    (hle : ∀ q ∈ U, g q.1 v.1 v.1 ≤ ⟪fderiv ℝ F q v, fderiv ℝ F q v⟫)
    (heq : ⟪fderiv ℝ F p v, fderiv ℝ F p v⟫ = g p.1 v.1 v.1)
    (w : Space n × Space k) :
    (1 / 2 : ℝ) * fderiv ℝ (fun y => g y v.1 v.1) p.1 w.1 =
      ⟪fderiv ℝ F p v, fderiv ℝ (fderiv ℝ F) p v w⟫ := by
  let A := fderiv ℝ F
  let E := fun y => g y v.1 v.1
  have hA : DifferentiableAt ℝ A p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hAv : HasFDerivAt (fun q => A q v) ((fderiv ℝ A p).flip v) p := by
    simpa using hA.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have hE : DifferentiableAt ℝ E p.1 :=
    (hg.differentiableAt_one.clm_apply (differentiableAt_const v.1)).clm_apply
      (differentiableAt_const v.1)
  have hEp := hE.hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hnorm := hAv.inner ℝ hAv
  have hmin : IsLocalMin (fun q => ⟪A q v, A q v⟫ - E q.1) p := by
    change ∀ᶠ q in 𝓝 p, ⟪A p v, A p v⟫ - E p.1 ≤ ⟪A q v, A q v⟫ - E q.1
    filter_upwards [hU.mem_nhds hp] with q hq
    have hzero : ⟪A p v, A p v⟫ - E p.1 = 0 := sub_eq_zero.mpr heq
    rw [hzero]
    exact sub_nonneg.mpr (hle q hq)
  have hzero := hmin.hasFDerivAt_eq_zero (hnorm.sub hEp)
  have hvalue := congrArg (fun L : Space n × Space k →L[ℝ] ℝ => L w) hzero
  change
    (⟪A p v, fderiv ℝ A p w v⟫ + ⟪fderiv ℝ A p w v, A p v⟫) -
      fderiv ℝ E p.1 w.1 = 0 at hvalue
  have hsym := (hF.isSymmSndFDerivAt (by simp)).eq v w
  change fderiv ℝ A p v w = fderiv ℝ A p w v at hsym
  change (1 / 2 : ℝ) * fderiv ℝ E p.1 w.1 = ⟪A p v, fderiv ℝ A p v w⟫
  rw [hsym]
  rw [real_inner_comm (A p v) (fderiv ℝ A p w v)] at hvalue
  linarith

end OMA.P_mo_277823

theorem OMA.solution : type_of% @OMA.S_mo_277823.main := by
  intro n k d l U hU F hF μ hlevel htangent g hg hle hiso ε hε c hc hcU hh t ht
  let v := deriv c t
  let A := fderiv ℝ F
  let b : ℝ → Space n := fun r => (c r).1
  have hFAt (r : ℝ) (hr : r ∈ Set.Ioo (-ε) ε) : ContDiffAt ℝ 2 F (c r) :=
    hF.contDiffAt (hU.mem_nhds (hcU hr))
  have hcAt (r : ℝ) (hr : r ∈ Set.Ioo (-ε) ε) : ContDiffAt ℝ 2 c r :=
    hc.contDiffAt (isOpen_Ioo.mem_nhds hr)
  have hb (r : ℝ) (hr : r ∈ Set.Ioo (-ε) ε) : deriv b r = (deriv c r).1 := by
    have hfst : HasFDerivAt (@Prod.fst (Space n) (Space k))
        (ContinuousLinearMap.fst ℝ (Space n) (Space k)) (c r) := hasFDerivAt_fst
    exact (hfst.comp_hasDerivAt r
      ((hcAt r hr).differentiableAt (by norm_num)).hasDerivAt).deriv
  have hlift (r : ℝ) (hr : r ∈ Set.Ioo (-ε) ε) : deriv (F ∘ c) r = A (c r) (deriv c r) :=
    fderiv_comp_deriv r ((hFAt r hr).differentiableAt (by norm_num))
      ((hcAt r hr).differentiableAt (by norm_num))
  have hA : DifferentiableAt ℝ A (c t) :=
    ((hFAt t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hvel : DifferentiableAt ℝ (deriv (F ∘ c)) t :=
    (((hFAt t ht).comp t (hcAt t ht)).derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hpair (w : Space n × Space k) :
      deriv (fun r => g (b r) (deriv b r) w.1) t =
        (1 / 2 : ℝ) * fderiv ℝ (fun y => g y (deriv b t) (deriv b t)) (b t) w.1 +
          ⟪deriv (deriv (F ∘ c)) t, A (c t) w⟫ := by
    have hlocal : (fun r => g (b r) (deriv b r) w.1) =ᶠ[𝓝 t]
        (fun r => ⟪deriv (F ∘ c) r, A (c r) w⟫) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      rw [hb r hr, hlift r hr]
      exact (hiso (c r) (hcU hr) (deriv c r) (hh r hr) w).symm
    have hAw : HasFDerivAt (fun p => A p w) ((fderiv ℝ A (c t)).flip w) (c t) := by
      simpa using hA.hasFDerivAt.clm_apply (hasFDerivAt_const w (c t))
    have htest : HasDerivAt (fun r => A (c r) w) (fderiv ℝ A (c t) v w) t :=
      hAw.comp_hasDerivAt t ((hcAt t ht).differentiableAt (by norm_num)).hasDerivAt
    have hpos := OMA.P_mo_277823.position_derivative hU (hcU ht) (hFAt t ht)
      (hg (c t) (hcU ht)) (fun p hp => hle p hp v)
      (hiso (c t) (hcU ht) v (hh t ht) v) w
    rw [hlocal.deriv_eq, (hvel.hasDerivAt.inner ℝ htest).deriv, hlift t ht, hb t ht]
    change ⟪A (c t) v, fderiv ℝ A (c t) v w⟫ + _ =
      (1 / 2 : ℝ) * fderiv ℝ (fun y => g y v.1 v.1) (c t).1 w.1 + _
    rw [hpos]
  change GeodesicAt g b t ↔ _
  rw [← htangent (c t) (hcU ht)]
  constructor
  · intro h a ha
    rcases LinearMap.mem_range.mp ha with ⟨w, rfl⟩
    have he := (hpair w).symm.trans (h w.1)
    exact add_left_cancel (he.trans (add_zero _).symm)
  · intro h w
    have hz := h (A (c t) (w, 0)) (LinearMap.mem_range.mpr ⟨(w, 0), rfl⟩)
    exact (hpair (w, 0)).trans (by rw [hz, add_zero])
