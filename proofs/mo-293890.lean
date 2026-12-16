import OMAStatements.S_mo_293890
import Mathlib.Analysis.PSeries

open OMA.S_mo_293890

namespace OMA.P_mo_293890

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def graphVec (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) :
    graphSubmodule dom op :=
  ⟨WithLp.toLp 2 ((u : H), op u), ⟨u, rfl⟩⟩

@[simp]
lemma graphFstCLM_graphVec (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) :
    graphFstCLM dom op (graphVec dom op u) = (u : H) := rfl

@[simp]
lemma graphSndCLM_graphVec (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) :
    graphSndCLM dom op (graphVec dom op u) = op u := rfl

lemma exists_graphVec (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
    (x : graphSubmodule dom op) : ∃ u : dom, graphVec dom op u = x := by
  obtain ⟨u, hu⟩ := x.2
  exact ⟨u, Subtype.ext hu⟩

lemma inner_graphVec (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
    (u : dom) (s : graphSubmodule dom op) :
    inner ℂ (graphVec dom op u) s =
      inner ℂ (u : H) (graphFstCLM dom op s) + inner ℂ (op u) (graphSndCLM dom op s) := by
  change inner ℂ (graphVec dom op u).1 s.1 = _
  rw [WithLp.prod_inner_apply]
  rfl

lemma graphFstCLM_norm_le (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) :
    ‖graphFstCLM dom op‖ ≤ 1 := by
  refine LinearMap.mkContinuous_norm_le _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖x.1.fst‖ ≤ ‖x.1‖
  have hsq : ‖x.1.fst‖ ^ 2 ≤ ‖x.1‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖x.1.snd‖]
  nlinarith [norm_nonneg x.1.fst, norm_nonneg x.1]

lemma graphSndCLM_norm_le (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) :
    ‖graphSndCLM dom op‖ ≤ 1 := by
  refine LinearMap.mkContinuous_norm_le _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖x.1.snd‖ ≤ ‖x.1‖
  have hsq : ‖x.1.snd‖ ^ 2 ≤ ‖x.1‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖x.1.fst‖]
  nlinarith [norm_nonneg x.1.snd, norm_nonneg x.1]

lemma part1 [CompleteSpace H] (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
    (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (H × H)))) :
    let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
    let J := graphFstCLM dom op
    let D := graphSndCLM dom op
    let Jstar := ContinuousLinearMap.adjoint J
    let Dstar := ContinuousLinearMap.adjoint D
    ‖J‖ ≤ 1 ∧ ‖D‖ ≤ 1 ∧
    (∀ t : H,
      IsAdjointPair dom op (D (Jstar t)) (t - J (Jstar t)) ∧
      ∀ v : dom, IsAdjointPair dom op (op v) (t - (v : H)) → (v : H) = J (Jstar t)) ∧
    (∀ t : H, IsAdjointPair dom op (t - D (Dstar t)) (J (Dstar t))) ∧
    (∀ t z : H, IsAdjointPair dom op t z → Dstar t = Jstar z) := by
  letI : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
  let J := graphFstCLM dom op
  let D := graphSndCLM dom op
  let Jstar := ContinuousLinearMap.adjoint J
  let Dstar := ContinuousLinearMap.adjoint D
  refine ⟨graphFstCLM_norm_le dom op, graphSndCLM_norm_le dom op, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_⟩
    · intro u
      have h1 : inner ℂ (u : H) (J (Jstar t)) + inner ℂ (op u) (D (Jstar t)) =
          inner ℂ (u : H) t := by
        rw [← inner_graphVec, ContinuousLinearMap.adjoint_inner_right, graphFstCLM_graphVec]
      rw [inner_sub_right]
      exact eq_sub_of_add_eq' h1
    · intro v hv
      have hv_eq : graphVec dom op v = Jstar t := by
        refine ext_inner_left ℂ fun x => ?_
        obtain ⟨u, rfl⟩ := exists_graphVec dom op x
        rw [inner_graphVec, graphFstCLM_graphVec, graphSndCLM_graphVec, hv u,
          inner_sub_right, add_sub_cancel, ContinuousLinearMap.adjoint_inner_right,
          graphFstCLM_graphVec]
      have hJ := congr_arg J hv_eq
      simpa [J] using hJ
  · intro t u
    have h1 : inner ℂ (u : H) (J (Dstar t)) + inner ℂ (op u) (D (Dstar t)) =
        inner ℂ (op u) t := by
      rw [← inner_graphVec, ContinuousLinearMap.adjoint_inner_right, graphSndCLM_graphVec]
    rw [inner_sub_right]
    exact (eq_sub_of_add_eq h1).symm
  · intro t z htz
    refine ext_inner_left ℂ fun x => ?_
    obtain ⟨u, rfl⟩ := exists_graphVec dom op x
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      graphSndCLM_graphVec, graphFstCLM_graphVec, htz u]

lemma part2 [CompleteSpace H] (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
    (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (H × H))))
    (hsa : IsSelfAdjointOp dom op) :
    let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
    let J := graphFstCLM dom op
    let D := graphSndCLM dom op
    let Jstar := ContinuousLinearMap.adjoint J
    let Dstar := ContinuousLinearMap.adjoint D
    ∀ t : H,
      (∃ (v : dom) (hv : op v ∈ dom),
        (v : H) = J (Jstar t) ∧ (v : H) + op ⟨op v, hv⟩ = t ∧
        ∀ (w : dom) (hw : op w ∈ dom), (w : H) + op ⟨op w, hw⟩ = t → w = v) ∧
      J (Dstar t) = D (Jstar t) := by
  letI : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
  let J := graphFstCLM dom op
  let D := graphSndCLM dom op
  let Jstar := ContinuousLinearMap.adjoint J
  let Dstar := ContinuousLinearMap.adjoint D
  have hp1 := part1 dom op hclosed
  dsimp only
  intro t
  obtain ⟨v, hv_eq⟩ := exists_graphVec dom op (Jstar t)
  have hv_fst : (v : H) = J (Jstar t) := by
    rw [← hv_eq, graphFstCLM_graphVec]
  have hv_snd : op v = D (Jstar t) := by
    rw [← hv_eq, graphSndCLM_graphVec]
  have hadj : IsAdjointPair dom op (op v) (t - (v : H)) := by
    rw [hv_fst, hv_snd]
    exact (hp1.2.2.1 t).1
  obtain ⟨hv, hopv⟩ := hsa.2 (op v) (t - (v : H)) hadj
  have huniq : ∀ (w : dom) (hw : op w ∈ dom), (w : H) + op ⟨op w, hw⟩ = t → w = v := by
    intro w hw hweq
    have hwadj : IsAdjointPair dom op (op w) (t - (w : H)) := by
      intro u
      rw [hsa.1 u ⟨op w, hw⟩, ← hweq, add_sub_cancel_left]
    have hw_fst : (w : H) = J (Jstar t) := (hp1.2.2.1 t).2 w hwadj
    exact Subtype.ext (hw_fst.trans hv_fst.symm)
  refine ⟨⟨v, hv, hv_fst, by rw [hopv, add_sub_cancel], huniq⟩, ?_⟩
  obtain ⟨w, hw_eq⟩ := exists_graphVec dom op (Dstar t)
  have hw_fst : (w : H) = J (Dstar t) := by
    rw [← hw_eq, graphFstCLM_graphVec]
  have hw_snd : op w = D (Dstar t) := by
    rw [← hw_eq, graphSndCLM_graphVec]
  have hadj2 : IsAdjointPair dom op (t - D (Dstar t)) (J (Dstar t)) := hp1.2.2.2.1 t
  obtain ⟨hy, hopy⟩ := hsa.2 (t - D (Dstar t)) (J (Dstar t)) hadj2
  let y : dom := ⟨t - D (Dstar t), hy⟩
  have hy_mem : op y ∈ dom := by
    change op ⟨t - D (Dstar t), hy⟩ ∈ dom
    rw [hopy, ← hw_fst]
    exact w.2
  have hy_sub : (⟨op y, hy_mem⟩ : dom) = w := by
    apply Subtype.ext
    change op ⟨t - D (Dstar t), hy⟩ = (w : H)
    rw [hopy, hw_fst]
  have hy_eq : (y : H) + op ⟨op y, hy_mem⟩ = t := by
    rw [hy_sub, hw_snd]
    change (t - D (Dstar t)) + D (Dstar t) = t
    exact sub_add_cancel t (D (Dstar t))
  have hy_v : y = v := huniq y hy_mem hy_eq
  calc
    J (Dstar t) = op y := hopy.symm
    _ = op v := congr_arg op hy_v
    _ = D (Jstar t) := hv_snd

lemma part3 [CompleteSpace H] (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
    (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (H × H))))
    (hsym : IsSymmetricOp dom op) :
    IsSelfAdjointOp dom op ↔
      ∀ t : H, ∃ (v : dom) (hv : op v ∈ dom), (v : H) + op ⟨op v, hv⟩ = t := by
  constructor
  · intro hsa t
    obtain ⟨⟨v, hv, _, hsum, _⟩, _⟩ := part2 dom op hclosed hsa t
    exact ⟨v, hv, hsum⟩
  · intro hsurj
    refine ⟨hsym, ?_⟩
    have hplus : ∀ t : H, ∃ v : dom, op v + Complex.I • (v : H) = t := by
      intro t
      obtain ⟨w, hw, hsum⟩ := hsurj t
      refine ⟨⟨op w, hw⟩ - Complex.I • w, ?_⟩
      have h1 : op (⟨op w, hw⟩ - Complex.I • w) = op ⟨op w, hw⟩ - Complex.I • op w := by
        rw [map_sub, map_smul]
      have h2 : ((⟨op w, hw⟩ - Complex.I • w : dom) : H) = op w - Complex.I • (w : H) := rfl
      rw [h1, h2, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel_nf
      rw [add_comm]
      exact hsum
    have hminus : ∀ t : H, ∃ u : dom, op u - Complex.I • (u : H) = t := by
      intro t
      obtain ⟨w, hw, hsum⟩ := hsurj t
      refine ⟨⟨op w, hw⟩ + Complex.I • w, ?_⟩
      have h1 : op (⟨op w, hw⟩ + Complex.I • w) = op ⟨op w, hw⟩ + Complex.I • op w := by
        rw [map_add, map_smul]
      have h2 : ((⟨op w, hw⟩ + Complex.I • w : dom) : H) = op w + Complex.I • (w : H) := rfl
      rw [h1, h2, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel_nf
      rw [add_comm]
      exact hsum
    have hdom_mem : ∀ y z : H, IsAdjointPair dom op y z →
        ∃ v : dom, (v : H) = y ∧ op v + Complex.I • (v : H) = z + Complex.I • y := by
      intro y z hyz
      obtain ⟨v, hv⟩ := hplus (z + Complex.I • y)
      have horth : ∀ u : dom, inner ℂ (op u - Complex.I • (u : H)) (y - (v : H)) = 0 := by
        intro u
        have hI : starRingEnd ℂ Complex.I = -Complex.I := by simp
        rw [inner_sub_right, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, hI,
          hyz u, hsym u v]
        have h3 : inner ℂ (u : H) (op v + Complex.I • (v : H)) =
            inner ℂ (u : H) (z + Complex.I • y) := by rw [hv]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right] at h3
        linear_combination -h3
      obtain ⟨u, hu⟩ := hminus (y - (v : H))
      have hzero : inner ℂ (y - (v : H)) (y - (v : H)) = 0 := by
        nth_rw 1 [← hu]
        exact horth u
      have hy_eq : (v : H) = y := (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm
      exact ⟨v, hy_eq, hv⟩
    intro y z hyz
    obtain ⟨v, hvy, hv_eq⟩ := hdom_mem y z hyz
    have hy : y ∈ dom := hvy ▸ v.2
    refine ⟨hy, ?_⟩
    have hv_sub : (⟨y, hy⟩ : dom) = v := Subtype.ext hvy.symm
    rw [hv_sub]
    have horth_z : IsAdjointPair dom op (0 : H) (z - op v) := by
      intro u
      rw [inner_zero_right, inner_sub_right, ← hyz u, ← hvy, hsym u v, sub_self]
    obtain ⟨w, hw0, hw_eq⟩ := hdom_mem 0 (z - op v) horth_z
    have hw_zero : w = 0 := Subtype.ext hw0
    simp [hw_zero] at hw_eq
    exact (sub_eq_zero.mp hw_eq.symm).symm

end General

section Counterexample

noncomputable abbrev L2 := lp (fun _ : ℕ => ℂ) 2

noncomputable def invNSeq (n : ℕ) : ℂ := ((n : ℂ) + 1)⁻¹

lemma invNSeq_memℓp : Memℓp invNSeq 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have h2 : Summable fun n : ℕ => 1 / ((n : ℝ)) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    simpa [Function.comp_def, Nat.cast_succ] using h2.comp_injective Nat.succ_injective
  refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  have hnorm : ‖invNSeq n‖ = ((n : ℝ) + 1)⁻¹ := by
    rw [invNSeq, norm_inv]
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos]
  rw [ENNReal.toReal_ofNat, hnorm, Real.rpow_two, inv_pow, one_div]

noncomputable def invN : L2 := ⟨invNSeq, invNSeq_memℓp⟩

lemma invN_apply (n : ℕ) : invN n = ((n : ℂ) + 1)⁻¹ := rfl

lemma inner_invN_eq_tsum (u w : L2) (h : ∀ n : ℕ, w n = ((n : ℂ) + 1) * u n) :
    HasSum (fun n : ℕ => (u n : ℂ)) (inner ℂ invN w) := by
  have hs := lp.hasSum_inner (𝕜 := ℂ) invN w
  refine hs.congr_fun fun n => ?_
  rw [h n, invN_apply]
  have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hstar : starRingEnd ℂ (((n : ℂ) + 1)⁻¹) = ((n : ℂ) + 1)⁻¹ := by
    have hcast : (((n : ℂ) + 1)⁻¹) = (((((n : ℝ) + 1)⁻¹ : ℝ)) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.conj_ofReal]
  rw [RCLike.inner_apply', hstar, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

lemma summable_of_mul_memℓp (u : L2) (hu : Memℓp (fun n : ℕ => ((n : ℂ) + 1) * u n) 2) :
    Summable fun n : ℕ => u n :=
  (inner_invN_eq_tsum u ⟨fun n => ((n : ℂ) + 1) * u n, hu⟩ (fun _ => rfl)).summable

lemma tsum_eq_inner_invN (u : L2) (hu : Memℓp (fun n : ℕ => ((n : ℂ) + 1) * u n) 2) :
    ∑' n : ℕ, u n = inner ℂ invN (⟨fun n => ((n : ℂ) + 1) * u n, hu⟩ : L2) :=
  (inner_invN_eq_tsum u ⟨fun n => ((n : ℂ) + 1) * u n, hu⟩ (fun _ => rfl)).tsum_eq

noncomputable def domA : Submodule ℂ L2 where
  carrier := { u | Memℓp (fun n : ℕ => ((n : ℂ) + 1) * u n) 2 }
  zero_mem' := by
    change Memℓp (fun n : ℕ => ((n : ℂ) + 1) * (0 : L2) n) 2
    have heq : (fun n : ℕ => ((n : ℂ) + 1) * (0 : L2) n) = 0 := by ext n; simp
    rw [heq]
    exact zero_memℓp
  add_mem' {u v} hu hv := by
    change Memℓp (fun n : ℕ => ((n : ℂ) + 1) * (u + v) n) 2
    have h : (fun n : ℕ => ((n : ℂ) + 1) * (u + v) n) =
        (fun n : ℕ => ((n : ℂ) + 1) * u n) + (fun n : ℕ => ((n : ℂ) + 1) * v n) := by
      ext n
      simp [mul_add]
    rw [h]
    exact hu.add hv
  smul_mem' c {u} hu := by
    change Memℓp (fun n : ℕ => ((n : ℂ) + 1) * (c • u) n) 2
    have h : (fun n : ℕ => ((n : ℂ) + 1) * (c • u) n) =
        c • (fun n : ℕ => ((n : ℂ) + 1) * u n) := by
      ext n
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact hu.const_smul c

noncomputable def domEx : Submodule ℂ L2 where
  carrier := { u | Memℓp (fun n : ℕ => ((n : ℂ) + 1) * u n) 2 ∧ ∑' n : ℕ, u n = 0 }
  zero_mem' := ⟨domA.zero_mem, tsum_zero⟩
  add_mem' {u v} hu hv := by
    refine ⟨domA.add_mem hu.1 hv.1, ?_⟩
    have hsu := summable_of_mul_memℓp u hu.1
    have hsv := summable_of_mul_memℓp v hv.1
    simp only [lp.coeFn_add, Pi.add_apply, hsu.tsum_add hsv, hu.2, hv.2, add_zero]
  smul_mem' c {u} hu := by
    refine ⟨domA.smul_mem c hu.1, ?_⟩
    have hsu := summable_of_mul_memℓp u hu.1
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [tsum_mul_left, hu.2, mul_zero]

noncomputable def opEx : domEx →ₗ[ℂ] L2 where
  toFun u := ⟨fun n => ((n : ℂ) + 1) * u.1 n, u.2.1⟩
  map_add' u v := by
    ext n
    change ((n : ℂ) + 1) * (u.1 n + v.1 n) = ((n : ℂ) + 1) * u.1 n + ((n : ℂ) + 1) * v.1 n
    ring
  map_smul' c u := by
    ext n
    change ((n : ℂ) + 1) * (c * u.1 n) = c * (((n : ℂ) + 1) * u.1 n)
    ring

lemma graphSubmodule_ex_isClosed :
    IsClosed (graphSubmodule domEx opEx : Set (WithLp 2 (L2 × L2))) := by
  have hset : (graphSubmodule domEx opEx : Set (WithLp 2 (L2 × L2))) =
      (⋂ n : ℕ, { p : WithLp 2 (L2 × L2) | p.snd n = ((n : ℂ) + 1) * p.fst n }) ∩
      { p : WithLp 2 (L2 × L2) | inner ℂ invN p.snd = 0 } := by
    ext p
    simp only [SetLike.mem_coe, graphSubmodule, LinearMap.mem_range, LinearMap.coe_mk,
      AddHom.coe_mk, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun n => rfl, ?_⟩
      change inner ℂ invN (opEx u) = 0
      rw [← u.2.2]
      exact (tsum_eq_inner_invN u.1 u.2.1).symm
    · rintro ⟨h1, h2⟩
      have hmem : Memℓp (fun n : ℕ => ((n : ℂ) + 1) * p.fst n) 2 := by
        have heq : (fun n : ℕ => ((n : ℂ) + 1) * p.fst n) = ⇑p.snd := funext fun n => (h1 n).symm
        rw [heq]
        exact lp.memℓp p.snd
      have hsum : ∑' n : ℕ, p.fst n = 0 := by
        rw [← h2]
        exact (inner_invN_eq_tsum p.fst p.snd h1).tsum_eq
      refine ⟨⟨p.fst, ⟨hmem, hsum⟩⟩, ?_⟩
      apply WithLp.ofLp_injective
      refine Prod.ext rfl ?_
      ext n
      exact (h1 n).symm
  rw [hset]
  refine IsClosed.inter (isClosed_iInter fun n => ?_) ?_
  · have hc1 : Continuous fun p : WithLp 2 (L2 × L2) => p.snd n :=
      (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).continuous.comp (WithLp.continuous_snd 2 L2 L2)
    have hc2 : Continuous fun p : WithLp 2 (L2 × L2) => ((n : ℂ) + 1) * p.fst n :=
      continuous_const.mul ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).continuous.comp (WithLp.continuous_fst 2 L2 L2))
    exact isClosed_eq hc1 hc2
  · have hc3 : Continuous fun p : WithLp 2 (L2 × L2) => inner ℂ invN p.snd :=
      continuous_const.inner (WithLp.continuous_snd 2 L2 L2)
    exact isClosed_eq hc3 continuous_const

noncomputable def singleL2 (k : ℕ) (c : ℂ) : L2 := lp.single 2 k c

lemma singleL2_apply (k n : ℕ) (c : ℂ) : singleL2 k c n = if n = k then c else 0 := by
  simp only [singleL2, lp.coeFn_single]
  rw [Pi.single_apply]

lemma singleL2_mem_domA (k : ℕ) (c : ℂ) : singleL2 k c ∈ domA := by
  change Memℓp (fun n : ℕ => ((n : ℂ) + 1) * singleL2 k c n) 2
  have heq : (fun n : ℕ => ((n : ℂ) + 1) * singleL2 k c n) =
      ⇑(singleL2 k (((k : ℂ) + 1) * c)) := by
    ext n
    rw [singleL2_apply, singleL2_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [heq]
  exact lp.memℓp _

lemma tsum_single_one (k : ℕ) : ∑' n : ℕ, singleL2 k 1 n = 1 := by
  have h : (fun n : ℕ => singleL2 k 1 n) = fun n : ℕ => if n = k then (1 : ℂ) else 0 := by
    ext n
    exact singleL2_apply k n 1
  rw [h]
  exact tsum_ite_eq k 1

lemma tsum_sum_single (s : Finset ℕ) :
    ∑' n : ℕ, (∑ j ∈ s, singleL2 j 1) n = (s.card : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have ha_sum : Summable fun n : ℕ => singleL2 a 1 n :=
      summable_of_mul_memℓp _ (singleL2_mem_domA a 1)
    have hs_sum : Summable fun n : ℕ => (∑ j ∈ s, singleL2 j 1) n :=
      summable_of_mul_memℓp _ (domA.sum_mem fun j _ => singleL2_mem_domA j 1)
    have hadd : (fun n : ℕ => (singleL2 a 1 + ∑ j ∈ s, singleL2 j 1) n) =
        fun n : ℕ => singleL2 a 1 n + (∑ j ∈ s, singleL2 j 1) n := rfl
    rw [hadd, ha_sum.tsum_add hs_sum, tsum_single_one a, ih, add_comm]

lemma domEx_dense : Dense (domEx : Set L2) := by
  have hsingle_clos : ∀ k : ℕ, singleL2 k 1 ∈ closure (domEx : Set L2) := by
    intro k
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨M, hM_lt⟩ := exists_nat_one_div_lt (mul_pos hε hε)
    let M1 : ℕ := M + 1
    have hM1_pos : (0 : ℝ) < (M1 : ℝ) := by positivity
    have hM1_inv_lt : ((M1 : ℝ)⁻¹) < ε * ε := by
      rw [← one_div]
      simpa [M1, Nat.cast_succ] using hM_lt
    let s : Finset ℕ := Finset.Ico (k + 1) (k + 1 + M1)
    have hs_card : s.card = M1 := by simp [s]
    let S : L2 := ∑ j ∈ s, singleL2 j 1
    let w : L2 := singleL2 k 1 - ((M1 : ℂ)⁻¹) • S
    have hwA : w ∈ domA :=
      domA.sub_mem (singleL2_mem_domA k 1)
        (domA.smul_mem _ (domA.sum_mem fun j _ => singleL2_mem_domA j 1))
    have hS_memA : S ∈ domA := domA.sum_mem fun j _ => singleL2_mem_domA j 1
    have hw_sum : ∑' n : ℕ, w n = 0 := by
      have hs1 : Summable (fun n : ℕ => singleL2 k 1 n) :=
        summable_of_mul_memℓp _ (singleL2_mem_domA k 1)
      have hsS : Summable (fun n : ℕ => S n) := summable_of_mul_memℓp S hS_memA
      have hS_tsum : ∑' n : ℕ, S n = (M1 : ℂ) := by
        rw [← hs_card]
        exact tsum_sum_single s
      have hw_fn : (fun n : ℕ => w n) =
          fun n : ℕ => singleL2 k 1 n - ((M1 : ℂ)⁻¹) * S n := by
        ext n
        change (singleL2 k 1 - ((M1 : ℂ)⁻¹) • S) n = _
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [hw_fn, hs1.tsum_sub (hsS.mul_left _), tsum_mul_left, tsum_single_one, hS_tsum]
      have hne : (M1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : M1 ≠ 0)
      rw [inv_mul_cancel₀ hne, sub_self]
    have hw_mem : w ∈ domEx := ⟨hwA, hw_sum⟩
    have hinner_S : inner ℂ S S = (M1 : ℂ) := by
      simp only [S, sum_inner, inner_sum]
      calc
        ∑ y ∈ s, ∑ x ∈ s, inner ℂ (singleL2 x 1) (singleL2 y 1)
            = ∑ y ∈ s, ∑ x ∈ s, (if x = y then (1 : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
              change inner ℂ (lp.single 2 x (1 : ℂ)) (singleL2 y 1) = _
              rw [lp.inner_single_left, singleL2_apply, RCLike.inner_apply']
              split_ifs with h
              · simp [h]
              · simp [Ne.symm h]
        _ = (M1 : ℂ) := by
              simp [Finset.sum_ite_eq, hs_card]
    have hnorm_S : ‖S‖ ^ 2 = (M1 : ℝ) := by
      have hre : ‖S‖ ^ 2 = RCLike.re (inner ℂ S S) := norm_sq_eq_re_inner S
      rw [hre, hinner_S]
      simp
    have hdist_sq : dist (singleL2 k 1) w ^ 2 < ε ^ 2 := by
      have hdiff : singleL2 k 1 - w = ((M1 : ℂ)⁻¹) • S := by simp [w]
      rw [dist_eq_norm, hdiff, norm_smul, mul_pow, norm_inv]
      have hnormM : ‖(M1 : ℂ)‖ = (M1 : ℝ) := by simp
      rw [hnormM, hnorm_S, inv_pow, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hM1_pos.ne', mul_one]
      simpa [sq] using hM1_inv_lt
    have hdist : dist (singleL2 k 1) w < ε :=
      lt_of_pow_lt_pow_left₀ 2 hε.le hdist_sq
    exact ⟨w, hw_mem, hdist⟩
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro f
  have hmem_clos : ∀ k : ℕ, lp.single 2 k (f k) ∈ domEx.topologicalClosure := by
    intro k
    have heq : lp.single 2 k (f k) = f k • singleL2 k 1 := by
      ext n
      rw [lp.coeFn_single, Pi.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        singleL2_apply]
      split_ifs with h
      · subst h; simp
      · simp
    rw [heq]
    refine domEx.topologicalClosure.smul_mem (f k) ?_
    exact hsingle_clos k
  have hsum_clos : ∀ s : Finset ℕ, (∑ k ∈ s, lp.single 2 k (f k)) ∈ closure (domEx : Set L2) := by
    intro s
    exact domEx.topologicalClosure.sum_mem fun k _ => hmem_clos k
  have hhas := lp.hasSum_single (E := fun _ : ℕ => ℂ) ENNReal.ofNat_ne_top f
  exact isClosed_closure.mem_of_tendsto hhas (Filter.Eventually.of_forall hsum_clos)

lemma domEx_symm : IsSymmetricOp domEx opEx := by
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  ext n
  rw [RCLike.inner_apply', RCLike.inner_apply']
  have hopu : (opEx u) n = ((n : ℂ) + 1) * u.1 n := rfl
  have hopv : (opEx v) n = ((n : ℂ) + 1) * v.1 n := rfl
  rw [hopu, hopv]
  have hstar : starRingEnd ℂ ((n : ℂ) + 1) = (n : ℂ) + 1 := by
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.conj_ofReal]
  rw [map_mul, hstar]
  ring

lemma domEx_not_selfAdjoint : ¬ IsSelfAdjointOp domEx opEx := by
  intro hsa
  let e0 : L2 := singleL2 0 1
  have hadj : IsAdjointPair domEx opEx e0 e0 := by
    intro u
    change inner ℂ (opEx u) (lp.single 2 0 (1 : ℂ)) = inner ℂ (u : L2) (lp.single 2 0 (1 : ℂ))
    rw [lp.inner_single_right, lp.inner_single_right]
    have hopu0 : (opEx u) 0 = (((0 : ℕ) : ℂ) + 1) * u.1 0 := rfl
    rw [hopu0]
    simp
  obtain ⟨he0_mem, _⟩ := hsa.2 e0 e0 hadj
  have htsum0 : ∑' n : ℕ, e0 n = 0 := he0_mem.2
  have htsum1 : ∑' n : ℕ, e0 n = 1 := tsum_single_one 0
  have h01 : (0 : ℂ) = 1 := htsum0.symm.trans htsum1
  exact zero_ne_one h01

lemma part4 :
    ∃ (dom : Submodule ℂ L2)
      (op : dom →ₗ[ℂ] L2)
      (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (L2 × L2)))),
      let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
      Dense (dom : Set L2) ∧
      IsSymmetricOp dom op ∧
      ¬ IsSelfAdjointOp dom op ∧
      (∃ t : L2, ∀ (v : dom) (hv : op v ∈ dom), (v : L2) + op ⟨op v, hv⟩ ≠ t) ∧
      ∃ T : L2 →L[ℂ] graphSubmodule dom op,
        ∀ (s : graphSubmodule dom op) (t : L2),
          inner ℂ (graphSndCLM dom op s) t = inner ℂ s (T t) := by
  refine ⟨domEx, opEx, graphSubmodule_ex_isClosed, domEx_dense, domEx_symm, domEx_not_selfAdjoint, ?_, ?_⟩
  · have hiff := part3 domEx opEx graphSubmodule_ex_isClosed domEx_symm
    by_contra h
    push_neg at h
    exact domEx_not_selfAdjoint (hiff.mpr h)
  · letI : CompleteSpace (graphSubmodule domEx opEx) := graphSubmodule_ex_isClosed.completeSpace_coe
    refine ⟨ContinuousLinearMap.adjoint (graphSndCLM domEx opEx), fun s t => ?_⟩
    exact (ContinuousLinearMap.adjoint_inner_right (graphSndCLM domEx opEx) s t).symm

end Counterexample

end OMA.P_mo_293890

theorem OMA.solution : type_of% @OMA.S_mo_293890.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H _ _ _ dom op hclosed
    exact OMA.P_mo_293890.part1 dom op hclosed
  · intro H _ _ _ dom op hclosed hsa
    exact OMA.P_mo_293890.part2 dom op hclosed hsa
  · intro H _ _ _ dom op hclosed hsym
    exact OMA.P_mo_293890.part3 dom op hclosed hsym
  · exact OMA.P_mo_293890.part4
