import OMAStatements.S_mo_424855
import Mathlib

open OMA.S_mo_424855
open scoped TensorProduct

namespace OMA.P_mo_424855

abbrev V := Fin 2 → ℂ
abbrev T := V ⊗[ℂ] V
abbrev W := Fin 2 × Fin 2 → ℂ

noncomputable def bT : Module.Basis (Fin 2 × Fin 2) ℂ T :=
  (Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))

noncomputable def e : T ≃ₗ[ℂ] W := bT.equivFun

lemma e_tmul (v w : V) (i j : Fin 2) : e (v ⊗ₜ w) (i, j) = w j * v i := by
  simp [e, bT]

lemma e_comm (x : T) (i j : Fin 2) :
    e (TensorProduct.comm ℂ V V x) (i, j) = e x (j, i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp only [TensorProduct.comm_tmul, e_tmul]; ring
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

lemma st_apply (v : V) : steinbergMonodromy v = ![v 1, 0] := rfl

lemma ps_apply {I : Type*} [Group I] (ψ : I →* ℂ) (g : I) (v : V) :
    principalSeriesInertia ψ g v = ![v 0, ψ g * v 1] := rfl

lemma triv_apply {I : Type*} [Group I] (g : I) : trivialInertia I g = 1 := rfl

lemma map11 : TensorProduct.map (1 : V →ₗ[ℂ] V) (1 : V →ₗ[ℂ] V) = (LinearMap.id : T →ₗ[ℂ] T) := by
  apply TensorProduct.ext'; intro v w; simp

lemma M0 : sym2Monodromy 0 = 0 := by
  apply TensorProduct.ext'; intro v w; simp [sym2Monodromy]

lemma eM (x : T) :
    e (sym2Monodromy steinbergMonodromy x) (0,0) = e x (1,0) + e x (0,1) ∧
    e (sym2Monodromy steinbergMonodromy x) (0,1) = e x (1,1) ∧
    e (sym2Monodromy steinbergMonodromy x) (1,0) = e x (1,1) ∧
    e (sym2Monodromy steinbergMonodromy x) (1,1) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    simp only [sym2Monodromy, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      map_add, Pi.add_apply, e_tmul, st_apply]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  | add a b ha hb =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [map_add, Pi.add_apply, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2] <;> ring

lemma eD {I : Type*} [Group I] (ψ : I →* ℂ) (g : I) (x : T) :
    e (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) x) (0,0)
      = e x (0,0) ∧
    e (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) x) (0,1)
      = ψ g * e x (0,1) ∧
    e (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) x) (1,0)
      = ψ g * e x (1,0) ∧
    e (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) x) (1,1)
      = ψ g * ψ g * e x (1,1) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    simp only [TensorProduct.map_tmul, e_tmul, ps_apply]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  | add a b ha hb =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [map_add, Pi.add_apply, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2] <;> ring

lemma T_eq_zero_iff (y : T) :
    y = 0 ↔ e y (0,0) = 0 ∧ e y (0,1) = 0 ∧ e y (1,0) = 0 ∧ e y (1,1) = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2, h3, h4⟩
    apply e.injective
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]

lemma mem_sym2 (x : T) : x ∈ sym2Space ↔ e x (0,1) = e x (1,0) := by
  unfold sym2Space
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearEquiv.coe_coe,
    LinearMap.id_apply]
  constructor
  · intro h
    have := congrArg (fun y => e y (1,0)) h
    simpa [e_comm] using this
  · intro h
    apply e.injective
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [e_comm, h]

def u00 : W := fun p => ![![1, 0], ![0, 0]] p.1 p.2
def u11 : W := fun p => ![![0, 0], ![0, 1]] p.1 p.2
def us : W := fun p => ![![0, 1], ![1, 0]] p.1 p.2

lemma li3 : LinearIndependent ℂ ![u00, us, u11] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h00 := congrFun hc (0,0)
  have h01 := congrFun hc (0,1)
  have h11 := congrFun hc (1,1)
  simp [Fin.sum_univ_succ, u00, us, u11] at h00 h01 h11
  intro i; fin_cases i <;> simp [h00, h01, h11]

lemma li2 : LinearIndependent ℂ ![u00, u11] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h00 := congrFun hc (0,0)
  have h11 := congrFun hc (1,1)
  simp [Fin.sum_univ_succ, u00, u11] at h00 h11
  intro i; fin_cases i <;> simp [h00, h11]

lemma li1 : LinearIndependent ℂ ![u00] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h00 := congrFun hc (0,0)
  simp [u00] at h00
  intro i; fin_cases i; simp [h00]

lemma mem3 (y : W) :
    y ∈ Submodule.span ℂ (Set.range ![u00, us, u11]) ↔ y (0,1) = y (1,0) := by
  rw [Submodule.mem_span_range_iff_exists_fun ℂ]
  constructor
  · rintro ⟨c, rfl⟩; simp [Fin.sum_univ_succ, u00, us, u11]
  · intro h
    refine ⟨![y (0,0), y (0,1), y (1,1)], ?_⟩
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, u00, us, u11, h]

lemma mem2 (y : W) :
    y ∈ Submodule.span ℂ (Set.range ![u00, u11]) ↔ y (0,1) = 0 ∧ y (1,0) = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun ℂ]
  constructor
  · rintro ⟨c, rfl⟩; simp [Fin.sum_univ_succ, u00, u11]
  · rintro ⟨h1, h2⟩
    refine ⟨![y (0,0), y (1,1)], ?_⟩
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, u00, u11, h1, h2]

lemma mem1 (y : W) :
    y ∈ Submodule.span ℂ (Set.range ![u00]) ↔ y (0,1) = 0 ∧ y (1,0) = 0 ∧ y (1,1) = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun ℂ]
  constructor
  · rintro ⟨c, rfl⟩; simp [u00]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨![y (0,0)], ?_⟩
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [u00, h1, h2, h3]

lemma fr3 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![u00, us, u11])) = 3 := by
  rw [finrank_span_eq_card li3]; simp

lemma fr2 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![u00, u11])) = 2 := by
  rw [finrank_span_eq_card li2]; simp

lemma fr1 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![u00])) = 1 := by
  rw [finrank_span_eq_card li1]; simp

lemma fr_sym2 : Module.finrank ℂ sym2Space = 3 := by
  have : sym2Space = (Submodule.span ℂ (Set.range ![u00, us, u11])).map
      (e.symm : W →ₗ[ℂ] T) := by
    ext x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem3, mem_sym2]
  rw [this, LinearEquiv.finrank_map_eq, fr3]

lemma fr_B : Module.finrank ℂ ↥(sym2Space ⊓ LinearMap.ker (sym2Monodromy steinbergMonodromy)) = 1 := by
  have : sym2Space ⊓ LinearMap.ker (sym2Monodromy steinbergMonodromy) =
      (Submodule.span ℂ (Set.range ![u00])).map (e.symm : W →ₗ[ℂ] T) := by
    ext x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem1, Submodule.mem_inf, mem_sym2,
      LinearMap.mem_ker, T_eq_zero_iff]
    obtain ⟨h1, h2, h3, h4⟩ := eM x
    rw [h1, h2, h3, h4]
    constructor
    · rintro ⟨h, h5, h6, -, -⟩
      have h7 : e x (1,0) = 0 := by linear_combination (1/2 : ℂ) * h5 - (1/2 : ℂ) * h
      exact ⟨h.trans h7, h7, h6⟩
    · rintro ⟨h5, h6, h7⟩
      refine ⟨h5.trans h6.symm, ?_, h7, h7, rfl⟩
      rw [h5, h6, add_zero]
  rw [this, LinearEquiv.finrank_map_eq, fr1]

lemma fix0 {a b : ℂ} (hb : b ≠ 1) (h : b * a = a) : a = 0 := by
  have : (b - 1) * a = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hb)

lemma iInf_triv {I : Type*} [Group I] (χ : I →* ℂ) (hχ : ∀ g, χ g = 1) :
    (⨅ g : I, LinearMap.ker (χ g • TensorProduct.map (trivialInertia I g) (trivialInertia I g)
      - LinearMap.id) : Submodule ℂ T) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [Submodule.mem_iInf]
  intro g
  rw [LinearMap.mem_ker]
  simp [triv_apply, map11, hχ]

lemma iInf_ram {I : Type*} [Group I] (χ : I →* ℂ) (hχ : ∃ g, χ g ≠ 1) :
    (⨅ g : I, LinearMap.ker (χ g • TensorProduct.map (trivialInertia I g) (trivialInertia I g)
      - LinearMap.id) : Submodule ℂ T) = ⊥ := by
  obtain ⟨g, hg⟩ := hχ
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  have h := hx g
  rw [LinearMap.mem_ker] at h
  simp only [triv_apply, map11, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at h
  have h2 : (χ g - 1) • x = 0 := (sub_smul (χ g) 1 x).trans (by rw [one_smul]; exact h)
  exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hg))

lemma cond_B {I : Type*} [Group I] (χ : I →* ℂ) (hχ : ∀ g, χ g = 1) :
    sym2Conductor (trivialInertia I) steinbergMonodromy χ = 2 := by
  unfold sym2Conductor
  rw [iInf_triv χ hχ, inf_top_eq, fr_sym2, fr_B]

lemma cond_C {I : Type*} [Group I] (χ : I →* ℂ) (hχ : ∃ g, χ g ≠ 1) :
    sym2Conductor (trivialInertia I) 0 χ = 3 := by
  unfold sym2Conductor
  rw [iInf_ram χ hχ, inf_bot_eq, fr_sym2]
  simp

lemma memPS {I : Type*} [Group I] (ψ : I →* ℂ) (χ : I →* ℂ) (hχ : ∀ g, χ g = 1) (x : T) :
    x ∈ sym2Space ⊓ (⨅ g : I, LinearMap.ker (χ g • TensorProduct.map (principalSeriesInertia ψ g)
      (principalSeriesInertia ψ g) - LinearMap.id)) ↔
    e x (0,1) = e x (1,0) ∧ ∀ g, ψ g * e x (0,1) = e x (0,1) ∧ ψ g * e x (1,0) = e x (1,0) ∧
      ψ g * ψ g * e x (1,1) = e x (1,1) := by
  rw [Submodule.mem_inf, mem_sym2, Submodule.mem_iInf]
  refine and_congr Iff.rfl (forall_congr' fun g => ?_)
  rw [LinearMap.mem_ker, hχ g, one_smul, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  obtain ⟨a0, a1, a2, a3⟩ := eD ψ g x
  constructor
  · intro h
    rw [h] at a1 a2 a3
    exact ⟨a1.symm, a2.symm, a3.symm⟩
  · rintro ⟨b1, b2, b3⟩
    apply e.injective
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact a0
    · exact a1.trans b1
    · exact a2.trans b2
    · exact a3.trans b3

lemma cond_Dq {I : Type*} [Group I] (ψ : I →* ℂ) (hψ : ∃ g, ψ g ≠ 1) (χ : I →* ℂ)
    (hχ : ∀ g, χ g = 1) (hq : ∀ g, ψ g ^ 2 = 1) :
    sym2Conductor (principalSeriesInertia ψ) 0 χ = 1 := by
  unfold sym2Conductor
  rw [M0, LinearMap.ker_zero, inf_top_eq, fr_sym2]
  obtain ⟨g0, hg0⟩ := hψ
  have : sym2Space ⊓ (⨅ g : I, LinearMap.ker (χ g • TensorProduct.map (principalSeriesInertia ψ g)
      (principalSeriesInertia ψ g) - LinearMap.id)) =
      (Submodule.span ℂ (Set.range ![u00, u11])).map (e.symm : W →ₗ[ℂ] T) := by
    ext x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem2, memPS ψ χ hχ]
    constructor
    · rintro ⟨h, hg⟩
      have h1 : e x (0,1) = 0 := fix0 hg0 (hg g0).1
      exact ⟨h1, h ▸ h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1.trans h2.symm, fun g => ⟨by rw [h1, mul_zero], by rw [h2, mul_zero], ?_⟩⟩
      rw [← sq, hq g, one_mul]
  rw [this, LinearEquiv.finrank_map_eq, fr2]

lemma cond_Dn {I : Type*} [Group I] (ψ : I →* ℂ) (hψ : ∃ g, ψ g ≠ 1) (χ : I →* ℂ)
    (hχ : ∀ g, χ g = 1) (hq : ∃ g, ψ g ^ 2 ≠ 1) :
    sym2Conductor (principalSeriesInertia ψ) 0 χ = 2 := by
  unfold sym2Conductor
  rw [M0, LinearMap.ker_zero, inf_top_eq, fr_sym2]
  obtain ⟨g0, hg0⟩ := hψ
  obtain ⟨g1, hg1⟩ := hq
  have : sym2Space ⊓ (⨅ g : I, LinearMap.ker (χ g • TensorProduct.map (principalSeriesInertia ψ g)
      (principalSeriesInertia ψ g) - LinearMap.id)) =
      (Submodule.span ℂ (Set.range ![u00])).map (e.symm : W →ₗ[ℂ] T) := by
    ext x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem1, memPS ψ χ hχ]
    constructor
    · rintro ⟨h, hg⟩
      have h1 : e x (0,1) = 0 := fix0 hg0 (hg g0).1
      have h3 : e x (1,1) = 0 := fix0 (by rw [← sq]; exact hg1) (hg g1).2.2
      exact ⟨h1, h ▸ h1, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.trans h2.symm, fun g => ⟨by rw [h1, mul_zero], by rw [h2, mul_zero],
        by rw [h3, mul_zero]⟩⟩
  rw [this, LinearEquiv.finrank_map_eq, fr1]

def v0 : V := ![1, 0]

lemma v0_ne : v0 ≠ 0 := by
  intro h; have := congrFun h 0; simp [v0] at this

lemma memv0 (v : V) : v ∈ Submodule.span ℂ {v0} ↔ v 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [v0]
  · intro h; exact ⟨v 0, by funext i; fin_cases i <;> simp [v0, h]⟩

lemma cond_E {I : Type*} [Group I] :
    localConductor2 (trivialInertia I) steinbergMonodromy = 1 := by
  unfold localConductor2
  have h1 : (⨅ g : I, LinearMap.ker (trivialInertia I g - LinearMap.id) : Submodule ℂ V) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_iInf]
    intro g
    rw [LinearMap.mem_ker]
    simp only [triv_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.id_apply, sub_self]
  have h2 : LinearMap.ker steinbergMonodromy = Submodule.span ℂ {v0} := by
    ext v
    rw [memv0, LinearMap.mem_ker, st_apply]
    constructor
    · intro h; simpa using congrFun h 0
    · intro h; funext i; fin_cases i <;> simp [h]
  rw [h1, inf_top_eq, h2, finrank_span_singleton v0_ne, Module.finrank_fin_fun]

lemma cond_F {I : Type*} [Group I] (ψ : I →* ℂ) (hψ : ∃ g, ψ g ≠ 1) :
    localConductor2 (principalSeriesInertia ψ) 0 = 1 := by
  unfold localConductor2
  obtain ⟨g0, hg0⟩ := hψ
  have h1 : (⨅ g : I, LinearMap.ker (principalSeriesInertia ψ g - LinearMap.id) :
      Submodule ℂ V) = Submodule.span ℂ {v0} := by
    ext v
    rw [memv0, Submodule.mem_iInf]
    constructor
    · intro h
      have h2 := h g0
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, ps_apply] at h2
      have h3 := congrFun h2 1
      simp at h3
      exact fix0 hg0 h3
    · intro h g
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, ps_apply]
      funext i; fin_cases i <;> simp [h]
  rw [LinearMap.ker_zero, top_inf_eq, h1, finrank_span_singleton v0_ne, Module.finrank_fin_fun]

lemma glob (N M a b : ℕ) (hN : N.Prime) (hM : Squarefree M) (hc : Nat.Coprime N M) :
    globalConductor N M a b = N ^ a * M ^ b := by
  unfold globalConductor
  rw [Nat.Coprime.primeFactors_mul hc, Finset.prod_union hc.disjoint_primeFactors,
    hN.primeFactors, Finset.prod_singleton, if_pos rfl]
  congr 1
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hM]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [if_neg]
  rintro rfl
  have := Nat.Coprime.eq_one_of_dvd hc (Nat.dvd_of_mem_primeFactors hp)
  exact hN.one_lt.ne' this

end OMA.P_mo_424855

open OMA.P_mo_424855 in
theorem OMA.solution : type_of% @OMA.S_mo_424855.main := by
  intro N M hN hM hc I_N I_M _ _ χ_N hχN χ_M hχM ψ hψ
  have hM0 : M ≠ 0 := by rintro rfl; exact not_squarefree_zero hM
  have hN1 : 1 < N := hN.one_lt
  have key : N ^ 2 * M ^ 3 ≠ N * M ^ 3 := by
    intro h
    have h' : N ^ 2 = N := Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hM0) 3) h
    nlinarith
  refine ⟨cond_E, cond_B χ_N hχN, cond_C χ_M hχM, ?_, ?_, ?_, cond_F ψ hψ, ?_, ?_⟩
  · rw [glob N 1 _ _ hN squarefree_one (Nat.coprime_one_right N), cond_B 1 (fun _ => rfl)]
    simp
  · rw [glob N M _ _ hN hM hc, cond_B χ_N hχN, cond_C χ_M hχM]
  · rw [glob N M _ _ hN hM hc, cond_B χ_N hχN, cond_C χ_M hχM]; exact key
  · rw [glob N M _ _ hN hM hc, cond_C χ_M hχM]
    by_cases hq : ∀ g, ψ g ^ 2 = 1
    · rw [cond_Dq ψ hψ χ_N hχN hq, pow_one]; exact iff_of_true rfl hq
    · rw [cond_Dn ψ hψ χ_N hχN (not_forall.mp hq)]; exact iff_of_false key hq
  · rw [glob N M _ _ hN hM hc, cond_C χ_M hχM]
    by_cases hq : ∀ g, ψ g ^ 2 = 1
    · rw [cond_Dq ψ hψ χ_N hχN hq, pow_one]
      exact iff_of_false (fun h => key h.symm) (fun ⟨g, hg⟩ => hg (hq g))
    · rw [cond_Dn ψ hψ χ_N hχN (not_forall.mp hq)]; exact iff_of_true rfl (not_forall.mp hq)
