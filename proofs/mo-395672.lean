import OMAStatements.S_mo_395672
import Mathlib

open OMA.S_mo_395672
open scoped Matrix

namespace OMA.P_mo_395672

lemma det_one_sub {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    (1 - X).det = 1 - X.trace + X.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp [Matrix.one_apply]
  ring

lemma det_sub_one {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    (X - 1).det = 1 - X.trace + X.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp [Matrix.one_apply]
  ring

lemma ch2 {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.one_apply] <;> ring

lemma pol {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    A * B + B * A = A.trace • B + B.trace • A
      + ((A * B).trace - A.trace * B.trace) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.one_apply] <;> ring

lemma tr_sub_one_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    ((A - 1) * (B - 1)).trace = (A * B).trace - A.trace - B.trace + 2 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  ring

lemma tr_sub_one {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A - 1).trace = A.trace - 2 := by
  simp [Matrix.trace_fin_two, Matrix.one_apply]

lemma fr {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (h0 : A ≠ 0) (hd : A.det = 0) :
    Module.finrank K (LinearMap.ker (Matrix.toLin' A)) = 1 := by
  have h1 : LinearMap.ker (Matrix.toLin' A) ≠ ⊥ := by
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hd
    intro hb
    have : v ∈ LinearMap.ker (Matrix.toLin' A) := by
      simp [LinearMap.mem_ker, Matrix.toLin'_apply, hv]
    rw [hb] at this
    exact hv0 ((Submodule.mem_bot K).mp this)
  have h2 : LinearMap.ker (Matrix.toLin' A) ≠ ⊤ := by
    intro ht
    apply h0
    have : Matrix.toLin' A = 0 := LinearMap.ker_eq_top.mp ht
    exact Matrix.toLin'.map_eq_zero_iff.mp this
  have h3 := Submodule.finrank_lt h2
  rw [Module.finrank_fin_fun] at h3
  have h4 : Module.finrank K (LinearMap.ker (Matrix.toLin' A)) ≠ 0 := by
    intro h; exact h1 (Submodule.finrank_eq_zero.mp h)
  omega

lemma det_inv_mul {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (x : Matrix.GeneralLinearGroup n R) : (x⁻¹).val.det * x.val.det = 1 := by
  rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]

end OMA.P_mo_395672

open OMA.P_mo_395672 in
theorem OMA.solution : type_of% @OMA.S_mo_395672.main := by
  intro p _ Γ _ ρ Frob a S htr hdet hcheb hdiv
  have key : ∀ γ : Γ, Matrix.det (1 - (ρ γ).val) = 0 := by
    intro γ
    obtain ⟨ℓ, hℓN, hℓp, h, hconj⟩ := hcheb γ (S.sup id + 1)
    have hℓS : ℓ ∉ S := by
      intro hmem
      have := Finset.le_sup (f := id) hmem
      simp at this
      omega
    have h1 : Matrix.det (1 - (ρ (Frob ℓ)).val) = 0 := by
      rw [det_one_sub, htr ℓ hℓp hℓS, hdet ℓ hℓp hℓS]
      obtain ⟨k, hk⟩ := hdiv ℓ hℓp hℓS
      have : (((ℓ : ℤ) + 1 - a ℓ : ℤ) : ZMod p) = 0 := by
        rw [hk]; push_cast; simp
      push_cast at this
      linear_combination this
    rw [hconj, det_one_sub] at h1
    rw [det_one_sub]
    have ht : ((h * ρ γ * h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p))).val.trace
        = (ρ γ).val.trace := by
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hd : ((h * ρ γ * h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p))).val.det
        = (ρ γ).val.det := by
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
      have := det_inv_mul h
      linear_combination (ρ γ).val.det * this
    rw [ht, hd] at h1
    exact h1
  have trd : ∀ γ : Γ, (ρ γ).val.trace = 1 + (ρ γ).val.det := by
    intro γ
    have := key γ
    rw [det_one_sub] at this
    linear_combination -this
  refine ⟨key, ?_⟩
  by_cases hA : ∃ γ0, (ρ γ0).val ≠ 1 ∧ Matrix.det (ρ γ0).val = 1
  · obtain ⟨γ0, hne, hd0⟩ := hA
    set u := (ρ γ0).val with hu
    set N := u - 1 with hN
    have hN0 : N ≠ 0 := by
      intro h; apply hne; rw [hN] at h; exact sub_eq_zero.mp h
    have hNd : N.det = 0 := by
      rw [hN, det_sub_one]; have := key γ0; rw [det_one_sub] at this; exact this
    have hfr := fr N hN0 hNd
    refine ⟨LinearMap.ker (Matrix.toLin' N), hfr, ?_⟩
    intro γ v hv
    have hv' : N *ᵥ v = 0 := by simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hv
    set g := (ρ γ).val with hg
    set w := (ρ (γ⁻¹ * γ0 * γ)).val with hw
    have hgw : g * w = u * g := by
      rw [hg, hw, hu, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
      congr 2
      group
    have hwd : w.det = 1 := by
      rw [hw, map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
        map_inv, ← hu, hd0]
      have := det_inv_mul (ρ γ)
      linear_combination this
    have hwt : w.trace = 2 := by rw [hw, trd, ← hw, hwd]; norm_num
    have hut : u.trace = 2 := by rw [hu, trd, ← hu, hd0]; norm_num
    have huwd : (u * w).det = 1 := by rw [Matrix.det_mul, hd0, hwd, one_mul]
    have huwt : (u * w).trace = 2 := by
      have h1 : u * w = (ρ (γ0 * (γ⁻¹ * γ0 * γ))).val := by
        rw [map_mul, Units.val_mul]
      rw [h1, trd, ← h1, huwd]; norm_num
    set M := w - 1 with hM
    have hMM : M * M = 0 := by
      rw [ch2, hM, tr_sub_one, hwt, det_sub_one, hwt, hwd]; norm_num
    have hMN : M * N + N * M = 0 := by
      rw [pol, hM, hN, tr_sub_one, tr_sub_one, hwt, hut, tr_sub_one_mul,
        Matrix.trace_mul_comm, huwt, hwt, hut]
      norm_num
    have hMv : M *ᵥ v = 0 := by
      by_contra hx
      set x := M *ᵥ v with hxdef
      have hxN : N *ᵥ x = 0 := by
        have : (N * M) = -(M * N) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hMN
        rw [hxdef, Matrix.mulVec_mulVec, this, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv',
          Matrix.mulVec_zero, neg_zero]
      have hxk : x ∈ LinearMap.ker (Matrix.toLin' N) := by
        simp [LinearMap.mem_ker, Matrix.toLin'_apply, hxN]
      have hx0 : (⟨x, hxk⟩ : LinearMap.ker (Matrix.toLin' N)) ≠ 0 := by
        intro h; apply hx; exact congrArg Subtype.val h
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hx0).mp hfr ⟨v, hv⟩
      have hc' : c • x = v := congrArg Subtype.val hc
      apply hx
      rw [hxdef, ← hc', Matrix.mulVec_smul, hxdef, Matrix.mulVec_mulVec, hMM,
        Matrix.zero_mulVec, smul_zero]
    have hwv : w *ᵥ v = v := by
      have : (w - 1) *ᵥ v = 0 := hMv
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
      exact this
    show Matrix.toLin' N (g *ᵥ v) = 0
    rw [Matrix.toLin'_apply, hN, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      ← hgw, ← Matrix.mulVec_mulVec, hwv, sub_self]
  · push_neg at hA
    by_cases hB : ∃ γ1, (ρ γ1).val ≠ 1
    · obtain ⟨γ1, hne⟩ := hB
      set N := (ρ γ1).val - 1 with hN
      have hN0 : N ≠ 0 := by
        intro h; apply hne; rw [hN] at h; exact sub_eq_zero.mp h
      have hNd : N.det = 0 := by
        rw [hN, det_sub_one]; have := key γ1; rw [det_one_sub] at this; exact this
      refine ⟨LinearMap.ker (Matrix.toLin' N), fr N hN0 hNd, ?_⟩
      intro γ v hv
      have hv' : N *ᵥ v = 0 := by simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hv
      have hcomm : (ρ γ1).val * (ρ γ).val = (ρ γ).val * (ρ γ1).val := by
        have hc1 : (ρ (γ1 * γ * γ1⁻¹ * γ⁻¹)).val = 1 := by
          by_contra hc
          apply hA _ hc
          rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, Units.val_mul,
            Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, map_inv, map_inv]
          have e1 := det_inv_mul (ρ γ1)
          have e2 := det_inv_mul (ρ γ)
          linear_combination (ρ γ).val.det * ((ρ γ)⁻¹).val.det * e1 + e2
        have hc2 : ρ (γ1 * γ * γ1⁻¹ * γ⁻¹) = 1 := Units.ext hc1
        have hc3 : ρ γ1 * ρ γ = ρ γ * ρ γ1 := by
          rw [map_mul, map_mul, map_mul, map_inv, map_inv] at hc2
          have := mul_inv_eq_one.mp hc2
          exact (mul_inv_eq_iff_eq_mul.mp this)
        rw [← Units.val_mul, ← Units.val_mul, hc3]
      show Matrix.toLin' N ((ρ γ).val *ᵥ v) = 0
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hN, Matrix.sub_mul, hcomm, Matrix.one_mul,
        ← mul_sub_one, ← Matrix.mulVec_mulVec, ← hN, hv', Matrix.mulVec_zero]
    · push_neg at hB
      have e0 : (Pi.single 0 1 : Fin 2 → ZMod p) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      refine ⟨ZMod p ∙ (Pi.single 0 1 : Fin 2 → ZMod p), finrank_span_singleton e0, ?_⟩
      intro γ v hv
      rw [hB γ, Matrix.one_mulVec]
      exact hv
