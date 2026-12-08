import OMAStatements.S_mo_122345

open OMA.S_mo_122345
open scoped Polynomial DirectSum Matrix

namespace OMA.P_mo_122345

private noncomputable def cyclicForm {𝔽 : Type} [Field 𝔽] {q : 𝔽[X]} (hq : q ≠ 0) :
    (𝔽[X] ⧸ Ideal.span ({q} : Set 𝔽[X])) → (𝔽[X] ⧸ Ideal.span ({q} : Set 𝔽[X])) → 𝔽 :=
  let q₀ : 𝔽[X] := Polynomial.C q.leadingCoeff⁻¹ * q
  have hq₀ : q₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq)
  have hmem : ∀ f : 𝔽[X], f ∈ Ideal.span ({q} : Set 𝔽[X]) ↔ q₀ ∣ f := fun f => by
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨Polynomial.C q.leadingCoeff * g, ?_⟩
      have hc : Polynomial.C q.leadingCoeff⁻¹ * Polynomial.C q.leadingCoeff = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq), map_one]
      calc q * g = q * (1 * g) := by ring
        _ = q * ((Polynomial.C q.leadingCoeff⁻¹ * Polynomial.C q.leadingCoeff) * g) := by rw [hc]
        _ = q₀ * (Polynomial.C q.leadingCoeff * g) := by dsimp [q₀]; ring
    · rintro ⟨g, rfl⟩
      exact ⟨Polynomial.C q.leadingCoeff⁻¹ * g, by dsimp [q₀]; ring⟩
  let lam : (𝔽[X] ⧸ Ideal.span ({q} : Set 𝔽[X])) → 𝔽 :=
    Quotient.lift (fun f : 𝔽[X] => (f %ₘ q₀).coeff (q₀.natDegree - 1)) (by
      intro a b hab
      have hsub : a - b ∈ Ideal.span ({q} : Set 𝔽[X]) :=
        (Submodule.quotientRel_def (Ideal.span ({q} : Set 𝔽[X]))).mp hab
      have hdvd : q₀ ∣ a - b := (hmem (a - b)).mp hsub
      rw [Polynomial.modByMonic_eq_of_dvd_sub hq₀ hdvd])
  fun u v => lam (u * v)

private lemma cyclicForm_mk {𝔽 : Type} [Field 𝔽] {q : 𝔽[X]} (hq : q ≠ 0) (f g : 𝔽[X]) :
    cyclicForm hq (Ideal.Quotient.mk _ f) (Ideal.Quotient.mk _ g) =
      ((f * g) %ₘ (Polynomial.C q.leadingCoeff⁻¹ * q)).coeff
        ((Polynomial.C q.leadingCoeff⁻¹ * q).natDegree - 1) :=
  rfl

private lemma cyclicForm_add_left {𝔽 : Type} [Field 𝔽] {q : 𝔽[X]} (hq : q ≠ 0)
    (u₁ u₂ v : 𝔽[X] ⧸ Ideal.span ({q} : Set 𝔽[X])) :
    cyclicForm hq (u₁ + u₂) v = cyclicForm hq u₁ v + cyclicForm hq u₂ v := by
  refine Quotient.inductionOn₃ u₁ u₂ v fun a b c => ?_
  change cyclicForm hq (Ideal.Quotient.mk _ (a + b)) (Ideal.Quotient.mk _ c) =
    cyclicForm hq (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ c) +
    cyclicForm hq (Ideal.Quotient.mk _ b) (Ideal.Quotient.mk _ c)
  simp only [cyclicForm_mk, add_mul, Polynomial.add_modByMonic, Polynomial.coeff_add]

private lemma cyclicForm_symm {𝔽 : Type} [Field 𝔽] {q : 𝔽[X]} (hq : q ≠ 0)
    (u v : 𝔽[X] ⧸ Ideal.span ({q} : Set 𝔽[X])) :
    cyclicForm hq u v = cyclicForm hq v u := by
  refine Quotient.inductionOn₂ u v fun a b => ?_
  change cyclicForm hq (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b) =
    cyclicForm hq (Ideal.Quotient.mk _ b) (Ideal.Quotient.mk _ a)
  simp only [cyclicForm_mk, mul_comm]

private lemma cyclicForm_C_smul_left {𝔽 : Type} [Field 𝔽] {q : 𝔽[X]} (hq : q ≠ 0)
    (c : 𝔽) (u v : 𝔽[X] ⧸ Ideal.span ({q} : Set 𝔽[X])) :
    cyclicForm hq (Polynomial.C c • u) v = c * cyclicForm hq u v := by
  refine Quotient.inductionOn₂ u v fun a b => ?_
  change cyclicForm hq (Ideal.Quotient.mk _ (Polynomial.C c * a)) (Ideal.Quotient.mk _ b) =
    c * cyclicForm hq (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b)
  simp only [cyclicForm_mk, mul_assoc, ← Polynomial.smul_eq_C_mul, smul_mul_assoc,
    Polynomial.smul_modByMonic, Polynomial.coeff_smul, smul_eq_mul]

private lemma cyclicForm_X_smul {𝔽 : Type} [Field 𝔽] {q : 𝔽[X]} (hq : q ≠ 0)
    (u v : 𝔽[X] ⧸ Ideal.span ({q} : Set 𝔽[X])) :
    cyclicForm hq ((Polynomial.X : 𝔽[X]) • u) v =
      cyclicForm hq u ((Polynomial.X : 𝔽[X]) • v) := by
  refine Quotient.inductionOn₂ u v fun a b => ?_
  change cyclicForm hq (Ideal.Quotient.mk _ (Polynomial.X * a)) (Ideal.Quotient.mk _ b) =
    cyclicForm hq (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ (Polynomial.X * b))
  simp only [cyclicForm_mk]
  congr 2
  ring

private lemma cyclicForm_nondeg {𝔽 : Type} [Field 𝔽] {q : 𝔽[X]} (hq : q ≠ 0)
    (u : 𝔽[X] ⧸ Ideal.span ({q} : Set 𝔽[X]))
    (hu : ∀ v, cyclicForm hq u v = 0) : u = 0 := by
  refine Quotient.inductionOn u (fun f hf => ?_) hu
  set q₀ : 𝔽[X] := Polynomial.C q.leadingCoeff⁻¹ * q
  have hq₀ : q₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq)
  set r : 𝔽[X] := f %ₘ q₀
  have hmk : (Ideal.Quotient.mk (Ideal.span ({q} : Set 𝔽[X])) f :
      𝔽[X] ⧸ Ideal.span ({q} : Set 𝔽[X])) = Ideal.Quotient.mk _ r := by
    rw [Ideal.Quotient.eq]
    rw [Ideal.mem_span_singleton]
    obtain ⟨g, hg⟩ := Polynomial.dvd_modByMonic_sub f q₀
    refine ⟨-(Polynomial.C q.leadingCoeff⁻¹ * g), ?_⟩
    have h1 : f - r = -(r - f) := by ring
    rw [h1, hg]
    dsimp [q₀]
    ring
  by_cases hr : r = 0
  · change Ideal.Quotient.mk (Ideal.span ({q} : Set 𝔽[X])) f = 0
    rw [hmk, hr, map_zero]
  · exfalso
    have hdeg : r.degree < q₀.degree := Polynomial.degree_modByMonic_lt f hq₀
    have hnat : r.natDegree < q₀.natDegree :=
      (Polynomial.natDegree_lt_natDegree_iff hr).mpr hdeg
    set d := q₀.natDegree
    set k := r.natDegree
    have hk_add : k + (d - 1 - k) = d - 1 := by omega
    have hd_pos : 0 < d := by omega
    set g : 𝔽[X] := r * Polynomial.X ^ (d - 1 - k)
    have hg_nat : g.natDegree = d - 1 := by
      rw [Polynomial.natDegree_mul_X_pow (d - 1 - k) hr]
      exact hk_add
    have hg_deg : g.degree < q₀.degree := by
      apply Polynomial.degree_lt_degree
      rw [hg_nat]
      omega
    have hg_mod : g %ₘ q₀ = g := (Polynomial.modByMonic_eq_self_iff hq₀).mpr hg_deg
    have h0 := hf (Ideal.Quotient.mk _ (Polynomial.X ^ (d - 1 - k)))
    change cyclicForm hq (Ideal.Quotient.mk _ f) (Ideal.Quotient.mk _ (Polynomial.X ^ (d - 1 - k))) = 0 at h0
    rw [hmk, cyclicForm_mk] at h0
    change (g %ₘ q₀).coeff (d - 1) = 0 at h0
    rw [hg_mod, ← hk_add] at h0
    have hcoeff : g.coeff (k + (d - 1 - k)) = r.coeff k := by
      dsimp [g]
      rw [Polynomial.coeff_mul_X_pow]
    rw [hcoeff] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hr h0

end OMA.P_mo_122345

theorem OMA.solution : type_of% @OMA.S_mo_122345.main := by
  intro 𝔽 n _ A
  let M := Module.AEval' A.mulVecLin
  have hTor : Module.IsTorsion 𝔽[X] M := by
    intro m
    have hint : IsIntegral 𝔽 A.mulVecLin := Algebra.IsIntegral.isIntegral A.mulVecLin
    refine ⟨⟨minpoly 𝔽 A.mulVecLin, mem_nonZeroDivisors_of_ne_zero (minpoly.ne_zero hint)⟩, ?_⟩
    apply (Module.AEval'.of A.mulVecLin).symm.injective
    rw [Submonoid.smul_def, map_zero]
    change Polynomial.aeval A.mulVecLin (minpoly 𝔽 A.mulVecLin) ((Module.AEval'.of A.mulVecLin).symm m) = 0
    rw [minpoly.aeval]
    rfl
  obtain ⟨ι, hι, p, hp, e, ⟨Φ⟩⟩ := Module.equiv_directSum_of_isTorsion (R := 𝔽[X]) (M := M) hTor
  classical
  have hq : ∀ i : ι, p i ^ e i ≠ 0 := fun i => pow_ne_zero (e i) (hp i).ne_zero
  let Bsum : (⨁ i : ι, 𝔽[X] ⧸ Submodule.span 𝔽[X] {p i ^ e i}) →
      (⨁ i : ι, 𝔽[X] ⧸ Submodule.span 𝔽[X] {p i ^ e i}) → 𝔽 :=
    fun x y => ∑ i : ι, OMA.P_mo_122345.cyclicForm (hq i) (x i) (y i)
  let ψ : (Fin n → 𝔽) → ⨁ i : ι, 𝔽[X] ⧸ Submodule.span 𝔽[X] {p i ^ e i} :=
    fun v => Φ (Module.AEval'.of A.mulVecLin v)
  let B : (Fin n → 𝔽) → (Fin n → 𝔽) → 𝔽 := fun v w => Bsum (ψ v) (ψ w)
  have hB_add_left : ∀ v₁ v₂ w, B (v₁ + v₂) w = B v₁ w + B v₂ w := by
    intro v₁ v₂ w
    simp only [B, Bsum, ψ, map_add, DirectSum.add_apply, OMA.P_mo_122345.cyclicForm_add_left,
      Finset.sum_add_distrib]
  have hB_symm : ∀ v w, B v w = B w v := by
    intro v w
    simp only [B, Bsum]
    exact Finset.sum_congr rfl fun i _ => OMA.P_mo_122345.cyclicForm_symm (hq i) _ _
  have hB_smul_left : ∀ (c : 𝔽) v w, B (c • v) w = c * B v w := by
    intro c v w
    have hψ : ψ (c • v) = Polynomial.C c • ψ v := by
      dsimp [ψ]
      rw [map_smul, ← Module.AEval.C_smul, map_smul]
    simp only [B, Bsum, hψ, DirectSum.smul_apply, OMA.P_mo_122345.cyclicForm_C_smul_left,
      Finset.mul_sum]
  have hB_smul_right : ∀ (c : 𝔽) v w, B v (c • w) = c * B v w := by
    intro c v w
    rw [hB_symm, hB_smul_left, hB_symm]
  have hB_zero_left : ∀ w, B 0 w = 0 := by
    intro w
    have h := hB_smul_left 0 0 w
    simpa using h
  have hB_sum_left : ∀ {α : Type} (s : Finset α) (f : α → Fin n → 𝔽) (w : Fin n → 𝔽),
      B (∑ a ∈ s, f a) w = ∑ a ∈ s, B (f a) w := by
    intro α s f w
    classical
    refine Finset.induction_on s ?_ ?_
    · simp [hB_zero_left]
    · intro a s ha ih
      rw [Finset.sum_insert ha, hB_add_left, ih, Finset.sum_insert ha]
  have hB_sum_right : ∀ {α : Type} (s : Finset α) (v : Fin n → 𝔽) (f : α → Fin n → 𝔽),
      B v (∑ a ∈ s, f a) = ∑ a ∈ s, B v (f a) := by
    intro α s v f
    rw [hB_symm, hB_sum_left]
    exact Finset.sum_congr rfl fun a _ => hB_symm _ _
  have hB_A : ∀ v w, B (A.mulVec v) w = B v (A.mulVec w) := by
    intro v w
    have hψA : ∀ u, ψ (A.mulVec u) = (Polynomial.X : 𝔽[X]) • ψ u := by
      intro u
      dsimp [ψ]
      change Φ (Module.AEval'.of A.mulVecLin (A.mulVecLin u)) = _
      rw [← Module.AEval'.X_smul_of, map_smul]
    simp only [B, Bsum, hψA, DirectSum.smul_apply]
    exact Finset.sum_congr rfl fun i _ => OMA.P_mo_122345.cyclicForm_X_smul (hq i) _ _
  have hB_nondeg : ∀ v, (∀ w, B v w = 0) → v = 0 := by
    intro v hv
    have hψ0 : ψ v = 0 := by
      ext i
      apply OMA.P_mo_122345.cyclicForm_nondeg (hq i)
      intro u
      let y := DirectSum.of (fun j : ι => 𝔽[X] ⧸ Submodule.span 𝔽[X] {p j ^ e j}) i u
      let w := (Module.AEval'.of A.mulVecLin).symm (Φ.symm y)
      have hψw : ψ w = y := by simp [ψ, w]
      have h0 : Bsum (ψ v) y = 0 := by rw [← hψw]; exact hv w
      dsimp [Bsum] at h0
      rw [Finset.sum_eq_single i] at h0
      · simpa [y] using h0
      · intro j _ hji
        have hyj : y j = 0 := by
          dsimp [y]
          exact DFinsupp.single_eq_of_ne hji
        rw [hyj]
        have hzero := OMA.P_mo_122345.cyclicForm_C_smul_left (hq j) 0 0 (ψ v j)
        rw [OMA.P_mo_122345.cyclicForm_symm]
        simpa using hzero
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hof0 : Module.AEval'.of A.mulVecLin v = 0 := Φ.injective (by simpa [ψ] using hψ0)
    exact (Module.AEval'.of A.mulVecLin).injective (by simpa using hof0)
  let S : Matrix (Fin n) (Fin n) 𝔽 := Matrix.of fun i j => B (Pi.single i 1) (Pi.single j 1)
  have hB_eq : ∀ v w, B v w = dotProduct v (S.mulVec w) := by
    intro v w
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : 𝔽) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : 𝔽) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, hw]
    rw [hB_sum_left]
    simp only [hB_smul_left, hB_sum_right, hB_smul_right, dotProduct, Matrix.mulVec, S,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS_inj : Function.Injective S.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply hB_nondeg w
    intro v
    rw [hB_symm, hB_eq]
    change dotProduct v (S.mulVecLin w) = 0
    rw [hw, dotProduct_zero]
  have hS_bij : Function.Bijective S.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hS_inj |> fun hsurj => ⟨hS_inj, hsurj⟩
  have hS_det : IsUnit S.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    let eS := LinearEquiv.ofBijective S.mulVecLin hS_bij
    refine ⟨⟨S, LinearMap.toMatrix' eS.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun v => eS.apply_symm_apply v
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun v => eS.symm_apply_apply v
  have hAT_S : Aᵀ * S = S * A := by
    ext i j
    have h1 : A.mulVec (Pi.single i 1) = ∑ k : Fin n, A k i • Pi.single k (1 : 𝔽) := by
      ext r
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    have h2 : A.mulVec (Pi.single j 1) = ∑ k : Fin n, A k j • Pi.single k (1 : 𝔽) := by
      ext r
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    have hBA := hB_A (Pi.single i 1) (Pi.single j 1)
    rw [h1, h2, hB_sum_left, hB_sum_right] at hBA
    simp only [hB_smul_left, hB_smul_right] at hBA
    simp only [Matrix.mul_apply, Matrix.transpose_apply, S, Matrix.of_apply]
    convert hBA using 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨S⁻¹, Matrix.isUnit_nonsing_inv_det S hS_det, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv S hS_det, Matrix.mul_assoc, hAT_S,
    Matrix.nonsing_inv_mul_cancel_left S A hS_det]
