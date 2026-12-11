import OMAStatements.S_mo_332079

open OMA.S_mo_332079 MvPolynomial

namespace OMA.P_mo_332079

lemma dim_hom (F : Type) [Field F] (d : ℕ) :
    Module.finrank F (homogeneousSubmodule (Fin 3) F d) = (d + 2).choose 2 := by
  classical
  let s : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag d
  have hs (a : Fin 3 →₀ ℕ) : a.degree = d ↔ a ∈ s := by
    simp [s, Finsupp.degree_eq_sum]
  let e : ↑({a : Fin 3 →₀ ℕ | a.degree = d} : Set (Fin 3 →₀ ℕ)) ≃ s := Equiv.subtypeEquivRight hs
  letI : Fintype ↑({a : Fin 3 →₀ ℕ | a.degree = d} : Set (Fin 3 →₀ ℕ)) := Fintype.ofEquiv s e.symm
  rw [homogeneousSubmodule_eq_finsupp_supported,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := F) (S := F)
      {a : Fin 3 →₀ ℕ | a.degree = d}).finrank_eq, Module.finrank_finsupp_self]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show 3 + d - 1 = d + 2 by omega, Nat.choose_symm_of_eq_add (show d + 2 = d + 2 by rfl)]

lemma coord_nonzero {F : Type} [Field F] (v : Fin 3 → F) (hv : v ≠ 0) :
    ∃ k, v k ≠ 0 := by
  by_contra! h
  apply hv
  funext k
  exact h k

lemma separate {F : Type} [Field F] {d : ℕ}
    (pts : Fin d → Projectivization F (Fin 3 → F)) (hinj : Function.Injective pts)
    (i j : Fin d) : ∃ p : MvPolynomial (Fin 3) F,
    p.IsHomogeneous 1 ∧ aeval (pts i).rep p ≠ 0 ∧
    (j ≠ i → aeval (pts j).rep p = 0) := by
  classical
  by_cases h : j = i
  · obtain ⟨k, hk⟩ := coord_nonzero (pts i).rep (pts i).rep_nonzero
    exact ⟨X k, isHomogeneous_X F k, by simpa using hk, fun hne => (hne h).elim⟩
  · obtain ⟨k, hk⟩ := coord_nonzero (pts j).rep (pts j).rep_nonzero
    have hex : ∃ l, (pts j).rep k * (pts i).rep l - (pts j).rep l * (pts i).rep k ≠ 0 := by
      by_contra! hh
      apply h
      symm
      apply hinj
      rw [← (pts i).mk_rep, ← (pts j).mk_rep, Projectivization.mk_eq_mk_iff']
      refine ⟨(pts i).rep k / (pts j).rep k, ?_⟩
      funext l
      change (pts i).rep k / (pts j).rep k * (pts j).rep l = (pts i).rep l
      field_simp
      linear_combination -(hh l)
    obtain ⟨l, hl⟩ := hex
    refine ⟨C ((pts j).rep k) * X l - C ((pts j).rep l) * X k,
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), ?_, ?_⟩
    · simpa using hl
    · intro _
      simp [mul_comm]

lemma interp {F : Type} [Field F] {d : ℕ}
    (pts : Fin d → Projectivization F (Fin 3 → F)) (hinj : Function.Injective pts)
    (i : Fin d) : ∃ p : homogeneousSubmodule (Fin 3) F d,
    ∀ j, aeval (pts j).rep (p : MvPolynomial (Fin 3) F) = if j = i then 1 else 0 := by
  classical
  choose p hp hn hz using separate pts hinj i
  let q := ∏ j, p j
  have hq : q.IsHomogeneous d := by
    simpa [q] using IsHomogeneous.prod Finset.univ p (fun _ => 1) (fun j _ => hp j)
  have hqi : aeval (pts i).rep q ≠ 0 := by
    simp only [q, map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)
  refine ⟨⟨C (aeval (pts i).rep q)⁻¹ * q, hq.C_mul _⟩, ?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    simp [aeval_eq_eval] at hqi
    simp [hqi]
  · have hqj : aeval (pts j).rep q = 0 := by
      simp only [q, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hz j hj)
    simp [aeval_eq_eval] at hqj
    simp [hj, hqj]

end OMA.P_mo_332079

open OMA.P_mo_332079

theorem OMA.solution : type_of% @OMA.S_mo_332079.main := by
  classical
  intro F _ _ d pts hinj _
  let H := homogeneousSubmodule (Fin 3) F d
  letI : Module.Finite F H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let T : H →ₗ[F] (Fin d → F) :=
    LinearMap.pi (fun i => (aeval (pts i).rep).toLinearMap.comp H.subtype)
  have hT (p : H) (i : Fin d) : T p i = aeval (pts i).rep (p : MvPolynomial (Fin 3) F) := rfl
  choose p hp using interp pts hinj
  have hsurj : Function.Surjective T := by
    intro y
    refine ⟨∑ i, y i • p i, ?_⟩
    funext j
    simp [map_sum, map_smul, Finset.sum_apply, hT, hp, mul_ite]
  have hdim := T.finrank_range_add_finrank_ker
  have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin] at hdim
  have hH : Module.finrank F H = (d + 2).choose 2 := dim_hom F d
  rw [hH] at hdim
  have hker : T.ker = (curveSpace F d pts).comap H.subtype := by
    ext x
    simp [LinearMap.mem_ker, curveSpace, H, hT, funext_iff, Submodule.mem_iInf, x.property]
  have hc : curveSpace F d pts ≤ LinearMap.range H.subtype := by
    rw [Submodule.range_subtype]
    exact inf_le_left
  let e := Submodule.comap_equiv_self_of_inj_of_le H.subtype_injective hc
  have hf : Module.finrank F (curveSpace F d pts) = (d + 2).choose 2 - d := by
    rw [← e.finrank_eq, ← hker]
    omega
  letI : Module.Finite F (curveSpace F d pts) := Module.Finite.of_injective
    (Submodule.inclusion (inf_le_left : curveSpace F d pts ≤ H)) (Submodule.inclusion_injective _)
  letI : Finite (curveSpace F d pts) := Module.finite_of_finite F
  letI : Fintype (curveSpace F d pts) := Fintype.ofFinite _
  rw [Projectivization.card'', ← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card,
    Module.card_eq_pow_finrank (K := F), hf]
