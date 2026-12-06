import OMAStatements.S_mo_469695

open OMA.S_mo_469695
open scoped Polynomial

namespace OMA.P_mo_469695

lemma add_self_zmod2 (a : ZMod 2) : a + a = 0 := by
  match a with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The order-3 additive automorphism `(a, b) ↦ (b, a + b)` of `A = ZMod 2 × ZMod 2`. -/
def sigmaAdd : AddAut A where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · dsimp
      calc b + (a + b) = a + (b + b) := by abel
        _ = a := by rw [add_self_zmod2, add_zero]
    · rfl
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · rfl
    · dsimp
      calc a + b + a = b + (a + a) := by abel
        _ = b := by rw [add_self_zmod2, add_zero]
  map_add' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    ext <;> simp [add_assoc, add_left_comm, add_comm]

def sigma : CoeffAut := Multiplicative.ofAdd sigmaAdd

lemma sigma_pow_three : sigma ^ 3 = 1 := by
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  rintro ⟨a, b⟩
  change (b + (a + b), a + b + (b + (a + b))) = (a, b)
  apply Prod.ext
  · calc b + (a + b) = a + (b + b) := by abel
      _ = a := by rw [add_self_zmod2, add_zero]
  · calc a + b + (b + (a + b)) = (a + a) + (b + b) + b := by abel
      _ = b := by rw [add_self_zmod2, add_self_zmod2, zero_add, zero_add]

lemma sigma_ne_one : sigma ≠ 1 := by
  intro h
  have h1 : sigma.toAdd (1, 0) = (1 : CoeffAut).toAdd (1, 0) := by
    rw [h]
  have h2 : ((0 : ZMod 2), (1 : ZMod 2)) = (1, 0) := h1
  have h3 : (0 : ZMod 2) = 1 := congrArg Prod.fst h2
  exact zero_ne_one h3

lemma orderOf_sigma : orderOf sigma = 3 := by
  have h3 : orderOf sigma ∣ 3 := orderOf_dvd_of_pow_eq_one sigma_pow_three
  have hne1 : orderOf sigma ≠ 1 := by
    intro h1
    exact sigma_ne_one (orderOf_eq_one_iff.mp h1)
  rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h1 | h3'
  · exact (hne1 h1).elim
  · exact h3'

/-- The cubic polynomial `X^3 - 3X + 1` over `ℚ`. -/
noncomputable def cubicPoly : ℚ[X] := Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X + 1

lemma cubicPoly_monic : cubicPoly.Monic := by
  unfold cubicPoly
  have h1 : (Polynomial.X ^ 3 : ℚ[X]).Monic := Polynomial.monic_X_pow 3
  have h2 : (Polynomial.C (3 : ℚ) * Polynomial.X).degree < (Polynomial.X ^ 3 : ℚ[X]).degree := by
    compute_degree!
  have h3 : (1 : ℚ[X]).degree < (Polynomial.X ^ 3 - Polynomial.C (3 : ℚ) * Polynomial.X).degree := by
    have hd : (Polynomial.X ^ 3 - Polynomial.C (3 : ℚ) * Polynomial.X).degree = 3 := by
      compute_degree!
    rw [hd]
    simp
  exact (h1.sub_of_left h2).add_of_left h3

lemma cubicPoly_natDegree : cubicPoly.natDegree = 3 := by
  unfold cubicPoly
  compute_degree!

lemma cubicPoly_eval_ne_zero (q : ℚ) : cubicPoly.eval q ≠ 0 := by
  intro hq
  unfold cubicPoly at hq
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one] at hq
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hden_ne : (q.den : ℚ) ≠ 0 := ne_of_gt hden_pos
  have hnum : (q.num : ℚ) / (q.den : ℚ) = q := q.num_div_den
  rw [← hnum] at hq
  have hmul : ((q.num : ℚ) / (q.den : ℚ) ^ 1) ^ 3 - 3 * ((q.num : ℚ) / (q.den : ℚ)) + 1 = 0 := by
    simpa using hq
  have hclear : (q.num : ℚ) ^ 3 - 3 * (q.num : ℚ) * (q.den : ℚ) ^ 2 + (q.den : ℚ) ^ 3 = 0 := by
    field_simp [hden_ne] at hq
    linarith
  have hint : (q.num : ℤ) ^ 3 - 3 * (q.num : ℤ) * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hclear
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hnotboth : ¬ (2 ∣ q.num ∧ 2 ∣ (q.den : ℤ)) := by
    rintro ⟨h1, h2⟩
    have h1' : 2 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp h1
    have h2' : 2 ∣ q.den := Int.ofNat_dvd.mp h2
    have h3 : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h1' h2'
    rw [hcop.gcd_eq_one] at h3
    omega
  have hmod := congrArg (fun z : ℤ => z % 2) hint
  dsimp at hmod
  have h1 : (q.num % 2 = 0 ∨ q.num % 2 = 1) := Int.emod_two_eq_zero_or_one q.num
  have h2 : ((q.den : ℤ) % 2 = 0 ∨ (q.den : ℤ) % 2 = 1) := Int.emod_two_eq_zero_or_one (q.den : ℤ)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hnotboth ⟨Int.dvd_of_emod_eq_zero h1, Int.dvd_of_emod_eq_zero h2⟩
  · have : ((q.num : ℤ) ^ 3 - 3 * (q.num : ℤ) * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3) % 2 = 1 := by
      simp [Int.add_emod, Int.sub_emod, Int.mul_emod, pow_succ, h1, h2]
    omega
  · have : ((q.num : ℤ) ^ 3 - 3 * (q.num : ℤ) * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3) % 2 = 1 := by
      simp [Int.add_emod, Int.sub_emod, Int.mul_emod, pow_succ, h1, h2]
    omega
  · have : ((q.num : ℤ) ^ 3 - 3 * (q.num : ℤ) * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3) % 2 = 1 := by
      simp [Int.add_emod, Int.sub_emod, Int.mul_emod, pow_succ, h1, h2]
    omega

lemma cubicPoly_irreducible : Irreducible cubicPoly := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [cubicPoly_natDegree] at hdeg
    omega
  · intro a b hab
    by_contra h
    push_neg at h
    rcases h with ⟨ha, hb⟩
    have ha0 : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_mul] at hab
      exact cubicPoly_monic.ne_zero hab
    have hb0 : b ≠ 0 := by
      intro hb0
      rw [hb0, mul_zero] at hab
      exact cubicPoly_monic.ne_zero hab
    have hda : 1 ≤ a.natDegree := by
      by_contra hle
      have h0 : a.natDegree = 0 := by omega
      exact ha (Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_natDegree ha0 |>.trans (by simp [h0])))
    have hdb : 1 ≤ b.natDegree := by
      by_contra hle
      have h0 : b.natDegree = 0 := by omega
      exact hb (Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_natDegree hb0 |>.trans (by simp [h0])))
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, cubicPoly_natDegree]
    have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
    rcases hlin with h1 | h1
    · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_degree_eq_one (Polynomial.degree_eq_natDegree ha0 |>.trans (by simp [h1]))
      have hroot : cubicPoly.eval q = 0 := by
        rw [hab, Polynomial.eval_mul, hq, zero_mul]
      exact cubicPoly_eval_ne_zero q hroot
    · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_degree_eq_one (Polynomial.degree_eq_natDegree hb0 |>.trans (by simp [h1]))
      have hroot : cubicPoly.eval q = 0 := by
        rw [hab, Polynomial.eval_mul, hq, mul_zero]
      exact cubicPoly_eval_ne_zero q hroot

/-- Existence of a cyclic cubic Galois intermediate field of `E / ℚ`, yielding a
continuous homomorphism `ρ : G →* CoeffAut` with `ρ.ker.index = 3` and image `⟨sigma⟩`. -/
lemma exists_rho :
    ∃ ρ : G →* CoeffAut, Continuous ρ ∧ ρ.ker.index = 3 ∧
      (∀ g : G, ρ g ^ 3 = 1) ∧ (∃ g : G, ρ g = sigma) := by
  have hdegC : (cubicPoly.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      Polynomial.degree_eq_natDegree cubicPoly_monic.ne_zero, cubicPoly_natDegree]
    decide
  obtain ⟨rC, hrC⟩ := IsAlgClosed.exists_root (cubicPoly.map (algebraMap ℚ ℂ)) hdegC
  have hrC_aeval : Polynomial.aeval rC cubicPoly = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  have hrC_int : IsIntegral ℚ rC := ⟨cubicPoly, cubicPoly_monic, hrC_aeval⟩
  let r : E := ⟨rC, mem_algebraicClosure_iff'.mpr hrC_int⟩
  have hr_aeval : Polynomial.aeval r cubicPoly = 0 := by
    apply Subtype.ext
    change (algebraicClosure ℚ ℂ).val (Polynomial.aeval r cubicPoly) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact hrC_aeval
  have hr_eq : r ^ 3 = 3 * r - 1 := by
    unfold cubicPoly at hr_aeval
    simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
      map_one, eq_ratCast, Rat.cast_ofNat] at hr_aeval
    linear_combination hr_aeval
  let L : IntermediateField ℚ E := IntermediateField.adjoin ℚ ({r} : Set E)
  have hr_int : IsIntegral ℚ r := ⟨cubicPoly, cubicPoly_monic, hr_aeval⟩
  haveI : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hr_int
  have hmin : minpoly ℚ r = cubicPoly :=
    (minpoly.eq_of_irreducible_of_monic cubicPoly_irreducible hr_aeval cubicPoly_monic).symm
  have hfinrank : Module.finrank ℚ L = 3 := by
    rw [IntermediateField.adjoin.finrank hr_int, hmin, cubicPoly_natDegree]
  let rL : L := ⟨r, IntermediateField.subset_adjoin ℚ {r} (Set.mem_singleton r)⟩
  have hrL_eq : rL ^ 3 = 3 * rL - 1 := by
    apply Subtype.ext
    change r ^ 3 = 3 * r - 1
    exact hr_eq
  have hfact : cubicPoly.map (algebraMap ℚ L) =
      (Polynomial.X - Polynomial.C rL) * (Polynomial.X - Polynomial.C (rL ^ 2 - 2)) *
        (Polynomial.X - Polynomial.C (-rL ^ 2 - rL + 2)) := by
    unfold cubicPoly
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one, Polynomial.map_ofNat, map_ofNat]
    have hc : (Polynomial.C rL) ^ 3 = 3 * Polynomial.C rL - 1 := by
      rw [← map_pow, hrL_eq, map_sub, map_mul, map_ofNat, map_one]
    have h1 : Polynomial.C (rL ^ 2 - 2) = (Polynomial.C rL) ^ 2 - 2 := by
      simp [map_sub, map_pow, map_ofNat]
    have h2 : Polynomial.C (-rL ^ 2 - rL + 2) = -(Polynomial.C rL) ^ 2 - Polynomial.C rL + 2 := by
      simp [map_add, map_sub, map_neg, map_pow, map_ofNat]
    rw [h1, h2]
    linear_combination
      ((Polynomial.C rL + 1) * Polynomial.X - (Polynomial.C rL) ^ 2 - Polynomial.C rL + 1) * hc
  have hsplits : (cubicPoly.map (algebraMap ℚ L)).Splits := by
    rw [hfact]
    exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
      (Polynomial.Splits.X_sub_C _)
  have hroot : rL ∈ cubicPoly.rootSet L := by
    rw [Polynomial.mem_rootSet_of_ne cubicPoly_monic.ne_zero]
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hfact]
    simp
  have hadj : Algebra.adjoin ℚ (cubicPoly.rootSet L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ (IntermediateField.adjoin ℚ ({r} : Set E)).toSubalgebra := x.2
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hr_int.isAlgebraic] at hx
    have hle : Algebra.adjoin ℚ ({r} : Set E) ≤
        (Algebra.adjoin ℚ (cubicPoly.rootSet L)).map L.val := by
      rw [Algebra.adjoin_le_iff]
      rintro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨rL, Algebra.subset_adjoin hroot, rfl⟩
    rcases hle hx with ⟨y, hy, hyx⟩
    have hy_eq : y = x := Subtype.ext hyx
    rw [← hy_eq]
    exact hy
  haveI : Polynomial.IsSplittingField ℚ L cubicPoly := ⟨hsplits, hadj⟩
  haveI : Normal ℚ L := Normal.of_isSplittingField cubicPoly
  haveI : IsGalois ℚ L := {}
  have hncard : Nat.card (L ≃ₐ[ℚ] L) = 3 := by
    rw [IsGalois.card_aut_eq_finrank, hfinrank]
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = 3 := by
    rw [← Nat.card_eq_fintype_card, hncard]
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : IsCyclic (L ≃ₐ[ℚ] L) := isCyclic_of_prime_card hncard
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[ℚ] L)
  have hordτ : orderOf τ = 3 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hτ, Nat.card_eq_fintype_card, hcard]
  have hτ_pow : τ ^ 3 = 1 := by
    rw [← hordτ, pow_orderOf_eq_one]
  let e1 : Multiplicative (ZMod 3) →* (L ≃ₐ[ℚ] L) :=
    { toFun := fun k => τ ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun a b => by
        change τ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          τ ^ (Multiplicative.toAdd a).val * τ ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        have hmod := pow_mod_orderOf τ ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
        rw [hordτ] at hmod
        exact hmod }
  have he1_inj : Function.Injective e1 := by
    intro a b hab
    have h1 : τ ^ (Multiplicative.toAdd a).val = τ ^ (Multiplicative.toAdd b).val := hab
    have ha : (Multiplicative.toAdd a).val < 3 := (Multiplicative.toAdd a).val_lt
    have hb : (Multiplicative.toAdd b).val < 3 := (Multiplicative.toAdd b).val_lt
    have hval : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val := by
      rcases le_total (Multiplicative.toAdd a).val (Multiplicative.toAdd b).val with hle | hle
      · have hpow1 : τ ^ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) = 1 := by
          apply mul_left_cancel (a := τ ^ (Multiplicative.toAdd a).val)
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, h1]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        rw [hordτ] at hdvd
        omega
      · have hpow1 : τ ^ ((Multiplicative.toAdd a).val - (Multiplicative.toAdd b).val) = 1 := by
          apply mul_left_cancel (a := τ ^ (Multiplicative.toAdd b).val)
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, h1]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        rw [hordτ] at hdvd
        omega
    exact Multiplicative.toAdd.injective (ZMod.val_injective 3 hval)
  have he1_bij : Function.Bijective e1 :=
    (Fintype.bijective_iff_injective_and_card e1).mpr ⟨he1_inj, by simp [hcard]⟩
  let e1Equiv : Multiplicative (ZMod 3) ≃* (L ≃ₐ[ℚ] L) := MulEquiv.ofBijective e1 he1_bij
  let e2 : Multiplicative (ZMod 3) →* CoeffAut :=
    { toFun := fun k => sigma ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun a b => by
        change sigma ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          sigma ^ (Multiplicative.toAdd a).val * sigma ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        have hmod := pow_mod_orderOf sigma ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
        rw [orderOf_sigma] at hmod
        exact hmod }
  have he2_inj : Function.Injective e2 := by
    intro a b hab
    have h1 : sigma ^ (Multiplicative.toAdd a).val = sigma ^ (Multiplicative.toAdd b).val := hab
    have ha : (Multiplicative.toAdd a).val < 3 := (Multiplicative.toAdd a).val_lt
    have hb : (Multiplicative.toAdd b).val < 3 := (Multiplicative.toAdd b).val_lt
    have hval : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val := by
      rcases le_total (Multiplicative.toAdd a).val (Multiplicative.toAdd b).val with hle | hle
      · have hpow1 : sigma ^ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) = 1 := by
          apply mul_left_cancel (a := sigma ^ (Multiplicative.toAdd a).val)
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, h1]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        rw [orderOf_sigma] at hdvd
        omega
      · have hpow1 : sigma ^ ((Multiplicative.toAdd a).val - (Multiplicative.toAdd b).val) = 1 := by
          apply mul_left_cancel (a := sigma ^ (Multiplicative.toAdd b).val)
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, h1]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        rw [orderOf_sigma] at hdvd
        omega
    exact Multiplicative.toAdd.injective (ZMod.val_injective 3 hval)
  let ψ : (L ≃ₐ[ℚ] L) →* CoeffAut := e2.comp e1Equiv.symm.toMonoidHom
  have hψ_inj : Function.Injective ψ := he2_inj.comp e1Equiv.symm.injective
  haveI : IsAlgClosure ℚ E := algebraicClosure.isAlgClosure ℚ ℂ
  let res : G →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictNormalHom L
  have hres_surj : Function.Surjective res :=
    AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L) E
  have hres_cont : Continuous res := by
    rw [continuous_discrete_rng]
    intro f
    obtain ⟨g, rfl⟩ := hres_surj f
    have hpre : res ⁻¹' {res g} = (fun x : G => g⁻¹ * x) ⁻¹' (L.fixingSubgroup : Set G) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
        IntermediateField.mem_fixingSubgroup_iff]
      constructor
      · intro h y hy
        have hres : res (g⁻¹ * x) = 1 := by
          rw [map_mul, map_inv, h, inv_mul_cancel]
        have hval : ((res (g⁻¹ * x) ⟨y, hy⟩) : E) = y := by
          rw [hres]
          rfl
        have hcomm : ((res (g⁻¹ * x) ⟨y, hy⟩) : E) = (g⁻¹ * x) y :=
          AlgEquiv.restrictNormal_commutes (g⁻¹ * x) L ⟨y, hy⟩
        exact hcomm.symm.trans hval
      · intro h
        apply AlgEquiv.ext
        rintro ⟨y, hy⟩
        apply Subtype.ext
        have h1 : (g⁻¹ * x) y = y := h y hy
        have h2 : x y = g y := by
          have := congrArg g h1
          simpa [AlgEquiv.mul_apply] using this
        have hx : ((res x ⟨y, hy⟩) : E) = x y :=
          AlgEquiv.restrictNormal_commutes x L ⟨y, hy⟩
        have hg : ((res g ⟨y, hy⟩) : E) = g y :=
          AlgEquiv.restrictNormal_commutes g L ⟨y, hy⟩
        exact hx.trans (h2.trans hg.symm)
    rw [hpre]
    exact L.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  let ρ : G →* CoeffAut := ψ.comp res
  have hρ_cont : Continuous ρ :=
    (continuous_of_discreteTopology (f := ψ)).comp hres_cont
  refine ⟨ρ, hρ_cont, ?_, ?_, ?_⟩
  · have hker : ρ.ker = res.ker := by
      ext g
      simp only [MonoidHom.mem_ker, ρ, MonoidHom.comp_apply]
      exact ⟨fun h => hψ_inj (h.trans (map_one ψ).symm), fun h => by rw [h, map_one]⟩
    rw [hker]
    have hq := QuotientGroup.quotientKerEquivOfSurjective res hres_surj
    change Nat.card (G ⧸ res.ker) = 3
    rw [Nat.card_congr hq.toEquiv, Nat.card_eq_fintype_card, hcard]
  · intro g
    change (sigma ^ (Multiplicative.toAdd (e1Equiv.symm (res g))).val) ^ 3 = 1
    rw [← pow_mul, mul_comm, pow_mul, sigma_pow_three, one_pow]
  · obtain ⟨g, hg⟩ := hres_surj τ
    refine ⟨g, ?_⟩
    have h1 : e1Equiv (Multiplicative.ofAdd (1 : ZMod 3)) = τ := by
      change τ ^ (1 : ZMod 3).val = τ
      rw [ZMod.val_one, pow_one]
    have h2 : e1Equiv.symm τ = Multiplicative.ofAdd (1 : ZMod 3) :=
      e1Equiv.symm_apply_eq.mpr h1.symm
    change e2 (e1Equiv.symm (res g)) = sigma
    rw [hg, h2]
    change sigma ^ (1 : ZMod 3).val = sigma
    rw [ZMod.val_one, pow_one]

/-- Complex conjugation on `E = algebraicClosure ℚ ℂ`. -/
noncomputable def conjE : G :=
  algebraicClosure.algEquivOfAlgEquiv (Complex.conjAe.restrictScalars ℚ)

lemma conjE_mul_conjE : conjE * conjE = 1 := by
  ext x
  change (starRingEnd ℂ) ((starRingEnd ℂ) (x : ℂ)) = (x : ℂ)
  simp

lemma i_isIntegral : IsIntegral ℚ (Complex.I : ℂ) := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.monic_X_pow_add_C (1 : ℚ) (by decide), ?_⟩
  simp [Complex.I_sq]

noncomputable def iE : E :=
  ⟨Complex.I, mem_algebraicClosure_iff'.mpr i_isIntegral⟩

lemma iE_isIntegral : IsIntegral ℚ iE := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.monic_X_pow_add_C (1 : ℚ) (by decide), ?_⟩
  apply Subtype.ext
  simp [iE, Complex.I_sq]

lemma iE_sq : iE ^ 2 = -1 := by
  apply Subtype.ext
  exact Complex.I_sq

lemma iE_ne_neg_iE : iE ≠ -iE := by
  intro h
  have h' : (iE : ℂ) = -(iE : ℂ) := congrArg Subtype.val h
  change Complex.I = -Complex.I at h'
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h'
  have : Complex.I = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact Complex.I_ne_zero this

lemma conjE_iE : conjE iE = -iE := by
  apply Subtype.ext
  change (starRingEnd ℂ) Complex.I = -Complex.I
  exact Complex.conj_I

lemma apply_iE_eq_or_neg (g : G) : g iE = iE ∨ g iE = -iE := by
  have hsq : (g iE) ^ 2 = iE ^ 2 := by
    rw [← map_pow, iE_sq, map_neg, map_one]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- Continuous quadratic character `χ : G →+ ZMod 2` cutting out `ℚ(i)`. -/
noncomputable def chi (g : G) : ZMod 2 :=
  if g iE = iE then 0 else 1

lemma chi_one : chi 1 = 0 := by
  simp [chi]

lemma chi_conjE : chi conjE = 1 := by
  unfold chi
  rw [conjE_iE]
  exact if_neg iE_ne_neg_iE.symm

lemma chi_mul (g h : G) : chi (g * h) = chi g + chi h := by
  rcases apply_iE_eq_or_neg g with hg | hg <;> rcases apply_iE_eq_or_neg h with hh | hh
  · simp [chi, AlgEquiv.mul_apply, hg, hh]
  · simp [chi, AlgEquiv.mul_apply, hg, hh, iE_ne_neg_iE.symm]
  · simp [chi, AlgEquiv.mul_apply, hg, hh, iE_ne_neg_iE.symm]
  · simp [chi, AlgEquiv.mul_apply, hg, hh, iE_ne_neg_iE.symm]
    decide

lemma continuous_chi : Continuous chi := by
  let Ki : IntermediateField ℚ E := IntermediateField.adjoin ℚ ({iE} : Set E)
  haveI : FiniteDimensional ℚ Ki :=
    IntermediateField.adjoin.finiteDimensional iE_isIntegral
  have hmem : ∀ g : G, g ∈ Ki.fixingSubgroup ↔ g iE = iE := by
    intro g
    constructor
    · intro hg
      exact hg ⟨iE, IntermediateField.subset_adjoin ℚ {iE} (Set.mem_singleton iE)⟩
    · intro hg ⟨x, hx⟩
      have hx' : x ∈ (IntermediateField.adjoin ℚ ({iE} : Set E)).toSubalgebra := hx
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic iE_isIntegral.isAlgebraic] at hx'
      change g x = x
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx'
      · rintro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact hg
      · intro q
        exact g.commutes q
      · intro u v _ _ hu hv
        rw [map_add, hu, hv]
      · intro u v _ _ hu hv
        rw [map_mul, hu, hv]
  rw [continuous_discrete_rng]
  intro a
  have ha : a = 0 ∨ a = 1 := by
    match a with
    | ⟨0, _⟩ => left; rfl
    | ⟨1, _⟩ => right; rfl
  rcases ha with rfl | rfl
  · have hpre : chi ⁻¹' {0} = (Ki.fixingSubgroup : Set G) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, hmem, chi]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [hpre]
    exact Ki.fixingSubgroup_isOpen
  · have hpre : chi ⁻¹' {1} = (Ki.fixingSubgroup : Set G)ᶜ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, SetLike.mem_coe,
        hmem, chi]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [hpre]
    exact Ki.fixingSubgroup_isClosed.isOpen_compl

/-- In `A = ZMod 2 × ZMod 2`, `a + a = 0` and `-a = a`. -/
lemma add_self_A (a : A) : a + a = 0 := by
  rcases a with ⟨x, y⟩
  ext <;> fin_cases x <;> fin_cases y <;> decide

lemma neg_eq_self_A (a : A) : -a = a := by
  rcases a with ⟨x, y⟩
  ext <;> fin_cases x <;> fin_cases y <;> decide

lemma sub_eq_add_A (a b : A) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_self_A]

/-- Conjugation action identity on a 2-cocycle `f : Cocycles G ρ` evaluated at an involution. -/
lemma cocycle_conj_involution (ρ : G →* CoeffAut) (f : Cocycles G ρ)
    (g x : G) (hx : x ∈ ρ.ker) (hx2 : x * x = 1) :
    f.value (x, x) + (ρ g).toAdd (f.value (g⁻¹ * x * g, g⁻¹ * x * g)) = 0 := by
  have hρx : (ρ x).toAdd = AddEquiv.refl A := by
    have h1 : ρ x = 1 := hx
    rw [h1]
    rfl
  have h1 := f.law x x g
  have h2 := f.law x g (g⁻¹ * x * g)
  have h3 := f.law g (g⁻¹ * x * g) (g⁻¹ * x * g)
  rw [hρx, AddEquiv.refl_apply, hx2, f.one_left] at h1
  rw [hρx, AddEquiv.refl_apply] at h2
  have hmul1 : g * (g⁻¹ * x * g) = x * g := by group
  have hmul2 : g⁻¹ * x * g * (g⁻¹ * x * g) = 1 := by
    calc g⁻¹ * x * g * (g⁻¹ * x * g) = g⁻¹ * (x * x) * g := by group
      _ = g⁻¹ * 1 * g := by rw [hx2]
      _ = 1 := by group
  rw [hmul1] at h2 h3
  rw [hmul2, f.one_right] at h3
  have h1' : f.value (x, x) = f.value (x, g) + f.value (x, x * g) := by
    simpa [zero_add] using h1
  have h2' : f.value (x, x * g) =
      f.value (x * g, g⁻¹ * x * g) + f.value (x, g) + f.value (g, g⁻¹ * x * g) := by
    calc f.value (x, x * g)
        = (f.value (g, g⁻¹ * x * g) + f.value (x, x * g)) + f.value (g, g⁻¹ * x * g) := by
          rw [add_right_comm, add_self_A, zero_add]
      _ = f.value (x * g, g⁻¹ * x * g) + f.value (x, g) + f.value (g, g⁻¹ * x * g) := by
          rw [← h2]
  have h3' : f.value (x * g, g⁻¹ * x * g) =
      (ρ g).toAdd (f.value (g⁻¹ * x * g, g⁻¹ * x * g)) + f.value (g, g⁻¹ * x * g) := by
    have := congrArg (fun v => v + f.value (g, g⁻¹ * x * g)) h3
    rw [add_assoc, add_self_A, add_zero, add_zero] at this
    exact this
  rw [h1', h2', h3']
  have hsimp : ∀ u v w : A,
      u + ((w + v) + u + v) + w = 0 := by
    intro u v w
    calc u + ((w + v) + u + v) + w
        = (u + u) + (v + v) + (w + w) := by abel
      _ = 0 := by simp [add_self_A]
  exact hsimp (f.value (x, g)) (f.value (g, g⁻¹ * x * g))
    ((ρ g).toAdd (f.value (g⁻¹ * x * g, g⁻¹ * x * g)))

end OMA.P_mo_469695

theorem OMA.solution : type_of% @OMA.S_mo_469695.main := by
  obtain ⟨ρ, hρ_cont, hρ_idx, hρ_pow3, g, hg⟩ := OMA.P_mo_469695.exists_rho
  refine ⟨ρ, hρ_cont, hρ_idx, ?_⟩
  let z : Cocycles ρ.ker (ρ.comp ρ.ker.subtype) :=
    { value := fun p => (OMA.P_mo_469695.chi p.1.1 * OMA.P_mo_469695.chi p.2.1, 0)
      continuous_value := by
        have hc1 : Continuous (fun p : ρ.ker × ρ.ker => OMA.P_mo_469695.chi p.1.1) :=
          OMA.P_mo_469695.continuous_chi.comp (continuous_subtype_val.comp continuous_fst)
        have hc2 : Continuous (fun p : ρ.ker × ρ.ker => OMA.P_mo_469695.chi p.2.1) :=
          OMA.P_mo_469695.continuous_chi.comp (continuous_subtype_val.comp continuous_snd)
        rw [continuous_discrete_rng]
        intro a
        have hc12 : Continuous (fun p : ρ.ker × ρ.ker =>
            OMA.P_mo_469695.chi p.1.1 * OMA.P_mo_469695.chi p.2.1) := hc1.mul hc2
        rcases a with ⟨a1, a2⟩
        by_cases ha2 : a2 = 0
        · subst ha2
          have hpre : (fun p : ρ.ker × ρ.ker =>
              ((OMA.P_mo_469695.chi p.1.1 * OMA.P_mo_469695.chi p.2.1, (0 : ZMod 2)) : A)) ⁻¹'
                {(a1, 0)} =
              (fun p : ρ.ker × ρ.ker =>
                OMA.P_mo_469695.chi p.1.1 * OMA.P_mo_469695.chi p.2.1) ⁻¹' {a1} := by
            ext p
            simp
          rw [hpre]
          exact (isOpen_discrete _).preimage hc12
        · have hpre : (fun p : ρ.ker × ρ.ker =>
              ((OMA.P_mo_469695.chi p.1.1 * OMA.P_mo_469695.chi p.2.1, (0 : ZMod 2)) : A)) ⁻¹'
                {(a1, a2)} = ∅ := by
            ext p
            simp [Ne.symm ha2]
          rw [hpre]
          exact isOpen_empty
      one_left := fun x => by
        simp [OMA.P_mo_469695.chi_one]
      one_right := fun x => by
        simp [OMA.P_mo_469695.chi_one]
      law := fun x y w => by
        have hρx : ((ρ.comp ρ.ker.subtype) x).toAdd = AddEquiv.refl A := by
          have h1 : ρ x.1 = 1 := x.2
          change (ρ x.1).toAdd = AddEquiv.refl A
          rw [h1]
          rfl
        rw [hρx, AddEquiv.refl_apply]
        ext
        · dsimp
          rw [OMA.P_mo_469695.chi_mul, OMA.P_mo_469695.chi_mul]
          ring
        · simp }
  refine ⟨z, ?_⟩
  rintro ⟨f, b, _, hb1, hzb⟩
  have hconj_ker : OMA.P_mo_469695.conjE ∈ ρ.ker := by
    rw [MonoidHom.mem_ker]
    have h2 : ρ OMA.P_mo_469695.conjE ^ 2 = 1 := by
      rw [← map_pow, sq, OMA.P_mo_469695.conjE_mul_conjE, map_one]
    have h3 : ρ OMA.P_mo_469695.conjE ^ 3 = 1 := hρ_pow3 OMA.P_mo_469695.conjE
    calc ρ OMA.P_mo_469695.conjE
        = ρ OMA.P_mo_469695.conjE ^ 3 * (ρ OMA.P_mo_469695.conjE ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3, h2, inv_one, mul_one]
  have hconj_conj_ker : g⁻¹ * OMA.P_mo_469695.conjE * g ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hconj_ker, mul_one,
      inv_mul_cancel]
  let c1 : ρ.ker := ⟨OMA.P_mo_469695.conjE, hconj_ker⟩
  let c2 : ρ.ker := ⟨g⁻¹ * OMA.P_mo_469695.conjE * g, hconj_conj_ker⟩
  have hc1_sq : c1 * c1 = 1 := by
    apply Subtype.ext
    exact OMA.P_mo_469695.conjE_mul_conjE
  have hc2_sq : c2 * c2 = 1 := by
    apply Subtype.ext
    change (g⁻¹ * OMA.P_mo_469695.conjE * g) * (g⁻¹ * OMA.P_mo_469695.conjE * g) = 1
    calc (g⁻¹ * OMA.P_mo_469695.conjE * g) * (g⁻¹ * OMA.P_mo_469695.conjE * g)
        = g⁻¹ * (OMA.P_mo_469695.conjE * OMA.P_mo_469695.conjE) * g := by group
      _ = g⁻¹ * 1 * g := by rw [OMA.P_mo_469695.conjE_mul_conjE]
      _ = 1 := by group
  have hf1 : z.value (c1, c1) = f.value (c1.1, c1.1) := by
    have h := hzb c1 c1
    rw [hc1_sq, hb1, sub_zero, OMA.P_mo_469695.add_self_A, add_zero] at h
    exact h
  have hf2 : z.value (c2, c2) = f.value (c2.1, c2.1) := by
    have h := hzb c2 c2
    rw [hc2_sq, hb1, sub_zero, OMA.P_mo_469695.add_self_A, add_zero] at h
    exact h
  have hsum := OMA.P_mo_469695.cocycle_conj_involution ρ f g OMA.P_mo_469695.conjE
    hconj_ker OMA.P_mo_469695.conjE_mul_conjE
  rw [← hf1, ← hf2, hg] at hsum
  have hfst := congrArg Prod.fst hsum
  dsimp [z, OMA.P_mo_469695.sigma, OMA.P_mo_469695.sigmaAdd] at hfst
  rw [OMA.P_mo_469695.chi_conjE] at hfst
  norm_num at hfst
