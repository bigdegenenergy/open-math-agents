import OMAStatements.S_mo_299637
import Mathlib

open OMA.S_mo_299637 Polynomial

namespace OMA.P_mo_299637

lemma pullDegree {K : Type*} [CommRing K] {f : MvPolynomial (Fin 3) ℤ}
    (hf : f.IsHomogeneous 6) {d : ℕ} (γ : ParamCurve K d) :
    (pullbackSextic K f γ).natDegree ≤ 6 * d := by
  classical
  unfold pullbackSextic
  change ((MvPolynomial.eval₂Hom _ γ.coords) f).natDegree ≤ _
  rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.eval₂Hom_monomial]
  change (C _ * (∏ i ∈ m.support, γ.coords i ^ m i)).natDegree ≤ _
  have hw : ∑ i ∈ m.support, m i = 6 := by
    simpa [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] using
      hf (MvPolynomial.mem_support_iff.mp hm)
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ i ∈ m.support, m i * d :=
      Finset.sum_le_sum fun i _ => natDegree_pow_le_of_le _ (γ.deg_le i)
    _ = 6 * d := by rw [← Finset.sum_mul, hw]

lemma baseMap (f : MvPolynomial (Fin 3) ℤ) {d : ℕ} (γ : ParamCurve ℚ d) :
    (pullbackSextic ℚ f γ).map (algebraMap ℚ ℂ) = pullbackSextic ℂ f γ.baseChangeC := by
  unfold pullbackSextic
  change (Polynomial.mapRingHom _) (MvPolynomial.eval₂ _ _ _) = _
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext n
  simp

lemma evenOfSquare {p g : Polynomial ℂ} (hp : p ≠ 0) (hg : g ^ 2 = p) :
    ∀ a : ℂ, Even (p.rootMultiplicity a) := by
  intro a
  rw [← hg, pow_two] at hp ⊢
  rw [rootMultiplicity_mul hp]
  exact ⟨_, rfl⟩

lemma complexSquare (p : Polynomial ℂ) (he : ∀ a : ℂ, Even (p.rootMultiplicity a)) :
    ∃ g : Polynomial ℂ, g ^ 2 = p := by
  classical
  let s := p.roots
  let t : Multiset ℂ := ∑ a ∈ s.toFinset, Multiset.replicate (s.count a / 2) a
  have ht : t + t = s := by
    apply Multiset.ext.mpr
    intro a
    let c : Multiset ℂ →+ ℕ :=
      { toFun := Multiset.count a
        map_zero' := rfl
        map_add' := Multiset.count_add a }
    have hc : t.count a = s.count a / 2 := by
      change c t = _
      rw [show t = _ from rfl, map_sum]
      simp only [show ∀ m, c m = Multiset.count a m from fun _ => rfl,
        Multiset.count_replicate, Finset.sum_ite_eq']
      split
      · rfl
      · rename_i ha
        rw [Multiset.count_eq_zero_of_notMem (by simpa using ha), Nat.zero_div]
    have h := he a
    rw [← count_roots] at h
    change Even (s.count a) at h
    rw [Multiset.count_add, hc]
    obtain ⟨k, hk⟩ := h
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq p.leadingCoeff (n := 2) (by decide)
  refine ⟨C r * (t.map fun a => X - C a).prod, ?_⟩
  conv_rhs => rw [(IsAlgClosed.splits p).eq_prod_roots, ← show t + t = p.roots from ht]
  rw [Multiset.map_add, Multiset.prod_add, mul_pow, ← map_pow, hr, pow_two]

lemma descend {p : Polynomial ℚ} {g : Polynomial ℂ} (hg : g ≠ 0)
    (hs : g ^ 2 = p.map (algebraMap ℚ ℂ)) {r : ℚ}
    (hr : g.leadingCoeff = algebraMap ℚ ℂ r) :
    ∃ q : Polynomial ℚ, q.map (algebraMap ℚ ℂ) = g := by
  let j := algebraMap ℚ ℂ
  change g ^ 2 = p.map j at hs
  change g.leadingCoeff = j r at hr
  have h2r : j (2 * r) ≠ 0 := by
    rw [map_mul, ← hr]
    exact mul_ne_zero (by norm_num) (leadingCoeff_ne_zero.mpr hg)
  have trim (u : Polynomial ℂ) (hu : u ≠ 0) (a : ℚ) (ha : u.leadingCoeff = j a) :
      (u - (monomial u.natDegree a).map j).degree < u.degree := by
    rw [Polynomial.map_monomial, ← ha]
    exact degree_sub_lt_left (by rw [degree_monomial _ (leadingCoeff_ne_zero.mpr hu),
      degree_eq_natDegree hu]) hu (leadingCoeff_monomial _ _).symm
  have improve (n : WithBot ℕ) : ∀ q : Polynomial ℚ,
      (g - q.map j).degree = n → n < g.degree → ∃ v : Polynomial ℚ, v.map j = g := by
    apply wellFounded_lt.induction n
    clear n
    intro n ih
    intro q hq hn
    let u := g - q.map j
    by_cases hu : u = 0
    · exact ⟨q, (sub_eq_zero.mp hu).symm⟩
    have he : g + q.map j = C (2 : ℂ) * g - u := by
      rw [map_ofNat]
      dsimp [u]
      ring
    have hc : (g + q.map j).leadingCoeff = j (2 * r) := by
      rw [he, leadingCoeff_sub_of_degree_lt (by
        rw [degree_C_mul (by norm_num)]
        exact hq.symm ▸ hn),
        leadingCoeff_mul, leadingCoeff_C, hr, map_mul, map_ofNat]
    have hm : u * (g + q.map j) = (p - q ^ 2).map j := by
      rw [Polynomial.map_sub, Polynomial.map_pow, ← hs]
      dsimp [u]
      ring
    have hmul := congrArg Polynomial.leadingCoeff hm
    rw [leadingCoeff_mul, hc, leadingCoeff_map_of_injective j.injective] at hmul
    let a := (p - q ^ 2).leadingCoeff / (2 * r)
    have ha : u.leadingCoeff = j a := by
      rw [map_div₀]
      exact (eq_div_iff h2r).mpr hmul
    have hstep := trim u hu a ha
    change (g - q.map j - (monomial u.natDegree a).map j).degree < u.degree at hstep
    rw [sub_sub, ← Polynomial.map_add] at hstep
    exact ih _ (hstep.trans_eq hq) _ rfl (hstep.trans (hq.symm ▸ hn))
  exact improve _ _ rfl (trim g hg r hr)

lemma liftOfSquare {K : Type*} [CommRing K] [IsDomain K]
    {f : MvPolynomial (Fin 3) ℤ} (hf : f.IsHomogeneous 6) {d : ℕ} {γ : ParamCurve K d}
    {g : Polynomial K} (hg : g ^ 2 = pullbackSextic K f γ) : g ∈ liftsOnK3 K f γ := by
  have h := pullDegree hf γ
  rw [← hg, natDegree_pow] at h
  exact ⟨by omega, hg⟩

lemma twoLifts {K : Type*} [Field K] [CharZero K]
    {f : MvPolynomial (Fin 3) ℤ} {d : ℕ} {γ : ParamCurve K d}
    (hp : pullbackSextic K f γ ≠ 0) (h : (liftsOnK3 K f γ).Nonempty) :
    ∃ g₁ g₂ : Polynomial K, g₁ ≠ g₂ ∧ liftsOnK3 K f γ = {g₁, g₂} := by
  obtain ⟨g, hd, hg⟩ := h
  have hpair : g ≠ -g := by
    intro he
    have hz : (2 : Polynomial K) * g = 0 := by linear_combination he
    have hg0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    exact hp (by rw [← hg, hg0, zero_pow (by decide)])
  refine ⟨g, -g, hpair, Set.ext fun x => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun hx => sq_eq_sq_iff_eq_or_eq_neg.mp (hx.2.trans hg.symm),
    fun hx => hx.elim (fun h => h ▸ ⟨hd, hg⟩) (fun h => h ▸ ⟨by simpa using hd, by simpa using hg⟩)⟩

end OMA.P_mo_299637

open OMA.P_mo_299637

theorem OMA.solution : type_of% @OMA.S_mo_299637.main := by
  intro f hf d
  constructor
  · intro γ hp
    have hiff : (liftsOnK3 ℂ f γ).Nonempty ↔ IsTotallyTangent f γ :=
      ⟨fun ⟨_, _, hg⟩ => evenOfSquare hp hg,
        fun h => let ⟨g, hg⟩ := complexSquare _ h; ⟨g, liftOfSquare hf hg⟩⟩
    exact ⟨hiff, fun h => twoLifts hp (hiff.mpr h),
      fun h => Set.eq_empty_iff_forall_notMem.mpr fun g hg => h (hiff.mp ⟨g, hg⟩)⟩
  · intro γ hp
    let j := algebraMap ℚ ℂ
    have hb := baseMap f γ
    have hpC : pullbackSextic ℂ f γ.baseChangeC ≠ 0 :=
      hb ▸ (Polynomial.map_ne_zero_iff j.injective).mpr hp
    refine ⟨⟨?_, ?_⟩, twoLifts hp⟩
    · rintro ⟨g, _, hg⟩
      have hm : (g.map j) ^ 2 = pullbackSextic ℂ f γ.baseChangeC := by
        rw [← Polynomial.map_pow, hg, hb]
      exact ⟨evenOfSquare hpC hm, g.leadingCoeff, by rw [← hg, leadingCoeff_pow]⟩
    · rintro ⟨ht, r, hr⟩
      obtain ⟨g, hg⟩ := complexSquare _ ht
      have hsq : g.leadingCoeff ^ 2 = (j r) ^ 2 := by
        rw [← leadingCoeff_pow, hg, ← hb, leadingCoeff_map_of_injective j.injective, hr, map_pow]
      have hg0 : g ≠ 0 := by
        rintro rfl
        exact hpC (by simpa using hg.symm)
      have hex (u : Polynomial ℂ) (a : ℚ) (hu : u ≠ 0)
          (hs : u ^ 2 = pullbackSextic ℂ f γ.baseChangeC) (ha : u.leadingCoeff = j a) :
          (liftsOnK3 ℚ f γ).Nonempty := by
        obtain ⟨q, hq⟩ := descend hu (hs.trans hb.symm) ha
        refine ⟨q, liftOfSquare hf (Polynomial.map_injective j j.injective ?_)⟩
        rw [Polynomial.map_pow, hq, hs, hb]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact hex g r hg0 hg h
      · exact hex (-g) r (neg_ne_zero.mpr hg0) (by simpa using hg)
          (by rw [leadingCoeff_neg, h, neg_neg])
