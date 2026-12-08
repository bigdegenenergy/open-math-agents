import OMAStatements.S_mo_371302

open OMA.S_mo_371302
open Module

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_371302.main := by
  classical
  intro K L _ _ _ _ _ hn
  letI : Finite L := Module.finite_of_finite K
  letI : Fintype K := Fintype.ofFinite K
  let n := finrank K L
  let p := n.minFac
  let m := n / p
  change 1 < n at hn
  have hp : 1 < p := (Nat.minFac_prime (by omega : n ≠ 1)).one_lt
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hmp : m * p = n := Nat.div_mul_cancel hpd
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) (by omega)
  have hmn : m < n := Nat.div_lt_self (by omega) hp
  let g := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hg : orderOf g = n := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L
  have he : Function.Bijective (fun i : Fin n => g ^ i.val) :=
    FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L
  let b := IsGalois.normalBasis K L
  have hb (s t : L ≃ₐ[K] L) : s (b t) = b (s * t) := by
    rw [show b t = t (b 1) from IsGalois.normalBasis_apply t,
      show b (s * t) = (s * t) (b 1) from IsGalois.normalBasis_apply (s * t)]
    rfl
  have hc (s t : L ≃ₐ[K] L) (x : L) : b.coord (s * t) (s x) = b.coord t x := by
    have h : (b.coord (s * t)).comp s.toLinearEquiv.toLinearMap = b.coord t := by
      apply b.ext
      intro u
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearEquiv_apply,
        LinearEquiv.coe_coe, hb, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      simp
    exact LinearMap.congr_fun h x
  constructor
  · let f : Fin (n - m) → L := fun i => b (g ^ (m + i.val))
    let V := Submodule.span K (Set.range f)
    have hi : Function.Injective (fun i : Fin (n - m) => g ^ (m + i.val)) := by
      intro i j h
      have hij := he.1 (a₁ := ⟨m + i.val, by omega⟩)
        (a₂ := ⟨m + j.val, by omega⟩) h
      apply Fin.ext
      have := congrArg Fin.val hij
      simp at this
      omega
    refine ⟨V, ?_, ?_⟩
    · change finrank K V = n - m
      simpa [V, f, Function.comp_def] using (finrank_span_eq_card (b.linearIndependent.comp _ hi))
    · intro x hx hx0
      have hz (i : ℕ) (him : i < m) : b.coord (g ^ i) x = 0 := by
        have hle : V ≤ LinearMap.ker (b.coord (g ^ i)) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          have hne : g ^ (m + j.val) ≠ g ^ i := by
            intro h
            have hh := he.1 (a₁ := ⟨m + j.val, by omega⟩) (a₂ := ⟨i, by omega⟩) h
            have := congrArg Fin.val hh
            simp at this
            omega
          simp [f, LinearMap.mem_ker, Module.Basis.coord_apply,
            Module.Basis.repr_self_apply, hne]
        exact hle hx
      by_contra htop
      let E := IntermediateField.adjoin K {x}
      let d := finrank K E
      let r := finrank E L
      have hr : 1 < r := by
        have hpos : 0 < r := finrank_pos
        by_contra h
        exact htop (IntermediateField.finrank_eq_one_iff_eq_top.mp (by omega : r = 1))
      have ht : d * r = n := Module.finrank_mul_finrank K E L
      have hd : 0 < d := finrank_pos
      have hrd : r ∣ n := ⟨d, by simpa [mul_comm] using ht.symm⟩
      have hpr : p ≤ r := Nat.minFac_le_of_dvd hr hrd
      have hdm : d ≤ m := by
        have hh : d * p ≤ n := (Nat.mul_le_mul_left d hpr).trans ht.le
        exact (Nat.le_div_iff_mul_le (by omega)).2 hh
      have hfix : (g ^ d) x = x := by
        letI : Fintype E := Fintype.ofFinite E
        let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
        have hy := FiniteField.pow_card y
        have hcard : Fintype.card E = Fintype.card K ^ d := Module.card_eq_pow_finrank
        rw [hcard] at hy
        have hy' := congrArg (fun z : E => (z : L)) hy
        change x ^ (Fintype.card K ^ d) = x at hy'
        simpa only [g, AlgEquiv.coe_pow,
          FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] using hy'
      apply hx0
      apply b.forall_coord_eq_zero_iff.mp
      have hall (j : ℕ) : b.coord (g ^ j) x = 0 := by
        induction j using Nat.strong_induction_on with
        | h j ih =>
          by_cases hj : j < m
          · exact hz j hj
          · have hstep := hc (g ^ d) (g ^ (j - d)) x
            rw [hfix, ← pow_add, show d + (j - d) = j by omega] at hstep
            exact hstep.trans (ih (j - d) (by omega))
      intro s
      obtain ⟨i, rfl⟩ := he.2 s
      exact hall i.val
  · rintro k ⟨V, hk, hv⟩
    let E := IntermediateField.fixedField (Subgroup.zpowers (g ^ m))
    have hmdiv : m ∣ n := ⟨p, hmp.symm⟩
    have horder : orderOf (g ^ m) = p := by
      rw [orderOf_pow_of_dvd hm.ne' (hg ▸ hmdiv), hg]
      exact Nat.div_eq_of_eq_mul_right hm hmp.symm
    have hr : finrank E L = p := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, horder]
    have heproper : E ≠ ⊤ := by
      intro h
      have := IntermediateField.finrank_eq_one_iff_eq_top.mpr h
      omega
    have hdim : finrank K E = m := by
      have ht := Module.finrank_mul_finrank K E L
      rw [hr] at ht
      exact (Nat.div_eq_of_eq_mul_right (by omega : 0 < p) (by simpa [mul_comm] using ht.symm : n = p * finrank K E)).symm
    have hdis : Disjoint V E.toSubmodule := by
      rw [Submodule.disjoint_def]
      intro x hx hxe
      by_contra hx0
      have hle : IntermediateField.adjoin K {x} ≤ E :=
        IntermediateField.adjoin_simple_le_iff.mpr hxe
      rw [hv x hx hx0] at hle
      exact heproper (top_le_iff.mp hle)
    have hsum := Submodule.finrank_add_finrank_le_of_disjoint hdis
    change finrank K V + finrank K E ≤ n at hsum
    rw [hk, hdim] at hsum
    change k ≤ n - m
    omega
