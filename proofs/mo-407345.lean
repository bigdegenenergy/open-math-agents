import OMAStatements.S_mo_407345
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_407345

namespace OMA.P_mo_407345

lemma fixed_rat (y : Qbar) (h : ∀ σ : GQ, σ y = y) : ∃ q : ℚ, algebraMap ℚ Qbar q = y :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) y).2 h

lemma int_of_integral (q : ℚ) (h : algebraMap ℚ Qbar q ∈ integralClosure ℤ Qbar) :
    ∃ n : ℤ, (n : ℚ) = q := by
  rw [mem_integralClosure_iff] at h
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff ((Algebra.ofId ℚ Qbar).restrictScalars ℤ)
      (algebraMap ℚ Qbar).injective).1 h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  exact ⟨n, by simpa using hn⟩

lemma noint {r : ℚ} (d m : ℤ) (hr : r * d = m) (hd : ¬ d ∣ m)
    (h : algebraMap ℚ Qbar r ∈ integralClosure ℤ Qbar) : False := by
  obtain ⟨n, hn⟩ := int_of_integral r h
  apply hd
  refine ⟨n, ?_⟩
  have : ((m : ℤ) : ℚ) = ((d * n : ℤ) : ℚ) := by push_cast; rw [hn, ← hr]; ring
  exact_mod_cast this

lemma h90 (c : GQ → Qbar) (hc : ∀ σ τ : GQ, c (σ * τ) = c σ + σ (c τ))
    (S : Set Qbar) (hS : S.Finite) (hloc : ∀ σ τ : GQ, (∀ a ∈ S, σ a = τ a) → c σ = c τ) :
    ∃ b : Qbar, ∀ σ : GQ, c σ = σ b - b := by
  classical
  have hSf : Finite S := hS.to_subtype
  let res : GQ → (S → Qbar) := fun σ a => σ a.1
  have hfin : (Set.range res).Finite := by
    have hsub : Set.range res ⊆
        Set.univ.pi (fun a : S => (minpoly ℚ a.1).rootSet Qbar) := by
      rintro _ ⟨σ, rfl⟩ a _
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a.1), ?_⟩
      show Polynomial.aeval (σ.toAlgHom a.1) (minpoly ℚ a.1) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    exact Set.Finite.subset (Set.Finite.pi (fun a => Polynomial.rootSet_finite _ _)) hsub
  let T := hfin.toFinset
  let pick : (S → Qbar) → GQ := fun f => if h : f ∈ Set.range res then h.choose else 1
  have hpick : ∀ σ : GQ, res (pick (res σ)) = res σ := by
    intro σ
    have h : res σ ∈ Set.range res := ⟨σ, rfl⟩
    simp only [pick, dif_pos h]
    exact h.choose_spec
  have hc' : ∀ σ τ : GQ, res σ = res τ → c σ = c τ := by
    intro σ τ h
    apply hloc
    intro a ha
    exact congrFun h ⟨a, ha⟩
  let g : GQ → (S → Qbar) → (S → Qbar) := fun σ f a => σ (f a)
  have hg : ∀ σ τ : GQ, g σ (res τ) = res (σ * τ) := fun σ τ => rfl
  have hmemT : ∀ f, f ∈ T ↔ f ∈ Set.range res := fun f => Set.Finite.mem_toFinset hfin
  have reindex : ∀ σ : GQ, ∑ f ∈ T, c (σ * pick f) = ∑ f ∈ T, c (pick f) := by
    intro σ
    refine Finset.sum_nbij' (g σ) (g σ.symm) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      obtain ⟨τ, rfl⟩ := (hmemT f).1 hf
      exact (hmemT _).2 ⟨σ * τ, (hg σ τ).symm⟩
    · intro f hf
      obtain ⟨τ, rfl⟩ := (hmemT f).1 hf
      exact (hmemT _).2 ⟨σ.symm * τ, (hg σ.symm τ).symm⟩
    · intro f _
      funext a
      exact σ.symm_apply_apply (f a)
    · intro f _
      funext a
      exact σ.apply_symm_apply (f a)
    · intro f hf
      obtain ⟨τ, rfl⟩ := (hmemT f).1 hf
      apply hc'
      rw [← hg, hpick, hg σ τ, hpick]
  set n := T.card with hn
  have hn0 : (n : Qbar) ≠ 0 := by
    have : 0 < n := Finset.card_pos.2 ⟨res 1, (hmemT _).2 ⟨1, rfl⟩⟩
    exact_mod_cast this.ne'
  have key : ∀ σ : GQ, ∑ f ∈ T, σ (c (pick f)) = ∑ f ∈ T, c (pick f) - n * c σ := by
    intro σ
    calc ∑ f ∈ T, σ (c (pick f)) = ∑ f ∈ T, (c (σ * pick f) - c σ) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hc]; ring
      _ = ∑ f ∈ T, c (σ * pick f) - ∑ f ∈ T, c σ := Finset.sum_sub_distrib _ _
      _ = ∑ f ∈ T, c (pick f) - n * c σ := by
          rw [reindex, Finset.sum_const, nsmul_eq_mul]
  refine ⟨-((n : Qbar)⁻¹ * ∑ f ∈ T, c (pick f)), fun σ => ?_⟩
  rw [map_neg, map_mul, map_inv₀, map_natCast, map_sum, key]
  field_simp
  ring

lemma part1 (x : OQbar) : x ∈ H0O ↔ ∃ n : ℤ, (n : OQbar) = x := by
  constructor
  · intro hx
    have hx' : ∀ σ : GQ, σ x.1 = x.1 := fun σ => congrArg Subtype.val (hx σ)
    obtain ⟨q, hq⟩ := fixed_rat _ hx'
    obtain ⟨n, hn⟩ := int_of_integral q (by rw [hq]; exact x.2)
    refine ⟨n, Subtype.ext ?_⟩
    rw [← hq, ← hn, map_intCast]
    simp
  · rintro ⟨n, rfl⟩ σ
    apply Subtype.ext
    show σ ((n : OQbar) : Qbar) = ((n : OQbar) : Qbar)
    simp

lemma part2 : Subsingleton H1ContQbar := by
  have h : ∀ z : Z1ContQbar, (QuotientAddGroup.mk z : H1ContQbar) = 0 := by
    intro z
    rw [QuotientAddGroup.eq_zero_iff]
    obtain ⟨hc, S, hS, hloc⟩ := z.2
    obtain ⟨b, hb⟩ := h90 z.1 hc S hS hloc
    exact ⟨b, hb⟩
  constructor
  intro a b
  induction a using QuotientAddGroup.induction_on
  induction b using QuotientAddGroup.induction_on
  rw [h, h]

lemma h90O (z : Z1ContO) : ∃ b : Qbar, ∀ σ : GQ, (z.1 σ).1 = σ b - b := by
  obtain ⟨hc, S, hS, hloc⟩ := z.2
  exact h90 (fun σ => (z.1 σ).1)
    (fun σ τ => by
      show (z.1 (σ * τ)).1 = (z.1 σ).1 + σ (z.1 τ).1
      rw [hc σ τ]; rfl)
    S hS (fun σ τ h => by
      show (z.1 σ).1 = (z.1 τ).1
      rw [hloc σ τ h])

lemma part3a : Function.Surjective connectingHom := by
  intro y
  induction y using QuotientAddGroup.induction_on with | H z => ?_
  obtain ⟨b, hb⟩ := h90O z
  have hbm : b ∈ invModO := fun σ => by rw [← hb σ]; exact (z.1 σ).2
  refine ⟨⟨b, hbm⟩, ?_⟩
  unfold connectingHom
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr 1
  apply Subtype.ext
  funext σ
  apply Subtype.ext
  exact (hb σ).symm

lemma part3b (x : invModO) : connectingHom x = 0 ↔
    ∃ (q : ℚ) (b : OQbar), x.1 = algebraMap ℚ Qbar q + b.1 := by
  unfold connectingHom
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    have hfix : ∀ σ : GQ, σ (x.1 - b.1) = x.1 - b.1 := by
      intro σ
      have h1 := congrArg Subtype.val (hb σ)
      change σ x.1 - x.1 = σ b.1 - b.1 at h1
      rw [map_sub]
      linear_combination h1
    obtain ⟨q, hq⟩ := fixed_rat _ hfix
    exact ⟨q, b, by rw [hq]; ring⟩
  · rintro ⟨q, b, hxb⟩
    refine ⟨b, fun σ => ?_⟩
    apply Subtype.ext
    change σ x.1 - x.1 = σ b.1 - b.1
    rw [hxb, map_add, AlgEquiv.commutes]
    ring

lemma part4 (c : H1ContO) : ∃ d : ℕ, 0 < d ∧ d • c = 0 := by
  induction c using QuotientAddGroup.induction_on with | H z => ?_
  obtain ⟨b, hb⟩ := h90O z
  have hZQ : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have halg : IsAlgebraic ℤ b :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) b).restrictScalars ℤ
  obtain ⟨y, hy0, hyi⟩ := halg.exists_integral_multiple
  refine ⟨y.natAbs * y.natAbs, Nat.mul_pos (Int.natAbs_pos.2 hy0) (Int.natAbs_pos.2 hy0), ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hd : ((y.natAbs * y.natAbs : ℕ) : Qbar) = (y : Qbar) * y := by
    rw [← Int.cast_mul, ← Int.natAbs_mul_self' y, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  have hBmem : ((y.natAbs * y.natAbs : ℕ) : Qbar) * b ∈ integralClosure ℤ Qbar := by
    rw [hd, mul_assoc, show (y : Qbar) * b = y • b from (zsmul_eq_mul _ _).symm]
    exact mul_mem (intCast_mem _ y) ((mem_integralClosure_iff ..).2 hyi)
  refine ⟨⟨_, hBmem⟩, fun σ => ?_⟩
  apply Subtype.ext
  change (((y.natAbs * y.natAbs) • z.1 σ : OQbar) : Qbar) =
    σ (((y.natAbs * y.natAbs : ℕ) : Qbar) * b) - ((y.natAbs * y.natAbs : ℕ) : Qbar) * b
  rw [map_mul, map_natCast]
  push_cast
  rw [hb σ]
  ring

lemma part5 (L : IntermediateField ℚ Qbar) [Normal ℚ L] [FiniteDimensional ℚ L]
    (c : (L ≃ₐ[ℚ] L) → integralClosure ℤ L)
    (hc : ∀ σ τ : L ≃ₐ[ℚ] L, c (σ * τ) = c σ +
      ⟨σ (c τ).1, IsIntegral.map (σ.toAlgHom.restrictScalars ℤ) (c τ).2⟩) :
    inflateCocycle L c hc ∈ B1O ↔
      ∃ b : integralClosure ℤ L, ∀ τ : L ≃ₐ[ℚ] L,
        c τ = ⟨τ b.1, IsIntegral.map (τ.toAlgHom.restrictScalars ℤ) b.2⟩ - b := by
  constructor
  · rintro ⟨B, hB⟩
    have hB' : ∀ σ : GQ, (((c (σ.restrictNormal L)).1 : L) : Qbar) = σ B.1 - B.1 :=
      fun σ => congrArg Subtype.val (hB σ)
    have c1 : c 1 = 0 := by
      have h := hc 1 1
      rw [mul_one] at h
      have h2 : (⟨(1 : L ≃ₐ[ℚ] L) (c 1).1,
          IsIntegral.map (((1 : L ≃ₐ[ℚ] L)).toAlgHom.restrictScalars ℤ) (c 1).2⟩ :
          integralClosure ℤ L) = c 1 := Subtype.ext rfl
      rw [h2] at h
      exact left_eq_add.1 h
    have hfixB : B.1 ∈ IntermediateField.fixedField L.fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
      have hres : σ.restrictNormal L = 1 := by
        apply AlgEquiv.ext
        intro x
        apply Subtype.ext
        exact (AlgEquiv.restrictNormalHom_apply L σ x).trans (hσ x.1 x.2)
      have := hB' σ
      rw [hres, c1] at this
      have h0 : (((0 : integralClosure ℤ L) : L) : Qbar) = 0 := rfl
      rw [h0] at this
      linear_combination -this
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hfixB
    have hBint : IsIntegral ℤ (⟨B.1, hfixB⟩ : L) :=
      (isIntegral_algHom_iff (L.val.restrictScalars ℤ) Subtype.val_injective).1 B.2
    refine ⟨⟨⟨B.1, hfixB⟩, hBint⟩, fun τ => ?_⟩
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := L) Qbar τ
    apply Subtype.val_injective
    apply Subtype.val_injective
    have e1 := hB' σ
    change (((c (AlgEquiv.restrictNormalHom L σ)).1 : L) : Qbar) =
      ((AlgEquiv.restrictNormalHom L σ (⟨B.1, hfixB⟩ : L) : L) : Qbar) - B.1
    rw [AlgEquiv.restrictNormalHom_apply]
    exact e1
  · rintro ⟨b, hb⟩
    refine ⟨⟨(b.1 : Qbar), IsIntegral.map (L.val.restrictScalars ℤ) b.2⟩, fun σ => ?_⟩
    apply Subtype.ext
    change (((c (σ.restrictNormal L)).1 : L) : Qbar) = σ (b.1 : Qbar) - (b.1 : Qbar)
    rw [hb]
    change ((σ.restrictNormal L b.1 : L) : Qbar) - (b.1 : Qbar) = _
    rw [show ((σ.restrictNormal L b.1 : L) : Qbar) = σ (b.1 : Qbar) from
      AlgEquiv.restrictNormalHom_apply L σ b.1]

-- part 6

lemma half_mem (a : Qbar) (ha : a ∈ integralClosure ℤ Qbar)
    (hσ : ∀ σ : GQ, σ a = a ∨ σ a = -a) : a / 2 ∈ invModO := by
  intro σ
  rw [map_div₀, map_ofNat]
  rcases hσ σ with h | h
  · rw [h, sub_self]; exact zero_mem _
  · rw [h, show -a / 2 - a / 2 = -a by ring]; exact neg_mem ha

lemma sq_conj (a : Qbar) (r : ℚ) (h : a * a = algebraMap ℚ Qbar r) (σ : GQ) :
    σ a = a ∨ σ a = -a := by
  have : σ a * σ a = a * a := by rw [← map_mul, h, AlgEquiv.commutes]
  exact mul_self_eq_mul_self_iff.1 this

lemma half_not (a : Qbar) (ha : a ∈ integralClosure ℤ Qbar)
    (h0 : a / 2 ∉ integralClosure ℤ Qbar) (h1 : (a - 1) / 2 ∉ integralClosure ℤ Qbar)
    (q : ℚ) (b : OQbar) (hz : a / 2 = algebraMap ℚ Qbar q + b.1) : False := by
  have h2q : algebraMap ℚ Qbar (2 * q) ∈ integralClosure ℤ Qbar := by
    have : algebraMap ℚ Qbar (2 * q) = a - 2 * b.1 := by
      rw [map_mul, map_ofNat]; linear_combination -2 * hz
    rw [this]
    exact sub_mem ha (mul_mem (by simpa using intCast_mem (integralClosure ℤ Qbar) 2) b.2)
  obtain ⟨n, hn⟩ := int_of_integral _ h2q
  have hqn : algebraMap ℚ Qbar q = (n : Qbar) / 2 := by
    rw [show q = (n : ℚ) / 2 by rw [hn]; ring, map_div₀, map_intCast, map_ofNat]
  rcases Int.emod_two_eq_zero_or_one n with he | he
  · apply h0
    rw [show a / 2 = ((n / 2 : ℤ) : Qbar) + b.1 by
      rw [hz, hqn]
      have : (n : Qbar) = 2 * ((n / 2 : ℤ) : Qbar) := by
        have : n = 2 * (n / 2) := by omega
        exact_mod_cast this
      rw [this]; ring]
    exact add_mem (intCast_mem _ _) b.2
  · apply h1
    rw [show (a - 1) / 2 = ((n / 2 : ℤ) : Qbar) + b.1 by
      have : (n : Qbar) = 2 * ((n / 2 : ℤ) : Qbar) + 1 := by
        have : n = 2 * (n / 2) + 1 := by omega
        exact_mod_cast this
      linear_combination hz + (by rw [hqn, this]; ring : algebraMap ℚ Qbar q = ((n / 2 : ℤ) : Qbar) + 1 / 2)]
    exact add_mem (intCast_mem _ _) b.2

lemma part6 : ∃ x y : H1ContO, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ 2 • x = 0 ∧ 2 • y = 0 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : Qbar)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (2 : Qbar)
  have hi' : i * i = -1 := hi.symm
  have hs' : s * s = 2 := hs.symm
  set R := integralClosure ℤ Qbar with hR
  have hiR : i ∈ R := by
    rw [mem_integralClosure_iff]
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [pow_two, hi']
    exact ((mem_integralClosure_iff ..).1 (neg_mem (one_mem R)))
  have hsR : s ∈ R := by
    rw [mem_integralClosure_iff]
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [pow_two, hs']
    exact ((mem_integralClosure_iff ..).1 (by simpa using intCast_mem R (2:ℤ)))
  have hiσ : ∀ σ : GQ, σ i = i ∨ σ i = -i := sq_conj i (-1) (by rw [hi']; simp)
  have hsσ : ∀ σ : GQ, σ s = s ∨ σ s = -s := sq_conj s 2 (by rw [hs']; simp)
  let X : invModO := ⟨i / 2, half_mem i hiR hiσ⟩
  let Y : invModO := ⟨s / 2, half_mem s hsR hsσ⟩
  -- the six non-integrality facts
  have f1 : i / 2 ∉ R := fun h => noint (r := -1/4) 4 (-1) (by norm_num) (by decide)
    (by rw [show algebraMap ℚ Qbar (-1/4) = (i / 2) * (i / 2) by
          simp only [map_div₀, map_neg, map_one, map_ofNat]; linear_combination (-1/4 : Qbar) * hi']
        exact mul_mem h h)
  have f2 : (i - 1) / 2 ∉ R := fun h => by
    have v2 : (i - 1) / 2 * ((i - 1) / 2) = -i / 2 := by linear_combination (1/4 : Qbar) * hi'
    exact noint (r := -1/4) 4 (-1) (by norm_num) (by decide)
      (by rw [show algebraMap ℚ Qbar (-1/4) = (i - 1) / 2 * ((i - 1) / 2) * ((i - 1) / 2 * ((i - 1) / 2)) by
            rw [v2]; simp only [map_div₀, map_neg, map_one, map_ofNat]
            linear_combination (-1/4 : Qbar) * hi']
          exact mul_mem (mul_mem h h) (mul_mem h h))
  have f3 : s / 2 ∉ R := fun h => noint (r := 1/2) 2 1 (by norm_num) (by decide)
    (by rw [show algebraMap ℚ Qbar (1/2) = (s / 2) * (s / 2) by
          simp only [map_div₀, map_one, map_ofNat]; linear_combination (-1/4 : Qbar) * hs']
        exact mul_mem h h)
  have f4 : (s - 1) / 2 ∉ R := fun h => noint (r := 1/4) 4 1 (by norm_num) (by decide)
    (by rw [show algebraMap ℚ Qbar (1/4) = (s - 1) / 2 * ((s - 1) / 2) + (s - 1) / 2 by
          simp only [map_div₀, map_one, map_ofNat]; linear_combination (-1/4 : Qbar) * hs']
        exact add_mem (mul_mem h h) h)
  have f5 : (i - s) / 2 ∉ R := fun h => noint (r := -3/2) 2 (-3) (by norm_num) (by decide)
    (by rw [show algebraMap ℚ Qbar (-3/2) = (i - s) / 2 * (i + s) by
          simp only [map_div₀, map_neg, map_ofNat]
          linear_combination (-1/2 : Qbar) * hi' + (1/2 : Qbar) * hs']
        exact mul_mem h (add_mem hiR hsR))
  have f6 : (i - s - 1) / 2 ∉ R := fun h => by
    have hw : (i - s - 1) / 2 * ((i - s - 1) / 2) + (i - s - 1) / 2 = -(i * s) / 2 := by
      linear_combination (1/4 : Qbar) * hi' + (1/4 : Qbar) * hs'
    have hwR : (i - s - 1) / 2 * ((i - s - 1) / 2) + (i - s - 1) / 2 ∈ R :=
      add_mem (mul_mem h h) h
    exact noint (r := -1/2) 2 (-1) (by norm_num) (by decide)
      (by rw [show algebraMap ℚ Qbar (-1/2) =
            ((i - s - 1) / 2 * ((i - s - 1) / 2) + (i - s - 1) / 2) *
            ((i - s - 1) / 2 * ((i - s - 1) / 2) + (i - s - 1) / 2) by
            rw [hw]; simp only [map_div₀, map_neg, map_one, map_ofNat]
            linear_combination (-s * s / 4 : Qbar) * hi' + (1/4 : Qbar) * hs']
          exact mul_mem hwR hwR)
  have two_zero : ∀ (a : Qbar) (ha : a ∈ R) (hm : a / 2 ∈ invModO),
      2 • connectingHom ⟨a / 2, hm⟩ = 0 := by
    intro a ha hm
    rw [two_nsmul, ← map_add, part3b]
    exact ⟨0, ⟨a, ha⟩, by
      show a / 2 + a / 2 = algebraMap ℚ Qbar 0 + a
      rw [map_zero]; ring⟩
  refine ⟨connectingHom X, connectingHom Y, ?_, ?_, ?_, two_zero i hiR _, two_zero s hsR _⟩
  · intro h
    obtain ⟨q, b, hq⟩ := (part3b X).1 h
    exact half_not i hiR f1 f2 q b hq
  · intro h
    obtain ⟨q, b, hq⟩ := (part3b Y).1 h
    exact half_not s hsR f3 f4 q b hq
  · intro h
    have h' : connectingHom (X - Y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨q, b, hq⟩ := (part3b (X - Y)).1 h'
    refine half_not (i - s) (sub_mem hiR hsR) f5 (by rwa [show i - s - 1 = i - s - 1 from rfl]) q b ?_
    rw [← hq]
    show (i - s) / 2 = i / 2 - s / 2
    ring

-- parts 7 and 8

lemma quotEquiv {G : Type} [AddCommGroup G] (N : AddSubgroup G) (φ : G →+ ZMod 2)
    (hs : Function.Surjective φ) (hk : ∀ g, φ g = 0 ↔ g ∈ N) :
    Nonempty (G ⧸ N ≃+ ZMod 2) := by
  have : N = φ.ker := by
    ext g
    rw [AddMonoidHom.mem_ker, hk]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq this).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩

lemma quotSub {G : Type} [AddCommGroup G] (N : AddSubgroup G) (h : ∀ g, g ∈ N) :
    Subsingleton (G ⧸ N) := by
  constructor
  intro a b
  induction a using QuotientAddGroup.induction_on
  induction b using QuotientAddGroup.induction_on
  rw [(QuotientAddGroup.eq_zero_iff _).2 (h _), (QuotientAddGroup.eq_zero_iff _).2 (h _)]

lemma part7a (hσ : ∀ m, gaussConj (gaussConj m) = m) :
    Nonempty (tateH0 (ℤ × ℤ) gaussConj hσ ≃+ ZMod 2) := by
  let φ : fixedSubgroup (ℤ × ℤ) gaussConj →+ ZMod 2 :=
    AddMonoidHom.mk' (fun g => ((g.1.1 : ℤ) : ZMod 2)) (fun a b => by
      show (((a.1.1 + b.1.1 : ℤ)) : ZMod 2) = _
      push_cast; rfl)
  refine quotEquiv _ φ ?_ ?_
  · intro t
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
    refine ⟨⟨(k, 0), ?_⟩, rfl⟩
    show ((k, -0) : ℤ × ℤ) = (k, 0)
    simp
  · intro g
    have hg : gaussConj g.1 = g.1 := g.2
    have h2 : -g.1.2 = g.1.2 := congrArg Prod.snd hg
    rw [AddMonoidHom.mem_range]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd g.1.1 2).1 h
      refine ⟨(k, 0), Subtype.ext (Prod.ext ?_ ?_)⟩
      · show k + k = g.1.1
        push_cast at hk; omega
      · show (0 : ℤ) + -0 = g.1.2
        omega
    · rintro ⟨p, rfl⟩
      show (((p.1 + p.1 : ℤ)) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨p.1, by push_cast; ring⟩

lemma part7b (hσ : ∀ m, gaussConj (gaussConj m) = m) :
    Nonempty (groupH1 (ℤ × ℤ) gaussConj hσ ≃+ ZMod 2) := by
  let φ : kerNormSubgroup (ℤ × ℤ) gaussConj →+ ZMod 2 :=
    AddMonoidHom.mk' (fun g => ((g.1.2 : ℤ) : ZMod 2)) (fun a b => by
      show (((a.1.2 + b.1.2 : ℤ)) : ZMod 2) = _
      push_cast; rfl)
  refine quotEquiv _ φ ?_ ?_
  · intro t
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
    refine ⟨⟨(0, k), ?_⟩, rfl⟩
    show ((0, k) + (0, -k) : ℤ × ℤ) = 0
    ext <;> simp
  · intro g
    have hg : g.1 + gaussConj g.1 = 0 := g.2
    have h1 : g.1.1 + g.1.1 = 0 := congrArg Prod.fst hg
    rw [AddMonoidHom.mem_range]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd g.1.2 2).1 h
      refine ⟨(0, -k), Subtype.ext (Prod.ext ?_ ?_)⟩
      · show (0 : ℤ) - 0 = g.1.1
        omega
      · show -(-k) - (-k) = g.1.2
        push_cast at hk; omega
    · rintro ⟨p, rfl⟩
      show (((-p.2 - p.2 : ℤ)) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨-p.2, by push_cast; ring⟩

lemma part8a (hσ : ∀ m, goldenConj (goldenConj m) = m) :
    Subsingleton (tateH0 (ℤ × ℤ) goldenConj hσ) := by
  refine quotSub _ fun g => ?_
  have hg : goldenConj g.1 = g.1 := g.2
  have h2 : -g.1.2 = g.1.2 := congrArg Prod.snd hg
  rw [AddMonoidHom.mem_range]
  refine ⟨(0, g.1.1), Subtype.ext (Prod.ext ?_ ?_)⟩
  · show (0 : ℤ) + (0 + g.1.1) = g.1.1
    omega
  · show g.1.1 + -g.1.1 = g.1.2
    omega

lemma part8b (hσ : ∀ m, goldenConj (goldenConj m) = m) :
    Subsingleton (groupH1 (ℤ × ℤ) goldenConj hσ) := by
  refine quotSub _ fun g => ?_
  have hg : g.1 + goldenConj g.1 = 0 := g.2
  have h1 : g.1.1 + (g.1.1 + g.1.2) = 0 := congrArg Prod.fst hg
  rw [AddMonoidHom.mem_range]
  refine ⟨(0, g.1.1), Subtype.ext (Prod.ext ?_ ?_)⟩
  · show (0 + g.1.1) - 0 = g.1.1
    omega
  · show -g.1.1 - g.1.1 = g.1.2
    omega

end OMA.P_mo_407345

theorem OMA.solution : type_of% @OMA.S_mo_407345.main := by
  refine ⟨OMA.P_mo_407345.part1, OMA.P_mo_407345.part2,
    ⟨OMA.P_mo_407345.part3a, OMA.P_mo_407345.part3b⟩, OMA.P_mo_407345.part4,
    fun L _ _ c hc => OMA.P_mo_407345.part5 L c hc, OMA.P_mo_407345.part6,
    ⟨OMA.P_mo_407345.part7a _, OMA.P_mo_407345.part7b _⟩,
    ⟨OMA.P_mo_407345.part8a _, OMA.P_mo_407345.part8b _⟩⟩
