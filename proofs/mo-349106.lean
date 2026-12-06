import OMAStatements.S_mo_349106

open OMA.S_mo_349106
open Matrix NumberField

namespace OMA.P_mo_349106

abbrev SL (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

lemma map_inj {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) :
    Function.Injective (Matrix.SpecialLinearGroup.map (n := Fin 2) f) := by
  intro x y h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply hf
  exact congrArg (fun z : SL S => z i j) h

set_option maxHeartbeats 2000000 in
lemma finite_char {G : Type*} [Group G] [Fintype G] (f : G →* SL ℝ)
    (hf : Function.Injective f) :
    ∃ e : G →* ℂ, Function.Injective e ∧
      ∀ x, e x + (e x)⁻¹ = ((f x 0 0 + f x 1 1 : ℝ) : ℂ) := by
  classical
  let A : G →* Matrix (Fin 2) (Fin 2) ℝ := Matrix.SpecialLinearGroup.coeMonoidHom.comp f
  let P := ∑ x : G, (A x)ᴴ * A x
  have hP : P.PosDef := by
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro x hx
    apply PosDef.conjTranspose_mul_self
    intro v w hv
    have h := congrArg (fun z => A x⁻¹ *ᵥ z) hv
    simpa only [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec] using h
  have hp : 0 < P 0 0 := hP.diag_pos
  have hp' : P 0 0 ≠ 0 := hp.ne'
  have hsym : P 1 0 = P 0 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hP.isHermitian
    simpa [IsHermitian] using h
  let q := P 0 1 / P 0 0
  let r := P 1 1 / P 0 0
  have hq : P 0 0 * q = P 0 1 := by dsimp [q]; field_simp
  have hr : P 0 0 * r = P 1 1 := by dsimp [r]; field_simp
  have hpos : 0 < r - q ^ 2 := by
    have hd := hP.det_pos
    rw [det_fin_two, hsym, ← hq, ← hr] at hd
    have he : P 0 0 * P 0 0 * (r - q ^ 2) = P 0 0 * (P 0 0 * r) - P 0 0 * q * (P 0 0 * q) := by ring
    rw [← he] at hd
    exact pos_of_mul_pos_right hd (by positivity)
  let s := Real.sqrt (r - q ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 = r - q ^ 2 := Real.sq_sqrt hpos.le
  have hinv (x : G) : (A x)ᴴ * P * A x = P := by
    dsimp [P]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    calc
      _ = ∑ y : G, (A (y * x))ᴴ * A (y * x) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [map_mul, conjTranspose_mul]
        simp only [mul_assoc]
      _ = _ := by simpa only [Equiv.coe_mulRight] using
        (Equiv.sum_comp (Equiv.mulRight x) (fun y => (A y)ᴴ * A y))
  have hrel (x : G) : P * A x = (A x⁻¹)ᴴ * P := by
    have h := congrArg (fun M => (A x⁻¹)ᴴ * M) (hinv x)
    simpa only [← mul_assoc, ← conjTranspose_mul, ← map_mul, mul_inv_cancel, map_one,
      conjTranspose_one, one_mul] using h
  have hb (x : G) : A x 0 1 = -r * A x 1 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) (hrel x)
    change (P * (f x : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 =
      (((f x⁻¹ : SL ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * P) 0 1 at h
    rw [map_inv, Matrix.SpecialLinearGroup.SL2_inv_expl] at h
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hr] at h
    change P 0 0 * A x 0 1 + P 0 1 * A x 1 1 =
      A x 1 1 * P 0 1 + -A x 1 0 * (P 0 0 * r) at h
    have hh : P 0 0 * (A x 0 1 + r * A x 1 0) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hh with hh | hh
    · exact False.elim (hp' hh)
    · linarith
  have hd (x : G) : A x 1 1 = A x 0 0 + 2 * q * A x 1 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) (hrel x)
    change (P * (f x : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 =
      (((f x⁻¹ : SL ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * P) 0 0 at h
    rw [map_inv, Matrix.SpecialLinearGroup.SL2_inv_expl] at h
    simp [Matrix.mul_apply, Fin.sum_univ_two, hsym, ← hq] at h
    change P 0 0 * A x 0 0 + (P 0 0 * q) * A x 1 0 =
      A x 1 1 * P 0 0 + -A x 1 0 * (P 0 0 * q) at h
    have hh : P 0 0 * (A x 0 0 + 2 * q * A x 1 0 - A x 1 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hh with hh | hh
    · exact False.elim (hp' hh)
    · linarith
  let e : G →* ℂ :=
    { toFun := fun x => ⟨A x 0 0 + q * A x 1 0, s * A x 1 0⟩
      map_one' := by apply Complex.ext <;> simp [map_one, Matrix.one_apply]
      map_mul' := by
        intro x y
        apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, map_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
          simp only [hb x, hd x]
        · linear_combination (A x 1 0 * A y 1 0) * hs2
        · ring }
  refine ⟨e, ?_, ?_⟩
  · intro x y h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    change s * A x 1 0 = s * A y 1 0 at h2
    have hc := mul_left_cancel₀ hs.ne' h2
    change A x 0 0 + q * A x 1 0 = A y 0 0 + q * A y 1 0 at h1
    rw [hc] at h1
    have ha := add_right_cancel h1
    apply hf
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change A x i j = A y i j
    fin_cases i <;> fin_cases j
    · exact ha
    · change A x 0 1 = A y 0 1
      rw [hb, hb, hc]
    · exact hc
    · change A x 1 1 = A y 1 1
      rw [hd, hd, ha, hc]
  · intro x
    have detx : A x 0 0 * A x 1 1 - A x 0 1 * A x 1 0 = 1 := by
      exact (det_fin_two _).symm.trans (f x).2
    rw [hb, hd] at detx
    have hnorm : e x * ⟨(e x).re, -(e x).im⟩ = 1 := by
      apply Complex.ext
      · change (A x 0 0 + q * A x 1 0) * (A x 0 0 + q * A x 1 0) -
          (s * A x 1 0) * -(s * A x 1 0) = 1
        linear_combination detx + (A x 1 0 ^ 2) * hs2
      · change (A x 0 0 + q * A x 1 0) * -(s * A x 1 0) +
          (s * A x 1 0) * (A x 0 0 + q * A x 1 0) = 0
        ring
    rw [← eq_inv_of_mul_eq_one_right hnorm]
    apply Complex.ext
    · change A x 0 0 + q * A x 1 0 + (A x 0 0 + q * A x 1 0) = A x 0 0 + A x 1 1
      rw [hd]; ring
    · change s * A x 1 0 + -(s * A x 1 0) = 0
      ring

set_option maxHeartbeats 1000000 in
lemma companion_order {R : Type*} [CommRing R] (f : R →+* ℂ)
    (hf : Function.Injective f) (t : R) (z : ℂ) (m : ℕ)
    (hm : 2 < m) (hz : IsPrimitiveRoot z m) (ht : z + z⁻¹ = f t) :
    ∃ H : Subgroup (SL R), Nat.card H = m := by
  classical
  let g : SL R := ⟨!![t, -1; 1, 0], by simp [det_fin_two_of]⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.SpecialLinearGroup.map f g
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![z, z⁻¹; 1, 1]
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![z, z⁻¹]
  have hn : z ≠ 0 := hz.ne_zero (by omega)
  have hne : z ≠ z⁻¹ := by
    intro h
    have hp : z ^ 2 = 1 := by calc
      z ^ 2 = z⁻¹ * z := by nth_rw 1 [pow_two]; nth_rw 1 [h]
      _ = 1 := inv_mul_cancel₀ hn
    have := hz.dvd_of_pow_eq_one 2 hp
    exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) this)
  have hV : IsUnit V := by
    apply (Matrix.isUnit_iff_isUnit_det V).2
    apply isUnit_iff_ne_zero.2
    simpa [V, det_fin_two_of, sub_ne_zero] using hne
  have hMV : M * V = V * D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, V, D, g, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.mul_apply,
        Fin.sum_univ_two, ← ht] <;> field_simp <;> ring
  have hpow (n : ℕ) : M ^ n * V = V * D ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hMV, mul_assoc, ← pow_succ']
  have heq (n : ℕ) : M ^ n = 1 ↔ z ^ n = 1 := by
    constructor
    · intro h
      have h' := hpow n
      rw [h, one_mul] at h'
      have h'' : D ^ n = 1 := hV.mul_left_cancel (by simpa using h'.symm)
      simpa [D, diagonal_pow] using congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T 0 0) h''
    · intro h
      have hD : D ^ n = 1 := by
        change (diagonal ![z, z⁻¹]) ^ n = 1
        rw [diagonal_pow]
        ext i j; fin_cases i <;> fin_cases j <;> simp [h, inv_pow]
      have h' := hpow n
      rw [hD, mul_one] at h'
      exact hV.mul_right_cancel (by simpa using h')
  have ho : orderOf M = m := by
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one ((heq m).2 hz.pow_eq_one)
    · exact hz.dvd_of_pow_eq_one _ ((heq _).1 (pow_orderOf_eq_one M))
  refine ⟨Subgroup.zpowers g, ?_⟩
  rw [Nat.card_zpowers, ← orderOf_injective (Matrix.SpecialLinearGroup.map f) (map_inj f hf),
    ← orderOf_injective Matrix.SpecialLinearGroup.coeMonoidHom Matrix.SpecialLinearGroup.coeMonoidHom_injective]
  exact ho

end OMA.P_mo_349106

open OMA.P_mo_349106

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_349106.main := by
  classical
  intro K _ _ _ _ σ m hm
  let f : 𝓞 K →+* ℝ := σ.comp (algebraMap (𝓞 K) K)
  have hf : Function.Injective f := σ.injective.comp RingOfIntegers.coe_injective
  constructor
  · rintro ⟨H, hH⟩
    letI : Finite H := Nat.finite_of_card_ne_zero (hH ▸ hm.ne')
    letI : Fintype H := Fintype.ofFinite H
    obtain ⟨e, he, ht⟩ := finite_char ((Matrix.SpecialLinearGroup.map f).comp H.subtype)
      ((map_inj f hf).comp Subtype.coe_injective)
    letI : IsCyclic H := isCyclic_of_injective_ringHom e he
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic H)
    right; right
    refine ⟨(x : SL (𝓞 K)) 0 0 + (x : SL (𝓞 K)) 1 1, e x, ?_, ?_⟩
    · rw [IsPrimitiveRoot.iff_orderOf, orderOf_injective e he, hx, hH]
    · simpa [f, MonoidHom.comp_apply, Matrix.SpecialLinearGroup.map_apply_coe] using ht x
  · intro h
    by_cases h1 : m = 1
    · subst m; exact ⟨⊥, by simp⟩
    by_cases h2 : m = 2
    · subst m
      refine ⟨Subgroup.zpowers (-(1 : SL (𝓞 K))), ?_⟩
      rw [Nat.card_zpowers]
      have hne : -(1 : SL (𝓞 K)) ≠ 1 := by
        intro h
        have hh := congrArg (fun x : SL (𝓞 K) => x 0 0) h
        norm_num [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one] at hh
      have h1 : orderOf (-(1 : SL (𝓞 K))) ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
      have h2 : orderOf (-(1 : SL (𝓞 K))) ∣ 2 := orderOf_dvd_of_pow_eq_one (by simp [pow_two])
      exact ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left h1
    rcases h with h | h | ⟨t, z, hz, ht⟩
    · contradiction
    · contradiction
    · exact companion_order (Complex.ofRealHom.comp f) (Complex.ofReal_injective.comp hf) t z m (by omega) hz ht
