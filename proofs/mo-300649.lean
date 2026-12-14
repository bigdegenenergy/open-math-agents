import OMAStatements.S_mo_300649
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_300649 WeierstrassCurve Polynomial

namespace OMA.P_mo_300649

variable {k : Type*} [Field k]

def short (a b : k) : WeierstrassCurve k := ⟨0, 0, 0, a, b⟩

def pencil (u : k) : WeierstrassCurve k :=
  ⟨0, -12 * u ^ 6, 0, 48 * u ^ 3 * (u ^ 9 - u), -64 * (u ^ 9 - u) ^ 2⟩

lemma pencil_delta (u : k) : (pencil u).Δ = -1769472 * u ^ 4 * (u ^ 8 - 1) ^ 2 := by
  unfold pencil Δ b₂ b₄ b₆ b₈
  dsimp only
  ring

lemma j_formula (W : WeierstrassCurve k) [W.IsElliptic] : W.j = W.c₄ ^ 3 / W.Δ := by
  rw [j, Units.val_inv_eq_inv_val, coe_Δ', div_eq_mul_inv, mul_comm]

lemma scaling (a b q : k) [IsAlgClosed k] (hq : q ≠ 0) :
    ∃ C : WeierstrassCurve.VariableChange k, C • short a b = short (a * q ^ 2) (b * q ^ 3) := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq q (n := 2) (by decide)
  have hv₀ : v ≠ 0 := by rintro rfl; simp at hv; exact hq hv.symm
  refine ⟨⟨(Units.mk0 v hv₀)⁻¹, 0, 0, 0⟩, ?_⟩
  rw [variableChange_def]
  ext <;> simp [short, ← hv] <;> ring

lemma midpoint (h₂ : (2 : k) ≠ 0) (x d : k) :
    (x + d) ^ 4 - x ^ 4 = d * (4 * (x + d / 2) ^ 3 + (x + d / 2) * d ^ 2) := by
  field_simp [h₂]
  <;> ring

end OMA.P_mo_300649

open OMA.P_mo_300649

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_300649.main := by
  classical
  intro k _ _ p _ _ hp
  have pp : p.Prime := Fact.out
  have h₂ : (2 : k) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff k p 2).mp h
    have he := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp hd
    omega
  have h₄ : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 ^ 2 by ring]
    exact pow_ne_zero _ h₂
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z t
    simp [h₄, pow_eq_zero_iff]
  · have hn : (nthRootsFinset 4 (-1 : k)).card = 4 := by
      have hs := separable_X_pow_sub_C (n := 4) (-1 : k) h₄ (neg_ne_zero.mpr one_ne_zero)
      rw [nthRootsFinset_def, nthRoots, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
        IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
    let e := (Finset.equivFinOfCardEq hn).symm
    let ζ : Fin 4 ↪ k := ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
    have hz (i : Fin 4) : ζ i ^ 4 = -1 :=
      (mem_nthRootsFinset (by decide : 0 < 4) _).mp (e i).property
    refine ⟨ζ, hz, ?_⟩
    intro a b s w
    simp only [mul_pow, hz]
    exact ⟨by ring, by ring, by ring⟩
  · intro ζ hζ
    refine ⟨?_, ?_, pencil_delta, ?_, ?_⟩
    · intro u y z t
      dsimp only
      set w := z - ζ * t
      have hz : z = ζ * t + w := by dsimp [w]; ring
      have hy' : (ζ * y) ^ 4 = -y ^ 4 := by rw [mul_pow, hζ]; ring
      have ht' : (ζ * t) ^ 4 = -t ^ 4 := by rw [mul_pow, hζ]; ring
      rw [hz]
      linear_combination midpoint h₂ (ζ * y) (u * w) + midpoint h₂ (ζ * t) w + hy' + ht'
    · intro u t w s hs h
      dsimp [s] at hs ⊢
      field_simp [hs]
      <;> linear_combination (16 * (u ^ 9 - u) ^ 2) * h
    · intro hp₃
      have h₃ : (3 : k) ≠ 0 := by
        intro h
        exact hp₃ ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp
          ((CharP.cast_eq_zero_iff k p 3).mp h))
      have hc : (1769472 : k) ≠ 0 := by
        rw [show (1769472 : k) = 2 ^ 16 * 3 ^ 3 by ring]
        exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
      have hj (u : k) (hu : u ≠ 0) (hu' : u ^ 8 ≠ 1) :
          ∃ h : (pencil u).IsElliptic, @j k _ (pencil u) h = -6912 * u ^ 8 / (u ^ 8 - 1) ^ 2 := by
        have hd : (pencil u).Δ ≠ 0 := by
          rw [pencil_delta]
          exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero _ hu))
            (pow_ne_zero _ (sub_ne_zero.mpr hu'))
        refine ⟨⟨IsUnit.mk0 _ hd⟩, ?_⟩
        rw [j_formula, pencil_delta]
        have hc₄ : (pencil u).c₄ = 2304 * u ^ 4 := by
          unfold pencil c₄ b₂ b₄
          dsimp only
          ring
        rw [hc₄]
        field_simp [hc, hu, sub_ne_zero.mpr hu']
        <;> ring
      refine ⟨hj, ?_⟩
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 8) (by decide)
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) (n := 8) (by decide)
      have hneg : (-1 : k) - 1 = -2 := by ring
      have hu₀ : u ≠ 0 := by rintro rfl; simp at hu
      have hv₀ : v ≠ 0 := by rintro rfl; simp at hv; exact h₂ hv.symm
      have hu₁ : u ^ 8 ≠ 1 := by rw [hu]; intro h; apply h₂; linear_combination -h
      have hv₁ : v ^ 8 ≠ 1 := by rw [hv]; intro h; exact one_ne_zero (by linear_combination h)
      obtain ⟨huE, huj⟩ := hj u hu₀ hu₁
      obtain ⟨hvE, hvj⟩ := hj v hv₀ hv₁
      refine ⟨u, v, huE, hvE, ?_⟩
      change @j k _ (pencil u) huE ≠ @j k _ (pencil v) hvE
      rw [huj, hvj, hu, hv, hneg, show (2 : k) - 1 = 1 by ring]
      intro h
      have hzero : (62208 : k) = 0 := by
        field_simp [h₂] at h
        linear_combination h
      rw [show (62208 : k) = 2 ^ 8 * 3 ^ 5 by ring] at hzero
      exact (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)) hzero
    · intro h u
      have h₃ : (3 : k) = 0 := by subst p; exact CharP.cast_eq_zero k 3
      change (pencil u).Δ = 0
      rw [pencil_delta, show (1769472 : k) = 2 ^ 16 * 3 ^ 3 by ring]
      simp [h₃]
  · have hd (u : k) : (short (-(u ^ 3 - u) ^ 2) (0 : k)).Δ = 64 * (u ^ 3 - u) ^ 6 := by
      unfold short Δ b₂ b₄ b₆ b₈
      dsimp only
      ring
    refine ⟨hd, ?_, ?_⟩
    · intro u hu
      change ∃ h : (short (-(u ^ 3 - u) ^ 2) 0).IsElliptic, _
      have hw : (short (-(u ^ 3 - u) ^ 2) (0 : k)).IsElliptic := by
        rw [isElliptic_iff, hd]
        apply IsUnit.mk0
        rw [show (64 : k) = 2 ^ 6 by ring]
        exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ hu)
      refine ⟨hw, ?_, ?_⟩
      · change (short (-(u ^ 3 - u) ^ 2) (0 : k)).j = _
        rw [j_formula, hd]
        apply (div_eq_iff (by rw [← hd]; exact hw.isUnit.ne_zero)).2
        unfold short c₄ b₂ b₄
        dsimp only
        ring
      · simpa [short, neg_mul] using scaling (-1 : k) 0 (u ^ 3 - u) hu
    · let n := (p - 1) / 2
      have he : p - 1 = n + n := by dsimp [n]; omega
      have hn : ¬ 2 ∣ n := by dsimp [n]; omega
      have hpoly : (X ^ 3 - X : k[X]) ^ n =
          X ^ n * expand k 2 ((X - 1) ^ n) := by
        rw [map_pow, map_sub, expand_X, map_one, ← mul_pow]
        congr 1
        ring
      change ((X ^ 3 - X : k[X]) ^ n).coeff (p - 1) = _
      rw [hpoly, he, coeff_X_pow_mul, coeff_expand (by decide : 0 < 2), if_neg hn]
  · intro a b Q
    dsimp only
    intro h₀
    letI : (short a b).IsElliptic := h₀
    have hd (q : k) : (short (a * q ^ 2) (b * q ^ 3)).Δ = q ^ 6 * (short a b).Δ := by
      unfold short Δ b₂ b₄ b₆ b₈
      dsimp only
      ring
    refine ⟨fun u => hd (Q.eval u), ?_, ?_⟩
    · intro u hu
      let q := Q.eval u
      have hw : (short (a * q ^ 2) (b * q ^ 3)).IsElliptic := by
        rw [isElliptic_iff, hd]
        exact IsUnit.mk0 _ (mul_ne_zero (pow_ne_zero _ hu) h₀.isUnit.ne_zero)
      refine ⟨hw, ?_, scaling a b q hu⟩
      change (short (a * q ^ 2) (b * q ^ 3)).j = (short a b).j
      rw [j_formula, j_formula, hd]
      have hδ : (short a b).Δ ≠ 0 := h₀.isUnit.ne_zero
      have hc : (short (a * q ^ 2) (b * q ^ 3)).c₄ = q ^ 2 * (short a b).c₄ := by
        unfold short c₄ b₂ b₄
        dsimp only
        ring
      rw [hc]
      field_simp [show q ≠ 0 from hu, hδ]
      <;> ring
    · intro u x v w hv hw
      linear_combination (Q.eval u) ^ 3 * hv + (Q.eval u) ^ 2 * v ^ 2 * hw
