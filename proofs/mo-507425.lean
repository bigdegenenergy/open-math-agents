import OMAStatements.S_mo_507425
import Mathlib

open OMA.S_mo_507425

namespace OMA.P_mo_507425

open PowerSeries

noncomputable def Phi (a₁ a₂ a₃ a₄ a₆ : ℤ) (s V : PowerSeries ℤ) : PowerSeries ℤ :=
  1 + C a₁ * s * V + C a₂ * s ^ 2 * V + C a₃ * s ^ 3 * V ^ 2 + C a₄ * s ^ 4 * V ^ 2 +
    C a₆ * s ^ 6 * V ^ 3

noncomputable def Gf (a₁ a₂ a₃ a₄ a₆ : ℤ) (s V : PowerSeries ℤ) : PowerSeries ℤ :=
  1 - C a₁ * s - C a₂ * s ^ 2 - 2 * C a₃ * s ^ 3 * V - 2 * C a₄ * s ^ 4 * V -
    3 * C a₆ * s ^ 6 * V ^ 2

noncomputable def Hf (a₁ a₂ a₃ a₄ a₆ : ℤ) (s V : PowerSeries ℤ) : PowerSeries ℤ :=
  C a₁ * V + 2 * C a₂ * s * V + 3 * C a₃ * s ^ 2 * V ^ 2 + 4 * C a₄ * s ^ 3 * V ^ 2 +
    6 * C a₆ * s ^ 5 * V ^ 3

lemma phi_dvd (a₁ a₂ a₃ a₄ a₆ : ℤ) (s : PowerSeries ℤ) (hs : X ∣ s) (n : ℕ)
    (V W : PowerSeries ℤ) (h : X ^ n ∣ V - W) :
    X ^ (n + 1) ∣ Phi a₁ a₂ a₃ a₄ a₆ s V - Phi a₁ a₂ a₃ a₄ a₆ s W := by
  have e : Phi a₁ a₂ a₃ a₄ a₆ s V - Phi a₁ a₂ a₃ a₄ a₆ s W =
      s * (V - W) * (C a₁ + C a₂ * s + C a₃ * s ^ 2 * (V + W) + C a₄ * s ^ 3 * (V + W) +
        C a₆ * s ^ 5 * (V ^ 2 + V * W + W ^ 2)) := by
    unfold Phi; ring
  rw [e, pow_succ']
  exact dvd_mul_of_dvd_left (mul_dvd_mul hs h) _

lemma fix_exists (f : PowerSeries ℤ → PowerSeries ℤ)
    (hf : ∀ n V W, X ^ n ∣ V - W → X ^ (n + 1) ∣ f V - f W) : ∃ V, f V = V := by
  have h1 : ∀ n, X ^ n ∣ f^[n] 1 - f^[n + 1] 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f (n + 1)]
      exact hf n _ _ ih
  have h2 : ∀ n k, X ^ n ∣ f^[n] 1 - f^[n + k] 1 := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : f^[n] 1 - f^[n + (k + 1)] 1 =
          (f^[n] 1 - f^[n + k] 1) + (f^[n + k] 1 - f^[n + k + 1] 1) := by
        rw [← add_assoc]; ring
      rw [e]
      exact dvd_add ih (dvd_trans (pow_dvd_pow X (Nat.le_add_right n k)) (h1 (n + k)))
  let V : PowerSeries ℤ := PowerSeries.mk fun k => coeff k (f^[k + 1] 1)
  have h3 : ∀ n, X ^ n ∣ V - f^[n] 1 := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, PowerSeries.coeff_mk]
    have h := h2 (m + 1) (n - (m + 1))
    rw [show m + 1 + (n - (m + 1)) = n by omega, PowerSeries.X_pow_dvd_iff] at h
    have h' := h m (by omega)
    rw [map_sub] at h'
    exact h'
  refine ⟨V, ?_⟩
  rw [← sub_eq_zero]
  refine PowerSeries.ext fun n => ?_
  rw [map_zero]
  have h4 : X ^ (n + 1) ∣ f V - V := by
    have a := hf n _ _ (h3 n)
    have b := h3 (n + 1)
    rw [Function.iterate_succ_apply'] at b
    have e : f V - V = (f V - f (f^[n] 1)) - (V - f (f^[n] 1)) := by ring
    rw [e]
    exact dvd_sub a b
  rw [PowerSeries.X_pow_dvd_iff] at h4
  exact h4 n (by omega)

lemma fix_unique (f : PowerSeries ℤ → PowerSeries ℤ)
    (hf : ∀ n V W, X ^ n ∣ V - W → X ^ (n + 1) ∣ f V - f W) (V W : PowerSeries ℤ)
    (hV : f V = V) (hW : f W = W) : V = W := by
  have h : ∀ n, X ^ n ∣ V - W := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h' := hf n V W ih
      rwa [hV, hW] at h'
  rw [← sub_eq_zero]
  refine PowerSeries.ext fun n => ?_
  have h' := h (n + 1)
  rw [PowerSeries.X_pow_dvd_iff] at h'
  rw [map_zero]
  exact h' n (by omega)

lemma inv_ex (f : PowerSeries ℤ) (h : IsUnit (constantCoeff f)) : ∃ g, f * g = 1 := by
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr h
  exact ⟨↑u⁻¹, by rw [← hu]; simp⟩

lemma deriv_rel (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z V : PowerSeries ℤ)
    (hV : V = Phi a₁ a₂ a₃ a₄ a₆ (X * Z) V) :
    derivative ℤ V * Gf a₁ a₂ a₃ a₄ a₆ (X * Z) V =
      (Z + X * derivative ℤ Z) * Hf a₁ a₂ a₃ a₄ a₆ (X * Z) V := by
  have h := congrArg (derivative ℤ) hV
  unfold Phi at h
  simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  have hc : ∀ a : ℤ, (C a : PowerSeries ℤ) = (a : PowerSeries ℤ) := fun a => by simp
  unfold Gf Hf
  simp only [hc]
  linear_combination h

lemma weier_fwd (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z V A B : PowerSeries ℤ) (hZ : Z ≠ 0) (hV0 : V ≠ 0)
    (hV : V = Phi a₁ a₂ a₃ a₄ a₆ (X * Z) V)
    (hA : A * Z ^ 2 * V = 1) (hB : B * Z ^ 3 * V = -1) :
    WeierstrassRel a₁ a₂ a₃ a₄ a₆ A B := by
  unfold WeierstrassRel
  apply mul_right_cancel₀ (b := Z ^ 6 * V ^ 3) (mul_ne_zero (pow_ne_zero 6 hZ) (pow_ne_zero 3 hV0))
  unfold Phi at hV
  linear_combination (V * (B * Z ^ 3 * V - 1) + C a₁ * (X * Z) * V + C a₃ * (X * Z) ^ 3 * V ^ 2) * hB
    + (C a₁ * (X * Z) * V * (B * Z ^ 3 * V) - ((A * Z ^ 2 * V) ^ 2 + A * Z ^ 2 * V + 1)
      - C a₂ * (X * Z) ^ 2 * V * (A * Z ^ 2 * V + 1) - C a₄ * (X * Z) ^ 4 * V ^ 2) * hA + hV

lemma weier_rev (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z V A B : PowerSeries ℤ)
    (hW : WeierstrassRel a₁ a₂ a₃ a₄ a₆ A B)
    (hA : A * Z ^ 2 * V = 1) (hB : B * Z ^ 3 * V = -1) :
    V = Phi a₁ a₂ a₃ a₄ a₆ (X * Z) V := by
  unfold WeierstrassRel at hW
  unfold Phi
  linear_combination (Z ^ 6 * V ^ 3) * hW
    - (V * (B * Z ^ 3 * V - 1) + C a₁ * (X * Z) * V + C a₃ * (X * Z) ^ 3 * V ^ 2) * hB
    - (C a₁ * (X * Z) * V * (B * Z ^ 3 * V) - ((A * Z ^ 2 * V) ^ 2 + A * Z ^ 2 * V + 1)
      - C a₂ * (X * Z) ^ 2 * V * (A * Z ^ 2 * V + 1) - C a₄ * (X * Z) ^ 4 * V ^ 2) * hA

lemma pull (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z V A B F : PowerSeries ℤ) (hZ : Z ≠ 0) (hV0 : V ≠ 0)
    (hG : Gf a₁ a₂ a₃ a₄ a₆ (X * Z) V ≠ 0)
    (hV : V = Phi a₁ a₂ a₃ a₄ a₆ (X * Z) V)
    (hA : A * Z ^ 2 * V = 1) (hB : B * Z ^ 3 * V = -1)
    (hF : F * Gf a₁ a₂ a₃ a₄ a₆ (X * Z) V = Z + X * derivative ℤ Z) :
    PullbackDiffRel a₁ a₃ A B F := by
  have e5 := deriv_rel a₁ a₂ a₃ a₄ a₆ Z V hV
  have e3 := congrArg (derivative ℤ) hA
  simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at e3
  unfold PullbackDiffRel
  apply mul_right_cancel₀ (b := (Z ^ 2 * V) ^ 2 * Z * Gf a₁ a₂ a₃ a₄ a₆ (X * Z) V)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hZ) hV0)) hZ) hG)
  generalize hGd : Gf a₁ a₂ a₃ a₄ a₆ (X * Z) V = G at *
  generalize hHd : Hf a₁ a₂ a₃ a₄ a₆ (X * Z) V = H at *
  unfold Gf at hGd
  unfold Hf at hHd
  linear_combination
    (X * (Z ^ 2 * V) * Z * G) * e3
    + (-X * Z * G * (2 * Z * derivative ℤ Z * V + Z ^ 2 * derivative ℤ V)
      - 2 * (Z ^ 2 * V) * Z * G
      - (Z + X * derivative ℤ Z) * (Z ^ 2 * V) * C a₁ * X * Z) * hA
    - ((2 * B + C a₁ * X * A + C a₃ * X ^ 3) * (Z ^ 2 * V) ^ 2 * Z) * hF
    - (2 * (Z + X * derivative ℤ Z) * (Z ^ 2 * V)) * hB
    - (Z ^ 2 * (X * Z)) * e5
    + (2 * Z ^ 2 * (Z + X * derivative ℤ Z) * V) * hGd
    + (Z ^ 2 * (Z + X * derivative ℤ Z) * (X * Z)) * hHd

end OMA.P_mo_507425

open OMA.P_mo_507425 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_507425.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a₁ a₂ a₃ a₄ a₆
    obtain ⟨U, hU⟩ := fix_exists (Phi a₁ a₂ a₃ a₄ a₆ X)
      (fun n V W h => phi_dvd a₁ a₂ a₃ a₄ a₆ X dvd_rfl n V W h)
    have hU0 : constantCoeff U = 1 := by rw [← hU]; simp [Phi]
    have hUe : U = 1 + C a₁ * X * U + C a₂ * X ^ 2 * U + C a₃ * X ^ 3 * U ^ 2 +
        C a₄ * X ^ 4 * U ^ 2 + C a₆ * X ^ 6 * U ^ 3 := hU.symm
    refine ⟨U, hU0, hUe, ?_, ?_⟩
    · intro U' _ hU'
      exact fix_unique (Phi a₁ a₂ a₃ a₄ a₆ X)
        (fun n V W h => phi_dvd a₁ a₂ a₃ a₄ a₆ X dvd_rfl n V W h) U' U hU'.symm hU
    · obtain ⟨A, hA⟩ := inv_ex U (by rw [hU0]; exact isUnit_one)
      have hV : U = Phi a₁ a₂ a₃ a₄ a₆ (X * 1) U := by rw [mul_one]; exact hU.symm
      have hG0 : constantCoeff (Gf a₁ a₂ a₃ a₄ a₆ (X * 1) U) = 1 := by simp [Gf]
      obtain ⟨Gi, hGi⟩ := inv_ex _ (by rw [hG0]; exact isUnit_one)
      have hU00 : U ≠ 0 := fun h => by simp [h] at hU0
      have hGn : Gf a₁ a₂ a₃ a₄ a₆ (X * 1) U ≠ 0 := fun h => by rw [h] at hG0; simp at hG0
      have hA' : A * 1 ^ 2 * U = 1 := by linear_combination hA
      have hB' : (-A) * 1 ^ 3 * U = -1 := by linear_combination -hA
      have hF : ((1 + X * derivative ℤ 1) * Gi) * Gf a₁ a₂ a₃ a₄ a₆ (X * 1) U =
          1 + X * derivative ℤ 1 := by
        linear_combination (1 + X * derivative ℤ 1) * hGi
      have hGi0 : constantCoeff Gi = 1 := by
        have := congrArg constantCoeff hGi
        rw [map_mul, map_one, hG0, one_mul] at this
        exact this
      refine ⟨A, -A, (1 + X * derivative ℤ 1) * Gi, by linear_combination hA, rfl, ?_,
        weier_fwd a₁ a₂ a₃ a₄ a₆ 1 U A (-A) one_ne_zero hU00 hV hA' hB',
        pull a₁ a₂ a₃ a₄ a₆ 1 U A (-A) _ one_ne_zero hU00 hGn hV hA' hB' hF⟩
      simp [hGi0]
  · intro a₁ a₂ a₃ a₄ a₆ Z hZ0
    obtain ⟨V, hV'⟩ := fix_exists (Phi a₁ a₂ a₃ a₄ a₆ (X * Z))
      (fun n V W h => phi_dvd a₁ a₂ a₃ a₄ a₆ _ (dvd_mul_right X Z) n V W h)
    have hV := hV'.symm
    have hV0 : constantCoeff V = 1 := by rw [← hV']; simp [Phi]
    have hZ2 : constantCoeff Z ^ 2 = 1 := by rcases hZ0 with h | h <;> rw [h] <;> norm_num
    obtain ⟨Zi, hZi⟩ := inv_ex Z (by rcases hZ0 with h | h <;> rw [h] <;> simp)
    have hZi0 : constantCoeff Zi = constantCoeff Z := by
      have := congrArg constantCoeff hZi
      simp at this
      rcases hZ0 with h | h <;> rw [h] at this ⊢ <;> linarith
    obtain ⟨A, hA⟩ := inv_ex (Z ^ 2 * V) (by simp [hV0, hZ2])
    have hG0 : constantCoeff (Gf a₁ a₂ a₃ a₄ a₆ (X * Z) V) = 1 := by simp [Gf]
    obtain ⟨Gi, hGi⟩ := inv_ex _ (by rw [hG0]; exact isUnit_one)
    have hGi0 : constantCoeff Gi = 1 := by
      have := congrArg constantCoeff hGi
      rw [map_mul, map_one, hG0, one_mul] at this
      exact this
    have hZn : Z ≠ 0 := fun h => by simp [h] at hZ2
    have hVn : V ≠ 0 := fun h => by simp [h] at hV0
    have hGn : Gf a₁ a₂ a₃ a₄ a₆ (X * Z) V ≠ 0 := fun h => by rw [h] at hG0; simp at hG0
    have hA' : A * Z ^ 2 * V = 1 := by linear_combination hA
    have hB' : (-(A * Zi)) * Z ^ 3 * V = -1 := by linear_combination (-(Z * Zi)) * hA - hZi
    have hF : ((Z + X * derivative ℤ Z) * Gi) * Gf a₁ a₂ a₃ a₄ a₆ (X * Z) V =
        Z + X * derivative ℤ Z := by
      linear_combination (Z + X * derivative ℤ Z) * hGi
    have hA0 : constantCoeff A = 1 := by
      have := congrArg constantCoeff hA
      simpa [hZ2, hV0] using this
    refine ⟨A, -(A * Zi), (Z + X * derivative ℤ Z) * Gi, hA0, ?_, ?_,
      weier_fwd a₁ a₂ a₃ a₄ a₆ Z V A _ hZn hVn hV hA' hB',
      pull a₁ a₂ a₃ a₄ a₆ Z V A _ _ hZn hVn hGn hV hA' hB' hF, ?_⟩
    · simp [hA0, hZi0]
    · simp [hGi0]
    · linear_combination (-A) * hZi
  · intro a₁ a₂ a₃ a₄ a₆ A B F hW hP hA0 hB0
    unfold WeierstrassRel at hW
    unfold PullbackDiffRel at hP
    rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm] at hP
    have hW0 := congrArg constantCoeff hW
    have hP0 := congrArg constantCoeff hP
    simp at hW0 hP0
    have hcy : constantCoeff F * constantCoeff B = - constantCoeff A := by
      linear_combination -hP0 / 2
    intro c
    have hc : c * constantCoeff B = - constantCoeff A := hcy
    have hy2 : constantCoeff B ^ 2 ≠ 0 := pow_ne_zero 2 hB0
    have h2 : c ^ 2 * constantCoeff A = 1 := by
      have : (c ^ 2 * constantCoeff A - 1) * constantCoeff B ^ 2 = 0 := by
        linear_combination (constantCoeff A * (c * constantCoeff B - constantCoeff A)) * hc - hW0
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hy2
    have h3 : c ^ 3 * constantCoeff B = -1 := by
      have : (c ^ 3 * constantCoeff B + 1) * constantCoeff B ^ 2 = 0 := by
        linear_combination ((c * constantCoeff B) ^ 2 - c * constantCoeff B * constantCoeff A +
          constantCoeff A ^ 2) * hc + hW0
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hy2
    refine ⟨fun h => ?_, h2, h3, ?_⟩
    · rw [h] at h2; simp at h2
    · rintro ⟨Xz, hXz⟩ ⟨m, hm⟩
      have h0 := congrArg (coeff 0) hXz
      rw [coeff_map] at h0
      simp at h0
      have hint : m * (m * constantCoeff Xz) = 1 := by
        have : ((m * (m * constantCoeff Xz) : ℤ) : ℚ) = 1 := by
          push_cast
          rw [hm, h0]
          linear_combination h2
        exact_mod_cast this
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hint with h | h
      · left; rw [← hm, h]; simp
      · right; rw [← hm, h]; simp
  · intro a₁ a₂ a₃ a₄ a₆ A B hW hA0 hB0
    obtain ⟨Ai, hAi⟩ := inv_ex A (by rw [hA0]; exact isUnit_one)
    obtain ⟨Bi, hBi⟩ := inv_ex B (by rw [hB0]; exact isUnit_one.neg)
    have hAi0 : constantCoeff Ai = 1 := by
      have := congrArg constantCoeff hAi
      simpa [hA0] using this
    have hBi0 : constantCoeff Bi = -1 := by
      have := congrArg constantCoeff hBi
      simp [hB0] at this
      linarith
    have hA' : A * (-(A * Bi)) ^ 2 * (B ^ 2 * Ai ^ 3) = 1 := by
      linear_combination ((A * Ai) ^ 2 + A * Ai + 1) * (B * Bi) ^ 2 * hAi + (B * Bi + 1) * hBi
    have hB' : B * (-(A * Bi)) ^ 3 * (B ^ 2 * Ai ^ 3) = -1 := by
      linear_combination (-(((A * Ai) ^ 2 + A * Ai + 1) * (B * Bi) ^ 3)) * hAi
        - ((B * Bi) ^ 2 + B * Bi + 1) * hBi
    have hV := weier_rev a₁ a₂ a₃ a₄ a₆ _ _ A B hW hA' hB'
    have hZ0 : constantCoeff (-(A * Bi)) = 1 := by simp [hA0, hBi0]
    have hV0 : constantCoeff (B ^ 2 * Ai ^ 3) = 1 := by simp [hB0, hAi0]
    have hG0 : constantCoeff (Gf a₁ a₂ a₃ a₄ a₆ (X * (-(A * Bi))) (B ^ 2 * Ai ^ 3)) = 1 := by
      simp [Gf]
    obtain ⟨Gi, hGi⟩ := inv_ex _ (by rw [hG0]; exact isUnit_one)
    have hGi0 : constantCoeff Gi = 1 := by
      have := congrArg constantCoeff hGi
      rw [map_mul, map_one, hG0, one_mul] at this
      exact this
    have hZn : -(A * Bi) ≠ 0 := fun h => by rw [h] at hZ0; simp at hZ0
    have hVn : B ^ 2 * Ai ^ 3 ≠ 0 := fun h => by rw [h] at hV0; simp at hV0
    have hGn : Gf a₁ a₂ a₃ a₄ a₆ (X * (-(A * Bi))) (B ^ 2 * Ai ^ 3) ≠ 0 := fun h => by
      rw [h] at hG0; simp at hG0
    have hF : ((-(A * Bi) + X * derivative ℤ (-(A * Bi))) * Gi) *
        Gf a₁ a₂ a₃ a₄ a₆ (X * (-(A * Bi))) (B ^ 2 * Ai ^ 3) =
        -(A * Bi) + X * derivative ℤ (-(A * Bi)) := by
      linear_combination (-(A * Bi) + X * derivative ℤ (-(A * Bi))) * hGi
    refine ⟨-(A * Bi), (-(A * Bi) + X * derivative ℤ (-(A * Bi))) * Gi, hZ0, ?_, ?_,
      pull a₁ a₂ a₃ a₄ a₆ _ _ A B _ hZn hVn hGn hV hA' hB' hF⟩
    · simp [hA0, hBi0, hGi0]
    · linear_combination (-A) * hBi
  · intro A B hW hP hA0 hB0
    unfold WeierstrassRel at hW
    unfold PullbackDiffRel at hP
    rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm] at hP
    have hd : constantCoeff (derivative ℚ A) = coeff 1 A := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]; simp
    have h1 := congrArg (coeff 1) hW
    have h2 := congrArg (coeff 1) hP
    simp [pow_succ, coeff_one_mul, hd, hA0, hB0] at h1 h2
    have hx : coeff 1 A = -1 := by linarith
    have hy : coeff 1 B = 3 / 2 := by linarith
    refine ⟨hx, hy, ?_⟩
    rintro ⟨Yz, hYz⟩
    have h3 := congrArg (coeff 1) hYz
    rw [coeff_map, hy] at h3
    simp at h3
    have h4 : ((2 * coeff 1 Yz : ℤ) : ℚ) = 3 := by push_cast; linear_combination 2 * h3
    have h5 : 2 * coeff 1 Yz = 3 := by exact_mod_cast h4
    omega
