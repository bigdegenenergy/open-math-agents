import OMAStatements.S_mo_532

open OMA.S_mo_532
open scoped BigOperators

namespace OMA.P_mo_532

variable {N M A I : Type*}
  [Ring N] [StarRing N] [Algebra ℝ N]
  [Ring M] [StarRing M] [Algebra ℝ M]
  [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] [Fintype I]
  (T : JonesTower N M A) (B : RightBasis T I)

lemma gram_eq (i j k l : I) : gram T B (i,j) (k,l) =
    T.expect (star (B.b j) * T.incl (T.expect (star (B.b i) * B.b k)) * B.b l) := by
  unfold gram induced
  simp only [star_smul, star_trivial, star_mul, ← map_star, T.e_selfAdjoint,
    smul_mul_assoc, mul_smul_comm, smul_smul, LinearMap.map_smul]
  rw [show (T.up (star (B.b j)) * (T.e * T.up (star (B.b i)))) *
      (T.up (B.b k) * T.e * T.up (B.b l)) =
      T.up (star (B.b j)) *
        (T.e * T.up (star (B.b i) * B.b k) * T.e) * T.up (B.b l) by
    simp only [map_mul]; noncomm_ring]
  rw [T.compress, ← mul_assoc, ← map_mul, T.markov, LinearMap.map_smul, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero (ne_of_gt T.d_pos) (ne_of_gt T.d_pos)), one_smul]

lemma coeff (j : I) (x : M) (h : ∀ k, k ≠ j →
    T.expect (star (B.b k) * x) = 0) :
    x = B.b j * T.incl (T.expect (star (B.b j) * x)) := by
  classical
  calc
    x = ∑ k, B.b k * T.incl (T.expect (star (B.b k) * x)) := B.reconstruct x
    _ = B.b j * T.incl (T.expect (star (B.b j) * x)) := by
      apply Finset.sum_eq_single j
      · intro k hk hkj
        rw [h k hkj, map_zero, mul_zero]
      · simp

lemma vector_support (j : I) : B.b j = B.b j * T.incl (support T B j) :=
  coeff T B j (B.b j) (fun k h => B.orthogonal k j h)

lemma canonical (h : InducedOrthogonal T B) (i j : I) :
    T.incl (support T B i) * B.b j = B.b j * T.incl (gram T B (i,j) (i,j)) := by
  rw [gram_eq, mul_assoc]
  apply coeff T B
  intro k hk
  have hh := h (i,k) (i,j) (fun he => hk (congrArg Prod.snd he))
  rw [gram_eq] at hh
  simpa only [support, mul_assoc] using hh

lemma pres_orth (h : PreservesSummands T B) : InducedOrthogonal T B := by
  rintro ⟨i,j⟩ ⟨k,l⟩ hn
  rw [gram_eq]
  by_cases hik : i = k
  · subst k
    have hjl : j ≠ l := fun e => hn (by subst l; rfl)
    obtain ⟨n, hn⟩ := h i l
    rw [← show support T B i = T.expect (star (B.b i) * B.b i) from rfl,
      mul_assoc, hn, ← mul_assoc, T.expect_right, B.orthogonal j l hjl, zero_mul]
  · rw [B.orthogonal i k hik, map_zero, mul_zero, zero_mul, map_zero]

lemma diag_proj (h : InducedOrthogonal T B) (i j : I) :
    IsProjection (gram T B (i,j) (i,j)) := by
  let p := support T B i
  let b := B.b j
  let n := gram T B (i,j) (i,j)
  have hp : IsProjection p := B.projections i
  have hn : n = T.expect (star b * T.incl p * b) := gram_eq T B i j i j
  have hc : T.incl p * b = b * T.incl n := canonical T B h i j
  have hmul : T.incl p * T.incl p = T.incl p := by rw [← map_mul, hp.2]
  have hpn : support T B j * n = n := by
    conv_rhs => rw [hn, mul_assoc, hc, ← mul_assoc, T.expect_right]
    rfl
  have hnn : b * T.incl (n*n) = b * T.incl n := by
    rw [map_mul, ← mul_assoc, ← hc, mul_assoc, ← hc, ← mul_assoc, hmul, hc]
  constructor
  · change star n = n
    rw [hn, ← T.expect_star]
    simp only [star_mul, star_star, ← map_star, hp.1, mul_assoc]
  · have he := congrArg (fun x => T.expect (star b * x)) hnn
    change T.expect (star b * (b * T.incl (n*n))) =
      T.expect (star b * (b * T.incl n)) at he
    simp only [← mul_assoc, T.expect_right] at he
    change support T B j * n * n = support T B j * n at he
    rw [hpn] at he
    exact he

end OMA.P_mo_532

open OMA.P_mo_532

theorem OMA.solution : type_of% @OMA.S_mo_532.main := by
  unfold Claim
  intro N M A I _ _ _ _ _ _ _ _ _ _ _ T B
  refine ⟨gram_eq T B, ⟨?_, pres_orth T B⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro h i j
    exact ⟨_, canonical T B h i j⟩
  · intro h i j
    exact ⟨_, canonical T B h.1 i j⟩
  · intro h
    exact ⟨pres_orth T B h, fun ⟨i,j⟩ => diag_proj T B (pres_orth T B h) i j⟩
  · intro h i j
    constructor
    · intro hn hz
      apply hn
      rw [gram_eq, ← show support T B i = T.expect (star (B.b i) * B.b i) from rfl,
        mul_assoc, hz, mul_zero, map_zero]
    · intro hz hn
      apply hz
      rw [canonical T B h i j, hn, map_zero, mul_zero]
  · intro h j
    have hc := canonical T B h.1 j j
    rw [h.2 (j,j), map_one, mul_one] at hc
    have he := h.2 (j,j)
    rw [gram_eq, ← show support T B j = T.expect (star (B.b j) * B.b j) from rfl,
      mul_assoc, hc] at he
    exact he
  · intro h
    have hp : PreservesSummands T B := by
      intro i j
      exact ⟨1, by rw [h i, map_one, one_mul, mul_one]⟩
    refine ⟨pres_orth T B hp, ?_⟩
    rintro ⟨i,j⟩
    rw [gram_eq, ← show support T B i = T.expect (star (B.b i) * B.b i) from rfl,
      h i, map_one, mul_one]
    exact h j
