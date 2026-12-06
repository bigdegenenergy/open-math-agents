import OMAStatements.S_mo_416120

open OMA.S_mo_416120

namespace OMA.P_mo_416120

lemma key {E : Type*} [Add E] (F G : E → E → ℝ)
    (hF1 : ∀ x x' y, F (x + x') y = F x y + F x' y)
    (hF2 : ∀ x y y', F x (y + y') = F x y + F x y')
    (hG1 : ∀ x x' y, G (x + x') y = G x y + G x' y)
    (hG2 : ∀ x y y', G x (y + y') = G x y + G x y')
    (h : ∀ x y, F x y * G x y = 0) :
    (∀ x y, F x y = 0) ∨ (∀ x y, G x y = 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩⟩ := hc
  have h1 : G a b = 0 := by
    rcases mul_eq_zero.1 (h a b) with h' | h'
    · exact absurd h' hab
    · exact h'
  have h2 : F c d = 0 := by
    rcases mul_eq_zero.1 (h c d) with h' | h'
    · exact h'
    · exact absurd h' hcd
  have h3 : G a d = 0 := by
    have e1 := h a (b + d)
    have e2 := h a d
    rw [hF2, hG2, h1] at e1
    have : F a b * G a d = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hab
    · exact h'
  have h4 : F a d = 0 := by
    have e1 := h (a + c) d
    rw [hF1, hG1, h2, h3] at e1
    have : F a d * G c d = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hcd
  have h5 : G c b = 0 := by
    have e1 := h (a + c) b
    have e2 := h c b
    rw [hF1, hG1, h1] at e1
    have : F a b * G c b = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hab
    · exact h'
  have h6 : F c b = 0 := by
    have e1 := h c (b + d)
    rw [hF2, hG2, h2, h5] at e1
    have : F c b * G c d = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hcd
  have e := h (a + c) (b + d)
  rw [hF1, hF2, hF2, hG1, hG2, hG2, h1, h2, h3, h4, h5, h6] at e
  have : F a b * G c d = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h' | h'
  · exact hab h'
  · exact hcd h'

lemma lin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (I : E →ₗ[ℝ] E) (c : ℂ)
    (hc : ∀ x, I (Complex.I • x) = c • I x) (z : ℂ) (x : E) :
    I (z • x) = ((z.re : ℂ) + (z.im : ℂ) * c) • I x := by
  have hz : z • x = (z.re : ℝ) • x + (z.im : ℝ) • (Complex.I • x) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
      ← add_smul]
    congr 1
    apply Complex.ext <;> simp
  rw [hz, map_add, map_smul, map_smul, hc, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
  rfl

end OMA.P_mo_416120

theorem OMA.solution : type_of% @OMA.S_mo_416120.main := by
  intro E _ _ I _hbij hnorm h
  have hnormsq : ∀ x : E, (inner ℂ x x : ℂ).re = ‖x‖ ^ 2 := by
    intro x
    exact inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hre : ∀ x y, (inner ℂ (I x) (I y) : ℂ).re = (inner ℂ x y : ℂ).re := by
    intro x y
    have a := re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
      (𝕜 := ℂ) (I x) (I y)
    have b := re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
      (𝕜 := ℂ) x y
    rw [← map_add, hnorm, hnorm, hnorm] at a
    simp only [RCLike.re_to_complex] at a b
    rw [a, b]
  have hsq : ∀ x y, ((inner ℂ (I x) ((Complex.I : ℂ) • I y) : ℂ).re) ^ 2
      = ((inner ℂ x ((Complex.I : ℂ) • y) : ℂ).re) ^ 2 := by
    intro x y
    have := h x y
    simp only [hnormsq, hnorm, hre] at this
    linarith
  have hk := OMA.P_mo_416120.key
    (fun x y => (inner ℂ (I x) ((Complex.I : ℂ) • I y) : ℂ).re
      - (inner ℂ x ((Complex.I : ℂ) • y) : ℂ).re)
    (fun x y => (inner ℂ (I x) ((Complex.I : ℂ) • I y) : ℂ).re
      + (inner ℂ x ((Complex.I : ℂ) • y) : ℂ).re)
    (by intro x x' y; simp only [map_add, smul_add, inner_add_left, inner_add_right, Complex.add_re]; ring)
    (by intro x y y'; simp only [map_add, smul_add, inner_add_left, inner_add_right, Complex.add_re]; ring)
    (by intro x x' y; simp only [map_add, smul_add, inner_add_left, inner_add_right, Complex.add_re]; ring)
    (by intro x y y'; simp only [map_add, smul_add, inner_add_left, inner_add_right, Complex.add_re]; ring)
    (by intro x y; have := hsq x y; try beta_reduce; linear_combination this)
  have hix : ∀ x : E, ‖Complex.I • x‖ = ‖x‖ := by
    intro x; rw [norm_smul, Complex.norm_I, one_mul]
  rcases hk with hF | hG
  · left
    have hc : ∀ x, I (Complex.I • x) = Complex.I • I x := by
      intro x
      have e := hF (Complex.I • x) x
      try beta_reduce at e
      have e2 : (inner ℂ (Complex.I • x) (Complex.I • x) : ℂ).re = ‖x‖ ^ 2 := by
        rw [hnormsq, hix]
      have hv : ‖I (Complex.I • x) - Complex.I • I x‖ ^ 2 = 0 := by
        rw [@norm_sub_sq ℂ, hnorm, hix, hix, hnorm, RCLike.re_to_complex]
        linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hv))
    intro z x
    rw [OMA.P_mo_416120.lin I _ hc z x]
    congr 1
    apply Complex.ext <;> simp
  · right
    have hc : ∀ x, I (Complex.I • x) = (-Complex.I) • I x := by
      intro x
      have e := hG (Complex.I • x) x
      try beta_reduce at e
      have e2 : (inner ℂ (Complex.I • x) (Complex.I • x) : ℂ).re = ‖x‖ ^ 2 := by
        rw [hnormsq, hix]
      have hv : ‖I (Complex.I • x) - (-Complex.I) • I x‖ ^ 2 = 0 := by
        rw [@norm_sub_sq ℂ, hnorm, hix, neg_smul, norm_neg, hix, hnorm, RCLike.re_to_complex,
          inner_neg_right, Complex.neg_re]
        linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hv))
    intro z x
    rw [OMA.P_mo_416120.lin I _ hc z x]
    congr 1
    apply Complex.ext <;> simp
