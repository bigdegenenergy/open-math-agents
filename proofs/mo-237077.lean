import OMAStatements.S_mo_237077

open OMA.S_mo_237077
open scoped ContDiff

namespace OMA.P_mo_237077

abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℝ
abbrev a (g : G) := g 0 0
abbrev b (g : G) := g 0 1

lemma nz (g : G) : a g ^ 2 + b g ^ 2 ≠ 0 := by
  intro h
  have ha : a g = 0 := by nlinarith
  have hb : b g = 0 := by nlinarith
  have hh := g.det_coe
  rw [Matrix.det_fin_two] at hh
  change a g * g 1 1 - b g * g 1 0 = 1 at hh
  simp [ha, hb] at hh

lemma rowH (g : G) (t : ℝ) :
    a (g * expH t) = a g * Real.exp t ∧
    b (g * expH t) = b g * Real.exp (-t) := by
  constructor <;> change (↑(g * expH t) : Matrix (Fin 2) (Fin 2) ℝ) _ _ = _
  all_goals rw [Matrix.SpecialLinearGroup.coe_mul]
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, expH, a, b]

lemma rowE (g : G) (t : ℝ) :
    a (g * expE t) = a g ∧ b (g * expE t) = b g + a g * t := by
  constructor <;> change (↑(g * expE t) : Matrix (Fin 2) (Fin 2) ℝ) _ _ = _
  all_goals rw [Matrix.SpecialLinearGroup.coe_mul]
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, expE, a, b, add_comm]

lemma rowF (g : G) (t : ℝ) :
    a (g * expF t) = a g + b g * t ∧ b (g * expF t) = b g := by
  constructor <;> change (↑(g * expF t) : Matrix (Fin 2) (Fin 2) ℝ) _ _ = _
  all_goals rw [Matrix.SpecialLinearGroup.coe_mul]
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, expF, a, b]

def data (c : ℝ → G) (g : G) (u v : ℝ) : Prop :=
  a (g * c 0) = a g ∧ b (g * c 0) = b g ∧
  HasDerivAt (fun t => a (g * c t)) u 0 ∧ HasDerivAt (fun t => b (g * c t)) v 0

lemma dataH (g : G) : data expH g (a g) (-b g) := by
  refine ⟨by simp [(rowH g 0).1], by simp [(rowH g 0).2], ?_, ?_⟩
  · simp only [(rowH g _).1]
    simpa using (Real.hasDerivAt_exp 0).const_mul (a g)
  · simp only [(rowH g _).2]
    simpa using (((hasDerivAt_id (0 : ℝ)).neg).exp).const_mul (b g)

lemma dataE (g : G) : data expE g 0 (a g) := by
  refine ⟨by simp [(rowE g 0).1], by simp [(rowE g 0).2], ?_, ?_⟩
  · simp only [(rowE g _).1]
    exact hasDerivAt_const _ _ 
  · simp only [(rowE g _).2]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (a g)).const_add (b g)

lemma dataF (g : G) : data expF g (b g) 0 := by
  refine ⟨by simp [(rowF g 0).1], by simp [(rowF g 0).2], ?_, ?_⟩
  · simp only [(rowF g _).1]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (b g)).const_add (a g)
  · simp only [(rowF g _).2]
    exact hasDerivAt_const _ _

lemma derivs (c : ℝ → G) (g : G) (u v : ℝ) (h : data c g u v) :
    lie c (fun k => (a k ^ 2 + b k ^ 2)⁻¹) g =
      -(2 * a g * u + 2 * b g * v) / (a g ^ 2 + b g ^ 2)^2 ∧
    lie c (fun k => -(2 * a k ^ 2 - 2 * b k ^ 2) / (a k ^ 2 + b k ^ 2)^2) g =
      ((-(4 * a g * u - 4 * b g * v)) * (a g ^ 2 + b g ^ 2)^2 -
      (-(2 * a g ^ 2 - 2 * b g ^ 2)) * (2 * (a g ^ 2 + b g ^ 2) * (2 * a g * u + 2 * b g * v))) /
      ((a g ^ 2 + b g ^ 2)^2)^2 ∧
    lie c (fun k => -(2 * (a k * b k)) / (a k ^ 2 + b k ^ 2)^2) g =
      (-(2 * (u * b g + a g * v)) * (a g ^ 2 + b g ^ 2)^2 -
      (-(2 * a g * b g)) * (2 * (a g ^ 2 + b g ^ 2) * (2 * a g * u + 2 * b g * v))) /
      ((a g ^ 2 + b g ^ 2)^2)^2 ∧
    lie c (fun k => a k * b k) g = u * b g + a g * v ∧
    lie c (fun k => a k ^ 2) g = 2 * a g * u ∧
    lie c (fun k => b k ^ 2) g = 2 * b g * v := by
  rcases h with ⟨ha, hb, hA, hB⟩
  have hs := (hA.pow 2).add (hB.pow 2)
  have hn : a (g * c 0) ^ 2 + b (g * c 0) ^ 2 ≠ 0 := nz _
  have hs2 := hs.pow 2
  have hi := hs.inv hn
  have hh := (((hA.pow 2).const_mul 2).sub ((hB.pow 2).const_mul 2)).neg
  have he := ((hA.mul hB).const_mul 2).neg
  have dh := (hh.div hs2 (pow_ne_zero 2 hn)).deriv
  have de := (he.div hs2 (pow_ne_zero 2 hn)).deriv
  have dp := (hA.mul hB).deriv
  have da := (hA.pow 2).deriv
  have db := (hB.pow 2).deriv
  have di := hi.deriv
  simp only [ha,hb] at dh de dp da db di
  unfold lie
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert di using 1 <;> first | rfl | (simp [ha, hb] <;> ring)
  · convert dh using 1 <;> first | rfl | (simp [ha, hb] <;> ring)
  · convert de using 1 <;> first | rfl | (simp [ha, hb] <;> ring)
  · exact dp
  · convert da using 1 <;> first | rfl | norm_num
  · convert db using 1 <;> first | rfl | norm_num

noncomputable def f (g : G) := (a g ^ 2 + b g ^ 2)⁻¹
noncomputable def p (g : G) := a g * b g

lemma fH : lie expH f = fun k => -(2 * a k ^ 2 - 2 * b k ^ 2) / (a k ^ 2 + b k ^ 2)^2 := by
  funext g
  unfold f
  rw [(derivs _ _ _ _ (dataH g)).1]
  ring

lemma fE : lie expE f = fun k => -(2 * (a k * b k)) / (a k ^ 2 + b k ^ 2)^2 := by
  funext g
  unfold f
  rw [(derivs _ _ _ _ (dataE g)).1]
  ring

lemma fF : lie expF f = fun k => -(2 * (a k * b k)) / (a k ^ 2 + b k ^ 2)^2 := by
  funext g
  unfold f
  rw [(derivs _ _ _ _ (dataF g)).1]
  ring

lemma pH : lie expH p = fun _ => 0 := by
  funext g
  unfold p
  rw [(derivs _ _ _ _ (dataH g)).2.2.2.1]
  ring

lemma pE : lie expE p = fun k => a k ^ 2 := by
  funext g
  unfold p
  rw [(derivs _ _ _ _ (dataE g)).2.2.2.1]
  ring

lemma pF : lie expF p = fun k => b k ^ 2 := by
  funext g
  unfold p
  rw [(derivs _ _ _ _ (dataF g)).2.2.2.1]
  ring

end OMA.P_mo_237077

open OMA.P_mo_237077

theorem OMA.solution : type_of% @OMA.S_mo_237077.main := by
  have ha : ContDiff ℝ ∞ (fun m : Fin 2 → Fin 2 → ℝ => m 0 0) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun m : Fin 2 → Fin 2 → ℝ => m 0 1) := by fun_prop
  constructor
  · refine ⟨fun m => (m 0 0 ^ 2 + m 0 1 ^ 2)⁻¹, ?_, ?_, 1, ?_⟩
    · exact ((ha.pow 2).add (hb.pow 2)).contDiffOn.inv (fun _ hm => hm)
    · intro g
      change casimir f g = 0
      unfold casimir
      rw [fH, fE, fF, (derivs _ _ _ _ (dataH g)).2.1,
        (derivs _ _ _ _ (dataE g)).2.2.1, (derivs _ _ _ _ (dataF g)).2.2.1]
      field_simp [nz g]
      <;> ring
    · change laplacian f 1 ≠ 0
      unfold laplacian
      rw [fH, fE, fF, (derivs _ _ _ _ (dataH 1)).2.1,
        (derivs _ _ _ _ (dataE 1)).2.2.1, (derivs _ _ _ _ (dataF 1)).2.2.1]
      norm_num [a, b, Matrix.one_apply]
  · refine ⟨fun m => m 0 0 * m 0 1, ha.mul hb, ?_, expE 1, ?_⟩
    · intro g
      change laplacian p g = 0
      unfold laplacian
      rw [pH, pE, pF, (derivs _ _ _ _ (dataE g)).2.2.2.2.1,
        (derivs _ _ _ _ (dataF g)).2.2.2.2.2]
      simp [lie]
    · change casimir p (expE 1) ≠ 0
      unfold casimir
      rw [pH, pE, pF, (derivs _ _ _ _ (dataE (expE 1))).2.2.2.2.2,
        (derivs _ _ _ _ (dataF (expE 1))).2.2.2.2.1]
      norm_num [lie, a, b, expE]
