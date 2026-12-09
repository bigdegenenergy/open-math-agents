import OMAStatements.S_arxiv_2606_21997
import Mathlib.Topology.Order.IntermediateValue

open OMA.S_arxiv_2606_21997

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_21997.main := by
  let f : ℝ → ℝ := fun x => 2*x + 4*x^3/3
  have mono : ∀ x y : ℝ, 0 ≤ x → x < y → f x < f y := by
    intro x y hx hxy
    have hc : x^3 < y^3 := pow_lt_pow_left₀ hxy hx (by norm_num)
    dsimp [f]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hcont : Continuous f := by
      dsimp [f]
      fun_prop
    have hmem : s ∈ Set.Icc (f 0) (f s) := by
      constructor
      · simpa [f] using hs.le
      · dsimp [f]
        have hc : 0 ≤ s^3 := pow_nonneg hs.le _
        linarith
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc hs.le hcont.continuousOn hmem
    have hap : 0 < a := by
      by_contra hn
      have hz : a = 0 := le_antisymm (le_of_not_gt hn) ha.1
      subst a
      simp [f] at he
      linarith
    refine ⟨a, ⟨hap, he⟩, ?_⟩
    intro b hb
    change 0 < b ∧ f b = s at hb
    rcases lt_trichotomy b a with h | h | h
    · have hlt := mono b a hb.1.le h
      exact (by linarith [hb.2] : False).elim
    · exact h
    · have hlt := mono a b hap.le h
      exact (by linarith [hb.2] : False).elim
  · intro s a u hs ha he hu
    have hp : 0 < 1 + (u^2 + 2*a*u + 3*a^2)/3 := by
      have hmul := mul_nonneg ha.le hu
      nlinarith [sq_nonneg u, sq_nonneg a]
    have hid : a*(s-a-a^3/3) - u*(s-u-u^3/3) =
        (u-a)^2 * (1 + (u^2+2*a*u+3*a^2)/3) := by
      rw [← he]
      ring
    constructor
    · have hn := mul_nonneg (sq_nonneg (u-a)) hp.le
      linarith
    · intro heq
      have hz : (u-a)^2 * (1 + (u^2+2*a*u+3*a^2)/3) = 0 := by
        linarith
      rcases mul_eq_zero.mp hz with h | h
      · have hh : u-a = 0 := by
          rw [pow_two] at h
          exact (mul_eq_zero.mp h).elim id id
        linarith
      · linarith
  · intro M
    let B : ℝ := 2 + 2 * max M 0
    have hB : 2 ≤ B := by dsimp [B]; linarith [le_max_right M (0:ℝ)]
    have hBM : 2*M ≤ B := by dsimp [B]; linarith [le_max_left M (0:ℝ)]
    refine ⟨f B, ?_⟩
    intro s a hs ha he
    have hab : B ≤ a := by
      by_contra hn
      have hlt := mono a B ha.le (lt_of_not_ge hn)
      change f a = s at he
      linarith
    have hsq : a ≤ a^2 := by
      have hp := mul_nonneg ha.le (show 0 ≤ a-1 by linarith)
      nlinarith
    have hpos : 0 ≤ 1 / (2 * (1 + a^2)) := by positivity
    linarith
