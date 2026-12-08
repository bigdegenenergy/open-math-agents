import OMAStatements.S_mo_233773

open OMA.S_mo_233773
open Filter Function Topology

namespace OMA.P_mo_233773

lemma weighted {I : Type} [Fintype I] (p x : I → ℝ) (h : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (C : ℝ) (hx : ∀ i, |x i| ≤ C) :
    |∑ i, p i * x i| ≤ C := by
  calc
    _ ≤ ∑ i, |p i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, p i * |x i| := by simp_rw [abs_mul, abs_of_nonneg (h _)]
    _ ≤ ∑ i, p i * C := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (h i)
    _ = C := by rw [← Finset.sum_mul, hs, one_mul]

variable {S A : Type} [Fintype S] [Fintype A]
variable (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)

lemma contract (hp : ∀ s a t, 0 ≤ P s a t) (hs : ∀ s a, ∑ t, P s a t = 1)
    (hg : 0 ≤ γ) (hlt : γ < 1)
    (pi : S → A → ℝ) (hpi : IsPol pi) :
    ContractingWith ⟨γ, hg⟩ (step P r γ pi) := by
  refine ⟨hlt, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (step P r γ pi x) (step P r γ pi y) ≤ γ * dist x y
  apply (dist_pi_le_iff (mul_nonneg hg dist_nonneg)).2
  intro s
  rw [Real.dist_eq]
  have he : step P r γ pi x s - step P r γ pi y s =
      ∑ a, pi s a * (γ * ∑ t, P s a t * (x t - y t)) := by
    simp only [step, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [mul_sub]
  rw [he]
  apply weighted (pi s) _ (hpi s).1 (hpi s).2
  intro a
  rw [abs_mul, abs_of_nonneg hg]
  apply mul_le_mul_of_nonneg_left _ hg
  apply weighted (P s a) _ (hp s a) (hs s a)
  intro t
  rw [← Real.dist_eq]
  exact (dist_pi_le_iff dist_nonneg).1 le_rfl t

lemma convergence (hp : ∀ s a t, 0 ≤ P s a t) (hs : ∀ s a, ∑ t, P s a t = 1)
    (hg : 0 ≤ γ) (hlt : γ < 1)
    (pi : S → A → ℝ) (hpi : IsPol pi) (w : S → ℝ) :
    Tendsto (fun n : ℕ => (step P r γ pi)^[n] w) atTop (𝓝 (Val P r γ pi)) := by
  have hc := contract P r γ hp hs hg hlt pi hpi
  have he : Val P r γ pi = ContractingWith.fixedPoint (step P r γ pi) hc := by
    funext s
    exact ((continuous_apply s).continuousAt.tendsto.comp
      (hc.tendsto_iterate_fixedPoint (fun _ => 0))).limUnder_eq
  rw [he]
  exact hc.tendsto_iterate_fixedPoint w

lemma fixed (hp : ∀ s a t, 0 ≤ P s a t) (hs : ∀ s a, ∑ t, P s a t = 1)
    (hg : 0 ≤ γ) (hlt : γ < 1)
    (pi : S → A → ℝ) (hpi : IsPol pi) :
    step P r γ pi (Val P r γ pi) = Val P r γ pi := by
  have hc := contract P r γ hp hs hg hlt pi hpi
  have he : Val P r γ pi = ContractingWith.fixedPoint (step P r γ pi) hc := by
    funext s
    exact ((continuous_apply s).continuousAt.tendsto.comp
      (hc.tendsto_iterate_fixedPoint (fun _ => 0))).limUnder_eq
  rw [he]
  exact hc.fixedPoint_isFixedPt

lemma mono_step (hp : ∀ s a t, 0 ≤ P s a t) (hg : 0 ≤ γ)
    (pi : S → A → ℝ) (hpi : IsPol pi) :
    Monotone (step P r γ pi) := by
  intro x y h s
  unfold step
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (hp s a t)) hg) _)
    ((hpi s).1 a)

lemma improvement (hp : ∀ s a t, 0 ≤ P s a t) (hs : ∀ s a, ∑ t, P s a t = 1)
    (hg : 0 ≤ γ) (hlt : γ < 1)
    (pi : S → A → ℝ) (hpi : IsPol pi) (w : S → ℝ)
    (hw : w ≤ step P r γ pi w) : step P r γ pi w ≤ Val P r γ pi := by
  have hm := mono_step P r γ hp hg pi hpi
  have hh : ∀ n : ℕ, step P r γ pi w ≤ (step P r γ pi)^[n] (step P r γ pi w) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hm hw).trans (hm ih)
  intro s
  exact ge_of_tendsto' ((continuous_apply s).continuousAt.tendsto.comp
    (convergence P r γ hp hs hg hlt pi hpi (step P r γ pi w))) (fun n => hh n s)

end OMA.P_mo_233773

open OMA.P_mo_233773

theorem OMA.solution : type_of% @OMA.S_mo_233773.main := by
  intro S A _ _ _ P r γ hp hs hg hlt pi ho
  classical
  let w := Val P r γ pi
  let q := fun s a => r s a + γ * ∑ t, P s a t * w t
  have hf : step P r γ pi w = w := fixed P r γ hp hs hg hlt pi ho.1
  have hq : ∀ s a, q s a ≤ w s := by
    intro s a
    by_contra! h
    let σ : S → A → ℝ := fun t b => if t = s then (if b = a then 1 else 0) else pi t b
    have hσ : IsPol σ := by
      intro t
      by_cases ht : t = s
      · subst t
        constructor
        · intro b
          by_cases hb : b = a <;> simp [σ, hb]
        · simp [σ]
      · simpa [σ, ht] using ho.1 t
    have he : step P r γ σ w s = q s a := by simp [step, σ, q]
    have hw : w ≤ step P r γ σ w := by
      intro t
      by_cases ht : t = s
      · subst t
        rw [he]
        exact h.le
      · have e : step P r γ σ w t = step P r γ pi w t := by simp [step, σ, ht]
        rw [e, hf]
    have hi := improvement P r γ hp hs hg hlt σ hσ w hw s
    rw [he] at hi
    exact (not_lt_of_ge (hi.trans (ho.2 σ hσ s))) h
  have heq : ∀ s a, 0 < pi s a → q s a = w s := by
    intro s a ha
    have hz : ∑ b, pi s b * (w s - q s b) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (ho.1 s).2, one_mul]
      change w s - step P r γ pi w s = 0
      rw [hf, sub_self]
    have hn : ∀ b, 0 ≤ pi s b * (w s - q s b) := fun b =>
      mul_nonneg ((ho.1 s).1 b) (sub_nonneg.mpr (hq s b))
    have hb := Finset.single_le_sum (fun b _ => hn b) (Finset.mem_univ a)
    rw [hz] at hb
    apply le_antisymm (hq s a)
    by_contra! hh
    exact (not_lt_of_ge hb) (mul_pos ha (sub_pos.mpr hh))
  constructor
  · have hh : ∀ s, ∃ a, 0 < pi s a := by
      intro s
      by_contra! hh
      have hsum : ∑ a, pi s a ≤ 0 := Finset.sum_nonpos fun a _ => hh a
      rw [(ho.1 s).2] at hsum
      norm_num at hsum
    choose d hd using hh
    exact ⟨d, hd⟩
  · intro d hd
    have hdet : IsPol (det d) := by
      intro s
      constructor
      · intro a
        by_cases ha : a = d s <;> simp [det, ha]
      · simp [det]
    have hfix : step P r γ (det d) w = w := by
      funext s
      simpa [step, det, q] using heq s (d s) (hd s)
    have hc := contract P r γ hp hs hg hlt (det d) hdet
    have he : w = Val P r γ (det d) :=
      hc.fixedPoint_unique' hfix (fixed P r γ hp hs hg hlt (det d) hdet)
    exact ⟨hdet, fun σ hσ s => (ho.2 σ hσ s).trans (le_of_eq (congrFun he s))⟩
