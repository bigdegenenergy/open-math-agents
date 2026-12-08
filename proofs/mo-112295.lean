import OMAStatements.S_mo_112295

open OMA.S_mo_112295
open Complex

namespace OMA.P_mo_112295

private noncomputable def e1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
private noncomputable def e2 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, Real.sqrt 3 / 2]

private noncomputable def hexMap (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  p.1 • e1 + p.2 • e2

private def Q (p : ℤ × ℤ) : ℤ :=
  p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

private lemma hexMap_mem (p : ℤ × ℤ) : hexMap p ∈ hexLattice := by
  change p.1 • e1 + p.2 • e2 ∈ Submodule.span ℤ {e1, e2}
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma hexMap_surj (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ hexLattice) :
    ∃ p : ℤ × ℤ, hexMap p = x := by
  change x ∈ Submodule.span ℤ {e1, e2} at hx
  rw [Submodule.mem_span_pair] at hx
  rcases hx with ⟨a, b, rfl⟩
  exact ⟨(a, b), rfl⟩

private lemma hexMap_apply_zero (p : ℤ × ℤ) :
    hexMap p 0 = (p.1 : ℝ) + (p.2 : ℝ) / 2 := by
  simp [hexMap, e1, e2]
  ring

private lemma hexMap_apply_one (p : ℤ × ℤ) :
    hexMap p 1 = (p.2 : ℝ) * (Real.sqrt 3 / 2) := by
  simp [hexMap, e1, e2]

private lemma hexMap_injective : Function.Injective hexMap := by
  intro p q h
  have h1 : hexMap p 1 = hexMap q 1 := congrArg (fun f => f 1) h
  rw [hexMap_apply_one, hexMap_apply_one] at h1
  have hsqrt : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have hp2 : (p.2 : ℝ) = (q.2 : ℝ) := mul_right_cancel₀ hsqrt h1
  have hq2 : p.2 = q.2 := Int.cast_injective hp2
  have h0 : hexMap p 0 = hexMap q 0 := congrArg (fun f => f 0) h
  rw [hexMap_apply_zero, hexMap_apply_zero, hp2] at h0
  have hp1 : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
  have hq1 : p.1 = q.1 := Int.cast_injective hp1
  exact Prod.ext hq1 hq2

private noncomputable def hexEquiv : ℤ × ℤ ≃ hexLattice :=
  Equiv.ofBijective (fun p => ⟨hexMap p, hexMap_mem p⟩)
    ⟨fun _ _ h => hexMap_injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by
       rcases hexMap_surj x hx with ⟨p, rfl⟩
       exact ⟨p, rfl⟩⟩

private lemma norm_sq_hexMap (p : ℤ × ℤ) :
    ‖hexMap p‖ ^ 2 = (Q p : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hexMap_apply_zero, hexMap_apply_one, Q]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  nlinarith [h3]

private lemma int_one_le_sq {a : ℤ} (ha : a ≠ 0) : 1 ≤ a ^ 2 := by
  rcases lt_or_gt_of_ne ha with h | h <;> nlinarith

private lemma int_eq_pm_one {a : ℤ} (ha0 : a ≠ 0) (ha1 : a ^ 2 ≤ 1) : a = 1 ∨ a = -1 := by
  have : a ≤ 1 ∧ -1 ≤ a := by constructor <;> nlinarith
  omega

private lemma one_le_norm_sq_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hexLattice) (hx0 : x ≠ 0) : 1 ≤ ‖x‖ ^ 2 := by
  rcases hexMap_surj x hx with ⟨⟨a, b⟩, rfl⟩
  rw [norm_sq_hexMap]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx0
    simp [hexMap, h.1, h.2]
  have hQ : (1 : ℤ) ≤ Q (a, b) := by
    simp only [Q]
    rcases hab with ha | hb
    · have ha2 : 1 ≤ a ^ 2 := int_one_le_sq ha
      nlinarith
    · have hb2 : 1 ≤ b ^ 2 := int_one_le_sq hb
      nlinarith
  exact_mod_cast hQ

private lemma eq_pm_of_pair {α : Type*} [AddGroup α] {a b x : α}
    (ha : a = x ∨ a = -x) (hb : b = x ∨ b = -x) : a = b ∨ a = -b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma hexLattice_irreducible :
    ¬ ∃ v w : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ w ≠ 0 ∧ inner ℝ v w = 0 ∧
        hexLattice = (Submodule.span ℤ {v, w}).toAddSubgroup := by
  rintro ⟨v, w, hv0, hw0, hvw, hspan⟩
  have hv_mem : v ∈ hexLattice := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  have hw_mem : w ∈ hexLattice := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  have hv1 : 1 ≤ ‖v‖ ^ 2 := one_le_norm_sq_of_mem hv_mem hv0
  have hw1 : 1 ≤ ‖w‖ ^ 2 := one_le_norm_sq_of_mem hw_mem hw0
  have hunit : ∀ x ∈ hexLattice, ‖x‖ ^ 2 = 1 →
      (x = v ∨ x = -v) ∨ (x = w ∨ x = -w) := by
    intro x hx hx1
    rw [hspan] at hx
    change x ∈ Submodule.span ℤ {v, w} at hx
    rw [Submodule.mem_span_pair] at hx
    rcases hx with ⟨m, n, rfl⟩
    have hnorm : ‖m • v + n • w‖ ^ 2 = (m : ℝ) ^ 2 * ‖v‖ ^ 2 + (n : ℝ) ^ 2 * ‖w‖ ^ 2 := by
      have hm : m • v = (m : ℝ) • v := (Int.cast_smul_eq_zsmul ℝ m v).symm
      have hn : n • w = (n : ℝ) • w := (Int.cast_smul_eq_zsmul ℝ n w).symm
      rw [hm, hn, norm_add_sq_real, inner_smul_left, inner_smul_right, hvw,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      simp [mul_pow, sq_abs]
    rw [hnorm] at hx1
    by_cases hm : m = 0
    · subst hm
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_add] at hx1
      have hn0 : n ≠ 0 := by
        intro hn0
        subst hn0
        norm_num at hx1
      have hn_sq : (n : ℝ) ^ 2 ≤ 1 := by nlinarith
      have hn_le : n ^ 2 ≤ 1 := by exact_mod_cast hn_sq
      have hn_pm : n = 1 ∨ n = -1 := int_eq_pm_one hn0 hn_le
      right
      rcases hn_pm with rfl | rfl <;> simp
    · by_cases hn : n = 0
      · subst hn
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, add_zero] at hx1
        have hm_sq : (m : ℝ) ^ 2 ≤ 1 := by nlinarith
        have hm_le : m ^ 2 ≤ 1 := by exact_mod_cast hm_sq
        have hm_pm : m = 1 ∨ m = -1 := int_eq_pm_one hm hm_le
        left
        rcases hm_pm with rfl | rfl <;> simp
      · have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ m ^ 2 := int_one_le_sq hm
          exact_mod_cast this
        have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ n ^ 2 := int_one_le_sq hn
          exact_mod_cast this
        nlinarith
  have he1 : hexMap (1, 0) = e1 := by simp [hexMap]
  have he2 : hexMap (0, 1) = e2 := by simp [hexMap]
  have he3 : hexMap (-1, 1) = e2 - e1 := by simp [hexMap, sub_eq_neg_add]
  have h1 := hunit e1 (he1 ▸ hexMap_mem (1, 0)) (by rw [← he1, norm_sq_hexMap]; norm_num [Q])
  have h2 := hunit e2 (he2 ▸ hexMap_mem (0, 1)) (by rw [← he2, norm_sq_hexMap]; norm_num [Q])
  have h3 := hunit (e2 - e1) (he3 ▸ hexMap_mem (-1, 1))
    (by rw [← he3, norm_sq_hexMap]; norm_num [Q])
  have h12 : ¬ (e1 = e2 ∨ e1 = -e2) := by
    rintro (h | h) <;>
    · have hc := congrArg (fun f => f 1) h
      simp [e1, e2] at hc
      try linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have h13 : ¬ (e1 = e2 - e1 ∨ e1 = -(e2 - e1)) := by
    rintro (h | h) <;>
    · have hc := congrArg (fun f => f 1) h
      simp [e1, e2] at hc
      try linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have h23 : ¬ (e2 = e2 - e1 ∨ e2 = -(e2 - e1)) := by
    rintro (h | h)
    · have hc := congrArg (fun f => f 0) h
      simp [e1, e2] at hc
      norm_num at hc
    · have hc := congrArg (fun f => f 1) h
      simp [e1, e2] at hc
      have : Real.sqrt 3 > 0 := by positivity
      linarith
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact h12 (eq_pm_of_pair h1 h2)
  · exact h12 (eq_pm_of_pair h1 h2)
  · exact h13 (eq_pm_of_pair h1 h3)
  · exact h23 (eq_pm_of_pair h2 h3)
  · exact h23 (eq_pm_of_pair h2 h3)
  · exact h13 (eq_pm_of_pair h1 h3)
  · exact h12 (eq_pm_of_pair h1 h2)
  · exact h12 (eq_pm_of_pair h1 h2)

-- Part 2: Vanishing of the theta function at τ = 1 + I / √3

private noncomputable def theta1 (s : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-s * (n : ℝ) ^ 2)

private noncomputable def hexSum (t : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-t * (Q p : ℝ))

private lemma summable_exp_neg_sq {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℤ => Real.exp (-s * (n : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => Real.exp (-s * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (r := Real.exp (-s)) (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith)))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
      exact_mod_cast this
    nlinarith
  refine ⟨hnat, ?_⟩
  simpa using hnat

private lemma summable_exp_neg_sq_norm {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℤ => ‖Real.exp (-s * (n : ℝ) ^ 2)‖) := by
  simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using summable_exp_neg_sq hs

private lemma summable_hexSum {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℤ × ℤ => Real.exp (-t * (Q p : ℝ))) := by
  have h1 : Summable (fun n : ℤ => ‖Real.exp (-(t / 2) * (n : ℝ) ^ 2)‖) :=
    summable_exp_neg_sq_norm (by linarith)
  have hprod : Summable (fun p : ℤ × ℤ =>
      Real.exp (-(t / 2) * (p.1 : ℝ) ^ 2) * Real.exp (-(t / 2) * (p.2 : ℝ) ^ 2)) :=
    summable_mul_of_summable_norm h1 h1
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) hprod
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Q]
  push_cast
  have hsq : 0 ≤ ((p.1 : ℝ) + (p.2 : ℝ)) ^ 2 := sq_nonneg _
  nlinarith

private lemma tsum_ite_of_range {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (P : β → Prop) [DecidablePred P] (hP : ∀ y, P y ↔ y ∈ Set.range f) (g : β → ℝ) :
    (∑' y : β, if P y then g y else 0) = ∑' x : α, g (f x) := by
  have h1 : (fun y : β => if P y then g y else 0) = Set.indicator (Set.range f) g := by
    ext y
    by_cases hy : P y
    · rw [if_pos hy, Set.indicator_of_mem ((hP y).mp hy)]
    · rw [if_neg hy, Set.indicator_of_notMem (mt (hP y).mpr hy)]
  rw [h1, ← tsum_subtype (Set.range f) g]
  exact ((Equiv.ofInjective f hf).tsum_eq (fun y : Set.range f => g y.1)).symm

private lemma tsum_odd_theta1 {s : ℝ} (hs : 0 < s) :
    (∑' k : ℤ, Real.exp (-(s / 4) * ((2 * k + 1 : ℤ) : ℝ) ^ 2)) = theta1 (s / 4) - theta1 s := by
  have hsum : Summable (fun n : ℤ => Real.exp (-(s / 4) * (n : ℝ) ^ 2)) :=
    summable_exp_neg_sq (by linarith)
  have heven_sum : Summable (fun n : ℤ =>
      if Even n then Real.exp (-(s / 4) * (n : ℝ) ^ 2) else 0) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
      hsum
  have hodd_sum : Summable (fun n : ℤ =>
      if ¬ Even n then Real.exp (-(s / 4) * (n : ℝ) ^ 2) else 0) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> positivity)
      (fun n => by by_cases h : Even n <;> simp [h, (Real.exp_pos _).le])
      hsum
  have hsplit : theta1 (s / 4) =
      (∑' n : ℤ, if Even n then Real.exp (-(s / 4) * (n : ℝ) ^ 2) else 0) +
      (∑' n : ℤ, if ¬ Even n then Real.exp (-(s / 4) * (n : ℝ) ^ 2) else 0) := by
    rw [← heven_sum.tsum_add hodd_sum]
    unfold theta1
    congr 1
    ext n
    by_cases hn : Even n <;> simp [hn]
  have hrange_even : ∀ n : ℤ, Even n ↔ n ∈ Set.range (fun k : ℤ => 2 * k) := by
    intro n
    simp only [Set.mem_range, Even]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
  have hrange_odd : ∀ n : ℤ, ¬ Even n ↔ n ∈ Set.range (fun k : ℤ => 2 * k + 1) := by
    intro n
    simp only [Set.mem_range, Int.not_even_iff_odd, Odd]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  have h1 : (∑' n : ℤ, if Even n then Real.exp (-(s / 4) * (n : ℝ) ^ 2) else 0) = theta1 s := by
    rw [tsum_ite_of_range (f := fun k : ℤ => 2 * k) (fun a b h => by dsimp at h; omega)
      Even hrange_even (fun n => Real.exp (-(s / 4) * (n : ℝ) ^ 2))]
    unfold theta1
    congr 1
    ext k
    push_cast
    ring_nf
  have h2 : (∑' n : ℤ, if ¬ Even n then Real.exp (-(s / 4) * (n : ℝ) ^ 2) else 0) =
      ∑' k : ℤ, Real.exp (-(s / 4) * ((2 * k + 1 : ℤ) : ℝ) ^ 2) := by
    rw [tsum_ite_of_range (f := fun k : ℤ => 2 * k + 1) (fun a b h => by dsimp at h; omega)
      (fun n => ¬ Even n) hrange_odd (fun n => Real.exp (-(s / 4) * (n : ℝ) ^ 2))]
  linarith

private lemma hexSum_eq {t : ℝ} (ht : 0 < t) :
    hexSum t = theta1 t * theta1 (3 * t) +
      (theta1 (t / 4) - theta1 t) * (theta1 (3 * t / 4) - theta1 (3 * t)) := by
  have hsum : Summable (fun p : ℤ × ℤ => Real.exp (-t * (Q p : ℝ))) := summable_hexSum ht
  have heven_sum : Summable (fun p : ℤ × ℤ =>
      if Even p.2 then Real.exp (-t * (Q p : ℝ)) else 0) :=
    Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> positivity)
      (fun p => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
      hsum
  have hodd_sum : Summable (fun p : ℤ × ℤ =>
      if ¬ Even p.2 then Real.exp (-t * (Q p : ℝ)) else 0) :=
    Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> positivity)
      (fun p => by by_cases h : Even p.2 <;> simp [h, (Real.exp_pos _).le])
      hsum
  have hsplit : hexSum t =
      (∑' p : ℤ × ℤ, if Even p.2 then Real.exp (-t * (Q p : ℝ)) else 0) +
      (∑' p : ℤ × ℤ, if ¬ Even p.2 then Real.exp (-t * (Q p : ℝ)) else 0) := by
    rw [← heven_sum.tsum_add hodd_sum]
    unfold hexSum
    congr 1
    ext p
    by_cases hp : Even p.2 <;> simp [hp]
  let fEven : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 - p.2, 2 * p.2)
  have hfEven_inj : Function.Injective fEven := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    simp only [fEven, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hfEven_range : ∀ p : ℤ × ℤ, Even p.2 ↔ p ∈ Set.range fEven := by
    rintro ⟨a, b⟩
    simp only [Set.mem_range, fEven, Prod.mk.injEq, Even]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨(a + k, k), by ring, by ring⟩
    · rintro ⟨⟨m, k⟩, _, rfl⟩; exact ⟨k, by ring⟩
  have hpart1 : (∑' p : ℤ × ℤ, if Even p.2 then Real.exp (-t * (Q p : ℝ)) else 0) =
      theta1 t * theta1 (3 * t) := by
    rw [tsum_ite_of_range hfEven_inj (fun p : ℤ × ℤ => Even p.2) hfEven_range
      (fun p => Real.exp (-t * (Q p : ℝ)))]
    rw [theta1, theta1,
      tsum_mul_tsum_of_summable_norm (summable_exp_neg_sq_norm ht)
        (summable_exp_neg_sq_norm (by linarith))]
    congr 1
    ext ⟨m, k⟩
    rw [← Real.exp_add]
    congr 1
    simp only [fEven, Q]
    push_cast
    ring
  let fOdd : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 - p.2, 2 * p.2 + 1)
  have hfOdd_inj : Function.Injective fOdd := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    simp only [fOdd, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hfOdd_range : ∀ p : ℤ × ℤ, ¬ Even p.2 ↔ p ∈ Set.range fOdd := by
    rintro ⟨a, b⟩
    simp only [Set.mem_range, fOdd, Prod.mk.injEq, Int.not_even_iff_odd, Odd]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨(a + k, k), by ring, rfl⟩
    · rintro ⟨⟨m, k⟩, _, rfl⟩; exact ⟨k, rfl⟩
  have hpart2 : (∑' p : ℤ × ℤ, if ¬ Even p.2 then Real.exp (-t * (Q p : ℝ)) else 0) =
      (theta1 (t / 4) - theta1 t) * (theta1 (3 * t / 4) - theta1 (3 * t)) := by
    rw [tsum_ite_of_range hfOdd_inj (fun p : ℤ × ℤ => ¬ Even p.2) hfOdd_range
      (fun p => Real.exp (-t * (Q p : ℝ)))]
    rw [← tsum_odd_theta1 ht, ← tsum_odd_theta1 (by linarith : 0 < 3 * t)]
    have hnorm1 : Summable (fun m : ℤ => ‖Real.exp (-(t / 4) * ((2 * m + 1 : ℤ) : ℝ) ^ 2)‖) := by
      exact (summable_exp_neg_sq_norm (by linarith : 0 < t / 4)).comp_injective
        (i := fun m : ℤ => 2 * m + 1) (fun a b h => by dsimp at h; omega)
    have hnorm2 : Summable (fun k : ℤ =>
        ‖Real.exp (-(3 * t / 4) * ((2 * k + 1 : ℤ) : ℝ) ^ 2)‖) := by
      exact (summable_exp_neg_sq_norm (by linarith : 0 < 3 * t / 4)).comp_injective
        (i := fun k : ℤ => 2 * k + 1) (fun a b h => by dsimp at h; omega)
    rw [tsum_mul_tsum_of_summable_norm hnorm1 hnorm2]
    congr 1
    ext ⟨m, k⟩
    rw [← Real.exp_add]
    congr 1
    simp only [fOdd, Q]
    push_cast
    ring
  rw [hsplit, hpart1, hpart2]

private lemma theta1_functional {a : ℝ} (ha : 0 < a) :
    theta1 (Real.pi * a) = (Real.sqrt a)⁻¹ * theta1 (Real.pi / a) := by
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have hsqrt : (1 : ℝ) / a ^ (1 / 2 : ℝ) = (Real.sqrt a)⁻¹ := by
    rw [one_div, Real.sqrt_eq_rpow]
  rw [hsqrt] at h
  simpa only [theta1, neg_mul, neg_div] using h

private lemma hexSum_vanish_identity :
    2 * hexSum (4 * (Real.pi / Real.sqrt 3)) - hexSum (Real.pi / Real.sqrt 3) = 0 := by
  set a : ℝ := 1 / Real.sqrt 3
  have ha : 0 < a := by positivity
  have h3a2 : 3 * a ^ 2 = 1 := by
    simp only [a, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hpi_a : Real.pi / Real.sqrt 3 = Real.pi * a := by
    simp only [a]; ring
  have h4pi_a : 4 * (Real.pi / Real.sqrt 3) = Real.pi * (4 * a) := by
    simp only [a]; ring
  rw [h4pi_a, hpi_a, hexSum_eq (by positivity), hexSum_eq (by positivity)]
  set r : ℝ := Real.sqrt a
  have hr_pos : 0 < r := Real.sqrt_pos.mpr ha
  have hr3 : Real.sqrt (3 * a) = r⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 * a)]
    have : 3 * a * a = 1 := by linarith
    rw [this, Real.sqrt_one]
  have hr_a4 : Real.sqrt (a / 4) = r / 2 := by
    rw [Real.sqrt_div ha.le, show Real.sqrt 4 = 2 by norm_num]
  have hr_3a4 : Real.sqrt (3 * a / 4) = r⁻¹ / 2 := by
    rw [Real.sqrt_div (by positivity), hr3, show Real.sqrt 4 = 2 by norm_num]
  have hB : theta1 (Real.pi * (3 * a)) = r * theta1 (Real.pi * a) := by
    have h := theta1_functional (by positivity : 0 < 3 * a)
    rw [hr3, inv_inv] at h
    have hdiv : Real.pi / (3 * a) = Real.pi * a := by
      field_simp
      linarith
    rw [hdiv] at h
    exact h
  have hC : r * theta1 (Real.pi * (a / 4)) = 2 * theta1 (Real.pi * (12 * a)) := by
    have h := theta1_functional (by positivity : 0 < a / 4)
    rw [hr_a4] at h
    have hdiv : Real.pi / (a / 4) = Real.pi * (12 * a) := by
      field_simp
      linarith
    rw [hdiv] at h
    have hr_ne : r ≠ 0 := hr_pos.ne'
    field_simp at h ⊢
    linarith
  have hD : theta1 (Real.pi * (3 * a / 4)) = 2 * r * theta1 (Real.pi * (4 * a)) := by
    have h := theta1_functional (by positivity : 0 < 3 * a / 4)
    rw [hr_3a4] at h
    have hdiv : Real.pi / (3 * a / 4) = Real.pi * (4 * a) := by
      field_simp
      linarith
    rw [hdiv] at h
    have hr_ne : r ≠ 0 := hr_pos.ne'
    field_simp at h ⊢
    linarith
  have hmul1 : 3 * (Real.pi * (4 * a)) = Real.pi * (12 * a) := by ring
  have hmul2 : Real.pi * (4 * a) / 4 = Real.pi * a := by ring
  have hmul3 : 3 * (Real.pi * (4 * a)) / 4 = Real.pi * (3 * a) := by ring
  have hmul4 : 3 * (Real.pi * a) = Real.pi * (3 * a) := by ring
  have hmul5 : Real.pi * a / 4 = Real.pi * (a / 4) := by ring
  have hmul6 : 3 * (Real.pi * a) / 4 = Real.pi * (3 * a / 4) := by ring
  rw [hmul3, hmul1, hmul2, hmul6, hmul4, hmul5]
  set A := theta1 (Real.pi * a)
  set B := theta1 (Real.pi * (3 * a))
  set C := theta1 (Real.pi * (a / 4))
  set D := theta1 (Real.pi * (3 * a / 4))
  set E := theta1 (Real.pi * (4 * a))
  set G := theta1 (Real.pi * (12 * a))
  have hG : G = r * C / 2 := by linarith
  rw [hB, hD, hG]
  ring

private lemma even_Q_iff (p : ℤ × ℤ) : Even (Q p) ↔ Even p.1 ∧ Even p.2 := by
  rcases p with ⟨a, b⟩
  rcases Int.even_or_odd a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
  rcases Int.even_or_odd b with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have h1 : Even (x + x) := ⟨x, rfl⟩
    have h2 : Even (y + y) := ⟨y, rfl⟩
    have h3 : Even (Q (x + x, y + y)) :=
      ⟨2 * x ^ 2 + 2 * x * y + 2 * y ^ 2, by simp only [Q]; ring⟩
    simp [h1, h2, h3]
  · have h1 : ¬ Even (2 * y + 1) := by rw [Int.not_even_iff_odd]; exact ⟨y, rfl⟩
    have h2 : ¬ Even (Q (x + x, 2 * y + 1)) := by
      rw [Int.not_even_iff_odd]
      exact ⟨2 * x ^ 2 + 2 * x * y + x + 2 * y ^ 2 + 2 * y, by simp only [Q]; ring⟩
    simp [h1, h2]
  · have h1 : ¬ Even (2 * x + 1) := by rw [Int.not_even_iff_odd]; exact ⟨x, rfl⟩
    have h2 : ¬ Even (Q (2 * x + 1, y + y)) := by
      rw [Int.not_even_iff_odd]
      exact ⟨2 * x ^ 2 + 2 * x + 2 * x * y + y + 2 * y ^ 2, by simp only [Q]; ring⟩
    simp [h1, h2]
  · have h1 : ¬ Even (2 * x + 1) := by rw [Int.not_even_iff_odd]; exact ⟨x, rfl⟩
    have h2 : ¬ Even (Q (2 * x + 1, 2 * y + 1)) := by
      rw [Int.not_even_iff_odd]
      exact ⟨2 * x ^ 2 + 3 * x + 2 * x * y + 3 * y + 2 * y ^ 2 + 1, by simp only [Q]; ring⟩
    simp [h1, h2]

private lemma cexp_int_mul_pi_I (k : ℤ) :
    cexp ((k : ℂ) * (Real.pi * I)) = if Even k then 1 else -1 := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    rw [if_pos hev]
    have h : ((m + m : ℤ) : ℂ) * (Real.pi * I) = (m : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  · have hodd : ¬ Even (2 * m + 1) := by
      rw [Int.not_even_iff_odd]; exact ⟨m, rfl⟩
    rw [if_neg hodd]
    have h : ((2 * m + 1 : ℤ) : ℂ) * (Real.pi * I) =
        (m : ℂ) * (2 * Real.pi * I) + Real.pi * I := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

private lemma theta_zero_exists :
    ∃ τ : ℂ, 0 < τ.im ∧ theta hexLattice τ = 0 := by
  refine ⟨1 + I / (Real.sqrt 3 : ℂ), ?_, ?_⟩
  · simp [Complex.div_ofReal_im]
  · set t : ℝ := Real.pi / Real.sqrt 3
    have ht : 0 < t := by positivity
    unfold theta
    rw [← hexEquiv.tsum_eq]
    have hterm : ∀ p : ℤ × ℤ,
        cexp (Real.pi * I * (1 + I / (Real.sqrt 3 : ℂ)) *
          ((‖(hexEquiv p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 : ℝ) : ℂ)) =
        (((if Even p.1 ∧ Even p.2 then (1 : ℝ) else -1) *
          Real.exp (-t * (Q p : ℝ)) : ℝ) : ℂ) := by
      intro p
      have hnorm : ‖(hexEquiv p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (Q p : ℝ) :=
        norm_sq_hexMap p
      rw [hnorm]
      have hexp : Real.pi * I * (1 + I / (Real.sqrt 3 : ℂ)) * ((Q p : ℝ) : ℂ) =
          (Q p : ℂ) * (Real.pi * I) + ((-t * (Q p : ℝ) : ℝ) : ℂ) := by
        simp only [t]
        push_cast
        have hI2 : I * I = -1 := I_mul_I
        ring_nf
        rw [I_sq]
        ring
      rw [hexp, Complex.exp_add, cexp_int_mul_pi_I, ← Complex.ofReal_exp]
      simp only [even_Q_iff]
      by_cases hp : Even p.1 ∧ Even p.2 <;> simp [hp]
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, Complex.ofReal_eq_zero]
    have hsum := summable_hexSum ht
    have heven_sum : Summable (fun p : ℤ × ℤ =>
        if Even p.1 ∧ Even p.2 then Real.exp (-t * (Q p : ℝ)) else 0) :=
      Summable.of_nonneg_of_le
        (fun p => by split_ifs <;> positivity)
        (fun p => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
        hsum
    have hrewrite : ∀ p : ℤ × ℤ,
        (if Even p.1 ∧ Even p.2 then (1 : ℝ) else -1) * Real.exp (-t * (Q p : ℝ)) =
        2 * (if Even p.1 ∧ Even p.2 then Real.exp (-t * (Q p : ℝ)) else 0) -
          Real.exp (-t * (Q p : ℝ)) := by
      intro p
      split_ifs <;> ring
    simp_rw [hrewrite]
    rw [(heven_sum.mul_left 2).tsum_sub hsum, tsum_mul_left]
    have hdbl : (∑' p : ℤ × ℤ, if Even p.1 ∧ Even p.2 then Real.exp (-t * (Q p : ℝ)) else 0) =
        hexSum (4 * t) := by
      let f2 : ℤ × ℤ → ℤ × ℤ := fun p => (2 * p.1, 2 * p.2)
      have hf2_inj : Function.Injective f2 := by
        intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        simp only [f2, Prod.mk.injEq] at h
        exact Prod.ext (by omega) (by omega)
      have hf2_range : ∀ p : ℤ × ℤ, Even p.1 ∧ Even p.2 ↔ p ∈ Set.range f2 := by
        rintro ⟨a, b⟩
        simp only [Set.mem_range, f2, Prod.mk.injEq, Even]
        constructor
        · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩; exact ⟨(x, y), by ring, by ring⟩
        · rintro ⟨⟨x, y⟩, rfl, rfl⟩; exact ⟨⟨x, by ring⟩, ⟨y, by ring⟩⟩
      rw [tsum_ite_of_range hf2_inj (fun p : ℤ × ℤ => Even p.1 ∧ Even p.2) hf2_range
        (fun p => Real.exp (-t * (Q p : ℝ)))]
      unfold hexSum
      congr 1
      ext ⟨a, b⟩
      congr 1
      simp only [f2, Q]
      push_cast
      ring
    rw [hdbl]
    exact hexSum_vanish_identity

end OMA.P_mo_112295

theorem OMA.solution : type_of% @OMA.S_mo_112295.main :=
  ⟨OMA.P_mo_112295.hexLattice_irreducible, OMA.P_mo_112295.theta_zero_exists⟩
