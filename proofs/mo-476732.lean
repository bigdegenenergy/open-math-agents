import OMAStatements.S_mo_476732
import Mathlib.Tactic

open OMA.S_mo_476732

namespace OMA.P_mo_476732

lemma zero_of_shifts (p x : ℝ) (h : ∀ n : ℤ, 0 ≤ p + (n : ℝ) * x) : x = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · obtain ⟨n, hn⟩ := exists_int_gt (-p / x)
    linarith [(div_lt_iff_of_neg hx).mp hn, h n]
  · exact hx
  · obtain ⟨n, hn⟩ := exists_int_lt (-p / x)
    linarith [(lt_div_iff₀ hx).mp hn, h n]

lemma no_positive_translate (L : AddSubgroup Phase) (hL : lagrangian L) (p : Phase) :
    ¬∀ w ∈ L, 0 ≤ (p+w).2.2.1 ∧ 0 ≤ (p+w).2.2.2 := by
  intro h
  have hz (w : Phase) (hw : w ∈ L) : w.2.2.1 = 0 ∧ w.2.2.2 = 0 := by
    constructor
    · apply zero_of_shifts p.2.2.1
      intro n
      have hn := (h (n • w) (L.zsmul_mem hw n)).1
      change 0 ≤ p.2.2.1 + n • w.2.2.1 at hn
      simpa only [zsmul_eq_mul] using hn
    · apply zero_of_shifts p.2.2.2
      intro n
      have hn := (h (n • w) (L.zsmul_mem hw n)).2
      change 0 ≤ p.2.2.2 + n • w.2.2.2 at hn
      simpa only [zsmul_eq_mul] using hn
  have hmem : ((0, 0, 1, 0) : Phase) ∈ L := (hL _).mp fun w hw => by
    simp [omega, (hz w hw).2, AddCircle.coe_zero]
  have habs : (1 : ℝ) = 0 := (hz _ hmem).1
  exact one_ne_zero habs

lemma graph_exists (a : ℝ) : ∃ L : AddSubgroup Phase, lagrangian L ∧
    (∀ w, w ∈ L ↔ w.1 = 0 ∧ w.2.2.2 = a * w.2.2.1) ∧
    ∀ b : ℝ, (∀ w ∈ L, w.2.2.2 = b * w.2.2.1) ↔ b = a := by
  let L : AddSubgroup Phase :=
    { carrier := {w | w.1 = 0 ∧ w.2.2.2 = a * w.2.2.1}
      zero_mem' := by change (0 : UnitAddCircle) = 0 ∧ (0 : ℝ) = a * 0; simp
      add_mem' := by
        rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
        change u.1 + v.1 = 0 ∧ u.2.2.2 + v.2.2.2 = a * (u.2.2.1 + v.2.2.1)
        simp [hu, hv, hu', hv', mul_add]
      neg_mem' := by
        rintro u ⟨hu, hu'⟩
        change -u.1 = 0 ∧ -u.2.2.2 = a * (-u.2.2.1)
        simp [hu, hu'] }
  have hmem (w : Phase) : w ∈ L ↔ w.1 = 0 ∧ w.2.2.2 = a * w.2.2.1 := Iff.rfl
  refine ⟨L, ?_, hmem, ?_⟩
  · intro p
    constructor
    · intro h
      have hp : p.1 = 0 := by
        have ht := h (0, 1, 0, 0) ((hmem _).2 (by simp))
        simpa [omega, AddCircle.coe_zero] using ht
      refine (hmem _).2 ⟨hp, ?_⟩
      by_contra hne
      have hd : p.2.2.1 * a - p.2.2.2 ≠ 0 := by
        rwa [sub_ne_zero, mul_comm, ne_comm]
      let t : ℝ := (1 / 2) / (p.2.2.1 * a - p.2.2.2)
      have ht := h (0, 0, t, a*t) ((hmem _).2 ⟨rfl, rfl⟩)
      have he : p.2.2.1 * (a*t) - p.2.2.2*t = 1/2 := by
        rw [show p.2.2.1 * (a*t) - p.2.2.2*t =
          (p.2.2.1*a - p.2.2.2)*t by ring, mul_comm]
        exact div_mul_cancel₀ _ hd
      have hc : ((1/2 : ℝ) : UnitAddCircle) = 0 := by
        simpa [omega, he] using ht
      have hhalf : (1/2 : ℝ) ∈ Set.Ico 0 1 := by norm_num [Set.mem_Ico]
      have := (AddCircle.coe_eq_zero_iff_of_mem_Ico hhalf).1 hc
      norm_num at this
    · intro hp q hq
      obtain ⟨hp₁, hp₂⟩ := (hmem _).1 hp
      obtain ⟨hq₁, hq₂⟩ := (hmem _).1 hq
      have he : p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1 = 0 := by
        rw [hp₂, hq₂]
        ring
      simp [omega, hp₁, hq₁, he, AddCircle.coe_zero]
  · intro b
    constructor
    · intro h
      have ht := h (0, 0, 1, a) ((hmem _).2 (by simp))
      change a = b * 1 at ht
      simpa using ht.symm
    · rintro rfl w hw
      exact ((hmem _).1 hw).2

lemma quadratic_form (q : ℤ → UnitAddCircle → ℝ) (hc : ∀ n, Continuous (q n))
    (hn : ∀ n z, 0 ≤ q n z)
    (hq : ∀ n m z w, q (n+m) (z+w) + q (n-m) (z-w) = 2*q n z + 2*q m w) :
    ∀ n z, q n z = q 1 0 * (n : ℝ)^2 := by
  have h00 : q 0 0 = 0 := by
    have h := hq 0 0 0 0
    simp only [add_zero, sub_zero] at h
    linarith
  have hmax (n : ℤ) : ∃ x, ∀ y, q n y ≤ q n x := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hc n).continuousOn
    exact ⟨x, fun y => hx (Set.mem_univ y)⟩
  have h0 (z : UnitAddCircle) : q 0 z = 0 := by
    obtain ⟨x, hx⟩ := hmax 0
    have hd := hq 0 0 x x
    simp only [add_zero, sub_zero, sub_self, h00] at hd
    linarith [hx (x+x), hx z, hn 0 z]
  have hconst (n : ℤ) (z : UnitAddCircle) : q n z = q n 0 := by
    obtain ⟨x, hx⟩ := hmax n
    have hall (y : UnitAddCircle) : q n y = q n x := by
      have hh := hq n 0 x (y-x)
      rw [add_zero, sub_zero, show x + (y-x) = y by abel, h0, mul_zero, add_zero] at hh
      linarith [hx y, hx (x-(y-x))]
    rw [hall z, hall 0]
  have heven (n : ℤ) : q (-n) 0 = q n 0 := by
    have h := hq 0 n 0 0
    simp only [zero_add, zero_sub, sub_zero, h00, mul_zero] at h
    linarith
  have hnat (k : ℕ) : q (k : ℤ) 0 = q 1 0 * (k : ℝ)^2 ∧
      q ((k : ℤ)+1) 0 = q 1 0 * ((k : ℝ)+1)^2 := by
    induction k with
    | zero => simp [h00]
    | succ k ih =>
      simp only [Int.natCast_succ, Nat.cast_succ]
      refine ⟨ih.2, ?_⟩
      have h := hq ((k : ℤ)+1) 1 0 0
      simp only [add_zero, sub_zero, add_sub_cancel_right, ih.1, ih.2] at h
      linear_combination h
  intro n z
  rw [hconst]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using (hnat n).1
  · simpa [heven] using (hnat n).1

end OMA.P_mo_476732

theorem OMA.solution : type_of% @OMA.S_mo_476732.main := by
  open OMA.P_mo_476732 in
  refine ⟨no_positive_translate, graph_exists, ?_⟩
  intro μ _
  constructor
  · rintro ⟨p, q, hc, hn, hq, ht⟩
    exact ⟨p, q 1 0, hn 1 0, fun n z => by rw [ht, quadratic_form q hc hn hq]⟩
  · rintro ⟨p, a, ha, ht⟩
    refine ⟨p, fun n _ => a * (n : ℝ)^2, fun _ => continuous_const,
      fun n _ => mul_nonneg ha (sq_nonneg _), ?_, ht⟩
    intros
    push_cast
    ring
