import OMAStatements.S_mo_165567
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_165567

namespace OMA.P_mo_165567

theorem sumFin_eq : ∀ {r : Nat} (f : Fin r → Int), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | r + 1, f => by
    show f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f i.succ) = _
    rw [Fin.sum_univ_succ, sumFin_eq]
    rfl

theorem prod_pos : ∀ ms : List Nat, ValidMults ms → 1 ≤ prodList ms
  | [], _ => by simp [prodList]
  | m :: ms, h => by
    simp only [ValidMults] at h
    simp only [prodList]
    have h1 := prod_pos ms h.2
    have h2 : (2:Int) ≤ m := by exact_mod_cast h.1
    nlinarith

theorem contrib_nonneg : ∀ ms : List Nat, ValidMults ms → 0 ≤ multContrib ms
  | [], _ => by simp [multContrib]
  | m :: ms, h => by
    simp only [ValidMults] at h
    simp only [multContrib]
    have h1 := contrib_nonneg ms h.2
    have h3 := prod_pos ms h.2
    have h2 : (2:Int) ≤ m := by exact_mod_cast h.1
    nlinarith

theorem contrib_pos (m : Nat) (ms : List Nat) (h : ValidMults (m :: ms)) :
    0 < multContrib (m :: ms) := by
  simp only [ValidMults] at h
  simp only [multContrib]
  have h1 := contrib_nonneg ms h.2
  have h3 := prod_pos ms h.2
  have h2 : (2:Int) ≤ m := by exact_mod_cast h.1
  nlinarith

theorem part1 : ∀ r : Nat, ∀ K F F' : VecLorentz r, ∀ m n : Int,
      0 < m → 0 < n →
      lSmul m K = lSmul n F →
      F ≠ lZero r → F' ≠ lZero r →
      lorentzDot r F F = 0 →
      lorentzDot r F' F' = 0 →
      lorentzDot r K F' = 0 →
      lorentzDot r F F' = 0 ∧ 0 < K.1 * F.1 ∧ F.1 ≠ 0 ∧ F'.1 ≠ 0 ∧ lSmul F'.1 F = lSmul F.1 F' := by
  intro r K F F' m n hm hn hK hF hF' hFF hF'F' hKF'
  simp only [lSmul, Prod.mk.injEq] at hK
  obtain ⟨hK1, hK2⟩ := hK
  have hK2' : ∀ i, m * K.2 i = n * F.2 i := fun i => congrFun hK2 i
  simp only [lorentzDot, sumFin_eq] at hFF hF'F' hKF'
  -- F · F' = 0
  have hFF'0 : F.1 * F'.1 - ∑ i, F.2 i * F'.2 i = 0 := by
    have e : m * (K.1 * F'.1 - ∑ i, K.2 i * F'.2 i)
        = n * (F.1 * F'.1 - ∑ i, F.2 i * F'.2 i) := by
      rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      have : ∑ i, m * (K.2 i * F'.2 i) = ∑ i, n * (F.2 i * F'.2 i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc, hK2' i, mul_assoc]
      rw [this, ← mul_assoc, hK1, mul_assoc]
    rw [hKF', mul_zero] at e
    rcases mul_eq_zero.1 e.symm with h | h
    · exact absurd h (ne_of_gt hn)
    · exact h
  -- nonzero first coordinates
  have nz : ∀ G : VecLorentz r, G ≠ lZero r →
      G.1 * G.1 - ∑ i, G.2 i * G.2 i = 0 → G.1 ≠ 0 := by
    intro G hG hGG h0
    apply hG
    rw [h0] at hGG
    have hs : ∑ i, G.2 i * G.2 i = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (G.2 i))).1 hs
    refine Prod.ext h0 (funext fun i => ?_)
    have := hall i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 this
  have ha := nz F hF hFF
  have hb := nz F' hF' hF'F'
  refine ⟨?_, ?_, ha, hb, ?_⟩
  · simp only [lorentzDot, sumFin_eq]; exact hFF'0
  · have hpos : 0 < n * (F.1 * F.1) := mul_pos hn (mul_self_pos.2 ha)
    have e : m * (K.1 * F.1) = n * (F.1 * F.1) := by rw [← mul_assoc, hK1, mul_assoc]
    by_contra hc
    push_neg at hc
    nlinarith
  · have key : ∑ i, (F'.1 * F.2 i - F.1 * F'.2 i) ^ 2
        = F'.1 * F'.1 * (∑ i, F.2 i * F.2 i) - 2 * F.1 * F'.1 * (∑ i, F.2 i * F'.2 i)
          + F.1 * F.1 * (∑ i, F'.2 i * F'.2 i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have s1 : ∑ i, F.2 i * F.2 i = F.1 * F.1 := by linarith
    have s2 : ∑ i, F'.2 i * F'.2 i = F'.1 * F'.1 := by linarith
    have s3 : ∑ i, F.2 i * F'.2 i = F.1 * F'.1 := by linarith
    rw [s1, s2, s3] at key
    have key0 : ∑ i, (F'.1 * F.2 i - F.1 * F'.2 i) ^ 2 = 0 := by rw [key]; ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
      (F'.1 * F.2 i - F.1 * F'.2 i))).1 key0
    simp only [lSmul, Prod.mk.injEq]
    refine ⟨by ring, funext fun i => ?_⟩
    have := hall i (Finset.mem_univ i)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith

end OMA.P_mo_165567

open OMA.P_mo_165567 in
theorem OMA.solution : type_of% @OMA.S_mo_165567.main := by
  refine ⟨part1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩⟩
  · intro f; cases f <;> simp [isSemistable, isAdditive]
  · intro f hf; cases f <;> simp_all [fiberEuler] <;> omega
  · intro gC chi mults hv hg
    have hP := prod_pos mults hv
    have hC := contrib_nonneg mults hv
    have h1 : (1:Int) ≤ 2 * (gC:Int) - 2 + (chi:Int) := by omega
    simp only [kodairaCanonNum]
    nlinarith
  · intro chi mults hv
    have hP := prod_pos mults hv
    have hC := contrib_nonneg mults hv
    simp only [kodairaCanonNum]
    push_cast
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      obtain ⟨h1, h2⟩ := hc
      subst h2
      have : chi = 0 := by omega
      subst this
      simp [prodList, multContrib] at h
    · rintro (h | h)
      · have : (1:Int) ≤ chi := by exact_mod_cast h
        nlinarith
      · obtain ⟨m, ms, rfl⟩ := List.exists_cons_of_ne_nil h
        have := contrib_pos m ms hv
        have : (0:Int) ≤ chi := by positivity
        nlinarith
  · intro chi mults hv h3
    have hP := prod_pos mults hv
    have hC := contrib_nonneg mults hv
    have h1 : (1:Int) ≤ 2 * ((0:Nat):Int) - 2 + (chi:Int) := by push_cast; omega
    simp only [kodairaCanonNum]
    nlinarith
  · intro mults hv
    simp only [kodairaCanonNum]
    push_cast
    constructor
    · intro h hc
      subst hc
      simp [prodList, multContrib] at h
    · intro h
      obtain ⟨m, ms, rfl⟩ := List.exists_cons_of_ne_nil h
      have := contrib_pos m ms hv
      nlinarith
  · intro m₁ m₂ h1 h2
    have key : kodairaCanonNum 0 1 [m₁, m₂] = ((m₁:Int) - 1) * ((m₂:Int) - 1) - 1 := by
      simp [kodairaCanonNum, prodList, multContrib]
      ring
    rw [key]
    constructor
    · rintro h ⟨rfl, rfl⟩
      norm_num at h
    · intro h
      have a1 : (2:Int) ≤ m₁ := by exact_mod_cast h1
      have a2 : (2:Int) ≤ m₂ := by exact_mod_cast h2
      have : 3 ≤ m₁ ∨ 3 ≤ m₂ := by omega
      rcases this with h3 | h3
      · have : (3:Int) ≤ m₁ := by exact_mod_cast h3
        nlinarith
      · have : (3:Int) ≤ m₂ := by exact_mod_cast h3
        nlinarith
  · refine ⟨(1, fun i => if i = 0 then 1 else 0), (1, fun i => if i = 0 then 0 else 1), ?_⟩
    simp [lorentzDot, sumFin, lZero]
  · simp [kodairaCanonNum, prodList, multContrib]
  · simp [totalEuler, fiberEuler]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [isSemistable]
  · simp [totalEuler, fiberEuler]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp [isAdditive]
  · rintro u v ⟨_, _, h⟩
    simp only [k3PolyDvv] at h
    nlinarith [mul_self_nonneg (u * u), mul_self_nonneg v,
      mul_nonneg (mul_self_nonneg (u * u)) (mul_self_nonneg v)]
  · intro v
    simp only [k3InfFiber, k3InfFiberDv]
    ring
  · norm_num [k3Poly, k3PolyV0Du, k3PolyV0Duu, k3PolyV0Duuu]
