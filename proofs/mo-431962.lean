import OMAStatements.S_mo_431962
import Mathlib

open OMA.S_mo_431962

namespace OMA.P_mo_431962

lemma inv_eq {R : Type} [CommRing R] (W : WittFrobData R) (x y : R) (h : x = W.σ y) :
    W.σInv x = y := by
  rw [h, W.σ_left]

lemma inv_add {R : Type} [CommRing R] (W : WittFrobData R) (x y : R) :
    W.σInv (x + y) = W.σInv x + W.σInv y :=
  inv_eq W _ _ (by rw [W.σ_add, W.σ_right, W.σ_right])

lemma inv_mul {R : Type} [CommRing R] (W : WittFrobData R) (x y : R) :
    W.σInv (x * y) = W.σInv x * W.σInv y :=
  inv_eq W _ _ (by rw [W.σ_mul, W.σ_right, W.σ_right])

lemma inv_p {R : Type} [CommRing R] (W : WittFrobData R) : W.σInv W.p = W.p :=
  inv_eq W _ _ W.σ_p.symm

lemma σ_sub {R : Type} [CommRing R] (W : WittFrobData R) (x y : R) :
    W.σ (x - y) = W.σ x - W.σ y := by
  rw [sub_eq_add_neg, W.σ_add, W.σ_neg, ← sub_eq_add_neg]

lemma pow_even_odd (p : Int) (m : Nat) (v : Int × Int) :
    intFrobPow p (2 * m) v = (p ^ m * v.1, p ^ m * v.2) ∧
      intFrobPow p (2 * m + 1) v = (p ^ (m + 1) * v.2, p ^ m * v.1) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [intFrobPow]
    · simp [intFrobPow]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    have e1 : intFrobPow p (2 * (k + 1)) v = (p ^ (k + 1) * v.1, p ^ (k + 1) * v.2) := by
      rw [h2]
      show (p * (intFrobPow p (2 * k + 1) v).2, (intFrobPow p (2 * k + 1) v).1) = _
      rw [ih.2]
      refine Prod.ext ?_ ?_
      · show p * (p ^ k * v.1) = p ^ (k + 1) * v.1
        ring
      · rfl
    refine ⟨e1, ?_⟩
    show (p * (intFrobPow p (2 * (k + 1)) v).2, (intFrobPow p (2 * (k + 1)) v).1) = _
    rw [e1]
    refine Prod.ext ?_ rfl
    show p * (p ^ (k + 1) * v.2) = p ^ (k + 1 + 1) * v.2
    ring

lemma not_dvd_pow (p : Int) (hp : 2 ≤ p) (k : Nat) : ¬ p ^ (k + 1) ∣ p ^ k := by
  intro h
  have hpos : 0 < p ^ k := pow_pos (by omega) k
  have hle := Int.le_of_dvd hpos h
  rw [pow_succ] at hle
  nlinarith

lemma part5 (p : Int) (n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (∀ v : Int × Int, zeroModPair (p ^ n) (intFrobPow p (2 * n) v)) ∧
      ¬ zeroModPair (p ^ n) (intFrobPow p (2 * n - 1) (1, 0)) := by
  refine ⟨fun v => ?_, ?_⟩
  · rw [(pow_even_odd p n v).1]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [this, (pow_even_odd p k (1, 0)).2]
    rintro ⟨_, h⟩
    simp only [mul_one] at h
    exact not_dvd_pow p hp k h

end OMA.P_mo_431962

open OMA.P_mo_431962 in
theorem OMA.solution : type_of% @OMA.S_mo_431962.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ W v a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [frob11, versch11, W.σ_mul, W.σ_p, W.σ_right]
    · simp only [frob11, versch11, inv_mul, inv_p, W.σ_left]
    · simp only [sympPairing, frob11, versch11, σ_sub, W.σ_mul, W.σ_p, W.σ_right]
      ring
    · simp only [sympPairing, frob11, σ_sub, W.σ_mul]
      ring
  · intro R _ W a c ha hc v
    have ia : W.σInv a = W.σ a := inv_eq W _ _ ha.symm
    have ic : W.σInv c = W.σ c := inv_eq W _ _ hc.symm
    refine ⟨?_, ?_⟩
    · simp only [quatEnd, frob11, W.σ_add, W.σ_mul, W.σ_p, ha, hc, Prod.mk.injEq]
      constructor <;> ring
    · simp only [quatEnd, versch11, inv_add, inv_mul, inv_p, ia, ic, W.σ_left, Prod.mk.injEq]
      constructor <;> ring
  · intro M F V pmul e1 hFV hVF he
    intro e2
    refine ⟨rfl, ?_, he.symm, hVF e1⟩
    show F (F e1) = pmul e1
    rw [he, hFV]
  · exact pow_even_odd
  · exact part5
  · intro p hp
    have h2 := part5 p 2 hp (by norm_num)
    refine ⟨fun v => ?_, h2.1, h2.2, ?_⟩
    · simp only [zeroModPair, intFrobPow]
      exact ⟨fun h => h.2, fun h => ⟨dvd_mul_right _ _, h⟩⟩
    · rintro ⟨h, _⟩
      exact not_dvd_pow p hp 1 (by simpa using h)
