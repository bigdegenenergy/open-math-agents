import OMAStatements.S_mo_455317
import Mathlib.Tactic

open OMA.S_mo_455317

namespace OMA.P_mo_455317

lemma cube {K : Type*} [Field K] {w : K} (hw : w ^ 2 + w + 1 = 0) :
    w ^ 3 = 1 := by
  linear_combination (w - 1) * hw

lemma pow_multiple {K : Type*} [Field K] {w : K} (hw : w ^ 3 = 1)
    {n : ℕ} (hn : 3 ∣ n) : w ^ n = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [pow_mul, hw, one_pow]

lemma nonzero_i {K : Type*} [Field K] {I : K} (hI : I ^ 2 = -1) : I ≠ 0 := by
  intro h
  simp [h] at hI

lemma conic_forward {K : Type*} [Field K] [CharZero K] {I t : K}
    (hI : I ^ 2 = -1) (ht : t ^ 2 + 1 ≠ 0) :
    conicParam I t ∈ DiagConic K ∧ conicParam I t ≠ (I, 0) ∧
      (conicParam I t).2 / (I - (conicParam I t).1) = t := by
  have hden : I - (conicParam I t).1 = 2 * I / (t ^ 2 + 1) := by
    dsimp [conicParam]
    field_simp
    <;> ring
  have hn : I - (conicParam I t).1 ≠ 0 :=
    hden ▸ div_ne_zero (mul_ne_zero (by norm_num) (nonzero_i hI)) ht
  refine ⟨?_, ?_, (div_eq_iff hn).2 ?_⟩
  · change (I * (t ^ 2 - 1) / (t ^ 2 + 1)) ^ 2 +
      (I * (2 * t) / (t ^ 2 + 1)) ^ 2 + 1 = 0
    field_simp
    linear_combination (t ^ 2 + 1) ^ 2 * hI
  · intro h
    exact hn (by rw [h]; exact sub_self I)
  · rw [hden]
    dsimp [conicParam]
    field_simp
    <;> ring

lemma conic_reverse {K : Type*} [Field K] [CharZero K] {I : K}
    (hI : I ^ 2 = -1) (p : K × K) (hp : p ∈ DiagConic K) (hne : p ≠ (I, 0)) :
    (p.2 / (I - p.1)) ^ 2 + 1 ≠ 0 ∧ conicParam I (p.2 / (I - p.1)) = p := by
  obtain ⟨x, y⟩ := p
  change x ^ 2 + y ^ 2 + 1 = 0 at hp
  have hd : I - x ≠ 0 := by
    intro h
    have hx := sub_eq_zero.mp h
    subst x
    have hy : y ^ 2 = 0 := by linear_combination hp - hI
    exact hne (by rw [sq_eq_zero_iff.mp hy])
  change (y / (I - x)) ^ 2 + 1 ≠ 0 ∧ conicParam I (y / (I - x)) = (x, y)
  have hs : (y / (I - x)) ^ 2 + 1 = 2 * I / (I - x) := by
    field_simp
    linear_combination hp - hI
  have ht : (y / (I - x)) ^ 2 + 1 ≠ 0 :=
    hs ▸ div_ne_zero (mul_ne_zero (by norm_num) (nonzero_i hI)) hd
  refine ⟨ht, Prod.ext ((div_eq_iff ht).2 ?_) ((div_eq_iff ht).2 ?_)⟩
  · change I * ((y / (I - x)) ^ 2 - 1) = x * ((y / (I - x)) ^ 2 + 1)
    rw [hs]
    field_simp
    linear_combination I * (hp - hI)
  · change I * (2 * (y / (I - x))) = y * ((y / (I - x)) ^ 2 + 1)
    rw [hs]
    field_simp
    <;> ring

end OMA.P_mo_455317

open OMA.P_mo_455317

theorem OMA.solution : type_of% @OMA.S_mo_455317.main := by
  refine ⟨?_, ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩⟩
  · intro K _ _ I w hI hw
    have h3 := cube hw
    have h6 : w ^ 6 = 1 := pow_multiple h3 (by decide)
    refine ⟨?_, ?_, fun t ht => conic_forward hI ht, conic_reverse hI⟩
    · intro p hp
      change p.1 ^ 6 + p.2 ^ 6 + 1 = 0 at hp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [DiagConic, Set.mem_setOf_eq, ← pow_mul] using hp
      · simpa only [FermatCurve, Set.mem_setOf_eq, mul_pow, h6, one_mul] using hp
      · simpa only [FermatCurve, Set.mem_setOf_eq, mul_pow, h6, one_mul] using hp
      · rw [mul_pow, h3, one_mul]
      · rw [mul_pow, h3, one_mul]
    · intro p hp
      change p.1 ^ 4 + p.2 ^ 4 + 1 = 0 at hp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [DiagConic, Set.mem_setOf_eq, ← pow_mul] using hp
      · simpa only [FermatCurve, Set.mem_setOf_eq, Even.neg_pow (by decide : Even 4)] using hp
      · simpa only [FermatCurve, Set.mem_setOf_eq, Even.neg_pow (by decide : Even 4)] using hp
      · rw [neg_sq]
      · rw [neg_sq]
  · intro K _ _ w hw a b p q act hp hq
    have h3 := cube hw
    have hrep (n : ℕ) (x : K) :
        w ^ n * (w ^ n * (w ^ n * x)) = x := by
      calc
        _ = (w ^ n) ^ 3 * x := by ring
        _ = x := by rw [← pow_mul, Nat.mul_comm n 3, pow_mul, h3, one_pow, one_mul]
    have hact : act (act (act p)) = p := Prod.ext (hrep a.val p.1) (hrep b.val p.2)
    simpa only [hp, hq] using hact.symm
  · intro K _ w hw i j hij
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 hij
    refine ⟨by omega, by omega, ?_⟩
    intro x y
    calc
      _ = w ^ (i + j + 2) * (x ^ i * y ^ j) := by
        rw [pow_add, pow_add, mul_pow, mul_pow]
        ring
      _ = _ := by rw [pow_multiple hw hd, one_mul]
  · intro K _ w hw i j hij x y
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 hij
    calc
      _ = w ^ (i + 2 * j) * (x ^ i * y ^ j) := by
        rw [pow_add, pow_mul, mul_pow, mul_pow, ← pow_succ', hw, mul_one]
        ring
      _ = _ := by rw [pow_multiple hw hd, one_mul]
  · intro K _ _ a b c h0 h1 h2
    change (c - a) ^ 2 + b ^ 2 = 0 at h0
    change (c + a) ^ 2 - b ^ 2 = 0 at h1
    change c * a = 0 at h2
    have hz : c ^ 2 + a ^ 2 = 0 := by linear_combination (h0 + h1) / 2
    rcases mul_eq_zero.mp h2 with hc | ha
    · rw [hc, zero_pow (by decide), zero_add] at hz
      have ha := sq_eq_zero_iff.mp hz
      exact ⟨ha, sq_eq_zero_iff.mp (by simpa [hc, ha] using h0), hc⟩
    · rw [ha, zero_pow (by decide), add_zero] at hz
      have hc := sq_eq_zero_iff.mp hz
      exact ⟨ha, sq_eq_zero_iff.mp (by simpa [hc, ha] using h0), hc⟩
  · intro K _ _ I hI p q hp hq
    change p.1 ^ 4 + p.2 ^ 4 + 1 = 0 at hp
    change q.1 ^ 4 + q.2 ^ 4 + 1 = 0 at hq
    refine ⟨by simp [enriquesFactor], by simp [enriquesFactor], by unfold enriquesFactor; ring,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold enriquesFactor
      linear_combination hp + hq
    · unfold enriquesFactor
      linear_combination hp
    · unfold enriquesFactor
      linear_combination hp
    · unfold enriquesFactor
      linear_combination hp
    · unfold enriquesFactor
      linear_combination hp
    · intro s t hs ht hps hqt
      have hx := congrArg Prod.fst hps
      have hy := congrArg Prod.snd hps
      have hx' := congrArg Prod.fst hqt
      have hy' := congrArg Prod.snd hqt
      change p.1 ^ 2 = I * (s ^ 2 - 1) / (s ^ 2 + 1) at hx
      change p.2 ^ 2 = I * (2 * s) / (s ^ 2 + 1) at hy
      change q.1 ^ 2 = I * (t ^ 2 - 1) / (t ^ 2 + 1) at hx'
      change q.2 ^ 2 = I * (2 * t) / (t ^ 2 + 1) at hy'
      have hB : quarticBranch 0 1 (s + t) (s * t) = (s ^ 2 + 1) * (t ^ 2 + 1) := by
        change (s * t - 1) ^ 2 + (s + t) ^ 2 = _
        ring
      rw [mul_pow, mul_pow, hB]
      unfold enriquesFactor
      rw [hx, hy, hx', hy']
      refine ⟨?_, ?_, ?_⟩
      · change _ = -((s * t + 1) ^ 2 - (s + t) ^ 2)
        field_simp
        ring_nf
        rw [hI]
        ring
      · change _ = -4 * (s * t * 1)
        field_simp
        ring_nf
        rw [hI]
        ring
      · field_simp
        ring_nf
        rw [hI]
        ring
