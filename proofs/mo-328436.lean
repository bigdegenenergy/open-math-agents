import OMAStatements.S_mo_328436
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open OMA.S_mo_328436

namespace OMA.P_mo_328436

variable {M : Type*} [AddCommGroup M] (I : IntersectionLattice M)

lemma dot_add (x y z : M) : I.dot x (y + z) = I.dot x y + I.dot x z :=
  map_add _ _ _

lemma add_dot (x y z : M) : I.dot (x + y) z = I.dot x z + I.dot y z := by
  rw [map_add, LinearMap.add_apply]

lemma dot_sub (x y z : M) : I.dot x (y - z) = I.dot x y - I.dot x z :=
  map_sub _ _ _

lemma sub_dot (x y z : M) : I.dot (x - y) z = I.dot x z - I.dot y z := by
  rw [map_sub, LinearMap.sub_apply]

lemma dot_smul (n : ℤ) (x y : M) : I.dot x (n • y) = n * I.dot x y := by
  simp [map_zsmul, zsmul_eq_mul]

lemma smul_dot (n : ℤ) (x y : M) : I.dot (n • x) y = n * I.dot x y := by
  rw [I.symm (n • x) y, dot_smul, I.symm y x]

lemma genus_factor (K X Y : M) :
    twoPaMinusTwo I K X - twoPaMinusTwo I K Y = I.dot (X - Y) (X + Y + K) := by
  simp only [twoPaMinusTwo, sub_dot, dot_add, I.symm Y X]
  ring

lemma genus_add (K B D : M) :
    twoPaMinusTwo I K (B + D) - twoPaMinusTwo I K B =
      twoPaMinusTwo I K D + 2 * I.dot B D := by
  simp only [twoPaMinusTwo, add_dot, dot_add, I.symm D B]
  ring

lemma scaled_factor (K L H A B : M)
    (hL : L = (2 : ℤ) • H) (hA : L = A + (2 : ℤ) • B) :
    4 * (twoPaMinusTwo I K H - twoPaMinusTwo I K B) =
      I.dot A (L + (2 : ℤ) • B + (2 : ℤ) • K) := by
  have hA' : A = (2 : ℤ) • (H - B) := by
    rw [smul_sub, ← hL, hA, add_sub_cancel_right]
  rw [genus_factor, hL, hA']
  simp only [smul_dot, dot_add, dot_smul]
  ring

lemma cross_pos (H B D : M) (hodge : HasHodgeIndex I H) (hs : H = B + D)
    (hb : 0 < I.dot H B) (hd : 0 < I.dot H D) (hbd : 0 ≤ I.dot B D) :
    1 ≤ I.dot B D := by
  by_contra h
  have hz : I.dot B D = 0 := by omega
  have hzz : I.dot D B = 0 := (I.symm D B).trans hz
  have hbb : 0 < I.dot B B := by simpa only [hs, add_dot, hzz, add_zero] using hb
  have hdd : 0 < I.dot D D := by simpa only [hs, add_dot, hz, zero_add] using hd
  have hort : I.dot H (I.dot H B • D - I.dot H D • B) = 0 := by
    simp only [dot_sub, dot_smul]
    ring
  have hnonpos := hodge.2 _ hort
  simp only [sub_dot, dot_sub, smul_dot, dot_smul, hz, hzz, mul_zero, sub_zero,
    zero_sub, mul_neg, sub_neg_eq_add] at hnonpos
  exact (not_le_of_gt (add_pos (mul_pos hb (mul_pos hb hdd))
    (mul_pos hd (mul_pos hd hbb)))) hnonpos

end OMA.P_mo_328436

open OMA.P_mo_328436

theorem OMA.solution : type_of% @OMA.S_mo_328436.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro M _ I K L H A B D
    dsimp
    refine ⟨?_, ?_, scaled_factor I _ L H A B, ?_⟩
    · simp only [twoPaMinusTwo, dot_add]
      ring
    · intro h
      rw [h]
      simp only [twoPaMinusTwo, dot_add, dot_smul, smul_dot]
      ring
    · intro h
      rw [h]
      exact genus_add I _ B D
  · intro M _ I K H B D hodge hs hb hd hbd
    have hpos := cross_pos I H B D hodge hs hb hd hbd
    have hsum := genus_add I K B D
    rw [← hs] at hsum
    refine ⟨hpos, ?_, ?_⟩
    · omega
    · rintro (h | h) hD <;> omega
  · intro M _ I K L H A B hL hA hAL hAB hAK
    have h := scaled_factor I K L H A B hL hA
    simp only [dot_add, dot_smul] at h
    omega
  · refine ⟨⟨by decide, ?_⟩, by decide, by decide, by decide, by decide⟩
    intro x hx
    change 2 * x = 0 at hx
    change x * x ≤ 0
    have : x = 0 := by omega
    simp [this]
  · intro M _ I H C C' d e hd hs
    dsimp
    have hdegree := congrArg (fun x => I.dot x H) hs
    change I.dot (C + C') H = I.dot (e • H) H at hdegree
    rw [add_dot, smul_dot, hd, mul_comm e d] at hdegree
    refine ⟨hdegree, ?_⟩
    rw [genus_factor, hs]
    simp only [dot_add, dot_smul, sub_dot]
    ring
  · refine ⟨![3, -1, -1, -1, -1, -1, -1], ![0, 1, 1, 0, 0, 0, 0],
      ![6, -3, -3, -2, -2, -2, -2], by decide, ?_, by decide, by decide,
      by decide, by decide⟩
    funext i
    fin_cases i <;> decide
