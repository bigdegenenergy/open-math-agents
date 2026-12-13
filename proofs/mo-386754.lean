import OMAStatements.S_mo_386754
import Mathlib

open OMA.S_mo_386754
open Finset Matrix

namespace OMA.P_mo_386754

lemma cardNormals (p n : Nat) [Fact p.Prime] :
    ((univ : Finset (Fin n → ZMod p)).erase 0).card = p ^ n - 1 := by
  classical
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

lemma incidence {p n : Nat} [Fact p.Prime] (x : Fin n → Int)
    (hx : ∃ i, (x i : ZMod p) ≠ 0) :
    (((univ : Finset (Fin n → ZMod p)).erase 0).filter (fun a => modLattice a x)).card =
      p ^ (n - 1) - 1 := by
  classical
  cases n with
  | zero => obtain ⟨i, _⟩ := hx; exact Fin.elim0 i
  | succ n =>
    obtain ⟨k, hk⟩ := hx
    let U := (univ : Finset (Fin (n + 1) → ZMod p)).filter (fun a => modLattice a x)
    let rest (b : Fin n → ZMod p) := ∑ j, b j * (x (k.succAbove j) : ZMod p)
    let fill (b : Fin n → ZMod p) : Fin (n + 1) → ZMod p :=
      k.insertNth (-rest b / (x k : ZMod p)) b
    have hfill (b) : fill b ∈ U := by
      simp only [U, mem_filter, mem_univ, true_and, modLattice]
      rw [Fin.sum_univ_succAbove _ k]
      simp only [fill, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [div_mul_cancel₀ _ hk]
      exact neg_add_cancel _
    let e : (Fin n → ZMod p) ≃ U :=
      { toFun := fun b => ⟨fill b, hfill b⟩
        invFun := fun a j => a.val (k.succAbove j)
        left_inv := by intro b; funext j; simp [fill]
        right_inv := by
          intro a
          have ha : ∑ j, a.val j * (x j : ZMod p) = 0 := (mem_filter.mp a.property).2
          rw [Fin.sum_univ_succAbove _ k, add_eq_zero_iff_eq_neg] at ha
          apply Subtype.ext
          funext i
          induction i using k.succAboveCases
          · simpa [fill, rest] using (div_eq_iff hk).2 ha.symm
          · simp [fill] }
    have hc : U.card = p ^ n := by
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hz : (0 : Fin (n + 1) → ZMod p) ∈ U := by simp [U, modLattice]
    rw [filter_erase, card_erase_of_mem hz, hc, Nat.succ_sub_one]

lemma countPairs {p n : Nat} [Fact p.Prime] (S : Finset (Fin n → Int))
    (hS : ∀ x ∈ S, ∃ i, (x i : ZMod p) ≠ 0) :
    ∑ a ∈ (univ : Finset (Fin n → ZMod p)).erase 0, (S.filter (fun x => modLattice a x)).card =
      S.card * (p ^ (n - 1) - 1) := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _x ∈ S, (p ^ (n - 1) - 1) := by
      apply sum_congr rfl
      intro x hx
      simpa only [sum_boole, Nat.cast_id] using incidence x (hS x hx)
    _ = _ := by simp [Nat.mul_comm]

lemma avoid {p n : Nat} [Fact p.Prime] (S : Finset (Fin n → Int))
    (hS : ∀ x ∈ S, ∃ i, (x i : ZMod p) ≠ 0) (m : Nat)
    (hlt : S.card * (p ^ (n - 1) - 1) < m * (p ^ n - 1))
    (hmin : ∀ a : Fin n → ZMod p, (∃ x ∈ S, modLattice a x) →
      m ≤ (S.filter (fun x => modLattice a x)).card) :
    ∃ a : Fin n → ZMod p, a ≠ 0 ∧ ∀ x ∈ S, ¬ modLattice a x := by
  classical
  by_contra! h
  let T := (univ : Finset (Fin n → ZMod p)).erase 0
  have hb : (∑ _a ∈ T, m) ≤ ∑ a ∈ T, (S.filter (fun x => modLattice a x)).card := by
    exact sum_le_sum fun a ha => hmin a (h a (mem_erase.mp ha).1)
  rw [sum_const, nsmul_eq_mul, cardNormals, mul_comm _ m, countPairs S hS] at hb
  exact (not_le_of_gt hlt) hb

lemma symmetricMin {p n : Nat} [Fact p.Prime] (S : Finset (Fin n → Int))
    (hs : ∀ x ∈ S, -x ∈ S) (hz : 0 ∉ S) (a : Fin n → ZMod p)
    (h : ∃ x ∈ S, modLattice a x) : 2 ≤ (S.filter (fun x => modLattice a x)).card := by
  classical
  obtain ⟨x, hx, ha⟩ := h
  have hn : modLattice a (-x) := by
    simpa [modLattice, Int.cast_neg, mul_neg, sum_neg_distrib] using congrArg Neg.neg ha
  have hne : x ≠ -x := by
    intro he
    apply hz
    have he0 : x = 0 := by
      funext i
      have hi := congrFun he i
      change x i = -x i at hi
      change x i = 0
      omega
    exact he0 ▸ hx
  rw [← card_pair hne]
  apply card_le_card
  intro y hy
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact mem_filter.mpr ⟨hx, ha⟩
  · exact mem_filter.mpr ⟨hs x hx, hn⟩

lemma detGen {p n : Nat} [Fact p.Prime] (a : Fin n → ZMod p) (k : Fin n) :
    (genMatrix a k).det = (p : Int) := by
  let c (j : Fin n) : Int := if j = k then p else -(((a k)⁻¹ * a j).val : Int)
  have h : genMatrix a k = (1 : Matrix (Fin n) (Fin n) Int).updateRow k
      (∑ j, c j • (1 : Matrix (Fin n) (Fin n) Int) j) := by
    ext i j
    simp only [Matrix.updateRow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
    by_cases hi : i = k <;> by_cases hj : j = k <;> by_cases hij : i = j <;>
      simp_all [genMatrix, c]
  rw [h, Matrix.det_updateRow_sum]
  simp [c]

lemma spanGen {p n : Nat} [Fact p.Prime] (a : Fin n → ZMod p) (k : Fin n)
    (hk : a k ≠ 0) (x : Fin n → Int) :
    modLattice a x ↔ ∃ z : Fin n → Int, genMatrix a k *ᵥ z = x := by
  classical
  let D := (univ : Finset (Fin n)).erase k
  let r (i : Fin n) : Int := ((a k)⁻¹ * a i).val
  let s (z : Fin n → Int) := ∑ i ∈ D, r i * z i
  have hs (z w : Fin n → Int) (h : ∀ i, i ≠ k → z i = w i) : s z = s w := by
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_erase.mp hi).1]
  have hrow (z : Fin n → Int) : (genMatrix a k *ᵥ z) k = (p : Int) * z k - s z := by
    rw [Matrix.mulVec_apply_eq_sum,
      ← sum_erase_add _ (fun i => genMatrix a k k i * z i) (mem_univ k)]
    have hsum : (∑ i ∈ D, genMatrix a k k i * z i) = -s z := by
      change _ = -(∑ i ∈ D, r i * z i)
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have hne := (mem_erase.mp hi).1
      simp [genMatrix, hne, Ne.symm hne, r]
    change (∑ i ∈ D, genMatrix a k k i * z i) + _ = _
    rw [hsum]
    simp [genMatrix, sub_eq_add_neg, add_comm]
  have hother (z : Fin n → Int) (i : Fin n) (hi : i ≠ k) :
      (genMatrix a k *ᵥ z) i = z i := by
    rw [Matrix.mulVec_apply_eq_sum]
    have he (j : Fin n) : genMatrix a k i j * z j = if i = j then z j else 0 := by
      by_cases hj : j = k <;> by_cases hij : i = j <;> simp_all [genMatrix]
    simp_rw [he]
    simp
  have hd : modLattice a x ↔ (p : Int) ∣ x k + s x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have he : a k * ((x k + s x : Int) : ZMod p) = ∑ i, a i * (x i : ZMod p) := by
      rw [Int.cast_add, mul_add, ← sum_erase_add _ _ (mem_univ k), add_comm]
      simp only [s, Int.cast_sum, Int.cast_mul, mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      simp only [r, Int.cast_natCast, ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    change (∑ i, a i * (x i : ZMod p)) = 0 ↔ _
    rw [← he, mul_eq_zero]
    simp [hk]
  rw [hd]
  constructor
  · rintro ⟨q, hq⟩
    let z := Function.update x k q
    have hz (i) (hi : i ≠ k) : z i = x i := by simp [z, hi]
    refine ⟨z, funext fun i => ?_⟩
    by_cases hi : i = k
    · subst i
      rw [hrow, hs z x hz]
      simpa [z, ← hq] using (add_sub_cancel_right (x k) (s x))
    · rw [hother z i hi, hz i hi]
  · rintro ⟨z, hz⟩
    have hx (i) (hi : i ≠ k) : z i = x i := (hother z i hi).symm.trans (congrFun hz i)
    refine ⟨z k, ?_⟩
    rw [← hs z x hx, ← congrFun hz k, hrow, sub_add_cancel]

end OMA.P_mo_386754

open OMA.P_mo_386754

theorem OMA.solution : type_of% @OMA.S_mo_386754.main := by
  classical
  refine ⟨fun p n _ S hS => countPairs S hS, ?_, ?_, ?_, ?_, ?_⟩
  · intro p n _ S hS h
    apply avoid S hS 1 (by simpa using h)
    rintro a ⟨x, hx, ha⟩
    exact Nat.succ_le_of_lt (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, ha⟩⟩)
  · intro p n hp hn S hS hs hz hc
    apply avoid S hS 2 _ (symmetricMin S hs hz)
    have hp2 : 2 ≤ p := hp.out.two_le
    have hpw : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    have hwp : 1 < p ^ (n - 1) * p := lt_of_lt_of_le (by omega : 1 < p)
      (by simpa using Nat.mul_le_mul_right p hpw)
    have he : p ^ n = p ^ (n - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega), pow_succ]
    calc
      _ ≤ (2 * p) * (p ^ (n - 1) - 1) := Nat.mul_le_mul_right _ hc
      _ = 2 * (p ^ (n - 1) * p - p) := by rw [Nat.mul_assoc, Nat.mul_sub_left_distrib, mul_comm p]
                                                        <;> simp
      _ < _ := by
        rw [he]
        apply Nat.mul_lt_mul_of_pos_left _ (by decide)
        exact Nat.sub_lt_sub_left hwp (by omega)
  · intro p n _ a x k hk
    have hkn := mt (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk
    simp only [modLattice, Int.cast_mul]
    simp_rw [show ∀ i, a i * ((k : ZMod p) * (x i : ZMod p)) =
      (k : ZMod p) * (a i * (x i : ZMod p)) from fun i => by ring]
    rw [← mul_sum, mul_eq_zero]
    simp [hkn]
  · intro p n _ a k hk
    exact ⟨detGen a k, spanGen a k hk⟩
  · dsimp only
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine ⟨detGen _ _, ?_⟩
    intro x hx hne
    change (∑ i : Fin 2, (if i.val = 0 then (1 : ZMod 5) else 2) * (x i : ZMod 5)) = 0 at hx
    rw [Fin.sum_univ_two] at hx
    norm_num at hx
    have hd : (5 : Int) ∣ x 0 + 2 * x 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      simpa using hx
    by_contra! h
    have h0 : -2 ≤ x 0 ∧ x 0 ≤ 2 := by
      constructor <;> by_contra! hh <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - 3),
        sq_nonneg (x 0 + 3), show x 0 ≤ -3 ∨ 3 ≤ x 0 by omega]
    have h1 : -2 ≤ x 1 ∧ x 1 ≤ 2 := by
      constructor <;> by_contra! hh <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - 3),
        sq_nonneg (x 1 + 3), show x 1 ≤ -3 ∨ 3 ≤ x 1 by omega]
    have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      contrapose! hne
      funext i
      fin_cases i
      · exact hne.1
      · exact hne.2
    obtain ⟨h0l, h0r⟩ := h0
    obtain ⟨h1l, h1r⟩ := h1
    generalize x 0 = u at *
    generalize x 1 = v at *
    interval_cases u <;> interval_cases v
    all_goals norm_num at *
