import OMAReductions.R_mo_82173_R1
import Mathlib.Algebra.Order.Group.Unbundled.Int

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_82173 (wordValue wordDist)

theorem OMA.solution : OMA.R_mo_82173_R1.H1 := by
  intro G _ A gen e hgen g h
  let exponent : G → ℤ := fun x => (e x).toAdd
  have exponent_mul (x y : G) : exponent (x * y) = exponent x + exponent y := by
    simp only [exponent, map_mul, toAdd_mul]
  have cons_exponent (a : A) (w : List A) :
      exponent (wordValue gen (a :: w)) = exponent (gen a) + exponent (wordValue gen w) := by
    rw [show wordValue gen (a :: w) = gen a * wordValue gen w by rfl, exponent_mul]
  have letter_length (a : A) : (exponent (gen a)).natAbs = 1 := by
    have ha : exponent (gen a) ∈ Set.range (fun b => (e (gen b)).toAdd) := ⟨a, rfl⟩
    rw [hgen] at ha
    change exponent (gen a) ∈ ({1, -1} : Set ℤ) at ha
    rcases Set.mem_insert_iff.mp ha with ha | ha
    · rw [ha]; rfl
    · rw [Set.mem_singleton_iff.mp ha]; rfl
  have lower_bound (w : List A) : (exponent (wordValue gen w)).natAbs ≤ w.length := by
    induction w with
    | nil => simp [exponent, wordValue]
    | cons a w ih =>
      rw [cons_exponent, List.length_cons]
      calc
        _ ≤ (exponent (gen a)).natAbs + (exponent (wordValue gen w)).natAbs :=
          Int.natAbs_add_le _ _
        _ ≤ 1 + w.length := by rw [letter_length]; exact Nat.add_le_add_left ih 1
        _ = w.length + 1 := Nat.add_comm _ _
  have repeat_exponent (a : A) (n : ℕ) :
      exponent (wordValue gen (List.replicate n a)) = (n : ℤ) * exponent (gen a) := by
    induction n with
    | zero => simp [exponent, wordValue]
    | succ n ih =>
      rw [List.replicate_succ, cons_exponent, ih, Nat.cast_succ, add_mul, one_mul, add_comm]
  let z := exponent h - exponent g
  have diff_exponent : exponent (g⁻¹ * h) = z := by
    simp only [z, exponent, map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg, add_comm]
  have hpositive : (1 : ℤ) ∈ Set.range (fun a => (e (gen a)).toAdd) := by
    rw [hgen]
    simp
  have hnegative : (-1 : ℤ) ∈ Set.range (fun a => (e (gen a)).toAdd) := by
    rw [hgen]
    simp
  have realize : ∃ a : A, (z.natAbs : ℤ) * exponent (gen a) = z := by
    by_cases hz : 0 ≤ z
    · obtain ⟨a, ha⟩ := hpositive
      change exponent (gen a) = 1 at ha
      exact ⟨a, by rw [ha, mul_one, Int.natCast_natAbs, abs_of_nonneg hz]⟩
    · obtain ⟨a, ha⟩ := hnegative
      change exponent (gen a) = -1 at ha
      exact ⟨a, by rw [ha, mul_neg, mul_one, Int.natCast_natAbs,
        abs_of_nonpos (le_of_not_ge hz), neg_neg]⟩
  obtain ⟨a, ha⟩ := realize
  let lengths : Set ℕ := {n | ∃ w : List A, w.length = n ∧ wordValue gen w = g⁻¹ * h}
  have attainable : z.natAbs ∈ lengths := by
    refine ⟨List.replicate z.natAbs a, List.length_replicate, e.injective ?_⟩
    change exponent (wordValue gen (List.replicate z.natAbs a)) = exponent (g⁻¹ * h)
    rw [repeat_exponent, ha, diff_exponent]
  change sInf lengths = z.natAbs
  apply le_antisymm (Nat.sInf_le attainable)
  obtain ⟨w, hw, hwval⟩ := Nat.sInf_mem ⟨_, attainable⟩
  rw [← hw, ← diff_exponent, ← hwval]
  exact lower_bound w
