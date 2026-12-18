import OMAStatements.S_mo_336383

open OMA.S_mo_336383

namespace OMA.P_mo_336383

def blocks (A : List ℕ) : List ℕ :=
  (List.range A.length).flatMap fun i =>
    (List.range (A.length + 1)).filterMap fun j =>
      if i < j then some (((A.drop i).take (j - i)).sum) else none

theorem mem_blocks {A : List ℕ} {m : ℕ} :
    m ∈ blocks A ↔
      ∃ i j, i < j ∧ j ≤ A.length ∧ ((A.drop i).take (j - i)).sum = m := by
  simp only [blocks, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    split at h
    · exact ⟨i, j, by assumption, by omega, Option.some.inj h⟩
    · simp at h
  · rintro ⟨i, j, hij, hj, hsum⟩
    exact ⟨i, by omega, j, by omega, by simp [hij, hsum]⟩

def goodCheck (n : ℕ) (A : List ℕ) : Bool :=
  let sums := blocks A
  (List.range n).all fun m => sums.contains (m + 1)

theorem goodCheck_eq {n : ℕ} {A : List ℕ} : goodCheck n A = true ↔ Good n A := by
  simp only [goodCheck, List.all_eq_true, List.mem_range, List.contains_iff_mem, mem_blocks, Good]
  constructor
  · intro h m hm hmn
    simpa [Nat.sub_add_cancel hm] using h (m - 1) (by omega)
  · intro h m hm
    exact h (m + 1) (by omega) (by omega)

def candidates (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range (n + 1)).flatMap fun a =>
      (candidates n k).map (List.cons (a + 1))

theorem mem_candidates {n k : ℕ} {A : List ℕ} (hlen : A.length = k)
    (hbound : ∀ a ∈ A, 0 < a ∧ a ≤ n + 1) : A ∈ candidates n k := by
  induction A generalizing k with
  | nil =>
    simp at hlen
    subst k
    simp [candidates]
  | cons a A ih =>
    cases k with
    | zero => simp at hlen
    | succ k =>
      obtain ⟨ha, han⟩ := hbound a (by simp)
      apply List.mem_flatMap.mpr
      refine ⟨a - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
      exact ⟨A, ih (by simpa using hlen) (fun b hb => hbound b (by simp [hb])),
        by simp [Nat.sub_add_cancel ha]⟩

theorem sum_map_min {n : ℕ} {B : List ℕ} (h : B.sum ≤ n) :
    (B.map fun a => min a (n + 1)).sum = B.sum := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    simp only [List.sum_cons] at h
    simp [min_eq_left (show a ≤ n + 1 by omega), ih (by omega)]

theorem good_map_min {n : ℕ} {A : List ℕ} (h : Good n A) :
    Good n (A.map fun a => min a (n + 1)) := by
  intro m hm hmn
  obtain ⟨i, j, hij, hj, hsum⟩ := h m hm hmn
  refine ⟨i, j, hij, by simpa using hj, ?_⟩
  rw [← List.map_drop, ← List.map_take, sum_map_min (hsum ▸ hmn), hsum]

theorem greatest_of_check {k n : ℕ} (w : Achievable k n)
    (upper : ((candidates (n + 1) k).any (goodCheck (n + 1))) = false) :
    IsGreatest {m | Achievable k m} n := by
  refine ⟨w, ?_⟩
  intro m hm
  change Achievable k m at hm
  change m ≤ n
  by_contra! h
  obtain ⟨A, hlen, hpos, hgood⟩ := hm
  have hsmall : Good (n + 1) A := fun x hx hxn => hgood x hx (by omega)
  have hmem : (A.map fun a => min a (n + 1 + 1)) ∈ candidates (n + 1) k := by
    apply mem_candidates (by simpa using hlen)
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨lt_min (hpos a ha) (by omega), min_le_right ..⟩
  have ht := List.any_eq_true.mpr ⟨_, hmem, goodCheck_eq.mpr (good_map_min hsmall)⟩
  rw [upper] at ht
  contradiction

theorem achievable_of_check {k n : ℕ} (A : List ℕ) (hlen : A.length = k)
    (hpos : ∀ a ∈ A, 0 < a) (hgood : goodCheck n A = true) : Achievable k n :=
  ⟨A, hlen, hpos, goodCheck_eq.mp hgood⟩

theorem candidates_step {n k : ℕ} {p : List ℕ → Bool}
    (h : ∀ a < n + 1, (candidates n k).any (p ∘ List.cons (a + 1)) = false) :
    (candidates n (k + 1)).any p = false := by
  rw [candidates, List.any_flatMap, List.any_eq_false]
  intro a ha
  rw [List.any_map, h a (List.mem_range.mp ha)]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem check_four : (candidates 10 4).any (goodCheck 10) = false := by
  apply candidates_step
  intro a ha
  apply candidates_step
  intro b hb
  interval_cases a <;> interval_cases b <;> decide +kernel

end OMA.P_mo_336383

open OMA.P_mo_336383

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_336383.main := by
  refine ⟨greatest_of_check (achievable_of_check [1] rfl (by simp) (by decide)) (by decide),
    greatest_of_check (achievable_of_check [1, 2] rfl (by simp) (by decide)) (by decide),
    greatest_of_check (achievable_of_check [1, 3, 2] rfl (by simp) (by decide)) (by decide_cbv),
    greatest_of_check (achievable_of_check [1, 1, 4, 3] rfl (by simp) (by decide)) check_four⟩
