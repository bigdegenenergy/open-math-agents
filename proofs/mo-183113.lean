import OMAStatements.S_mo_183113
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic

open OMA.S_mo_183113

namespace OMA.P_mo_183113

private theorem prefix_mono {m : Nat} (S : Fin m → Bool) {a b : Nat}
    (ha : a ≤ m) (hb : b ≤ m) (hab : a ≤ b) :
    countPrefix S a ha ≤ countPrefix S b hb := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases he : a = b + 1
    · subst a
      rfl
    · rw [countPrefix]
      exact (ih (by omega) (by omega)).trans (Nat.le_add_right ..)

private def point {n : Nat} (S : Fin (n - 1) → Bool) (i : Fin n) : Int × Int :=
  (countPrefix (fun k => !S k) i.val (by have := i.isLt; omega), i.val)

private theorem realizes (n : Nat) (S : Fin (n - 1) → Bool) :
    ∃ z : LexConfig n, fnStratum z = S := by
  have horder : ∀ i j : Fin n, i.val < j.val → lexLt (point S i) (point S j) := by
    intro i j hij
    have hle : (point S i).1 ≤ (point S j).1 := by
      unfold point
      exact Int.ofNat_le.mpr (prefix_mono _ _ _ hij.le)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Int.ofNat_lt.mpr hij⟩
  refine ⟨⟨point S, horder⟩, ?_⟩
  funext i
  have h := i.isLt
  simp only [fnStratum, point, countPrefix, Int.ofNat_inj]
  by_cases hs : S i = true
  · simp [hs]
  · have hf := Bool.eq_false_of_not_eq_true hs
    simp [hf]

private def prefixSet {m : Nat} (S : Fin m → Bool) (k : Nat) : Finset (Fin m) :=
  Finset.univ.filter (fun i => i.val < k ∧ S i = true)

private theorem prefix_card {m : Nat} (S : Fin m → Bool) (k : Nat) (hk : k ≤ m) :
    countPrefix S k hk = (prefixSet S k).card := by
  induction k with
  | zero => simp [countPrefix, prefixSet]
  | succ k ih =>
    let i : Fin m := ⟨k, hk⟩
    rw [countPrefix, ih (by omega)]
    change (prefixSet S k).card + (if S i then 1 else 0) = _
    cases hs : S i with
    | false =>
      have he : prefixSet S (k + 1) = prefixSet S k := by
        ext j
        simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hj, ht⟩
          refine ⟨?_, ht⟩
          by_contra hn
          have hji : j = i := Fin.ext (show j.val = k by omega)
          simp [hji, hs] at ht
        · exact fun ⟨hj, ht⟩ => ⟨by omega, ht⟩
      simp [he, hs]
    | true =>
      have he : prefixSet S (k + 1) = insert i (prefixSet S k) := by
        ext j
        simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hj, ht⟩
          by_cases hlt : j.val < k
          · exact Or.inr ⟨hlt, ht⟩
          · exact Or.inl (Fin.ext (show j.val = k by omega))
        · rintro (rfl | ⟨hj, ht⟩)
          · exact ⟨Nat.lt_succ_self k, hs⟩
          · exact ⟨by omega, ht⟩
      have hn : i ∉ prefixSet S k := by simp [prefixSet, i]
      simp [he, hs, Finset.card_insert_of_notMem hn]

private def support {m : Nat} (S : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => S i = true)

@[simp] private theorem mem_support {m : Nat} (S : Fin m → Bool) (i : Fin m) :
    i ∈ support S ↔ S i = true := by simp [support]

private theorem support_inj {m : Nat} {S T : Fin m → Bool} (h : support S = support T) : S = T := by
  funext i
  have he := Finset.ext_iff.mp h i
  simp only [mem_support] at he
  exact Bool.eq_iff_iff.mpr he

private theorem dim_card {n : Nat} (S : Fin (n - 1) → Bool) :
    cellDim S = (support S).card := by
  rw [cellDim, prefix_card]
  congr 1
  ext i
  simp [prefixSet, i.isLt]

@[simp] private theorem support_one (n : Nat) (i : Fin (n - 1)) :
    support (oneCell n i) = {i} := by ext k; simp [oneCell]

@[simp] private theorem support_two (n : Nat) (i j : Fin (n - 1)) :
    support (twoCell n i j) = {i, j} := by ext k; simp [twoCell]

end OMA.P_mo_183113

open OMA.P_mo_183113

theorem OMA.solution : type_of% @OMA.S_mo_183113.main := by
  refine ⟨realizes, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n S
    rw [dim_card, Finset.card_eq_zero]
    exact ⟨fun h => support_inj (by simpa [support] using h),
      fun h => by simp [h, support]⟩
  · intro n S
    rw [dim_card, Finset.card_eq_one]
    exact exists_congr (fun i => ⟨fun h => support_inj (by simpa using h),
      fun h => by simp [h]⟩)
  · intro n i j h
    simpa using congrArg support h
  · intro n S
    rw [dim_card, Finset.card_eq_two]
    constructor
    · rintro ⟨i, j, hij, h⟩
      have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨i, j, hlt, support_inj (by simpa using h)⟩
      · exact ⟨j, i, hlt, support_inj (by simpa [Finset.pair_comm j i] using h)⟩
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨i, j, fun h => by subst j; omega, support_two n i j⟩
  · intro n i₁ j₁ i₂ j₂ h₁ h₂ h
    have he : ({i₁, j₁} : Finset _) = {i₂, j₂} := by simpa using congrArg support h
    have hi : i₁ ∈ ({i₂, j₂} : Finset _) := he ▸ (by simp : i₁ ∈ ({i₁, j₁} : Finset _))
    have hj : j₁ ∈ ({i₂, j₂} : Finset _) := he ▸ (by simp : j₁ ∈ ({i₁, j₁} : Finset _))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    all_goals first | exact ⟨hi, hj⟩ | (subst i₁; subst j₁; omega)
  · intro n i j hij
    by_cases he : j.val = i.val + 1
    · simp [classifyTwoCell, boundaryWord, expSum, he]
    · have hfar : i.val + 2 ≤ j.val := by omega
      simp [classifyTwoCell, boundaryWord, expSum, he, hfar]
  · intro n hn
    have he : n - 1 = (n - 2) + 1 := by omega
    rw [he, choose2, choose2, ← Nat.choose_two_right, ← Nat.choose_two_right,
      Nat.choose_succ_succ', Nat.choose_one_right]
