import OMAStatements.S_mo_288146
import Mathlib

open OMA.S_mo_288146

namespace OMA.P_mo_288146

theorem pos {d : Nat} (C : ConstructibleVerdierCtx d) (M : C.Obj)
    (h : SatisfiesSupport C M) (i : Int) (hi : 0 < i) : C.suppDim M i = none := by
  have hs := h i
  cases he : C.suppDim M i with
  | none => rfl
  | some s =>
    rw [he] at hs
    change (s : Int) ≤ -i at hs
    omega

theorem lowAux {d : Nat} (C : ConstructibleVerdierCtx d) (i : Int)
    (hi : i < -(d : Int)) (n : Nat) (M : C.Obj) (hs : SatisfiesSupport C M)
    (hb : ∀ j : Int, j < 1 - (n : Int) → C.suppDim M j = none) :
    C.suppDim (C.dual M) i = none := by
  induction n generalizing M with
  | zero =>
    apply C.dual_zero_sheaf M
    intro j
    by_cases hj : 0 < j
    · exact pos C M hs j hj
    · exact hb j (by omega)
  | succ n ih =>
    let a : Int := -(n : Int)
    have ha : ∀ j : Int, j < a → C.suppDim M j = none := by
      intro j hj
      exact hb j (by dsimp [a] at hj; omega)
    apply C.trunc_dual_exact_mid M a i ha
    · apply ih (C.truncGt M a)
      · intro j
        rw [C.suppDim_truncGt]
        split_ifs
        · exact hs j
        · trivial
      · intro j hj
        rw [C.suppDim_truncGt, if_neg (by dsimp [a]; omega)]
    · rw [C.suppDim_dual_shift]
      have hc : ∀ j : Int, j ≠ 0 → C.suppDim (C.cohAt M a) j = none := by
        intro j hj
        simp [C.suppDim_cohAt, hj]
      cases he : C.suppDim M a with
      | none =>
        apply C.dual_zero_sheaf
        intro j
        simp [C.suppDim_cohAt, he]
      | some s =>
        have hsd := C.suppDim_le_dim M a s he
        have hsa := hs a
        rw [he] at hsa
        change (s : Int) ≤ -a at hsa
        exact C.dual_sheaf_vanish_low (C.cohAt M a) s hc
          (by simp [C.suppDim_cohAt, he]) _ (by omega)

theorem low {d : Nat} (C : ConstructibleVerdierCtx d) (M : C.Obj)
    (hs : SatisfiesSupport C (C.dual M)) (i : Int) (hi : i < -(d : Int)) :
    C.suppDim M i = none := by
  obtain ⟨a, b, hb⟩ := C.bounded (C.dual M)
  rw [← C.suppDim_dual_dual M i]
  apply lowAux C i hi (1 - a).toNat (C.dual M) hs
  intro j hj
  exact hb j (Or.inl (by omega))

theorem curve (C : ConstructibleVerdierCtx 1) (M : C.Obj) (h : IsPerverse C M) :
    (∀ i : Int, i ≠ -1 → i ≠ 0 → C.suppDim M i = none) ∧
    suppDimLe (C.suppDim M 0) 0 ∧
    C.suppDim (C.dual (C.cohAt M (-1))) 0 = none ∧
    ¬ HasPointSupportedSubsheaf C (C.cohAt M (-1)) := by
  have ht : ∀ j : Int, j ≠ 0 → C.suppDim (C.truncGt M (-1)) j = none := by
    intro j hj
    rw [C.suppDim_truncGt]
    split_ifs with ha
    · exact pos C M h.1 j (by omega)
    · rfl
  have hz := C.trunc_dual_exact_right M (-1) 1
    (fun j hj => low C M h.2 j (by exact hj))
    (pos C (C.dual M) h.2 1 (by decide))
    (C.dual_sheaf_vanish_pos (C.truncGt M (-1)) ht 2 (by decide))
  rw [C.suppDim_dual_shift] at hz
  change C.suppDim (C.dual (C.cohAt M (-1))) 0 = none at hz
  refine ⟨?_, by simpa using h.1 0, hz, ?_⟩
  · intro i h₁ h₀
    by_cases hi : 0 < i
    · exact pos C M h.1 i hi
    · exact low C M h.2 i (by omega)
  · rintro ⟨S, Q, hseq, hS⟩
    have hc := C.ses_concentrated S (C.cohAt M (-1)) Q hseq
    exact C.dual_point_sheaf_nonzero S hc.1 hS
      (C.ses_dual_exact S (C.cohAt M (-1)) Q hseq hz
        (C.dual_sheaf_vanish_pos Q hc.2.2 1 (by decide)))

structure Complex where
  has : Int → Bool → Bool
  bounded : ∃ a b : Int, ∀ i, (i < a ∨ b < i) → ∀ k, has i k = false

def dim (M : Complex) (i : Int) : Option Nat :=
  if M.has i true then some 1 else if M.has i false then some 0 else none

theorem dim_none (M : Complex) (i : Int) : dim M i = none ↔ ∀ k, M.has i k = false := by
  cases h₁ : M.has i true <;> cases h₀ : M.has i false <;>
    simp [dim, h₁, h₀, Bool.forall_bool]

def shift (M : Complex) (m : Int) : Complex where
  has i k := M.has (i + m) k
  bounded := by
    obtain ⟨a, b, h⟩ := M.bounded
    exact ⟨a - m, b - m, fun i hi => h (i + m) (by omega)⟩

def dual (M : Complex) : Complex where
  has i k := M.has (-i - if k then 2 else 0) k
  bounded := by
    obtain ⟨a, b, h⟩ := M.bounded
    refine ⟨-b - 2, -a, fun i hi k => h _ ?_ k⟩
    cases k <;> simp <;> omega

def coh (M : Complex) (a : Int) : Complex where
  has i k := if i = 0 then M.has a k else false
  bounded := ⟨0, 0, fun i hi k => if_neg (by omega)⟩

def trunc (M : Complex) (a : Int) : Complex where
  has i k := if a < i then M.has i k else false
  bounded := by
    obtain ⟨l, u, h⟩ := M.bounded
    exact ⟨l, u, fun i hi k => by simp [h i hi k]⟩

theorem source_zero (F : Complex) (h : ∀ i : Int, i ≠ 0 → dim F i = none)
    (i : Int) (k : Bool) (hi : F.has i k ≠ false) : i = 0 := by
  by_contra hn
  exact hi ((dim_none F i).mp (h i hn) k)

def model : ConstructibleVerdierCtx 1 where
  Obj := Complex
  suppDim := dim
  suppDim_le_dim := by
    intro M i s h
    unfold dim at h
    split_ifs at h <;> simp_all <;> omega
  bounded := by
    intro M
    obtain ⟨a, b, h⟩ := M.bounded
    exact ⟨a, b, fun i hi => (dim_none M i).mpr (h i hi)⟩
  dual := dual
  shift := shift
  suppDim_shift := by intros; rfl
  suppDim_dual_dual := by
    intros
    simp [dim, dual]
  suppDim_dual_shift := by
    intro M m i
    have h₁ : -i - 2 + m = -(i - m) - 2 := by omega
    have h₀ : -i + m = -(i - m) := by omega
    simp [dim, dual, shift, h₁, h₀]
  cohAt := coh
  suppDim_cohAt := by
    intros M a i
    by_cases h : i = 0 <;> simp [dim, coh, h]
  truncGt := trunc
  suppDim_truncGt := by
    intros M a i
    by_cases h : a < i <;> simp [dim, trunc, h]
  dual_sheaf_vanish_pos := by
    intro F h p hp
    apply (dim_none _ _).mpr
    intro k
    apply (dim_none F _).mp (h _ (by cases k <;> simp <;> omega))
  dual_sheaf_vanish_low := by
    intro F s h hs p hp
    apply (dim_none _ _).mpr
    intro k
    change F.has (-p - if k then 2 else 0) k = false
    by_contra hn
    have hz := source_zero F h _ k hn
    cases k with
    | false => simp at hz; omega
    | true =>
      change -p - 2 = 0 at hz
      change F.has (-p - 2) true ≠ false at hn
      rw [hz] at hn
      simp [dim, Bool.eq_true_of_not_eq_false hn] at hs
      omega
  dual_zero_sheaf := by
    intro F h p
    exact (dim_none _ _).mpr (fun k => (dim_none F _).mp (h _) k)
  dual_point_sheaf_nonzero := by
    intro S _ hs h
    have h₀ := (dim_none _ _).mp h false
    change S.has (-0 - if false then 2 else 0) false = false at h₀
    simp at h₀
    simp [dim, h₀] at hs
  trunc_dual_exact_mid := by
    intro M a i h ht hc
    apply (dim_none _ _).mpr
    intro k
    let j : Int := -i - if k then 2 else 0
    change M.has j k = false
    rcases lt_trichotomy j a with hj | hj | hj
    · exact (dim_none M j).mp (h j hj) k
    · have hh := (dim_none _ _).mp hc k
      change (if j + -a = 0 then M.has a k else false) = false at hh
      simpa [hj] using hh
    · have hh := (dim_none _ _).mp ht k
      change (if a < j then M.has j k else false) = false at hh
      simpa [hj] using hh
  trunc_dual_exact_right := by
    intro M a i _ h _
    apply (dim_none _ _).mpr
    intro k
    let j : Int := -i - if k then 2 else 0
    change (if j + -a = 0 then M.has a k else false) = false
    split_ifs with hj
    · have he : j = a := by omega
      have hh := (dim_none _ _).mp h k
      change M.has j k = false at hh
      simpa [he] using hh
    · rfl
  IsShortExactSheaf S F Q :=
    S = F ∧ (∀ i : Int, i ≠ 0 → dim F i = none) ∧ (∀ i : Int, dim Q i = none)
  ses_concentrated := by
    rintro S F Q ⟨rfl, hF, hQ⟩
    exact ⟨hF, hF, fun i _ => hQ i⟩
  ses_dual_exact := by
    rintro S F Q ⟨rfl, _, _⟩ h _
    exact h

def single (a : Int) (k : Bool) : Complex where
  has i b := decide (i = a ∧ b = k)
  bounded := ⟨a, a, fun i hi b => by simp [show i ≠ a by omega]⟩

def zero : Complex where
  has _ _ := false
  bounded := ⟨0, 0, fun _ _ _ => rfl⟩

theorem exampleModel :
    ∃ (C : ConstructibleVerdierCtx 1) (M_loc M_sky M_bad : C.Obj),
      IsPerverse C M_loc ∧ C.suppDim M_loc (-1) = some 1 ∧ C.suppDim M_loc 0 = none ∧
      IsPerverse C M_sky ∧ C.suppDim M_sky 0 = some 0 ∧ C.suppDim M_sky (-1) = none ∧
      SatisfiesSupport C M_bad ∧
      (∀ i : Int, i ≠ -1 → i ≠ 0 → C.suppDim M_bad i = none) ∧
      HasPointSupportedSubsheaf C (C.cohAt M_bad (-1)) ∧ ¬ IsPerverse C M_bad := by
  refine ⟨model, single (-1) true, single 0 false, single (-1) false,
    ?_, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro i <;>
      simp [model, dim, single, dual, suppDimLe] <;> split_ifs <;> simp_all <;> omega
  · constructor <;> intro i <;>
      simp [model, dim, single, dual, suppDimLe] <;> split_ifs <;> simp_all <;> omega
  · intro i
    simp [model, dim, single, suppDimLe]
    split_ifs <;> simp_all
  · intro i hi _
    simp [model, dim, single, hi]
  · refine ⟨coh (single (-1) false) (-1), zero, ⟨rfl, ?_, fun _ => rfl⟩, rfl⟩
    intro i hi
    simp [model, dim, coh, hi]
  · intro h
    have hp := h.2 1
    change (0 : Int) ≤ -1 at hp
    omega

end OMA.P_mo_288146

open OMA.P_mo_288146

theorem OMA.solution : type_of% @OMA.S_mo_288146.main := ⟨@pos, @low, curve, exampleModel⟩
