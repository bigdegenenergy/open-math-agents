import OMAStatements.S_mo_143629
import Mathlib.Data.List.Induction

open OMA.S_mo_143629

namespace OMA.P_mo_143629

def good (w : List Bool) : Prop :=
  Even w.length ∧ ∀ (k : ℕ) (h : 2 * k + 1 < w.length), w[2 * k + 1] = false

theorem good_nil : good [] := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  intro k h
  simp at h

theorem good_cons_cons (a b : Bool) (w : List Bool) :
    good (a :: b :: w) ↔ b = false ∧ good w := by
  have shift (k : ℕ) : 2 * (k + 1) + 1 = (2 * k + 1).succ.succ := by omega
  constructor
  · rintro ⟨he, hz⟩
    refine ⟨hz 0 (by simp), ?_, ?_⟩
    · obtain ⟨n, hn⟩ := he
      simp only [List.length_cons] at hn
      exact ⟨n - 1, by omega⟩
    · intro k hk
      have h := hz (k + 1) (by simp only [List.length_cons]; omega)
      simpa only [shift, List.getElem_cons_succ] using h
  · rintro ⟨rfl, he, hz⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨n, hn⟩ := he
      refine ⟨n + 1, ?_⟩
      simp only [List.length_cons]
      omega
    · intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        have hl : 2 * k + 1 < w.length := by
          simp only [List.length_cons] at hk
          omega
        simpa only [shift, List.getElem_cons_succ] using hz k hl

theorem base_iff (x : List Bool) : x ∈ baseLang ↔ ∃ a : Bool, x = [a, false] := by
  change (x = [true, false] ∨ x = [false, false]) ↔ _
  constructor
  · rintro (rfl | rfl)
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  · rintro ⟨a, rfl⟩
    cases a
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem good_flatten (L : List (List Bool)) (h : ∀ x ∈ L, x ∈ baseLang) :
    good L.flatten := by
  induction L with
  | nil => exact good_nil
  | cons x L ih =>
    obtain ⟨a, rfl⟩ := (base_iff x).mp (h x (List.mem_cons_self ..))
    exact (good_cons_cons a false L.flatten).mpr
      ⟨rfl, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem mem_of_good (w : List Bool) (h : good w) : w ∈ R0 := by
  induction w using List.twoStepInduction with
  | nil => exact Language.nil_mem_kstar _
  | singleton x =>
    obtain ⟨n, hn⟩ := h.1
    simp only [List.length_cons, List.length_nil] at hn
    omega
  | cons_cons a b w ih =>
    obtain ⟨rfl, hw⟩ := (good_cons_cons a b w).mp h
    obtain ⟨L, hL, hm⟩ := Language.mem_kstar.mp (ih hw)
    apply Language.mem_kstar.mpr
    refine ⟨[a, false] :: L, ?_, ?_⟩
    · exact congrArg (fun t => a :: false :: t) hL
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (base_iff _).mpr ⟨a, rfl⟩
      · exact hm x hx

end OMA.P_mo_143629

open OMA.P_mo_143629

theorem OMA.solution : type_of% @OMA.S_mo_143629.main := by
  intro w
  change w ∈ R0 ↔ good w
  constructor
  · intro h
    obtain ⟨L, rfl, hm⟩ := Language.mem_kstar.mp h
    exact good_flatten L hm
  · exact mem_of_good w
