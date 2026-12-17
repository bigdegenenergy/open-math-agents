import OMAStatements.S_mo_290654
import Mathlib

open OMA.S_mo_290654

namespace OMA.P_mo_290654

open Polynomial

lemma ratPow_eq (x : Rat) (n : Nat) : ratPow x n = x ^ n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih => simp [ratPow, ih, pow_succ]

lemma ratSum_eq (l : List Rat) : ratSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ratSum, ih]

lemma ratProd_eq (l : List Rat) : ratProd l = l.prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ratProd, ih]

lemma two_pow_inj : Function.Injective (fun g : Nat => (2 : Rat) ^ g) :=
  pow_right_injective₀ (by norm_num) (by norm_num)

def ws (k : Nat) : List Rat := (1 / 2 : Rat) :: List.replicate k 1

lemma frobGenus_ws (k g : Nat) : frobGenus (ws k) g = (k : Rat) + 2 ^ g / 2 := by
  simp [frobGenus, ws, ratSum_eq, ratPow_eq, List.sum_replicate]
  ring

def b (g : Nat) : Rat := -(2 ^ g / 2)

lemma b_inj : Function.Injective b := by
  intro x y h
  apply two_pow_inj
  simp only [b, neg_inj] at h
  have := congrArg (· * 2) h
  simpa using this

lemma frobSurface_ws (k : Nat) (M : List Nat) :
    frobSurface (ws k) M =
      eval (k : Rat) (((M : Multiset Nat).map b).map (fun a => X - C a)).prod := by
  rw [frobSurface, ratProd_eq, Multiset.map_map, Multiset.map_coe, Multiset.prod_coe,
    eval_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  simp [frobGenus_ws, b]

end OMA.P_mo_290654

open OMA.P_mo_290654 in
theorem OMA.solution : type_of% @OMA.S_mo_290654.main := by
  refine ⟨⟨1 / 2, by norm_num, ?_⟩, ?_, ?_⟩
  · intro g₁ g₂ h
    have h' : (1 / 2 : Rat) * 2 ^ g₁ = 1 / 2 * 2 ^ g₂ := by
      simpa [frobGenus, ratSum_eq, ratPow_eq] using h
    apply two_pow_inj
    simpa using h'
  · intro θ hθ
    simp [frobSurface, frobGenus, ratProd_eq, ratSum_eq, ratPow_eq]
    field_simp
  · intro M₁ M₂ h g
    have hp : (((M₁ : Multiset Nat).map b).map (fun a => Polynomial.X - Polynomial.C a)).prod
        = (((M₂ : Multiset Nat).map b).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono (s := Set.range (fun k : Nat => (k : Rat)))
      · rintro _ ⟨k, rfl⟩
        have := h (ws k) (by simp [ws])
        rw [frobSurface_ws, frobSurface_ws] at this
        exact this
      · exact Set.infinite_range_of_injective Nat.cast_injective
    have hr := congrArg Polynomial.roots hp
    rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hr
    have hm := Multiset.map_injective b_inj hr
    have := congrArg (Multiset.count g) hm
    simpa using this
