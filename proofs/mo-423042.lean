import OMAStatements.S_mo_423042
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_423042

namespace OMA.P_mo_423042

open Equiv

noncomputable def basis {α : Type} (R : Type) [CommRing R] (σ : Perm α) :
    MonoidAlgebra R (Perm α) :=
  MonoidAlgebra.single σ 1

lemma move_swap {α R : Type} [DecidableEq α] [CommRing R]
    (σ : Perm α) (i t : α) :
    basis R σ * basis R (swap i t) = basis R (swap (σ i) (σ t)) * basis R σ := by
  simp only [basis, MonoidAlgebra.single_mul_single, one_mul, mul_swap_eq_swap_mul σ i t]

lemma sum_comm {α R : Type} [Fintype α] [DecidableEq α] [CommRing R]
    (σ : Perm α) (t : α) (P : α → Prop) [DecidablePred P]
    (ht : σ t = t) (hP : ∀ i, P (σ i) ↔ P i) :
    basis R σ * (∑ i, if P i then basis R (swap i t) else 0) =
      (∑ i, if P i then basis R (swap i t) else 0) * basis R σ := by
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Fintype.sum_equiv σ
  intro i
  by_cases hi : P i
  · simpa only [hi, (hP i).2 hi, if_true, ht] using move_swap (R := R) σ i t
  · have hn : ¬ P (σ i) := fun h => hi ((hP i).1 h)
    simp [hi, hn]

lemma fixed_ne {α : Type} (σ : Perm α) {t : α} (ht : σ t = t) (i : α) :
    σ i ≠ t ↔ i ≠ t := by
  calc
    σ i ≠ t ↔ σ i ≠ σ t := by rw [ht]
    _ ↔ i ≠ t := σ.injective.ne_iff

end OMA.P_mo_423042

open OMA.P_mo_423042 Equiv

theorem OMA.solution : type_of% @OMA.S_mo_423042.main := by
  intro R _ m
  let a : Fin (m + 2) := (Fin.last m).castSucc
  let b : Fin (m + 2) := Fin.last (m + 1)
  let S := basis R (swap a b)
  change (∀ σ : Perm (Fin (m + 2)), σ a = a → σ b = b →
      basis R σ * jmX1 R m = jmX1 R m * basis R σ ∧
      basis R σ * jmX2 R m = jmX2 R m * basis R σ ∧
      basis R σ * S = S * basis R σ) ∧
    S * S = 1 ∧ S * jmX2 R m - jmX1 R m * S = 1 ∧
    jmX1 R m * jmX2 R m = jmX2 R m * jmX1 R m
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  have hkb (k : Fin (m + 1)) : k.castSucc ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [b] at hv
    exact (Nat.ne_of_lt k.isLt) hv
  have hja (j : Fin m) : j.castSucc.castSucc ≠ a := by
    intro h
    have hv := congrArg Fin.val h
    simp [a] at hv
    exact (Nat.ne_of_lt j.isLt) hv
  have hx₁ : jmX1 R m =
      ∑ i : Fin (m + 2), if i ≠ a ∧ i ≠ b then basis R (swap i a) else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [show Fin.last (m + 1) = b from rfl, ne_self_iff_false,
      and_false, if_false, add_zero]
    rw [Fin.sum_univ_castSucc]
    simp only [show (Fin.last m).castSucc = a from rfl, ne_self_iff_false,
      false_and, if_false, add_zero]
    unfold jmX1
    apply Finset.sum_congr rfl
    intro j _
    rw [if_pos ⟨hja j, hkb j.castSucc⟩]
    rfl
  have hx₂ : jmX2 R m =
      ∑ i : Fin (m + 2), if i ≠ b then basis R (swap i b) else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [show Fin.last (m + 1) = b from rfl, ne_self_iff_false,
      if_false, add_zero]
    unfold jmX2
    apply Finset.sum_congr rfl
    intro k _
    rw [if_pos (hkb k)]
    rfl
  have comm₂ (σ : Perm (Fin (m + 2))) (hb : σ b = b) :
      basis R σ * jmX2 R m = jmX2 R m * basis R σ := by
    rw [hx₂]
    exact sum_comm σ b (· ≠ b) hb (fixed_ne σ hb)
  have sq : S * S = 1 := by
    simp [S, basis, MonoidAlgebra.one_def]
  refine ⟨?_, sq, ?_, ?_⟩
  · intro σ ha hb
    refine ⟨?_, comm₂ σ hb, ?_⟩
    · rw [hx₁]
      exact sum_comm σ a (fun i => i ≠ a ∧ i ≠ b) ha
        (fun i => and_congr (fixed_ne σ ha i) (fixed_ne σ hb i))
    · simpa only [S, ha, hb] using move_swap (R := R) σ a b
  · have split₂ : jmX2 R m =
        (∑ j : Fin m, basis R (swap j.castSucc.castSucc b)) + S := by
      unfold jmX2
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [split₂, mul_add, sq]
    have cross : S * (∑ j : Fin m, basis R (swap j.castSucc.castSucc b)) =
        jmX1 R m * S := by
      unfold jmX1
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      change S * basis R (swap j.castSucc.castSucc b) =
        basis R (swap j.castSucc.castSucc a) * S
      simpa only [S, swap_apply_right, swap_apply_of_ne_of_ne (hja j) (hkb j.castSucc)]
        using move_swap (R := R) (swap a b) j.castSucc.castSucc b
    rw [cross, add_comm _ 1, add_sub_cancel_right]
  · unfold jmX1
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact comm₂ (swap j.castSucc.castSucc a)
      (swap_apply_of_ne_of_ne (hkb j.castSucc).symm hab.symm)
