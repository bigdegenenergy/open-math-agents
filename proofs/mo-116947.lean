import OMAStatements.S_mo_116947

open OMA.S_mo_116947

namespace OMA.P_mo_116947

lemma mass_single (x : ℝ) (n : ℕ) : massOf (Finsupp.single x n) = n :=
  Finsupp.sum_single_index (h := fun _ k => k) rfl

lemma moment_single (x : ℝ) (n : ℕ) : momentOf (Finsupp.single x n) = (n : ℝ) * x :=
  Finsupp.sum_single_index (h := fun y (k : ℕ) => (k : ℝ) * y) (by simp)

lemma mass_add (D E : ℝ →₀ ℕ) : massOf (D + E) = massOf D + massOf E :=
  Finsupp.sum_add_index' (h := fun _ k => k) (fun _ => rfl) (fun _ _ _ => rfl)

lemma moment_add (D E : ℝ →₀ ℕ) : momentOf (D + E) = momentOf D + momentOf E :=
  Finsupp.sum_add_index' (h := fun x (k : ℕ) => (k : ℝ) * x)
    (fun _ => by simp) (fun _ _ _ => by rw [Nat.cast_add, add_mul])

lemma mass_compress (D : ℝ →₀ ℕ) : massOf (compress D) = massOf D :=
  mass_single _ _

lemma moment_compress (D : ℝ →₀ ℕ) : momentOf (compress D) = momentOf D := by
  by_cases h : massOf D = 0
  · have hD : D = 0 := (Finsupp.degree_eq_zero_iff D).mp h
    rw [compress, moment_single, h, Nat.cast_zero, zero_mul, hD]
    simp [momentOf]
  · have hn : (massOf D : ℝ) ≠ 0 := by exact_mod_cast h
    rw [compress, moment_single, center, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

end OMA.P_mo_116947

open OMA.P_mo_116947

theorem OMA.solution : type_of% @OMA.S_mo_116947.main := by
  refine ⟨mass_compress, ?_, ?_⟩
  · intro D E
    have hm : massOf (compress D + compress E) = massOf (D + E) := by
      simp only [mass_add, mass_compress]
    have ht : momentOf (compress D + compress E) = momentOf (D + E) := by
      simp only [moment_add, moment_compress]
    change Finsupp.single (center (D + E)) (massOf (D + E)) =
      Finsupp.single (center (compress D + compress E)) (massOf (compress D + compress E))
    rw [center, center, hm, ht]
  · intro p q
    simp only [compress, center, mass_add, mass_single, moment_add, moment_single]
    norm_num [div_eq_mul_inv, mul_comm]
