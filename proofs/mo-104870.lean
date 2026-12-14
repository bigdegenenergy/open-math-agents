import OMAStatements.S_mo_104870
import Mathlib

open OMA.S_mo_104870 Finset
open scoped BigOperators

namespace OMA.P_mo_104870

lemma fs {n} (f : Fin n → ℚ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl

lemma fc {n} (p : Fin n → Bool) :
    (finCount p : ℚ) = ∑ i, if p i then (1 : ℚ) else 0 := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [finCount, Nat.cast_add, Fin.sum_univ_castSucc, ih]
    change _ + ((if p (Fin.last n) then 1 else 0 : ℕ) : ℚ) =
      _ + (if p (Fin.last n) then 1 else 0)
    cases p (Fin.last n) <;> simp

lemma adj {n d} (G : RegGraph n d) (v : Fin n → ℚ) (i) :
    adjMul G v i = ∑ j, (if G.adj i j then (1 : ℚ) else 0) * v j := by
  rw [adjMul, fs]
  apply sum_congr rfl
  intro j _
  split <;> simp_all

lemma selfAdj {n d} (G : RegGraph n d) (u v : Fin n → ℚ) :
    innerProd (adjMul G u) v = innerProd u (adjMul G v) := by
  simp only [innerProd, fs, adj, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [G.symm j i]
  ring

lemma constAdj {n d} (G : RegGraph n d) (i) :
    adjMul G (fun _ => 1) i = (d : ℚ) := by
  simp only [adj, mul_one, ← fc, G.deg_eq]

lemma spectral {n d} (G : RegGraph n d) (l : ℚ) (v : Fin n → ℚ)
    (h : IsEigenvector G l v) : l * l ≤ (d : ℚ) * d := by
  obtain ⟨j, hj⟩ := h.1
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun k => |v k|) ⟨j, mem_univ _⟩
  have hp : 0 < |v i| := (abs_pos.mpr hj).trans_le (hi j (mem_univ _))
  have hb : |l| * |v i| ≤ (d : ℚ) * |v i| := calc
    _ = |adjMul G v i| := by rw [h.2 i, abs_mul]
    _ ≤ ∑ k, |(if G.adj i k then (1 : ℚ) else 0) * v k| := by
      rw [adj]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, (if G.adj i k then (1 : ℚ) else 0) * |v i| := by
      apply sum_le_sum
      intro k hk
      split <;> simpa using (hi k hk)
    _ = _ := by rw [← sum_mul, ← fc, G.deg_eq]
  have hl := le_of_mul_le_mul_right hb hp
  simpa [← abs_mul, abs_of_nonneg (mul_self_nonneg l),
    abs_of_nonneg (mul_self_nonneg (d : ℚ))] using
    mul_le_mul hl hl (abs_nonneg l) (Nat.cast_nonneg d)

lemma zeroMean {n d} (G : RegGraph n d) (l : ℚ) (v : Fin n → ℚ)
    (h : IsEigenvector G l v) (hl : l ≠ (d : ℚ)) : finSum v = 0 := by
  have hh := selfAdj G v (fun _ => 1)
  simp only [innerProd, fs, mul_one, h.2, constAdj, ← mul_sum, ← sum_mul] at hh
  rw [fs]
  exact (mul_eq_zero.mp (show (l - d) * (∑ i, v i) = 0 by rw [sub_mul, hh, mul_comm, sub_self])).resolve_left
    (sub_ne_zero.mpr hl)

lemma cauchy {α : Type*} (s : Finset α) (f : α → ℚ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℚ) * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℚ)) f

lemma coordBounds (n : ℕ) (v : Fin n → ℚ) (h : finSum v = 0) :
    (1 ≤ n → ∃ i : Fin n, normSq v ≤ (n : ℚ) * (v i * v i)) ∧
    (1 ≤ n → ∀ i : Fin n, (n : ℚ) * (v i * v i) ≤ ((n - 1 : ℕ) : ℚ) * normSq v) ∧
    normSq v * normSq v ≤ (n : ℚ) * fourthSum v := by
  simp only [fs] at h
  simp only [normSq, fourthSum, fs]
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => v j * v j)
      ⟨⟨0, hn⟩, mem_univ _⟩
    exact ⟨i, (sum_le_sum hi).trans_eq (by simp [nsmul_eq_mul])⟩
  · intro hn i
    have hv := sum_erase_add univ v (mem_univ i)
    rw [h] at hv
    have he := sum_erase_add univ (fun j => v j * v j) (mem_univ i)
    have hc := cauchy (univ.erase i) v
    have hn' : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub hn
    have hcard : ((univ : Finset (Fin n)).erase i).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    simp only [hcard, hn', pow_two] at hc
    rw [show (∑ j ∈ univ.erase i, v j) = -v i by linarith] at hc
    rw [hn', ← he]
    rw [neg_mul_neg] at hc
    nlinarith only [hc]
  · simpa [pow_two] using cauchy univ (fun i => v i * v i)

lemma cliqueEig (d : ℕ) (v : Fin (d + 1) → ℚ)
    (hv : ∃ i, v i ≠ 0) (hz : finSum v = 0) :
    IsEigenvector (completeRegGraph d) (-1) v := by
  refine ⟨hv, fun i => ?_⟩
  rw [adjMul, fs]
  have hs : (∑ j, if (completeRegGraph d).adj i j then v j else 0) =
      ∑ j, (v j - if i = j then v j else 0) := by
    apply sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j; simp [completeRegGraph]
    · have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp [completeRegGraph, hn, h]
  rw [hs, sum_sub_distrib, Fintype.sum_ite_eq, ← fs, hz]
  ring

lemma twoFlat (d : ℕ) :
    ∃ v : Fin ((d + 1) + (d + 1)) → ℚ,
      IsEigenvector (twoCliqueGraph d) (d : ℚ) v ∧ finSum v = 0 ∧
      (((d + 1) + (d + 1) : ℕ) : ℚ) * fourthSum v = normSq v * normSq v := by
  let v : Fin ((d + 1) + (d + 1)) → ℚ := fun i => if i.val < d + 1 then 1 else -1
  have hh (i j) (h : (twoCliqueGraph d).adj i j = true) : v j = v i := by
    change decide (_ ∧ ((i.val < d + 1 ∧ j.val < d + 1) ∨
      (d + 1 ≤ i.val ∧ d + 1 ≤ j.val))) = true at h
    rcases (of_decide_eq_true h).2 with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · simp only [v, if_pos hi, if_pos hj]
    · simp only [v, if_neg (Nat.not_lt.mpr hi), if_neg (Nat.not_lt.mpr hj)]
  have hsq (i) : v i * v i = 1 := by simp only [v]; split <;> norm_num
  refine ⟨v, ⟨⟨0, by simp [v]⟩, fun i => ?_⟩, ?_, ?_⟩
  · rw [adj, ← constAdj (twoCliqueGraph d) i, adj, sum_mul]
    apply sum_congr rfl
    intro j _
    cases h : (twoCliqueGraph d).adj i j <;> simp [h, hh i j]
  · rw [fs, Fin.sum_univ_add]
    have hR (j : Fin (d + 1)) : ¬ d + 1 + j.val < d + 1 := by omega
    simp only [v, Fin.val_castAdd, Fin.val_natAdd, if_neg (hR _), if_pos (Fin.isLt _)]
    simp [nsmul_eq_mul]
  · simp [normSq, fourthSum, fs, hsq, nsmul_eq_mul]

lemma twoSparse (d : ℕ) (hd : 3 ≤ d) :
    ∃ v : Fin ((d + 1) + (d + 1)) → ℚ,
      IsEigenvector (twoCliqueGraph d) (-1) v ∧ normSq v = 2 ∧ fourthSum v = 2 := by
  let a : Fin ((d + 1) + (d + 1)) := ⟨0, by omega⟩
  let b : Fin ((d + 1) + (d + 1)) := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  let v : Fin ((d + 1) + (d + 1)) → ℚ :=
    fun j => (if j = a then 1 else 0) - (if j = b then 1 else 0)
  have hsq (j) : v j * v j = (if j = a then 1 else 0) + (if j = b then 1 else 0) := by
    by_cases ha : j = a <;> by_cases hb : j = b
    · exact (hab (ha.symm.trans hb)).elim
    all_goals norm_num [v, ha, hb, hab, Ne.symm hab]
  refine ⟨v, ⟨⟨a, by simp [v, hab]⟩, fun i => ?_⟩, ?_, ?_⟩
  · simp only [adj, v, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
    have hadj (j : Fin ((d + 1) + (d + 1))) (hj : j.val < d + 1) :
        (twoCliqueGraph d).adj i j = decide (i ≠ j ∧ i.val < d + 1) := by
      apply decide_eq_decide.mpr
      have hj' : ¬ d + 1 ≤ j.val := by omega
      simp only [hj, hj', and_true, and_false, or_false]
      exact and_congr (not_congr ⟨Fin.ext, congrArg Fin.val⟩) Iff.rfl
    have ha : a.val < d + 1 := by change 0 < d + 1; omega
    have hb : b.val < d + 1 := by change 1 < d + 1; omega
    rw [hadj a ha, hadj b hb]
    by_cases hi : i.val < d + 1
    · by_cases hia : i = a <;> by_cases hib : i = b <;> norm_num [hi, hia, hib, hab, Ne.symm hab, show 0 < d by omega]
    · have hia : i ≠ a := by intro h; subst i; exact hi (by simp [a])
      have hib : i ≠ b := by intro h; subst i; exact hi (by change 1 < d + 1; omega)
      simp [hi, hia, hib]
  · norm_num [normSq, fs, hsq, sum_add_distrib, Fintype.sum_ite_eq']
  · have hfour (j) : (v j * v j) * (v j * v j) = v j * v j := by
      rw [hsq]
      by_cases ha : j = a <;> by_cases hb : j = b
      · exact (hab (ha.symm.trans hb)).elim
      all_goals norm_num [ha, hb, hab, Ne.symm hab]
    simp only [fourthSum, fs, hfour]
    norm_num [hsq, sum_add_distrib, Fintype.sum_ite_eq']

end OMA.P_mo_104870

open OMA.P_mo_104870

theorem OMA.solution : type_of% @OMA.S_mo_104870.main := by
  refine ⟨fun _ _ G => ⟨selfAdj G, constAdj G, spectral G, zeroMean G⟩,
    coordBounds, cliqueEig, ?_, ?_, ?_, fun d hd => ⟨twoFlat d, twoSparse d hd⟩⟩
  · let v : Fin 4 → ℚ := fun i => if i.val < 2 then 1 else -1
    exact ⟨v, ⟨⟨0, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩
  · let v : Fin 4 → ℚ := fun i => if i.val = 0 then 3 else -1
    exact ⟨v, ⟨⟨0, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩
  · let v : Fin 8 → ℚ := fun i => if i.val < 4 then 1 else -1
    exact ⟨v, ⟨⟨0, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
