import OMAStatements.S_mo_327692

open OMA.S_mo_327692

namespace OMA.P_mo_327692

open DihedralGroup Finset PowerSeries

def wordProd {n : ℕ} (w : Fin n → Fin 2) : DihedralGroup 3 :=
  (List.ofFn fun i => gen (w i)).prod

theorem wordProd_succ {n : ℕ} (w : Fin (n + 1) → Fin 2) :
    wordProd w = gen (w 0) * wordProd (Fin.tail w) := by
  rw [wordProd, List.ofFn_succ, List.prod_cons]
  rfl

theorem wordProd_cons {n : ℕ} (a : Fin 2) (w : Fin n → Fin 2) :
    wordProd (Fin.cons a w) = gen a * wordProd w := by
  rw [wordProd_succ]
  simp

theorem shape (n : ℕ) :
    (∀ w : Fin (2 * n) → Fin 2, ∃ i, wordProd w = r i) ∧
    (∀ w : Fin (2 * n + 1) → Fin 2, ∃ i, wordProd w = sr i) := by
  induction n with
  | zero =>
    constructor
    · intro w
      exact ⟨0, by simp [wordProd]⟩
    · intro w
      exact ⟨(w 0 : ℕ), by simp [wordProd, gen, List.ofFn_succ]⟩
  | succ n ih =>
    have even : ∀ w : Fin (2 * (n + 1)) → Fin 2, ∃ i, wordProd w = r i := by
      intro w
      obtain ⟨i, hi⟩ := ih.2 (Fin.tail w)
      rw [wordProd_succ, hi, gen, sr_mul_sr]
      exact ⟨_, rfl⟩
    refine ⟨even, fun w => ?_⟩
    obtain ⟨i, hi⟩ := even (Fin.tail w)
    rw [wordProd_succ, hi, gen, sr_mul_r]
    exact ⟨_, rfl⟩

def count (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Fin 2 => wordProd w = 1).card

def hit (g : DihedralGroup 3) : ℕ := if g = 1 then 1 else 0

theorem count_sum (n : ℕ) : count n = ∑ w : Fin n → Fin 2, hit (wordProd w) := by
  simp [count, hit]

theorem sum_words (n : ℕ) (f : DihedralGroup 3 → ℕ) :
    (∑ w : Fin (n + 1) → Fin 2, f (wordProd w)) =
      ∑ w : Fin n → Fin 2, ∑ a : Fin 2, f (gen a * wordProd w) := by
  let e : (Fin n → Fin 2) × Fin 2 ≃ (Fin (n + 1) → Fin 2) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Fin 2))
  rw [← e.sum_comp (fun w => f (wordProd w)), Fintype.sum_prod_type]
  change (∑ w : Fin n → Fin 2, ∑ a : Fin 2, f (wordProd (Fin.cons a w))) = _
  simp only [wordProd_cons]

theorem pair_hits : ∀ i : ZMod 3,
    (∑ b : Fin 2, ∑ a : Fin 2, hit (gen a * (gen b * r i))) = hit (r i) + 1 := by
  simp only [Fin.sum_univ_two]
  decide +kernel

theorem count_step (n : ℕ) : count (2 * (n + 1)) = count (2 * n) + 4 ^ n := by
  change count (2 * n + 1 + 1) = _
  rw [count_sum (2 * n + 1 + 1), sum_words (2 * n + 1) hit,
    sum_words (2 * n) (fun g => ∑ a : Fin 2, hit (gen a * g))]
  calc
    _ = ∑ w : Fin (2 * n) → Fin 2, (hit (wordProd w) + 1) := by
      apply Finset.sum_congr rfl
      intro w _
      obtain ⟨i, hi⟩ := (shape n).1 w
      rw [hi, pair_hits]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← count_sum]
      simp [Fintype.card_pi, pow_mul]

theorem count_even (n : ℕ) : 3 * count (2 * n) = 2 + 4 ^ n := by
  induction n with
  | zero => norm_num [count, wordProd, Fintype.card_pi]
  | succ n ih =>
    rw [count_step, Nat.mul_add, ih, pow_succ]
    omega

theorem count_odd (n : ℕ) : count (2 * n + 1) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨i, hi⟩ := (shape n).2 w
  have h := (Finset.mem_filter.mp hw).2
  rw [hi, DihedralGroup.one_def] at h
  cases h

def geo (a : ℚ) (n : ℕ) : ℚ := if n % 2 = 0 then a ^ (n / 2) else 0

theorem geo_step (a : ℚ) (n : ℕ) : geo a (n + 2) = a * geo a n := by
  have hm : (n + 2) % 2 = n % 2 := by omega
  have hd : (n + 2) / 2 = n / 2 + 1 := by omega
  rw [geo, geo, hm, hd]
  split <;> simp [pow_succ']

theorem geo_inv (a : ℚ) :
    PowerSeries.mk (geo a) = (1 - C a * (X : PowerSeries ℚ) ^ 2)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp : constantCoeff
    (1 - C a * (X : PowerSeries ℚ) ^ 2) ≠ 0)).mpr
  rw [mul_comm, sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  simp only [map_sub, coeff_mk, coeff_C_mul, coeff_X_pow_mul', coeff_one]
  rcases n with _ | _ | n
  · simp [geo]
  · simp [geo]
  · simp [geo_step]

end OMA.P_mo_327692

open OMA.P_mo_327692 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_327692.main := by
  have two : C (2 : ℚ) = 2 := map_ofNat C 2
  have four : C (4 : ℚ) = 4 := map_ofNat C 4
  have hOne : PowerSeries.mk (geo 1) = (1 - (X : PowerSeries ℚ) ^ 2)⁻¹ := by
    simpa only [map_one, one_mul] using geo_inv 1
  change PowerSeries.mk (fun n => (count n : ℚ)) = _
  rw [← two, ← four, ← hOne, ← geo_inv 4]
  apply PowerSeries.ext
  intro n
  simp only [coeff_mk, coeff_C_mul, map_add]
  have hn : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  generalize n / 2 = k at hn
  rcases hn with rfl | rfl
  · have hm : 2 * k % 2 = 0 := by omega
    have hd : 2 * k / 2 = k := by omega
    simp [geo, hm, hd]
    have h : (3 : ℚ) * count (2 * k) = 2 + 4 ^ k := by exact_mod_cast count_even k
    linarith only [h]
  · have hm : (2 * k + 1) % 2 ≠ 0 := by omega
    simp [geo, hm, count_odd]
