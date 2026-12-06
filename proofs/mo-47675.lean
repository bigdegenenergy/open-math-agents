import OMAStatements.S_mo_47675

open OMA.S_mo_47675
open Finset Filter Matrix
open scoped Topology BigOperators Matrix

namespace OMA.P_mo_47675

lemma denom_pos (m : ℕ) : (0 : ℝ) < (m : ℝ) + L + R := by
  unfold L R
  positivity

lemma denom_ne_zero (m : ℕ) : (m : ℝ) + L + R ≠ 0 :=
  ne_of_gt (denom_pos m)

lemma G_neg_one_sub_zero (m i : ℕ) :
    G m (-1) i - (999 / 1000 : ℝ) * G m 0 i = 0 := by
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have h1 : (-1 : ℝ) ≤ (i : ℝ) := by linarith
  unfold G L R
  rw [min_eq_left h1, max_eq_right h1, min_eq_left hi, max_eq_right hi]
  ring

lemma G_m_sub_succ (m i : ℕ) (hi : i ≤ m) :
    G m m i - b * G m (m + 1) i = 0 := by
  have him : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hi
  have him1 : (i : ℝ) ≤ (m : ℝ) + 1 := by linarith
  unfold G L R b
  rw [min_eq_right him, max_eq_left him, min_eq_right him1, max_eq_left him1]
  ring

lemma G_second_diff (m k i : ℕ) :
    2 * G m k i - G m ((k : ℝ) - 1) i - G m ((k : ℝ) + 1) i = if i = k then 1 else 0 := by
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · have h1 : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    have hle1 : (i : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hle0 : (i : ℝ) ≤ (k : ℝ) := by linarith
    have hle2 : (i : ℝ) ≤ (k : ℝ) + 1 := by linarith
    rw [if_neg (ne_of_lt hlt)]
    unfold G
    rw [min_eq_right hle0, max_eq_left hle0,
        min_eq_right hle1, max_eq_left hle1,
        min_eq_right hle2, max_eq_left hle2]
    ring
  · rw [if_pos rfl]
    have hle1 : (i : ℝ) - 1 ≤ (i : ℝ) := by linarith
    have hle2 : (i : ℝ) ≤ (i : ℝ) + 1 := by linarith
    have hd : (m : ℝ) + L + R ≠ 0 := denom_ne_zero m
    unfold G
    rw [min_self, max_self,
        min_eq_left hle1, max_eq_right hle1,
        min_eq_right hle2, max_eq_left hle2]
    field_simp [hd]
    ring
  · have h1 : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
    have hle0 : (k : ℝ) ≤ (i : ℝ) := by linarith
    have hle1 : (k : ℝ) - 1 ≤ (i : ℝ) := by linarith
    rw [if_neg (ne_of_gt hgt)]
    unfold G
    rw [min_eq_left hle0, max_eq_right hle0,
        min_eq_left hle1, max_eq_right hle1,
        min_eq_left h1, max_eq_right h1]
    ring

lemma part1 (m : ℕ) (z : ℕ → ℝ) (left right : ℝ) :
    let u := recover m z left right
    (u (-1) - (999 / 1000 : ℝ) * u 0 = left) ∧
    (u m - b * u (m + 1) = right) ∧
    ∀ k : ℕ, k ≤ m → 2 * u k - u ((k : ℝ) - 1) - u ((k : ℝ) + 1) = z k := by
  intro u
  set w : ℕ → ℝ := fun i =>
    z i + (if i = 0 then left else 0) - (if i = m then right / b else 0)
  have hu : ∀ x : ℝ, u x = potential m w x + (if x = -1 then left else 0) -
      (if x = (m : ℝ) + 1 then right / b else 0) := fun x => rfl
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hb : b ≠ 0 := by unfold b; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (-1 : ℝ) ≠ (m : ℝ) + 1 := by linarith
    have h2 : (0 : ℝ) ≠ -1 := by norm_num
    have h3 : (0 : ℝ) ≠ (m : ℝ) + 1 := by linarith
    rw [hu (-1), hu 0, if_pos rfl, if_neg h1, if_neg h2, if_neg h3]
    have hpot : potential m w (-1) - (999 / 1000 : ℝ) * potential m w 0 = 0 := by
      unfold potential
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hG := G_neg_one_sub_zero m i
      calc G m (-1) i * w i - (999 / 1000 : ℝ) * (G m 0 i * w i)
          = (G m (-1) i - (999 / 1000 : ℝ) * G m 0 i) * w i := by ring
        _ = 0 := by rw [hG, zero_mul]
    linarith
  · have h1 : (m : ℝ) ≠ -1 := by linarith
    have h2 : (m : ℝ) ≠ (m : ℝ) + 1 := by linarith
    have h3 : (m : ℝ) + 1 ≠ -1 := by linarith
    rw [hu m, hu ((m : ℝ) + 1), if_neg h1, if_neg h2, if_neg h3, if_pos rfl]
    have hpot : potential m w m - b * potential m w ((m : ℝ) + 1) = 0 := by
      unfold potential
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hG := G_m_sub_succ m i him
      calc G m m i * w i - b * (G m ((m : ℝ) + 1) i * w i)
          = (G m m i - b * G m ((m : ℝ) + 1) i) * w i := by ring
        _ = 0 := by rw [hG, zero_mul]
    have hbr : b * (right / b) = right := mul_div_cancel₀ right hb
    linarith
  · intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
    have h1 : (k : ℝ) ≠ -1 := by linarith
    have h2 : (k : ℝ) ≠ (m : ℝ) + 1 := by linarith
    have h3 : (k : ℝ) - 1 ≠ (m : ℝ) + 1 := by linarith
    have h4 : (k : ℝ) + 1 ≠ -1 := by linarith
    have hiff0 : ((k : ℝ) - 1 = -1) ↔ k = 0 := by
      constructor
      · intro h; exact_mod_cast (by linarith : (k : ℝ) = 0)
      · intro h; subst h; norm_num
    have hiffm : ((k : ℝ) + 1 = (m : ℝ) + 1) ↔ k = m := by
      constructor
      · intro h; exact_mod_cast (by linarith : (k : ℝ) = (m : ℝ))
      · intro h; subst h; ring
    rw [hu k, hu ((k : ℝ) - 1), hu ((k : ℝ) + 1),
        if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    have hpot : 2 * potential m w k - potential m w ((k : ℝ) - 1) -
        potential m w ((k : ℝ) + 1) = w k := by
      unfold potential
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hsum : ∑ i ∈ range (m + 1),
          (2 * (G m k i * w i) - G m ((k : ℝ) - 1) i * w i - G m ((k : ℝ) + 1) i * w i) =
          ∑ i ∈ range (m + 1), if i = k then w k else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hG := G_second_diff m k i
        have hlin : 2 * (G m k i * w i) - G m ((k : ℝ) - 1) i * w i -
            G m ((k : ℝ) + 1) i * w i =
            (2 * G m k i - G m ((k : ℝ) - 1) i - G m ((k : ℝ) + 1) i) * w i := by ring
        rw [hlin, hG]
        split_ifs with hik
        · subst hik; ring
        · ring
      rw [hsum, Finset.sum_ite_eq' (range (m + 1)) k (fun _ => w k),
          if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    simp only [hiff0, hiffm]
    dsimp only [w] at hpot
    linarith

lemma sum_quad_eq_powerSum (a c d : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (a * (i : ℝ) ^ 2 + c * (i : ℝ) + d) = powerSum a c d n := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold powerSum
    push_cast
    ring

lemma sum_Ico_quad_eq_powerSum (a c d : ℝ) {p q : ℕ} (hpq : p ≤ q) :
    ∑ i ∈ Ico p q, (a * (i : ℝ) ^ 2 + c * (i : ℝ) + d) =
      powerSum a c d q - powerSum a c d p := by
  rw [Finset.sum_Ico_eq_sub _ hpq, sum_quad_eq_powerSum, sum_quad_eq_powerSum]

lemma part2 (m k l : ℕ) (hkl : k ≤ l) (hlm : l ≤ m) :
    cov m k l = fast m k l := by
  have hk1 : k + 1 ≤ l + 1 := Nat.add_le_add_right hkl 1
  have hl1 : l + 1 ≤ m + 1 := Nat.add_le_add_right hlm 1
  set U : ℝ := (m : ℝ) + R
  set D : ℝ := (m : ℝ) + L + R
  have hsplit : ∑ i ∈ range (m + 1), G m k i * G m l i =
      (∑ i ∈ range (k + 1), G m k i * G m l i) +
      (∑ i ∈ Ico (k + 1) (l + 1), G m k i * G m l i) +
      (∑ i ∈ Ico (l + 1) (m + 1), G m k i * G m l i) := by
    rw [← Finset.sum_range_add_sum_Ico _ hl1, ← Finset.sum_range_add_sum_Ico _ hk1]
  have hs1 : ∑ i ∈ range (k + 1), G m k i * G m l i =
      (U - k) * (U - l) * powerSum 1 (2 * L) (L ^ 2) ((k : ℝ) + 1) / D ^ 2 := by
    have hterm : ∀ i ∈ range (k + 1), G m k i * G m l i =
        ((U - k) * (U - l) * (1 * (i : ℝ) ^ 2 + (2 * L) * (i : ℝ) + L ^ 2)) / D ^ 2 := by
      intro i hi
      have hik : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have hil : (i : ℝ) ≤ (l : ℝ) := le_trans hik (Nat.cast_le.mpr hkl)
      unfold G
      rw [min_eq_right hik, max_eq_left hik, min_eq_right hil, max_eq_left hil]
      change ((L + (i : ℝ)) * (U - k) / D) * ((L + (i : ℝ)) * (U - l) / D) = _
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum,
        sum_quad_eq_powerSum]
    push_cast
    rfl
  have hs2 : ∑ i ∈ Ico (k + 1) (l + 1), G m k i * G m l i =
      ((k : ℝ) + L) * (U - l) *
        (powerSum (-1) (U - L) (U * L) ((l : ℝ) + 1) -
         powerSum (-1) (U - L) (U * L) ((k : ℝ) + 1)) / D ^ 2 := by
    have hterm : ∀ i ∈ Ico (k + 1) (l + 1), G m k i * G m l i =
        (((k : ℝ) + L) * (U - l) * ((-1) * (i : ℝ) ^ 2 + (U - L) * (i : ℝ) + U * L)) / D ^ 2 := by
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hki, hil⟩
      have hki' : (k : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hki)
      have hil' : (i : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hil)
      unfold G
      rw [min_eq_left hki', max_eq_right hki', min_eq_right hil', max_eq_left hil']
      change ((L + (k : ℝ)) * (U - i) / D) * ((L + (i : ℝ)) * (U - l) / D) = _
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum,
        sum_Ico_quad_eq_powerSum _ _ _ hk1]
    push_cast
    rfl
  have hs3 : ∑ i ∈ Ico (l + 1) (m + 1), G m k i * G m l i =
      ((k : ℝ) + L) * ((l : ℝ) + L) *
        (powerSum 1 (-2 * U) (U ^ 2) ((m : ℝ) + 1) -
         powerSum 1 (-2 * U) (U ^ 2) ((l : ℝ) + 1)) / D ^ 2 := by
    have hterm : ∀ i ∈ Ico (l + 1) (m + 1), G m k i * G m l i =
        (((k : ℝ) + L) * ((l : ℝ) + L) * (1 * (i : ℝ) ^ 2 + (-2 * U) * (i : ℝ) + U ^ 2)) / D ^ 2 := by
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hli, _⟩
      have hli' : (l : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hli)
      have hki' : (k : ℝ) ≤ (i : ℝ) := le_trans (Nat.cast_le.mpr hkl) hli'
      unfold G
      rw [min_eq_left hki', max_eq_right hki', min_eq_left hli', max_eq_right hli']
      change ((L + (k : ℝ)) * (U - i) / D) * ((L + (l : ℝ)) * (U - i) / D) = _
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum,
        sum_Ico_quad_eq_powerSum _ _ _ hl1]
    push_cast
    rfl
  have hb0 : G m k 0 * G m l 0 = (L * (U - k)) * (L * (U - l)) / D ^ 2 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    unfold G
    rw [min_eq_right hk0, max_eq_left hk0, min_eq_right hl0, max_eq_left hl0]
    change ((L + 0) * (U - k) / D) * ((L + 0) * (U - l) / D) = _
    ring
  have hbm : G m k m * G m l m / b ^ 2 = (((k : ℝ) + L) * R) * (((l : ℝ) + L) * R) / b ^ 2 / D ^ 2 := by
    have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_trans hkl hlm)
    have hlm' : (l : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlm
    unfold G
    rw [min_eq_left hkm, max_eq_right hkm, min_eq_left hlm', max_eq_right hlm']
    change (((L + (k : ℝ)) * ((m : ℝ) + R - m) / D) * ((L + (l : ℝ)) * ((m : ℝ) + R - m) / D)) / b ^ 2 = _
    ring
  unfold cov fast
  rw [hsplit, hs1, hs2, hs3, hb0, hbm]
  dsimp only [U, D]
  ring

lemma part3 (m : ℕ) (u v : ℕ → ℝ) :
    blend m u v (cov m) =
      (∑ i ∈ range (m + 1), filtered m u i * filtered m v i) +
        filtered m u 0 * filtered m v 0 + filtered m u m * filtered m v m / b ^ 2 := by
  unfold blend cov filtered
  have h1 : ∀ k : ℕ, u k * ∑ l ∈ range (m + 1), v l *
      ((∑ i ∈ range (m + 1), G m k i * G m l i) +
        G m k 0 * G m l 0 + G m k m * G m l m / b ^ 2) =
      (∑ i ∈ range (m + 1), (u k * G m k i) * (∑ l ∈ range (m + 1), v l * G m l i)) +
      (u k * G m k 0) * (∑ l ∈ range (m + 1), v l * G m l 0) +
      (u k * G m k m) * (∑ l ∈ range (m + 1), v l * G m l m) / b ^ 2 := by
    intro k
    have hexp : ∀ l : ℕ, v l * ((∑ i ∈ range (m + 1), G m k i * G m l i) +
        G m k 0 * G m l 0 + G m k m * G m l m / b ^ 2) =
        (∑ i ∈ range (m + 1), G m k i * (v l * G m l i)) +
        G m k 0 * (v l * G m l 0) + G m k m * (v l * G m l m) / b ^ 2 := by
      intro l
      rw [mul_add, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ => by ring
        · ring
      · ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [mul_add, mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · ring
    · ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, Nat.cast_zero]

lemma tendsto_inv_nat : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

lemma tendsto_rat_inv {f : ℕ → ℝ} {N D : ℝ → ℝ}
    (hN : ContinuousAt N 0) (hD : ContinuousAt D 0) (hD0 : D 0 ≠ 0)
    (heq : ∀ᶠ n : ℕ in atTop, f n = N ((n : ℝ)⁻¹) / D ((n : ℝ)⁻¹)) :
    Tendsto f atTop (𝓝 (N 0 / D 0)) :=
  ((hN.div hD hD0).tendsto.comp tendsto_inv_nat).congr' (heq.mono fun _ h => h.symm)

lemma lim_a :
    Tendsto (fun n : ℕ => (cov (2 * n) 0 0 + 1) / (n : ℝ)) atTop (𝓝 (2 * L ^ 2 / 3)) := by
  set N : ℝ → ℝ := fun t =>
    8000000 / 3 + 4010000004 * t + 6030025024012 / 3 * t ^ 2 + 3004006004001 * t ^ 3
  set D : ℝ → ℝ := fun t => (2 + 2001 * t) ^ 2
  have h := tendsto_rat_inv (N := N) (D := D)
    (f := fun n : ℕ => (cov (2 * n) 0 0 + 1) / (n : ℝ))
    (by fun_prop) (by fun_prop) (by dsimp [D]; norm_num) ?_
  · convert h using 1
    dsimp [N, D]; unfold L; norm_num
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    rw [part2 (2 * n) 0 0 le_rfl (Nat.zero_le _)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : (2 * (n : ℝ) + 1000 + 1001) ≠ 0 := by positivity
    have hD' : (2 + 2001 * (n : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
    dsimp only [N, D]
    unfold fast powerSum L R b
    push_cast
    field_simp [hn0, hd, hD']
    ring

lemma lim_bc :
    Tendsto (fun n : ℕ => cov (2 * n) 0 (2 * n) / (n : ℝ)) atTop (𝓝 (L * R / 3)) := by
  set N : ℝ → ℝ := fun t =>
    4004000 / 3 + 4006002000 * t + 6030020002000 / 3 * t ^ 2 + 3004002000000 * t ^ 3
  set D : ℝ → ℝ := fun t => (2 + 2001 * t) ^ 2
  have h := tendsto_rat_inv (N := N) (D := D)
    (f := fun n : ℕ => cov (2 * n) 0 (2 * n) / (n : ℝ))
    (by fun_prop) (by fun_prop) (by dsimp [D]; norm_num) ?_
  · convert h using 1
    dsimp [N, D]; unfold L R; norm_num
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    rw [part2 (2 * n) 0 (2 * n) (Nat.zero_le _) le_rfl]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : (2 * (n : ℝ) + 1000 + 1001) ≠ 0 := by positivity
    have hD' : (2 + 2001 * (n : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
    dsimp only [N, D]
    unfold fast powerSum L R b
    push_cast
    field_simp [hn0, hd, hD']
    ring

lemma lim_d :
    Tendsto (fun n : ℕ => (cov (2 * n) (2 * n) (2 * n) + 1) / (n : ℝ)) atTop (𝓝 (2 * R ^ 2 / 3)) := by
  set N : ℝ → ℝ := fun t =>
    8016008 / 3 + 4014008006 * t + 6030019032013 / 3 * t ^ 2 + 3004006004001 * t ^ 3
  set D : ℝ → ℝ := fun t => (2 + 2001 * t) ^ 2
  have h := tendsto_rat_inv (N := N) (D := D)
    (f := fun n : ℕ => (cov (2 * n) (2 * n) (2 * n) + 1) / (n : ℝ))
    (by fun_prop) (by fun_prop) (by dsimp [D]; norm_num) ?_
  · convert h using 1
    dsimp [N, D]; unfold R; norm_num
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    rw [part2 (2 * n) (2 * n) (2 * n) le_rfl le_rfl]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : (2 * (n : ℝ) + 1000 + 1001) ≠ 0 := by positivity
    have hD' : (2 + 2001 * (n : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
    dsimp only [N, D]
    unfold fast powerSum L R b
    push_cast
    field_simp [hn0, hd, hD']
    ring

lemma lim_e :
    Tendsto (fun n : ℕ => cov (2 * n) 0 n / (n : ℝ) ^ 2) atTop (𝓝 (L / 4)) := by
  set N : ℝ → ℝ := fun t =>
    1000 + 12006500 / 3 * t + 5009501500 * t ^ 2 +
      6030022501000 / 3 * t ^ 3 + 3004002000000 * t ^ 4
  set D : ℝ → ℝ := fun t => (2 + 2001 * t) ^ 2
  have h := tendsto_rat_inv (N := N) (D := D)
    (f := fun n : ℕ => cov (2 * n) 0 n / (n : ℝ) ^ 2)
    (by fun_prop) (by fun_prop) (by dsimp [D]; norm_num) ?_
  · convert h using 1
    dsimp [N, D]; unfold L; norm_num
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    rw [part2 (2 * n) 0 n (Nat.zero_le _) (by omega)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : (2 * (n : ℝ) + 1000 + 1001) ≠ 0 := by positivity
    have hD' : (2 + 2001 * (n : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
    dsimp only [N, D]
    unfold fast powerSum L R b
    push_cast
    field_simp [hn0, hd, hD']
    ring

lemma lim_f :
    Tendsto (fun n : ℕ => cov (2 * n) n (2 * n) / (n : ℝ) ^ 2) atTop (𝓝 (R / 4)) := by
  set N : ℝ → ℝ := fun t =>
    1001 + 24035011 / 6 * t + 5011505501 * t ^ 2 +
      12060039010001 / 6 * t ^ 3 + 3004002000000 * t ^ 4
  set D : ℝ → ℝ := fun t => (2 + 2001 * t) ^ 2
  have h := tendsto_rat_inv (N := N) (D := D)
    (f := fun n : ℕ => cov (2 * n) n (2 * n) / (n : ℝ) ^ 2)
    (by fun_prop) (by fun_prop) (by dsimp [D]; norm_num) ?_
  · convert h using 1
    dsimp [N, D]; unfold R; norm_num
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    rw [part2 (2 * n) n (2 * n) (by omega) le_rfl]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : (2 * (n : ℝ) + 1000 + 1001) ≠ 0 := by positivity
    have hD' : (2 + 2001 * (n : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
    dsimp only [N, D]
    unfold fast powerSum L R b
    push_cast
    field_simp [hn0, hd, hD']
    ring

lemma lim_j :
    Tendsto (fun n : ℕ => cov (2 * n) n n / (n : ℝ) ^ 3) atTop (𝓝 (1 / 6)) := by
  set N : ℝ → ℝ := fun t =>
    2 / 3 + 3335 * t + 6673335 * t ^ 2 + 12024009335 / 2 * t ^ 3 +
      12060044008001 / 6 * t ^ 4 + 3004002000000 * t ^ 5
  set D : ℝ → ℝ := fun t => (2 + 2001 * t) ^ 2
  have h := tendsto_rat_inv (N := N) (D := D)
    (f := fun n : ℕ => cov (2 * n) n n / (n : ℝ) ^ 3)
    (by fun_prop) (by fun_prop) (by dsimp [D]; norm_num) ?_
  · convert h using 1
    dsimp [N, D]; norm_num
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    rw [part2 (2 * n) n n le_rfl (by omega)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : (2 * (n : ℝ) + 1000 + 1001) ≠ 0 := by positivity
    have hD' : (2 + 2001 * (n : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
    dsimp only [N, D]
    unfold fast powerSum L R b
    push_cast
    field_simp [hn0, hd, hD']
    ring

lemma part4 :
    Tendsto (fun n : ℕ => (parameters (2 * n) 0).1) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (parameters (2 * n) 0).2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (parameters (2 * n) n).1 / (2 * n : ℝ)) atTop (𝓝 ((1 / L + 1 / R) / 8)) ∧
    Tendsto (fun n : ℕ => (parameters (2 * n) n).2 / (2 * n : ℝ) ^ 2) atTop
      (𝓝 ((1 / L ^ 2 - 1 / (L * R) + 1 / R ^ 2) / 48)) := by
  set A : ℕ → ℝ := fun n => (cov (2 * n) 0 0 + 1) / (n : ℝ)
  set B : ℕ → ℝ := fun n => cov (2 * n) 0 (2 * n) / (n : ℝ)
  set D : ℕ → ℝ := fun n => (cov (2 * n) (2 * n) (2 * n) + 1) / (n : ℝ)
  set E : ℕ → ℝ := fun n => cov (2 * n) 0 n / (n : ℝ) ^ 2
  set F : ℕ → ℝ := fun n => cov (2 * n) n (2 * n) / (n : ℝ) ^ 2
  set J : ℕ → ℝ := fun n => cov (2 * n) n n / (n : ℝ) ^ 3
  set Δ : ℕ → ℝ := fun n => A n * D n - (B n) ^ 2
  have hA : Tendsto A atTop (𝓝 (2 * L ^ 2 / 3)) := lim_a
  have hB : Tendsto B atTop (𝓝 (L * R / 3)) := lim_bc
  have hD : Tendsto D atTop (𝓝 (2 * R ^ 2 / 3)) := lim_d
  have hE : Tendsto E atTop (𝓝 (L / 4)) := lim_e
  have hF : Tendsto F atTop (𝓝 (R / 4)) := lim_f
  have hJ : Tendsto J atTop (𝓝 (1 / 6)) := lim_j
  have hΔ : Tendsto Δ atTop (𝓝 (L ^ 2 * R ^ 2 / 3)) := by
    have h := (hA.mul hD).sub (hB.pow 2)
    convert h using 1
    ring
  have hΔ0 : L ^ 2 * R ^ 2 / 3 ≠ 0 := by unfold L R; norm_num
  have hΔ_ev : ∀ᶠ n : ℕ in atTop, Δ n ≠ 0 :=
    hΔ.eventually_ne hΔ0
  have hn_ev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => Nat.cast_ne_zero.mpr (by omega)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => 1 - ((D n - B n) * ((n : ℝ)⁻¹)) / Δ n) atTop (𝓝 1) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)).sub
        (((hD.sub hB).mul tendsto_inv_nat).div hΔ hΔ0)
      rwa [show 1 - ((2 * R ^ 2 / 3 - L * R / 3) * 0) / (L ^ 2 * R ^ 2 / 3) = (1 : ℝ) by ring] at h
    refine hlim.congr' ((hΔ_ev.and hn_ev).mono fun n ⟨hΔn, hn0⟩ => ?_)
    set a := cov (2 * n) 0 0 + 1
    set bc := cov (2 * n) 0 (2 * n)
    set d := cov (2 * n) (2 * n) (2 * n) + 1
    have hΔn' : (a / (n : ℝ)) * (d / (n : ℝ)) - (bc / (n : ℝ)) ^ 2 ≠ 0 := hΔn
    have hdet : a * d - bc ^ 2 ≠ 0 := by
      intro h0
      apply hΔn'
      field_simp [hn0]
      linarith
    have hdet' : d * a - bc ^ 2 ≠ 0 := by rwa [mul_comm d a]
    unfold parameters pointLocation
    dsimp only [Δ, A, B, D]
    change 1 - (d / (n : ℝ) - bc / (n : ℝ)) * (n : ℝ)⁻¹ / ((a / (n : ℝ)) * (d / (n : ℝ)) - (bc / (n : ℝ)) ^ 2) =
      ((d - bc) * cov (2 * n) 0 0 + (a - bc) * bc) / (a * d - bc ^ 2)
    have ha0 : cov (2 * n) 0 0 = a - 1 := by dsimp [a]; ring
    rw [ha0]
    field_simp [hn0, hdet, hdet', hΔn']
    ring
  · have hfac1 : Tendsto (fun n : ℕ => ((A n + D n - 2 * B n) * ((n : ℝ)⁻¹)) / Δ n) atTop (𝓝 0) := by
      have h := (((hA.add hD).sub (tendsto_const_nhds (x := (2 : ℝ)).mul hB)).mul tendsto_inv_nat).div hΔ hΔ0
      rwa [show ((2 * L ^ 2 / 3 + 2 * R ^ 2 / 3 - 2 * (L * R / 3)) * 0) / (L ^ 2 * R ^ 2 / 3) = (0 : ℝ) by ring] at h
    have hfac2 : Tendsto (fun n : ℕ => 1 - (D n * ((n : ℝ)⁻¹)) / Δ n) atTop (𝓝 1) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)).sub ((hD.mul tendsto_inv_nat).div hΔ hΔ0)
      rwa [show 1 - ((2 * R ^ 2 / 3) * 0) / (L ^ 2 * R ^ 2 / 3) = (1 : ℝ) by ring] at h
    have hlim : Tendsto (fun n : ℕ =>
        (((A n + D n - 2 * B n) * ((n : ℝ)⁻¹)) / Δ n) * (1 - (D n * ((n : ℝ)⁻¹)) / Δ n))
        atTop (𝓝 0) := by
      have h := hfac1.mul hfac2
      rwa [show (0 : ℝ) * 1 = 0 by ring] at h
    refine hlim.congr' ((hΔ_ev.and hn_ev).mono fun n ⟨hΔn, hn0⟩ => ?_)
    set a := cov (2 * n) 0 0 + 1
    set bc := cov (2 * n) 0 (2 * n)
    set d := cov (2 * n) (2 * n) (2 * n) + 1
    have hΔn' : (a / (n : ℝ)) * (d / (n : ℝ)) - (bc / (n : ℝ)) ^ 2 ≠ 0 := hΔn
    have hdet : a * d - bc ^ 2 ≠ 0 := by
      intro h0
      apply hΔn'
      field_simp [hn0]
      linarith
    have hdet' : d * a - bc ^ 2 ≠ 0 := by rwa [mul_comm d a]
    unfold parameters pointScaleSq
    dsimp only [Δ, A, B, D]
    change (((a / (n : ℝ) + d / (n : ℝ) - 2 * (bc / (n : ℝ))) * (n : ℝ)⁻¹) /
        ((a / (n : ℝ)) * (d / (n : ℝ)) - (bc / (n : ℝ)) ^ 2)) *
        (1 - (d / (n : ℝ) * (n : ℝ)⁻¹) / ((a / (n : ℝ)) * (d / (n : ℝ)) - (bc / (n : ℝ)) ^ 2)) =
      (a + d - 2 * bc) / (a * d - bc ^ 2) *
        (cov (2 * n) 0 0 - (d * cov (2 * n) 0 0 ^ 2 - 2 * bc * cov (2 * n) 0 0 * bc + a * bc ^ 2) / (a * d - bc ^ 2))
    have ha0 : cov (2 * n) 0 0 = a - 1 := by dsimp [a]; ring
    rw [ha0]
    field_simp [hn0, hdet, hdet', hΔn']
    ring
  · have hnum : Tendsto (fun n : ℕ => (D n - B n) * E n + (A n - B n) * F n) atTop
        (𝓝 (L * R * (L + R) / 12)) := by
      rw [show L * R * (L + R) / 12 = (2 * R ^ 2 / 3 - L * R / 3) * (L / 4) +
          (2 * L ^ 2 / 3 - L * R / 3) * (R / 4) by ring]
      exact ((hD.sub hB).mul hE).add ((hA.sub hB).mul hF)
    have hden : Tendsto (fun n : ℕ => 2 * Δ n) atTop (𝓝 (2 * (L ^ 2 * R ^ 2 / 3))) :=
      tendsto_const_nhds.mul hΔ
    have hden0 : 2 * (L ^ 2 * R ^ 2 / 3) ≠ 0 := by unfold L R; norm_num
    have hlim : Tendsto (fun n : ℕ => ((D n - B n) * E n + (A n - B n) * F n) / (2 * Δ n))
        atTop (𝓝 ((1 / L + 1 / R) / 8)) := by
      rw [show (1 / L + 1 / R) / 8 = (L * R * (L + R) / 12) / (2 * (L ^ 2 * R ^ 2 / 3)) by
        unfold L R; norm_num]
      exact hnum.div hden hden0
    refine hlim.congr' ((hΔ_ev.and hn_ev).mono fun n ⟨hΔn, hn0⟩ => ?_)
    set a := cov (2 * n) 0 0 + 1
    set bc := cov (2 * n) 0 (2 * n)
    set d := cov (2 * n) (2 * n) (2 * n) + 1
    set e := cov (2 * n) 0 n
    set f := cov (2 * n) n (2 * n)
    have hΔn' : (a / (n : ℝ)) * (d / (n : ℝ)) - (bc / (n : ℝ)) ^ 2 ≠ 0 := hΔn
    have hdet : a * d - bc ^ 2 ≠ 0 := by
      intro h0
      apply hΔn'
      field_simp [hn0]
      linarith
    unfold parameters pointLocation
    dsimp only [Δ, A, B, D, E, F]
    change ((d / (n : ℝ) - bc / (n : ℝ)) * (e / (n : ℝ) ^ 2) +
        (a / (n : ℝ) - bc / (n : ℝ)) * (f / (n : ℝ) ^ 2)) /
        (2 * ((a / (n : ℝ)) * (d / (n : ℝ)) - (bc / (n : ℝ)) ^ 2)) =
      ((d - bc) * e + (a - bc) * f) / (a * d - bc ^ 2) / (2 * (n : ℝ))
    field_simp [hn0, hdet, hΔn']
  · have hfac1 : Tendsto (fun n : ℕ => (A n + D n - 2 * B n) / Δ n) atTop
        (𝓝 (2 * (1 / L ^ 2 - 1 / (L * R) + 1 / R ^ 2))) := by
      rw [show 2 * (1 / L ^ 2 - 1 / (L * R) + 1 / R ^ 2) =
          (2 * L ^ 2 / 3 + 2 * R ^ 2 / 3 - 2 * (L * R / 3)) / (L ^ 2 * R ^ 2 / 3) by
        unfold L R; norm_num]
      exact ((hA.add hD).sub (tendsto_const_nhds.mul hB)).div hΔ hΔ0
    have hinner : Tendsto (fun n : ℕ =>
        (D n * (E n) ^ 2 - 2 * B n * E n * F n + A n * (F n) ^ 2) / Δ n) atTop (𝓝 (1 / 8)) := by
      rw [show (1 / 8 : ℝ) = ((2 * R ^ 2 / 3) * (L / 4) ^ 2 -
          2 * (L * R / 3) * (L / 4) * (R / 4) + (2 * L ^ 2 / 3) * (R / 4) ^ 2) /
          (L ^ 2 * R ^ 2 / 3) by unfold L R; norm_num]
      exact (((hD.mul (hE.pow 2)).sub (((tendsto_const_nhds.mul hB).mul hE).mul hF)).add
        (hA.mul (hF.pow 2))).div hΔ hΔ0
    have hfac2 : Tendsto (fun n : ℕ =>
        (J n - (D n * (E n) ^ 2 - 2 * B n * E n * F n + A n * (F n) ^ 2) / Δ n) / 4)
        atTop (𝓝 (1 / 96)) := by
      rw [show (1 / 96 : ℝ) = (1 / 6 - 1 / 8) / 4 by norm_num]
      exact (hJ.sub hinner).div_const 4
    have hlim : Tendsto (fun n : ℕ =>
        ((A n + D n - 2 * B n) / Δ n) *
          ((J n - (D n * (E n) ^ 2 - 2 * B n * E n * F n + A n * (F n) ^ 2) / Δ n) / 4))
        atTop (𝓝 ((1 / L ^ 2 - 1 / (L * R) + 1 / R ^ 2) / 48)) := by
      rw [show (1 / L ^ 2 - 1 / (L * R) + 1 / R ^ 2) / 48 =
          (2 * (1 / L ^ 2 - 1 / (L * R) + 1 / R ^ 2)) * (1 / 96) by ring]
      exact hfac1.mul hfac2
    refine hlim.congr' ((hΔ_ev.and hn_ev).mono fun n ⟨hΔn, hn0⟩ => ?_)
    set a := cov (2 * n) 0 0 + 1
    set bc := cov (2 * n) 0 (2 * n)
    set d := cov (2 * n) (2 * n) (2 * n) + 1
    set e := cov (2 * n) 0 n
    set f := cov (2 * n) n (2 * n)
    set j := cov (2 * n) n n
    have hΔn' : (a / (n : ℝ)) * (d / (n : ℝ)) - (bc / (n : ℝ)) ^ 2 ≠ 0 := hΔn
    have hdet : a * d - bc ^ 2 ≠ 0 := by
      intro h0
      apply hΔn'
      field_simp [hn0]
      linarith
    unfold parameters pointScaleSq
    dsimp only [Δ, A, B, D, E, F, J]
    change ((a / (n : ℝ) + d / (n : ℝ) - 2 * (bc / (n : ℝ))) /
        ((a / (n : ℝ)) * (d / (n : ℝ)) - (bc / (n : ℝ)) ^ 2)) *
        ((j / (n : ℝ) ^ 3 - ((d / (n : ℝ)) * (e / (n : ℝ) ^ 2) ^ 2 -
          2 * (bc / (n : ℝ)) * (e / (n : ℝ) ^ 2) * (f / (n : ℝ) ^ 2) +
          (a / (n : ℝ)) * (f / (n : ℝ) ^ 2) ^ 2) /
          ((a / (n : ℝ)) * (d / (n : ℝ)) - (bc / (n : ℝ)) ^ 2)) / 4) =
      (a + d - 2 * bc) / (a * d - bc ^ 2) *
        (j - (d * e ^ 2 - 2 * bc * e * f + a * f ^ 2) / (a * d - bc ^ 2)) / (2 * (n : ℝ)) ^ 2
    field_simp [hn0, hdet, hΔn']
    ring

lemma part5 (N : ℕ) (y c : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (r j s : ℝ)
    (hs : 0 < s) (hdet : (A + r • (1 : Matrix (Fin N) (Fin N) ℝ)).det ≠ 0) :
    filterParameters y (s * r) (s • A) (s • c) (s * j) = filterParameters y r A c j := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  set M : Matrix (Fin N) (Fin N) ℝ := A + r • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have hsmul : s • A + (s * r) • (1 : Matrix (Fin N) (Fin N) ℝ) = s • M := by
    dsimp only [M]
    rw [smul_add, mul_smul]
  have hinv : (s • M)⁻¹ = s⁻¹ • M⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs0, one_smul, hM]
  unfold filterParameters
  dsimp only
  rw [hsmul, hinv]
  ext
  · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp [hs0]
    rfl
  · simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp [hs0]
    rfl

lemma tendsto_dotProduct {N : ℕ} {u v : ℕ → Fin N → ℝ} {u₀ v₀ : Fin N → ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => u n ⬝ᵥ v n) atTop (𝓝 (u₀ ⬝ᵥ v₀)) := by
  simp only [dotProduct]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  exact (tendsto_pi_nhds.mp hu i).mul (tendsto_pi_nhds.mp hv i)

lemma tendsto_mulVec {N : ℕ} {P : ℕ → Matrix (Fin N) (Fin N) ℝ} {v : ℕ → Fin N → ℝ}
    {P₀ : Matrix (Fin N) (Fin N) ℝ} {v₀ : Fin N → ℝ}
    (hP : Tendsto P atTop (𝓝 P₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => P n *ᵥ v n) atTop (𝓝 (P₀ *ᵥ v₀)) := by
  rw [tendsto_pi_nhds]
  intro i
  exact tendsto_dotProduct (tendsto_pi_nhds.mp hP i) hv

lemma part6 (N : ℕ) (y : Fin N → ℝ) (η j : ℕ → ℝ) (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (c : ℕ → Fin N → ℝ) (A₀ : Matrix (Fin N) (Fin N) ℝ) (c₀ : Fin N → ℝ) (j₀ : ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (hA : Tendsto A atTop (𝓝 A₀))
    (hc : Tendsto c atTop (𝓝 c₀)) (hj : Tendsto j atTop (𝓝 j₀))
    (hdet : A₀.det ≠ 0) :
    Tendsto (fun n => filterParameters y (η n) (A n) (c n) (j n)) atTop
      (𝓝 (filterParameters y 0 A₀ c₀ j₀)) := by
  have hM : Tendsto (fun n => A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ)) atTop
      (𝓝 (A₀ + (0 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ))) :=
    hA.add (hη.smul tendsto_const_nhds)
  have hM' : Tendsto (fun n => A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ)) atTop (𝓝 A₀) := by
    simpa only [zero_smul, add_zero] using hM
  have hring_inv : ContinuousAt (Ring.inverse : ℝ → ℝ) A₀.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hP : Tendsto (fun n => (A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) atTop (𝓝 A₀⁻¹) :=
    (continuousAt_matrix_inv A₀ hring_inv).tendsto.comp hM'
  have hP0 : (A₀ + (0 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = A₀⁻¹ := by
    simp only [zero_smul, add_zero]
  have hPy : Tendsto (fun n => (A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y) atTop
      (𝓝 (A₀⁻¹ *ᵥ y)) :=
    tendsto_mulVec hP tendsto_const_nhds
  have hPc : Tendsto (fun n => (A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ c n) atTop
      (𝓝 (A₀⁻¹ *ᵥ c₀)) :=
    tendsto_mulVec hP hc
  have h1 : Tendsto (fun n => c n ⬝ᵥ ((A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y))
      atTop (𝓝 (c₀ ⬝ᵥ (A₀⁻¹ *ᵥ y))) :=
    tendsto_dotProduct hc hPy
  have h2a : Tendsto (fun n => y ⬝ᵥ ((A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y))
      atTop (𝓝 (y ⬝ᵥ (A₀⁻¹ *ᵥ y))) :=
    tendsto_dotProduct tendsto_const_nhds hPy
  have h2b : Tendsto (fun n => c n ⬝ᵥ ((A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ c n))
      atTop (𝓝 (c₀ ⬝ᵥ (A₀⁻¹ *ᵥ c₀))) :=
    tendsto_dotProduct hc hPc
  have h2 : Tendsto (fun n =>
      (y ⬝ᵥ ((A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y)) *
        (j n - c n ⬝ᵥ ((A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ c n)) / ((N : ℝ) - 1))
      atTop (𝓝 ((y ⬝ᵥ (A₀⁻¹ *ᵥ y)) * (j₀ - c₀ ⬝ᵥ (A₀⁻¹ *ᵥ c₀)) / ((N : ℝ) - 1))) :=
    (h2a.mul (hj.sub h2b)).div_const ((N : ℝ) - 1)
  unfold filterParameters
  dsimp only
  rw [hP0]
  exact h1.prodMk_nhds h2

end OMA.P_mo_47675

theorem OMA.solution : type_of% @OMA.S_mo_47675.main :=
  ⟨OMA.P_mo_47675.part1,
   OMA.P_mo_47675.part2,
   OMA.P_mo_47675.part3,
   OMA.P_mo_47675.part4,
   OMA.P_mo_47675.part5,
   OMA.P_mo_47675.part6⟩
