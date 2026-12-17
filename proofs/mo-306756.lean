import OMAStatements.S_mo_306756
import Mathlib

open OMA.S_mo_306756

namespace OMA.P_mo_306756

theorem foldl_sum (f : ℕ → ℕ) : ∀ n : ℕ,
    (List.range n).foldl (fun acc d => acc + f d) 0 = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_sum f n, Finset.sum_range_succ]
    rfl

theorem delta_eq (m : ℕ) (h : ℕ → ℕ) :
    deltaFromHilbert m h = ∑ d ∈ Finset.range m, (m - h d) :=
  foldl_sum (fun d => m - h d) m

theorem tri (n : ℕ) : n * (n + 1) / 2 * 2 = n * (n + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd

theorem sd2 (d : ℕ) : spaceDim d * 2 = (d + 1) * (d + 2) := by
  unfold spaceDim
  exact tri (d + 1)

theorem sd_mono {a b : ℕ} (h : a ≤ b) : spaceDim a ≤ spaceDim b := by
  have h1 := sd2 a
  have h2 := sd2 b
  nlinarith

theorem sd_sum (k : ℕ) : 6 * ∑ d ∈ Finset.range k, spaceDim d = k * (k + 1) * (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have := sd2 k
    nlinarith

theorem ax_eq : axes3 = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem cp_eq : coplanar3 = ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem part4 (k r m : ℕ) (hr : r ≤ k + 1) (hm : m = k * (k + 1) / 2 + r) :
    6 * deltaFromHilbert m (spaceGenHilbert m) = 6 * k * m - k * (k + 1) * (k + 2) := by
  rw [delta_eq]
  have hA := tri k
  have hTk := sd2 k
  have hkm : k ≤ m := by
    rcases k with _ | k
    · omega
    · nlinarith
  have hTkm : m ≤ spaceDim k := by nlinarith
  rw [← Finset.sum_range_add_sum_Ico _ hkm]
  have h0 : ∑ d ∈ Finset.Ico k m, (m - spaceGenHilbert m d) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_Ico] at hd
    have := sd_mono hd.1
    simp only [spaceGenHilbert]
    simp only [Nat.min_def, min_def]
    split_ifs <;> omega
  have h1 : ∑ d ∈ Finset.range k, (m - spaceGenHilbert m d) =
      ∑ d ∈ Finset.range k, (m - spaceDim d) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_range] at hd
    have h3 : spaceDim d ≤ m := by
      rcases k with _ | k
      · omega
      · have := sd_mono (show d ≤ k by omega)
        have := sd2 k
        nlinarith
    simp only [spaceGenHilbert]
    simp only [Nat.min_def, min_def]
    split_ifs <;> omega
  have h2 : ∑ d ∈ Finset.range k, (m - spaceDim d) + ∑ d ∈ Finset.range k, spaceDim d = k * m := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ => m)]
    · simp
    · intro d hd
      rw [Finset.mem_range] at hd
      have h3 : spaceDim d ≤ m := by
        rcases k with _ | k
        · omega
        · have := sd_mono (show d ≤ k by omega)
          have := sd2 k
          nlinarith
      omega
  have h4 := sd_sum k
  rw [h0, add_zero, h1]
  generalize ∑ d ∈ Finset.range k, (m - spaceDim d) = S at *
  generalize ∑ d ∈ Finset.range k, spaceDim d = U at *
  have : 6 * k * m = 6 * (k * m) := by ring
  rw [this]
  omega

theorem part2 (m : ℕ) : 2 * deltaFromHilbert m (planeHilbert m) = m * (m - 1) := by
  rw [delta_eq]
  have : ∑ d ∈ Finset.range m, (m - planeHilbert m d) = ∑ d ∈ Finset.range m, (m - 1 - d) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_range] at hd
    simp only [planeHilbert, planeDim]
    simp only [Nat.min_def, min_def]
    split_ifs <;> omega
  rw [this, Finset.sum_range_reflect (fun j => j) m, mul_comm, Finset.sum_range_id_mul_two]

theorem part5 (m : ℕ) (hm : 3 ≤ m) :
    deltaFromHilbert m (spaceGenHilbert m) < deltaFromHilbert m (planeHilbert m) := by
  rw [delta_eq, delta_eq]
  apply Finset.sum_lt_sum
  · intro d _
    have := sd2 d
    have : d + 1 ≤ spaceDim d := by nlinarith
    simp only [spaceGenHilbert, planeHilbert, planeDim]
    simp only [Nat.min_def, min_def]
    split_ifs <;> omega
  · refine ⟨1, by simp; omega, ?_⟩
    have : spaceDim 1 = 3 := by decide
    simp only [spaceGenHilbert, planeHilbert, planeDim, this]
    simp only [Nat.min_def, min_def]
    split_ifs <;> omega

theorem part8a (d : ℕ) (hd : 2 ≤ d) :
    4 * castelnuovoP3 d = if d % 2 = 0 then (d - 2) ^ 2 else (d - 1) * (d - 3) := by
  unfold castelnuovoP3
  obtain ⟨e, rfl | rfl⟩ := Nat.even_or_odd' d
  · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    have e1 : 2 * (f + 1) / 2 - 1 = f := by omega
    have e2 : (2 * (f + 1) + 1) / 2 - 1 = f := by omega
    have e3 : 2 * (f + 1) % 2 = 0 := by omega
    have e4 : 2 * (f + 1) - 2 = 2 * f := by omega
    rw [e1, e2, if_pos e3, e4]
    ring
  · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    have e1 : (2 * (f + 1) + 1) / 2 - 1 = f := by omega
    have e2 : (2 * (f + 1) + 1 + 1) / 2 - 1 = f + 1 := by omega
    have e3 : ¬ (2 * (f + 1) + 1) % 2 = 0 := by omega
    have e4 : 2 * (f + 1) + 1 - 1 = 2 * f + 2 := by omega
    have e5 : 2 * (f + 1) + 1 - 3 = 2 * f := by omega
    rw [e1, e2, if_neg e3, e4, e5]
    ring

theorem part8b (d a b : ℕ) (hab : a + b = d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a - 1) * (b - 1) ≤ castelnuovoP3 d := by
  unfold castelnuovoP3
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (x + y)
  · have e1 : d / 2 - 1 = t := by omega
    have e2 : (d + 1) / 2 - 1 = t := by omega
    rw [e1, e2]
    have hs : ((x : ℤ) + y) = 2 * t := by exact_mod_cast ht
    have := sq_nonneg ((x : ℤ) - y)
    have h1 : ((x * y : ℕ) : ℤ) ≤ ((t * t : ℕ) : ℤ) := by push_cast; nlinarith
    exact_mod_cast h1
  · have e1 : d / 2 - 1 = t := by omega
    have e2 : (d + 1) / 2 - 1 = t + 1 := by omega
    rw [e1, e2]
    have hs : ((x : ℤ) + y) = 2 * t + 1 := by exact_mod_cast ht
    have := sq_nonneg ((x : ℤ) - y)
    have h1 : 4 * ((x * y : ℕ) : ℤ) ≤ 4 * ((t * (t + 1) : ℕ) : ℤ) + 1 := by push_cast; nlinarith
    have h2 : 4 * (x * y) ≤ 4 * (t * (t + 1)) + 1 := by exact_mod_cast h1
    omega

theorem part8c (d : ℕ) (hd : 4 ≤ d) : castelnuovoP3 d < planeMaxGenus d := by
  have h8 := part8a d (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 4 := ⟨d - 4, by omega⟩
  unfold planeMaxGenus
  have p1 : e + 4 - 1 = e + 3 := by omega
  have p2 : e + 4 - 2 = e + 2 := by omega
  have p3 : e + 4 - 3 = e + 1 := by omega
  rw [p1, p2]
  rw [p2, p1, p3] at h8
  have hP : (e + 3) * (e + 2) / 2 * 2 = (e + 3) * (e + 2) := by
    have := tri (e + 2)
    rw [mul_comm (e + 3) (e + 2)]
    exact this
  generalize (e + 3) * (e + 2) / 2 = P at *
  split_ifs at h8 <;> nlinarith

end OMA.P_mo_306756

open OMA.P_mo_306756 in
theorem OMA.solution : type_of% @OMA.S_mo_306756.main := by
  refine ⟨?_, part2, ?_, fun k r hr => part4 k r _ hr rfl, part5, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨part8a, part8b, part8c⟩⟩
  · intro m h hm h0
    rw [delta_eq]
    have := Finset.single_le_sum (f := fun d => m - h d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show 0 < m by omega))
    simp only [h0] at this
    exact this
  · intro m h hh
    rw [delta_eq, delta_eq]
    apply Finset.sum_le_sum
    intro d _
    have := hh d
    simp only [spaceGenHilbert]
    simp only [Nat.min_def, min_def]
    split_ifs <;> omega
  · intro u
    refine ⟨u, ?_⟩
    funext i
    fin_cases i <;> simp [evalLinear3, ax_eq]
  · rintro ⟨L, hL⟩
    have h0 := congrFun hL 0
    have h1 := congrFun hL 1
    have h2 := congrFun hL 2
    simp [evalLinear3, cp_eq] at h0 h1 h2
    omega
  · intro u
    refine ⟨u 0, u 2 - u 0 - u 1, u 1, ?_⟩
    funext i
    fin_cases i <;> simp [evalQuadXY3, cp_eq] <;> ring
  · intro k n
    constructor
    · rintro ⟨a, b, c, rfl⟩
      rcases Nat.eq_zero_or_pos b with hb | hb
      · rcases Nat.eq_zero_or_pos c with hc | hc
        · subst hb hc
          left
          simp
        · right
          have := Nat.le_mul_of_pos_right (3 * k + 2) hc
          omega
      · right
        have := Nat.le_mul_of_pos_right (3 * k + 1) hb
        omega
    · rintro (h | h)
      · exact ⟨n / 3, 0, 0, by omega⟩
      · have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases this with h3 | h3 | h3
        · exact ⟨n / 3, 0, 0, by omega⟩
        · exact ⟨(n - 3 * k - 1) / 3, 1, 0, by omega⟩
        · exact ⟨(n - 3 * k - 2) / 3, 0, 1, by omega⟩
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold gapCount3 at *
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, List.range_succ, List.range_succ,
        List.range_succ]
      simp only [List.filter_append, List.length_append, ih]
      have a1 : (3 * k) % 3 = 0 := by omega
      have a2 : (3 * k + 1) % 3 = 1 := by omega
      have a3 : (3 * k + 1 + 1) % 3 = 2 := by omega
      simp [a1, a2, a3]
      omega
