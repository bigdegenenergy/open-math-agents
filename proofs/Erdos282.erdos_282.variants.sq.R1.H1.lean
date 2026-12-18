import OMAReductions.R_Erdos282_erdos_282_variants_sq_R1

/-! Termination for finite sums of reciprocal squares with quadratically spaced roots. -/

-- Credit: @bigdegenenergy

open Filter Erdos282

private abbrev sqChain (L : List ℕ) : Prop := L.IsChain (fun a b => a ^ 2 ≤ b)

private abbrev sqSum (L : List ℕ) : ℚ :=
  (L.map (fun n : ℕ => 1 / (n : ℚ) ^ 2)).sum

private lemma sqSum_nonneg (L : List ℕ) : 0 ≤ sqSum L := by
  induction L with
  | nil => simp [sqSum]
  | cons n L ih =>
    change 0 ≤ 1 / (n : ℚ) ^ 2 + sqSum L
    exact add_nonneg (by positivity) ih

private lemma sqChain_step {n m : ℕ} {L : List ℕ} (h : sqChain (n :: m :: L)) :
    n ^ 2 ≤ m ∧ sqChain (m :: L) := by
  simpa only [sqChain, List.isChain_cons_cons] using h

private lemma root_lt_sq {n : ℕ} (hn : 2 ≤ n) : n < n ^ 2 := by
  nlinarith

private lemma sqChain_lt (L : List ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hc : sqChain (n :: L)) : ∀ m ∈ L, n < m := by
  induction L generalizing n with
  | nil => simp
  | cons b L ih =>
    obtain ⟨hnb, hbL⟩ := sqChain_step hc
    have hlt := (root_lt_sq hn).trans_le hnb
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hlt
    · exact hlt.trans (ih b (by omega) hbL m hm)

set_option maxHeartbeats 1000000 in
private lemma sqSum_tail (L : List ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hc : sqChain (n :: L)) : sqSum L ≤ 2 / ((n : ℚ) ^ 2) ^ 2 := by
  induction L generalizing n with
  | nil =>
    change (0 : ℚ) ≤ 2 / ((n : ℚ) ^ 2) ^ 2
    positivity
  | cons m L ih =>
    obtain ⟨hnm, hmL⟩ := sqChain_step hc
    have hm : 2 ≤ m := hn.trans ((root_lt_sq hn).le.trans hnm)
    have hmq : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hnq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hcast : (n : ℚ) ^ 2 ≤ (m : ℚ) := by exact_mod_cast hnm
    have hpos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
    have hm4 : (2 : ℚ) / ((m : ℚ) ^ 2) ^ 2 ≤ 1 / (m : ℚ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      have haux : (0 : ℚ) ≤ (m : ℚ) ^ 2 - 2 := by nlinarith
      nlinarith [mul_nonneg hpos.le haux]
    change 1 / (m : ℚ) ^ 2 + sqSum L ≤ _
    calc
      1 / (m : ℚ) ^ 2 + sqSum L ≤ 1 / (m : ℚ) ^ 2 + 2 / ((m : ℚ) ^ 2) ^ 2 :=
        add_le_add (le_refl _) (ih m hm hmL)
      _ ≤ 1 / (m : ℚ) ^ 2 + 1 / (m : ℚ) ^ 2 := add_le_add (le_refl _) hm4
      _ = 2 / (m : ℚ) ^ 2 := by rw [← add_div]; norm_num
      _ ≤ 2 / ((n : ℚ) ^ 2) ^ 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hcast 2

private lemma sqSum_gap {q : ℚ} (hq : 2 ≤ q) :
    1 / q ^ 2 + 2 / (q ^ 2) ^ 2 < 1 / (q - 1) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hp : 0 < q - 1 := by linarith
  have hd : 0 < q ^ 2 - 2 := by nlinarith
  calc
    _ = (q ^ 2 + 2) / (q ^ 2) ^ 2 := by field_simp
    _ < 1 / (q ^ 2 - 2) := by
      rw [div_lt_div_iff₀ (by positivity) hd]
      nlinarith
    _ < 1 / (q - 1) ^ 2 := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith

set_option maxHeartbeats 1200000 in
private lemma sqSum_head (L : List ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hc : sqChain (n :: L)) (A : Set ℕ) (hA : A ⊆ {k | IsSquare k})
    (hmem : n ^ 2 ∈ A) :
    sInf {k : ℕ | k ∈ A ∧ 1 / sqSum (n :: L) ≤ (k : ℚ)} = n ^ 2 := by
  have hnq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  change sInf {k : ℕ | k ∈ A ∧
    1 / (1 / (n : ℚ) ^ 2 + sqSum L) ≤ (k : ℚ)} = n ^ 2
  let x : ℚ := 1 / (n : ℚ) ^ 2 + sqSum L
  change sInf {k : ℕ | k ∈ A ∧ 1 / x ≤ (k : ℚ)} = n ^ 2
  have hxpos : 0 < x := add_pos_of_pos_of_nonneg (by positivity) (sqSum_nonneg L)
  have hxmin : 1 / (n : ℚ) ^ 2 ≤ x := le_add_of_nonneg_right (sqSum_nonneg L)
  have hxmax : x < 1 / ((n : ℚ) - 1) ^ 2 :=
    (add_le_add (le_refl (1 / (n : ℚ) ^ 2)) (sqSum_tail L n hn hc)).trans_lt (sqSum_gap hnq)
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨hmem, ?_⟩
    rw [Nat.cast_pow, div_le_iff₀ hxpos]
    have h := (div_le_iff₀ (show 0 < (n : ℚ) ^ 2 by positivity)).mp hxmin
    simpa [mul_comm] using h
  · intro k hk
    rcases hk with ⟨hkA, hkx⟩
    have hs : IsSquare k := hA hkA
    obtain ⟨m, rfl⟩ := hs
    by_contra! hlt
    have hmn : m < n := by
      by_contra! h
      have hle : n ^ 2 ≤ m * m := by
        simpa only [pow_two] using Nat.mul_le_mul h h
      exact hlt.not_ge hle
    have hmle : (m : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast (show m + 1 ≤ n by omega)
    have hsub : (0 : ℚ) ≤ (n : ℚ) - 1 := by linarith
    have hkbound : ((m * m : ℕ) : ℚ) ≤ ((n : ℚ) - 1) ^ 2 := by
      rw [Nat.cast_mul, ← pow_two]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hstrict : ((n : ℚ) - 1) ^ 2 < 1 / x := by
      rw [lt_div_iff₀ hxpos]
      have hh := (lt_div_iff₀ (show 0 < ((n : ℚ) - 1) ^ 2 by
        exact pow_pos (by linarith) _)).mp hxmax
      simpa [mul_comm] using hh
    exact (not_lt_of_ge (hkx.trans hkbound)) hstrict

private lemma sqSum_rem (L : List ℕ) (hL : ∀ n ∈ L, 2 ≤ n) (hc : sqChain L)
    (A : Set ℕ) (hA : A ⊆ {k | IsSquare k}) (hm : ∀ n ∈ L, n ^ 2 ∈ A)
    (t : ℕ) (ht : L.length ≤ t) : greedyUnitFractionRem A (sqSum L) t = 0 := by
  induction L generalizing A t with
  | nil => simp [sqSum, greedyUnitFractionRem]
  | cons n L ih =>
    have hn := hL n (by simp)
    have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpos : 0 < sqSum (n :: L) :=
      add_pos_of_pos_of_nonneg (by positivity : 0 < 1 / (n : ℚ) ^ 2) (sqSum_nonneg L)
    have hhead := sqSum_head L n hn hc A hA (hm n (by simp))
    have hsub : sqSum (n :: L) - 1 / ((n ^ 2 : ℕ) : ℚ) = sqSum L := by
      simp only [sqSum, List.map_cons, List.sum_cons, Nat.cast_pow]
      ring
    have hc' : sqChain L := by
      cases L with
      | nil => simp [sqChain]
      | cons m L => exact (sqChain_step hc).2
    cases t with
    | zero => simp at ht
    | succ t =>
      rw [greedyUnitFractionRem, if_neg (not_le_of_gt hpos)]
      simp only [hhead, hsub]
      apply ih (fun m h => hL m (List.mem_cons_of_mem _ h)) hc'
      · exact fun _ h => hA h.1
      · intro m h
        refine ⟨hm m (List.mem_cons_of_mem _ h), ?_⟩
        have hlt := sqChain_lt L n hn hc m h
        have hpow : n ^ 2 < m ^ 2 := by nlinarith
        simpa using hpow.ne'
      · simpa using ht

theorem OMA.solution : OMA.R_Erdos282_erdos_282_variants_sq_R1.H1 := by
  intro L hL hc
  refine eventually_atTop.2 ⟨L.length, ?_⟩
  intro t ht
  exact sqSum_rem L hL hc _ (fun _ h => h)
    (fun n _ => ⟨n, by ring⟩) t ht
