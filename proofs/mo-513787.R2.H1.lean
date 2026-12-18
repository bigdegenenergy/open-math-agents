import OMAReductions.R_mo_513787_R2

-- Credit: @bigdegenenergy
open OMA.S_mo_513787 (S s)

unseal Nat.sqrt.iter in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem gapTable :
    ∀ (t : Fin 17) (x : Fin 55), t.val % 4 ≠ 0 →
      x.val ^ 2 + (Nat.sqrt (2989 + t.val - x.val ^ 2)) ^ 2 ≠ 2989 + t.val := by
  decide

private theorem notMemGap {t : ℕ} (ht : t < 17) (hm : t % 4 ≠ 0) :
    2989 + t ∉ S := by
  rintro ⟨x, y, h⟩
  have hnat : 2989 + t = x.natAbs ^ 2 + y.natAbs ^ 2 := by
    have hz : ((2989 + t : ℕ) : ℤ) = (x.natAbs : ℤ)^2 + (y.natAbs : ℤ)^2 := by
      simpa only [Int.natCast_natAbs, sq_abs] using h
    exact_mod_cast hz
  have hx : x.natAbs < 55 := by
    by_contra! hlarge
    have hsq := Nat.pow_le_pow_left hlarge 2
    norm_num at hsq
    omega
  have hy : 2989 + t - x.natAbs ^ 2 = y.natAbs ^ 2 := by omega
  apply gapTable ⟨t, ht⟩ ⟨x.natAbs, hx⟩ hm
  change x.natAbs ^ 2 + (Nat.sqrt (2989 + t - x.natAbs ^ 2)) ^ 2 = 2989 + t
  rw [hy, Nat.sqrt_eq']
  exact hnat.symm

private theorem points (i : ℕ) (hi : i < 5) : 2989 + i * 4 ∈ S := by
  change ∃ x y : ℤ, ((2989 + i * 4 : ℕ) : ℤ) = x ^ 2 + y ^ 2
  interval_cases i
  · exact ⟨35, 42, by norm_num⟩
  · exact ⟨17, 52, by norm_num⟩
  · exact ⟨9, 54, by norm_num⟩
  · exact ⟨20, 51, by norm_num⟩
  · exact ⟨14, 53, by norm_num⟩

private theorem initialPoints (j : ℕ) (hj : j < 8) : 1 + j * 12 ∈ S := by
  change ∃ x y : ℤ, ((1 + j * 12 : ℕ) : ℤ) = x ^ 2 + y ^ 2
  interval_cases j
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨2, 3, by norm_num⟩
  · exact ⟨0, 5, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨0, 7, by norm_num⟩
  · exact ⟨5, 6, by norm_num⟩
  · exact ⟨3, 8, by norm_num⟩
  · exact ⟨2, 9, by norm_num⟩

private theorem infiniteS : S.Infinite := by
  have hinj : Function.Injective (fun m : ℕ => m ^ 2) :=
    fun _ _ h => Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) h
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨m, rfl⟩
  exact ⟨m, 0, by push_cast; ring⟩

private theorem rangeS : Set.range s = S :=
  Nat.range_nth_of_infinite infiniteS

private theorem monoS : StrictMono s := Nat.nth_strictMono infiniteS

theorem OMA.solution : OMA.R_mo_513787_R2.H1 := by
  constructor
  · have h0 : 2989 ∈ S := by simpa using points 0 (by decide)
    obtain ⟨n, hn⟩ : 2989 ∈ Set.range s := rangeS.symm ▸ h0
    refine ⟨n, ?_⟩
    intro i
    induction i with
    | zero => simpa using hn
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpt := points (i + 1) hi
      obtain ⟨m, hm⟩ : 2989 + (i + 1) * 4 ∈ Set.range s := rangeS.symm ▸ hpt
      have hlt : n + i < m := monoS.lt_iff_lt.mp (by rw [hprev, hm]; omega)
      have hub : s (n + (i + 1)) ≤ 2989 + (i + 1) * 4 := by
        rw [← hm]
        exact monoS.monotone (by omega)
      have hlb : 2989 + i * 4 < s (n + (i + 1)) := by
        rw [← hprev]
        exact monoS (by omega)
      have hmem : s (n + (i + 1)) ∈ S :=
        rangeS ▸ Set.mem_range_self (n + (i + 1))
      by_contra hne
      let t := s (n + (i + 1)) - 2989
      have heq : 2989 + t = s (n + (i + 1)) := by dsimp [t]; omega
      exact notMemGap (t := t) (by omega) (by omega) (heq.symm ▸ hmem)
  · exact initialPoints
