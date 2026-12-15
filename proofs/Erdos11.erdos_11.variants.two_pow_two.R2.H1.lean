import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R2
import Mathlib.Data.Nat.Squarefree

-- Credit: @bigdegenenergy

private def squareTest (k : ℕ) : Bool :=
  (List.range 30).all (fun j => k % ((j + 2) * (j + 2)) != 0)

private lemma squarefree_of_squareTest {k : ℕ} (hk : k < 1000)
    (h : squareTest k = true) : Squarefree k := by
  have ht := List.all_eq_true.mp (show (List.range 30).all
    (fun j => k % ((j + 2) * (j + 2)) != 0) = true from h)
  have hkpos : 0 < k := by
    by_contra! hzero
    have h4 := ht 0 (by simp)
    have he : k = 0 := by omega
    simp [he] at h4
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hp2 := hp.two_le
  have hle := Nat.le_of_dvd hkpos hd
  have hp32 : p < 32 := by
    by_contra! h32
    have hsq := Nat.mul_le_mul h32 h32
    omega
  have hpTest := ht (p - 2) (List.mem_range.mpr (by omega))
  have he : p - 2 + 2 = p := by omega
  simp [he, Nat.dvd_iff_mod_eq_zero.mp hd] at hpTest

private def offsets : List ℕ := [2, 3, 4, 5, 6, 9, 17]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma checked_offsets :
    (List.range 1000).all (fun n =>
      (n % 2 != 1) || (n ≤ 1) || offsets.any (fun t => squareTest (n - t))) = true := by
  decide

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2.H1 := by
  intro n hodd hn hlt
  have checked := List.all_eq_true.mp checked_offsets n (List.mem_range.mpr hlt)
  have hAny : offsets.any (fun t => squareTest (n - t)) = true := by
    simpa [Nat.odd_iff.mp hodd, not_le.mpr hn] using checked
  obtain ⟨t, ht, htest⟩ := List.any_eq_true.mp hAny
  have hs := squarefree_of_squareTest ((Nat.sub_le n t).trans_lt hlt) htest
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
