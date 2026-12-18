import OMAReductions.R_mse_49627_R1

-- Credit: @bigdegenenergy

open OMA.S_mse_49627 (N)

theorem OMA.solution : OMA.R_mse_49627_R1.H1 := by
  intro p _ hbound
  let x := primorial p
  let r := N (x + 2)
  let d := r - x
  change d ≤ p ^ 2 at hbound
  change d.Prime
  have hr : x + 2 ≤ r ∧ r.Prime := Nat.find_spec (Nat.exists_infinite_primes (x + 2))
  have hdx : d + x = r := Nat.sub_add_cancel (by omega)
  have hd : 2 ≤ d := by omega
  by_contra hcomp
  let q := d.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ d := Nat.minFac_dvd d
  have hsq : q ^ 2 ≤ p ^ 2 :=
    (Nat.minFac_sq_le_self (by omega) hcomp).trans hbound
  have hqp : q ≤ p :=
    (pow_le_pow_iff_left₀ (Nat.zero_le q) (Nat.zero_le p) (by decide : 2 ≠ 0)).mp hsq
  have hqx : q ∣ x := hq.dvd_primorial_iff.mpr hqp
  have hqr : q ∣ r := hdx ▸ dvd_add hqd hqx
  have hqr_eq : q = r := (Nat.dvd_prime_two_le hr.2 hq.two_le).mp hqr
  have hqx_le : q ≤ x := Nat.le_of_dvd (primorial_pos p) hqx
  omega
