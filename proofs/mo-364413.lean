import OMAStatements.S_mo_364413

open OMA.S_mo_364413

namespace OMA.P_mo_364413

theorem pow_eq_iff (r m k : ℕ) :
    (r : ZMod m) ^ k = 1 ↔ r ^ k ≡ 1 [MOD m] := by
  simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff (r ^ k) 1 m

theorem least_order {r m k : ℕ} (hk : 0 < k) (he : r ^ k ≡ 1 [MOD m])
    (hf : ∀ p : ℕ, p.Prime → p ∣ k → ¬ r ^ (k / p) ≡ 1 [MOD m]) :
    IsLeast {j : ℕ | 0 < j ∧ r ^ j ≡ 1 [MOD m]} k := by
  have ho : orderOf (r : ZMod m) = k :=
    orderOf_eq_of_pow_and_pow_div_prime hk ((pow_eq_iff r m k).2 he)
      (fun p hp hd h => hf p hp hd ((pow_eq_iff r m (k / p)).1 h))
  refine ⟨⟨hk, he⟩, ?_⟩
  intro j hj
  rw [← ho]
  exact orderOf_le_of_pow_eq_one hj.1 ((pow_eq_iff r m j).2 hj.2)

theorem prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hl : ∀ q ∈ l, Nat.Prime q) (hd : p ∣ l.prod) : p ∈ l := by
  induction l with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons q l ih =>
    rw [List.prod_cons, hp.dvd_mul] at hd
    rcases hd with hq | hrest
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hp (hl q (List.mem_cons_self))).1 hq))
    · exact List.mem_cons.mpr (Or.inr (ih
        (fun a ha => hl a (List.mem_cons_of_mem q ha)) hrest))

end OMA.P_mo_364413

open OMA.P_mo_364413

theorem OMA.solution : type_of% @OMA.S_mo_364413.main := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
    · intro p hlo hhi
      interval_cases p <;> decide +kernel
  · rw [show primorial 2 = 2 by decide +kernel]
    apply least_order (by decide +kernel) (by decide +kernel)
    intro p hp hd
    exact (hp.not_dvd_one hd).elim
  · rw [show primorial 3 = 6 by decide +kernel]
    apply least_order (by decide +kernel) (by decide +kernel)
    intro p hp hd
    have hmem := prime_mem_of_dvd_prod hp [2]
      (by simp [Nat.prime_two, Nat.prime_three, Nat.prime_five, Nat.prime_eleven])
      (show p ∣ ([2] : List ℕ).prod from hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst p
    decide +kernel
  · rw [show primorial 5 = 30 by decide +kernel]
    apply least_order (by decide +kernel) (by decide +kernel)
    intro p hp hd
    have hmem := prime_mem_of_dvd_prod hp [2, 2]
      (by simp [Nat.prime_two, Nat.prime_three, Nat.prime_five, Nat.prime_eleven])
      (show p ∣ ([2, 2] : List ℕ).prod from hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    all_goals decide +kernel
  · rw [show primorial 7 = 210 by decide +kernel]
    apply least_order (by decide +kernel) (by decide +kernel)
    intro p hp hd
    have hmem := prime_mem_of_dvd_prod hp [2, 3]
      (by simp [Nat.prime_two, Nat.prime_three, Nat.prime_five, Nat.prime_eleven])
      (show p ∣ ([2, 3] : List ℕ).prod from hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    all_goals decide +kernel
  · rw [show primorial 11 = 2310 by decide +kernel]
    apply least_order (by decide +kernel) (by decide +kernel)
    intro p hp hd
    have hmem := prime_mem_of_dvd_prod hp [2, 2, 5]
      (by simp [Nat.prime_two, Nat.prime_three, Nat.prime_five, Nat.prime_eleven])
      (show p ∣ ([2, 2, 5] : List ℕ).prod from hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    all_goals decide +kernel
  · rw [show primorial 13 = 30030 by decide +kernel]
    apply least_order (by decide +kernel) (by decide +kernel)
    intro p hp hd
    have hmem := prime_mem_of_dvd_prod hp [2, 2, 3, 5]
      (by simp [Nat.prime_two, Nat.prime_three, Nat.prime_five, Nat.prime_eleven])
      (show p ∣ ([2, 2, 3, 5] : List ℕ).prod from hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · rw [show primorial 17 = 510510 by decide +kernel]
    apply least_order (by decide +kernel) (by decide +kernel)
    intro p hp hd
    have hmem := prime_mem_of_dvd_prod hp [2, 2, 2, 3, 5]
      (by simp [Nat.prime_two, Nat.prime_three, Nat.prime_five, Nat.prime_eleven])
      (show p ∣ ([2, 2, 2, 3, 5] : List ℕ).prod from hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · rw [show primorial 19 = 9699690 by decide +kernel]
    apply least_order (by decide +kernel) (by decide +kernel)
    intro p hp hd
    have hmem := prime_mem_of_dvd_prod hp [2, 2, 2, 2, 3, 3]
      (by simp [Nat.prime_two, Nat.prime_three, Nat.prime_five, Nat.prime_eleven])
      (show p ∣ ([2, 2, 2, 2, 3, 3] : List ℕ).prod from hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · rw [show primorial 23 = 223092870 by decide +kernel]
    apply least_order (by decide +kernel) (by decide +kernel)
    intro p hp hd
    have hmem := prime_mem_of_dvd_prod hp [2, 2, 2, 2, 3, 3, 5, 11]
      (by simp [Nat.prime_two, Nat.prime_three, Nat.prime_five, Nat.prime_eleven])
      (show p ∣ ([2, 2, 2, 2, 3, 3, 5, 11] : List ℕ).prod from hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
