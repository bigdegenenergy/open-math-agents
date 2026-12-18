import OMAStatements.S_mo_145263

open OMA.S_mo_145263

theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq hp3 hpq hgap
  have hpOdd := hp.odd_iff.mpr hp3
  have hqOdd := hq.odd_iff.mpr (show 3 ≤ q by omega)
  obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp (hpOdd.add_odd hqOdd)
  have hm2 : 2 ≤ m := by omega
  have hmComposite : ¬ m.Prime := hgap m (by omega) (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ :=
    (Nat.not_prime_iff_exists_mul_eq hm2).mp hmComposite
  have ha1 : 1 < a := by
    by_contra! h
    interval_cases a <;> simp_all
  have hb1 : 1 < b := by
    by_contra! h
    interval_cases b <;> simp_all
  have haLen : 0 < a.primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil a).mpr ha1)
  have hbLen : 0 < b.primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil b).mpr hb1)
  have hMul := (Nat.perm_primeFactorsList_mul (a := a) (b := b)
    (by omega) (by omega)).length_eq
  have hDouble := (Nat.perm_primeFactorsList_mul (a := 2) (b := m)
    (by decide) (by omega)).length_eq
  rw [hab, List.length_append] at hMul
  rw [Nat.primeFactorsList_prime Nat.prime_two, List.length_append] at hDouble
  rw [hm, hDouble]
  simp only [List.length_cons, List.length_nil]
  omega
