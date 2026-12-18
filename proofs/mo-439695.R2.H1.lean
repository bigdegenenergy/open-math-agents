import OMAReductions.R_mo_439695_R2

/- Credit: @bigdegenenergy -/

open OMA.S_mo_439695 (IsReal DividesOnce)

 theorem OMA.solution : OMA.R_mo_439695_R2.H1 := by
  classical
  intro G _ _ r hr hOnce hNormal a ha hOdd hCoprime
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨P, hP⟩ := hNormal
  letI : (P : Subgroup G).Normal := hP
  have hd : r ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact hOnce.1
  have hn : ¬ r ^ 2 ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact hOnce.2
  have hlow : 1 ≤ (Nat.card G).factorization r :=
    (hr.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by simpa using hd)
  have hhigh : ¬ 2 ≤ (Nat.card G).factorization r :=
    fun h => hn ((hr.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h)
  have hf : (Nat.card G).factorization r = 1 := by omega
  have hcard : Nat.card (P : Subgroup G) = r := by
    rw [P.card_eq_multiplicity, hf, pow_one]
  letI : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hcard
  let φ : G →* MulAut (P : Subgroup G) := MulAut.conjNormal
  obtain ⟨u, hu⟩ := ha
  have hcomm : φ u * φ a = φ a * φ u := by
    let e := IsCyclic.mulAutMulEquiv (P : Subgroup G)
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have hinv : φ a = (φ a)⁻¹ := by
    have hh := congrArg φ hu
    simpa only [map_mul, map_inv, hcomm, mul_inv_cancel_right] using hh
  have hsquare : (φ a) ^ 2 = 1 := by
    calc
      (φ a) ^ 2 = φ a * φ a := pow_two _
      _ = φ a * (φ a)⁻¹ := congrArg (fun b => φ a * b) hinv
      _ = 1 := mul_inv_cancel _
  have hφ : φ a = 1 := orderOf_eq_one_iff.mp <|
    Nat.eq_one_of_dvd_coprimes hOdd.coprime_two_right (orderOf_map_dvd φ a)
      (orderOf_dvd_iff_pow_eq_one.mpr hsquare)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := (P : Subgroup G)) r (by rw [hcard])
  have hbG : orderOf (b : G) = r :=
    (orderOf_injective (P : Subgroup G).subtype Subtype.coe_injective b).trans hb
  have hc : a * (b : G) * a⁻¹ = (b : G) := by
    rw [← MulAut.conjNormal_apply]
    change ((φ a b : (P : Subgroup G)) : G) = (b : G)
    rw [hφ]
    rfl
  have hab : Commute a (b : G) := by
    show a * (b : G) = (b : G) * a
    simpa only [inv_mul_cancel_right] using congrArg (fun t : G => t * a) hc
  refine ⟨a * (b : G), ?_⟩
  rw [hab.orderOf_mul_eq_mul_orderOf_of_coprime (by simpa only [hbG] using hCoprime), hbG]
