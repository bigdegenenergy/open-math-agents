import OMAStatements.S_mo_238078

open OMA.S_mo_238078

namespace OMA.P_mo_238078

lemma fin_ord {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] (x : K)
    (hx : x ≠ 0) (ha : IsAlgebraic (ZMod p) x) : ∃ n : ℕ, n ≠ 0 ∧ ¬ p ∣ n ∧ x ^ n = 1 := by
  haveI : FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) {x}) :=
    IntermediateField.adjoin.finiteDimensional ha.isIntegral
  haveI : Finite (IntermediateField.adjoin (ZMod p) {x}) := Module.finite_of_finite (ZMod p)
  letI := Fintype.ofFinite (IntermediateField.adjoin (ZMod p) {x})
  haveI : CharP (IntermediateField.adjoin (ZMod p) {x}) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  obtain ⟨k, -, hk⟩ := FiniteField.card (IntermediateField.adjoin (ZMod p) {x}) p
  let y : IntermediateField.adjoin (ZMod p) {x} :=
    ⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have h1 := FiniteField.pow_card_sub_one_eq_one y hy
  have hnd : ¬ p ∣ Fintype.card (IntermediateField.adjoin (ZMod p) {x}) - 1 := by
    rw [hk]
    intro h
    have hpk : p ∣ p ^ (k : ℕ) := dvd_pow_self p (PNat.ne_zero k)
    have hpos : 1 ≤ p ^ (k : ℕ) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have h2 : p ∣ (p ^ (k : ℕ) - 1) + 1 := by rw [Nat.sub_add_cancel hpos]; exact hpk
    exact (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_right h).mp h2)
  refine ⟨Fintype.card (IntermediateField.adjoin (ZMod p) {x}) - 1,
    fun h0 => hnd (by rw [h0]; exact dvd_zero p), hnd, ?_⟩
  have := congrArg Subtype.val h1
  simpa [y] using this

lemma inj {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField R) p] (t s : R) (n m : ℕ) (hpn : ¬ p ∣ n)
    (hpm : ¬ p ∣ m) (ht : t ^ n = 1) (hs : s ^ m = 1)
    (h : IsLocalRing.residue R t = IsLocalRing.residue R s) : t = s := by
  have htN : t ^ (n * m) = 1 := by rw [pow_mul, ht, one_pow]
  have hsN : s ^ (n * m) = 1 := by rw [mul_comm, pow_mul, hs, one_pow]
  have hpN : ¬ p ∣ n * m := fun hd => ((Fact.out : p.Prime).dvd_mul.mp hd).elim hpn hpm
  have hN0 : n * m ≠ 0 := fun h0 => hpN (h0 ▸ dvd_zero p)
  have hg := geom_sum₂_mul t s (n * m)
  rw [htN, hsN, sub_self] at hg
  rcases mul_eq_zero.mp hg with hG | hG
  · exfalso
    have h3 := congrArg (IsLocalRing.residue R) hG
    simp only [map_sum, map_mul, map_pow, map_zero, ← h] at h3
    rw [geom_sum₂_self] at h3
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hpN ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p _).mp h4)
    · have h5 : IsLocalRing.residue R t = 0 := pow_eq_zero_iff'.mp h4 |>.1
      have h6 := congrArg (IsLocalRing.residue R) htN
      rw [map_pow, h5, zero_pow hN0, map_one] at h6
      exact zero_ne_one h6
  · exact sub_eq_zero.mp hG

end OMA.P_mo_238078

theorem OMA.solution : type_of% @OMA.S_mo_238078.main := by
  intro p _ R _ _ _ _ _ _ _ halg hp S hS
  obtain ⟨h0, huniq⟩ := hS
  haveI : CharP (IsLocalRing.ResidueField R) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have hmem : ∀ a b : R, a - b ∈ Ideal.span {(p : R)} ↔
      IsLocalRing.residue R a = IsLocalRing.residue R b := by
    intro a b
    rw [hp, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  have hU : ∀ x a b : R, a ∈ S → b ∈ S → IsLocalRing.residue R a = IsLocalRing.residue R x →
      IsLocalRing.residue R b = IsLocalRing.residue R x → a = b := by
    intro x a b ha hb hax hbx
    obtain ⟨s, -, hs⟩ := huniq x
    rw [hs a ⟨ha, (hmem x a).2 hax.symm⟩, hs b ⟨hb, (hmem x b).2 hbx.symm⟩]
  have hE : ∀ x : R, ∃ s ∈ S, IsLocalRing.residue R s = IsLocalRing.residue R x := by
    intro x
    obtain ⟨s, ⟨hs, hx⟩, -⟩ := huniq x
    exact ⟨s, hs, ((hmem x s).1 hx).symm⟩
  have hp0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  constructor
  · constructor
    · intro hM
      have h1 : (1 : R) ∈ S := by
        obtain ⟨e, he, hre⟩ := hE 1
        have hee : e * e = e := hU 1 _ _ (hM e he e he) he (by rw [map_mul, hre, map_one, mul_one]) hre
        have hne : e ≠ 0 := by
          rintro rfl
          rw [map_zero, map_one] at hre
          exact zero_ne_one hre
        have h2 : e * (e - 1) = 0 := by rw [mul_sub, hee, mul_one, sub_self]
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h hne
        · rw [sub_eq_zero] at h
          rwa [h] at he
      have hpow : ∀ s ∈ S, ∀ n : ℕ, s ^ n ∈ S := by
        intro s hs n
        induction n with
        | zero => simpa using h1
        | succ n ih => rw [pow_succ]; exact hM _ ih _ hs
      have hsub : S ⊆ teichmullerSet p R := by
        intro s hs
        by_cases hz : IsLocalRing.residue R s = 0
        · left
          exact hU s s 0 hs h0 rfl (by rw [hz, map_zero])
        · right
          obtain ⟨n, hn0, hpn, hn⟩ :=
            OMA.P_mo_238078.fin_ord (IsLocalRing.residue R s) hz (halg _)
          exact ⟨n, hn0, hpn,
            hU (s ^ n) (s ^ n) 1 (hpow s hs n) h1 rfl (by rw [map_one, map_pow, hn])⟩
      apply Set.Subset.antisymm hsub
      intro t ht
      rcases ht with rfl | ⟨n, hn0, hpn, htn⟩
      · exact h0
      · obtain ⟨s, hs, hst⟩ := hE t
        rcases hsub hs with hs0 | ⟨m, -, hpm, hsm⟩
        · exfalso
          rw [hs0, map_zero] at hst
          have h3 := congrArg (IsLocalRing.residue R) htn
          rw [map_pow, ← hst, zero_pow hn0, map_one] at h3
          exact zero_ne_one h3
        · have h4 : t = s := OMA.P_mo_238078.inj p t s n m hpn hpm htn hsm hst.symm
          rw [h4]
          exact hs
    · rintro rfl
      intro a ha b hb
      rcases ha with rfl | ⟨n, hn0, hpn, han⟩
      · left; exact zero_mul b
      rcases hb with rfl | ⟨m, hm0, hpm, hbm⟩
      · left; exact mul_zero a
      right
      refine ⟨n * m, mul_ne_zero hn0 hm0,
        fun hd => ((Fact.out : p.Prime).dvd_mul.mp hd).elim hpn hpm, ?_⟩
      rw [mul_pow, pow_mul, han, one_pow, one_mul, mul_comm n m, pow_mul, hbm, one_pow]
  · intro hA
    obtain ⟨e, he, hre⟩ := hE 1
    have hk : ∀ k : ℕ, (k : R) * e ∈ S := by
      intro k
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        exact hA _ ih _ he
    have h2 : (p : R) * e = 0 :=
      hU 0 _ _ (hk p) h0
        (by rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, map_zero]) rfl
    rcases mul_eq_zero.mp h2 with h | h
    · exact hp0 h
    · rw [h, map_zero, map_one] at hre
      exact zero_ne_one hre
