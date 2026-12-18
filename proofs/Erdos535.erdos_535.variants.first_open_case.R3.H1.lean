import OMAReductions.R_Erdos535_erdos_535_variants_first_open_case_R3
import Mathlib

/-!
# The squarefree semiprime case of Erdős 535

Credit: @bigdegenenergy.
-/

private lemma contradict_triple {A : Finset ℕ}
    (hno : ∀ S ⊆ A, S.card = 3 →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d))
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (gab : Nat.gcd a b = d) (gac : Nat.gcd a c = d) (gbc : Nat.gcd b c = d) : False := by
  have hs : ({a, b, c} : Finset ℕ) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  refine hno {a, b, c} hs hcard ⟨d, ?_⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | assumption | rw [Nat.gcd_comm]; assumption

private lemma split_off_prime {a p : ℕ} (hp : p.Prime) (hd : p ∣ a)
    (ha : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ a = q * r) :
    ∃ q : ℕ, q.Prime ∧ a = p * q := by
  obtain ⟨q, r, hq, hr, -, rfl⟩ := ha
  rcases hp.dvd_mul.mp hd with hd | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    exact ⟨r, hr, rfl⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp hd
    exact ⟨q, hq, Nat.mul_comm q p⟩

theorem OMA.solution : OMA.R_Erdos535_erdos_535_variants_first_open_case_R3.H1 := by
  intro A hfac hno
  let D (p : ℕ) := A.filter (fun a => p ∣ a)
  have hD : ∀ p : ℕ, p.Prime → (D p).card ≤ 2 := by
    intro p hp
    by_contra! hlarge
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlarge
    have hmem : ∀ {x : ℕ}, x ∈ D p → x ∈ A ∧ p ∣ x := fun hx => Finset.mem_filter.mp hx
    have hg : ∀ {x y : ℕ}, x ∈ D p → y ∈ D p → x ≠ y → Nat.gcd x y = p := by
      intro x y hx hy hxy
      obtain ⟨q, hq, rfl⟩ := split_off_prime hp (hmem hx).2 (hfac x (hmem hx).1)
      obtain ⟨r, hr, rfl⟩ := split_off_prime hp (hmem hy).2 (hfac y (hmem hy).1)
      have hqr : q ≠ r := fun he => hxy (congrArg (p * ·) he)
      rw [Nat.gcd_mul_left, ((Nat.coprime_primes hq hr).mpr hqr).gcd_eq_one, mul_one]
    exact contradict_triple hno (hmem ha).1 (hmem hb).1 (hmem hc).1 hab hac hbc
      (hg ha hb hab) (hg ha hc hac) (hg hb hc hbc)
  let B (a : ℕ) := A.filter (fun b => Nat.gcd a b ≠ 1)
  have hB : ∀ a ∈ A, (B a).card ≤ 4 := by
    intro a ha
    obtain ⟨p, q, hp, hq, -, hpq⟩ := hfac a ha
    have hsub : B a ⊆ D p ∪ D q := by
      intro b hb
      have ⟨hbA, hgab⟩ := Finset.mem_filter.mp hb
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hgab
      have hra : r ∣ p * q := hpq ▸ dvd_trans hrd (Nat.gcd_dvd_left a b)
      have hrb : r ∣ b := dvd_trans hrd (Nat.gcd_dvd_right a b)
      apply Finset.mem_union.mpr
      rcases hr.dvd_mul.mp hra with hd | hd
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).mp hd
        exact Or.inl (Finset.mem_filter.mpr ⟨hbA, hrb⟩)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
        exact Or.inr (Finset.mem_filter.mpr ⟨hbA, hrb⟩)
    have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le (D p) (D q))
    have hpcount := hD p hp
    have hqcount := hD q hq
    omega
  have self_mem : ∀ a ∈ A, a ∈ B a := by
    intro a ha
    obtain ⟨p, q, hp, hq, -, rfl⟩ := hfac a ha
    have hle := Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) (dvd_mul_right p q)
    have hp' := hp.two_le
    exact Finset.mem_filter.mpr ⟨ha, by rw [Nat.gcd_self]; omega⟩
  have outside : ∀ {a b : ℕ}, b ∈ A → b ∉ B a → Nat.gcd a b = 1 := by
    intro a b hb h
    by_contra hg
    exact h (Finset.mem_filter.mpr ⟨hb, hg⟩)
  by_contra! hlarge
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hBa := hB a ha
  obtain ⟨b, hb, hbnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (B a).card < A.card by omega)
  have hBb := hB b hb
  have hun := Finset.card_union_le (B a) (B b)
  obtain ⟨c, hc, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (B a ∪ B b).card < A.card by omega)
  have hca : c ∉ B a := fun h => hcnot (Finset.mem_union.mpr (Or.inl h))
  have hcb : c ∉ B b := fun h => hcnot (Finset.mem_union.mpr (Or.inr h))
  exact contradict_triple hno ha hb hc
    (fun e => hbnot (e ▸ self_mem a ha)) (fun e => hca (e ▸ self_mem a ha))
    (fun e => hcb (e ▸ self_mem b hb)) (outside hb hbnot) (outside hc hca) (outside hc hcb)
