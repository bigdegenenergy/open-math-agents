import OMAStatements.S_mo_62145

open OMA.S_mo_62145

namespace OMA.P_mo_62145

private lemma tPower_zero : tPower 0 = 1 := LaurentPolynomial.T_zero

private lemma tPower_add (m n : ℤ) : tPower (m + n) = tPower m * tPower n :=
  LaurentPolynomial.T_add m n

private lemma tPower_mul_tPower (m n : ℤ) : tPower m * tPower n = tPower (m + n) :=
  (LaurentPolynomial.T_add m n).symm

private lemma tPower_ne_zero (n : ℤ) : tPower n ≠ 0 :=
  (LaurentPolynomial.isUnit_T n).ne_zero

private noncomputable def f (n : ℤ) : R :=
  if n % 2 = 0 then 0
  else
    let k := (n - 1) / 2
    if k % 2 = 0 then tPower (-(k * (k + 1)))
    else -tPower (-(k * (k + 1)))

private lemma f_even {n : ℤ} (hn : n % 2 = 0) : f n = 0 := by
  simp [f, hn]

private lemma f_odd_val (k : ℤ) :
    f (2 * k + 1) = if k % 2 = 0 then tPower (-(k * (k + 1))) else -tPower (-(k * (k + 1))) := by
  have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * k + 1 - 1) / 2 = k := by omega
  simp [f, h1, h2]

private lemma f_odd_ne_zero (k : ℤ) : f (2 * k + 1) ≠ 0 := by
  rw [f_odd_val]
  split_ifs
  · exact tPower_ne_zero _
  · exact neg_ne_zero.mpr (tPower_ne_zero _)

private lemma f_odd (n : ℤ) : f (-n) = -f n := by
  by_cases hn : n % 2 = 0
  · have hneg : (-n) % 2 = 0 := by omega
    simp [f, hn, hneg]
  · have hneg : (-n) % 2 ≠ 0 := by omega
    set k := (n - 1) / 2
    have hnk : n = 2 * k + 1 := by omega
    have hnegk : (-n - 1) / 2 = -k - 1 := by omega
    have hquad : (-k - 1) * (-k - 1 + 1) = k * (k + 1) := by ring
    have hkn : (n - 1) / 2 = k := rfl
    simp only [f, hn, hneg, ↓reduceIte, hnegk, hkn, hquad]
    by_cases hk : k % 2 = 0
    · have hk' : (-k - 1) % 2 ≠ 0 := by omega
      simp [hk, hk']
    · have hk' : (-k - 1) % 2 = 0 := by omega
      simp [hk, hk']

private noncomputable def q : Operator :=
  Finsupp.single (1, 0) 1 + Finsupp.single (-1, -1) (tPower (-1))

private lemma applyAt_single (g : Sequence) (n : ℤ) (i : Exponent) (c : R) :
    applyAt g n (Finsupp.single i c) = c * (tPower ((n + i.1) * i.2) * g (n + i.1)) := by
  simp [applyAt, Finsupp.linearCombination_single, smul_eq_mul]

private lemma q_ann : Annihilates f q := by
  intro n
  simp only [q, map_add, applyAt_single]
  have h0 : (n + 1) * (0 : ℤ) = 0 := by ring
  rw [h0, tPower_zero, one_mul, one_mul]
  have h1 : tPower (-1) * (tPower ((n + -1) * -1) * f (n + -1)) =
      tPower (-n) * f (n - 1) := by
    rw [← mul_assoc, tPower_mul_tPower]
    have he : (-1 : ℤ) + (n + -1) * -1 = -n := by ring
    have hs : n + (-1 : ℤ) = n - 1 := by ring
    rw [he, hs]
  rw [h1]
  by_cases hn : n % 2 = 0
  · set k := n / 2
    have hnk : n = 2 * k := by omega
    have hp1 : n + 1 = 2 * k + 1 := by omega
    have hm1 : n - 1 = 2 * (k - 1) + 1 := by omega
    rw [hp1, hm1, f_odd_val k, f_odd_val (k - 1)]
    have he : -n + -((k - 1) * (k - 1 + 1)) = -(k * (k + 1)) := by
      rw [hnk]; ring
    by_cases hk : k % 2 = 0
    · have hk' : (k - 1) % 2 ≠ 0 := by omega
      simp only [hk, hk', ↓reduceIte, mul_neg, tPower_mul_tPower, he, add_neg_cancel]
    · have hk' : (k - 1) % 2 = 0 := by omega
      simp only [hk, hk', ↓reduceIte, tPower_mul_tPower, he, neg_add_cancel]
  · have hp1 : (n + 1) % 2 = 0 := by omega
    have hm1 : (n - 1) % 2 = 0 := by omega
    rw [f_even hp1, f_even hm1, mul_zero, add_zero]

private lemma applyAt_leftMonomial (g : Sequence) (n : ℤ) (c : R) (i : Exponent) (p : Operator) :
    applyAt g n (leftMonomial c i p) =
      c * tPower ((n + i.1) * i.2) * applyAt g (n + i.1) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂, mul_add]
  | single j r =>
    simp only [leftMonomial, Finsupp.linearCombination_single, map_smul, applyAt_single, smul_eq_mul]
    have h1 : tPower (-(i.2 * j.1)) * tPower ((n + i.1 + j.1) * (i.2 + j.2)) =
        tPower ((n + i.1) * i.2) * tPower ((n + i.1 + j.1) * j.2) := by
      rw [tPower_mul_tPower, tPower_mul_tPower]
      congr 1; ring
    have h2 : n + (i.1 + j.1) = n + i.1 + j.1 := by ring
    rw [h2]
    calc
      r * (c * tPower (-(i.2 * j.1)) * (tPower ((n + i.1 + j.1) * (i.2 + j.2)) * g (n + i.1 + j.1)))
        = r * c * (tPower (-(i.2 * j.1)) * tPower ((n + i.1 + j.1) * (i.2 + j.2))) * g (n + i.1 + j.1) := by ring
      _ = r * c * (tPower ((n + i.1) * i.2) * tPower ((n + i.1 + j.1) * j.2)) * g (n + i.1 + j.1) := by
            rw [h1]
      _ = c * tPower ((n + i.1) * i.2) * (r * (tPower ((n + i.1 + j.1) * j.2) * g (n + i.1 + j.1))) := by ring

private lemma annihilates_leftMonomial {g : Sequence} {p : Operator} (hp : Annihilates g p)
    (c : R) (i : Exponent) : Annihilates g (leftMonomial c i p) := by
  intro n
  rw [applyAt_leftMonomial, hp (n + i.1), mul_zero]

private lemma annihilates_add {g : Sequence} {p₁ p₂ : Operator}
    (h₁ : Annihilates g p₁) (h₂ : Annihilates g p₂) : Annihilates g (p₁ + p₂) := by
  intro n
  simp [map_add, h₁ n, h₂ n]

private lemma annihilates_sub {g : Sequence} {p₁ p₂ : Operator}
    (h₁ : Annihilates g p₁) (h₂ : Annihilates g p₂) : Annihilates g (p₁ - p₂) := by
  intro n
  simp [map_sub, h₁ n, h₂ n]

private noncomputable def ev1 (p : R) : ℂ := p.coeff.sum (fun _ c => c)

private lemma ev1_zero : ev1 0 = 0 := by simp [ev1]

private lemma ev1_add (a b : R) : ev1 (a + b) = ev1 a + ev1 b := by
  simpa [ev1, map_add] using Finsupp.sum_add_index' (f := a.coeff) (g := b.coeff)
    (h := fun _ (c : ℂ) => c) (fun _ => rfl) (fun _ _ _ => rfl)

private lemma ev1_single (n : ℤ) (c : ℂ) : ev1 (AddMonoidAlgebra.single n c) = c := by
  have h : (AddMonoidAlgebra.single n c : R).coeff = Finsupp.single n c := by
    ext m
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [ev1, h, Finsupp.sum_single_index rfl]

private lemma ev1_C_mul_T (n : ℤ) (c : ℂ) : ev1 (LaurentPolynomial.C c * LaurentPolynomial.T n) = c := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact ev1_single n c

private lemma ev1_tPower (n : ℤ) : ev1 (tPower n) = 1 := by
  simpa [tPower] using ev1_single n 1

private lemma ev1_one : ev1 1 = 1 := by
  rw [← tPower_zero]
  exact ev1_tPower 0

private lemma ev1_mul (a b : R) : ev1 (a * b) = ev1 a * ev1 b := by
  induction a using LaurentPolynomial.induction_on' with
  | add a₁ a₂ h₁ h₂ =>
    rw [add_mul, ev1_add, ev1_add, h₁, h₂, add_mul]
  | C_mul_T n r =>
    induction b using LaurentPolynomial.induction_on' with
    | add b₁ b₂ h₁ h₂ =>
      rw [mul_add, ev1_add, ev1_add, h₁, h₂, mul_add]
    | C_mul_T m s =>
      rw [ev1_C_mul_T, ev1_C_mul_T]
      have hmul : LaurentPolynomial.C r * LaurentPolynomial.T n *
          (LaurentPolynomial.C s * LaurentPolynomial.T m) =
          LaurentPolynomial.C (r * s) * LaurentPolynomial.T (n + m) := by
        rw [map_mul, LaurentPolynomial.T_add]
        ring
      rw [hmul, ev1_C_mul_T]

private def signZ (y : ℤ) : ℂ := if y % 2 = 0 then 1 else -1

private lemma signZ_zero : signZ 0 = 1 := by simp [signZ]

private lemma signZ_neg_one : signZ (-1) = -1 := by simp [signZ]

private lemma signZ_neg (y : ℤ) : signZ (-y) = signZ y := by
  by_cases hy : y % 2 = 0
  · have h' : (-y) % 2 = 0 := by omega
    simp [signZ, hy, h']
  · have h' : (-y) % 2 ≠ 0 := by omega
    simp [signZ, hy, h']

private lemma signZ_add (a b : ℤ) : signZ (a + b) = signZ a * signZ b := by
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [signZ, ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [signZ, ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [signZ, ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [signZ, ha, hb, hab]

private noncomputable def ev (p : Operator) : ℂ :=
  p.sum (fun i c => ev1 c * signZ i.2)

private lemma ev_zero : ev 0 = 0 := by simp [ev]

private lemma ev_add (p₁ p₂ : Operator) : ev (p₁ + p₂) = ev p₁ + ev p₂ := by
  simpa [ev] using Finsupp.sum_add_index' (f := p₁) (g := p₂)
    (h := fun (i : Exponent) (c : R) => ev1 c * signZ i.2)
    (fun _ => by simp [ev1_zero])
    (fun _ a b => by rw [ev1_add, add_mul])

private lemma ev_single (i : Exponent) (c : R) : ev (Finsupp.single i c) = ev1 c * signZ i.2 := by
  simp [ev, ev1_zero]

private lemma ev_q : ev q = 0 := by
  rw [q, ev_add, ev_single, ev_single, ev1_one, ev1_tPower, signZ_zero, signZ_neg_one]
  ring

private lemma ev_leftMonomial (c : R) (i : Exponent) (p : Operator) :
    ev (leftMonomial c i p) = ev1 c * signZ i.2 * ev p := by
  induction p using Finsupp.induction_linear with
  | zero => simp [ev_zero]
  | add p₁ p₂ h₁ h₂ => simp [map_add, ev_add, h₁, h₂, mul_add]
  | single j r =>
    simp only [leftMonomial, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
      ev_single, ev1_mul, ev1_tPower, mul_one, signZ_add]
    ring

private noncomputable def phi : Operator →+ ℂ where
  toFun p := p.sum (fun i c => ev1 c * (i.1 : ℂ) * signZ i.2)
  map_zero' := by simp
  map_add' p₁ p₂ := by
    simpa using Finsupp.sum_add_index' (f := p₁) (g := p₂)
      (h := fun (i : Exponent) (c : R) => ev1 c * (i.1 : ℂ) * signZ i.2)
      (fun _ => by simp [ev1_zero])
      (fun _ a b => by rw [ev1_add]; ring)

private lemma phi_single (i : Exponent) (c : R) :
    phi (Finsupp.single i c) = ev1 c * (i.1 : ℂ) * signZ i.2 := by
  change (Finsupp.single i c).sum (fun i c => ev1 c * (i.1 : ℂ) * signZ i.2) = _
  simp [ev1_zero]

private lemma phi_q : phi q = 2 := by
  rw [q, map_add, phi_single, phi_single, ev1_one, ev1_tPower, signZ_zero, signZ_neg_one]
  norm_num

private lemma phi_reflection (p : Operator) : phi (reflection p) = -phi p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]; ring
  | single j r =>
    simp only [reflection, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
      mul_one, phi_single, Int.cast_neg, signZ_neg]
    ring

private lemma phi_eq_zero_of_symm {p : Operator} (hp : reflection p = p) : phi p = 0 := by
  have h := phi_reflection p
  rw [hp] at h
  have h2 : (2 : ℂ) * phi p = 0 := by
    calc (2 : ℂ) * phi p = phi p + phi p := by ring
      _ = phi p + (-phi p) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma phi_leftMonomial (c : R) (i : Exponent) (p : Operator) :
    phi (leftMonomial c i p) = ev1 c * signZ i.2 * ((i.1 : ℂ) * ev p + phi p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp [ev_zero]
  | add p₁ p₂ h₁ h₂ =>
    simp only [map_add, ev_add, h₁, h₂]
    ring
  | single j r =>
    simp only [leftMonomial, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
      phi_single, ev_single, ev1_mul, ev1_tPower, mul_one, Int.cast_add, signZ_add]
    ring

private lemma leftMonomial_q (c : R) (a b : ℤ) :
    leftMonomial c (a, b) q =
      Finsupp.single (a + 1, b) (c * tPower (-b)) +
      Finsupp.single (a - 1, b - 1) (c * tPower (b - 1)) := by
  simp only [q, map_add, leftMonomial, Finsupp.linearCombination_single, Finsupp.smul_single,
    smul_eq_mul, one_mul]
  have h1 : (a + 1, b + 0) = (a + 1, b) := by simp
  have h2 : -(b * (1 : ℤ)) = -b := by ring
  have h3 : (a + -1, b + -1) = (a - 1, b - 1) := by ext <;> simp <;> ring
  have h4 : tPower (-1) * (c * tPower (-(b * -1))) = c * tPower (b - 1) := by
    rw [show -(b * (-1 : ℤ)) = b by ring, ← mul_assoc, mul_comm (tPower (-1)) c, mul_assoc,
      tPower_mul_tPower, show (-1 : ℤ) + b = b - 1 by ring]
  rw [h1, h2, h3, h4]

private lemma reduce_single (n : ℕ) :
    ∀ (x y : ℤ) (c : R), x.natAbs ≤ n →
      ∃ r s : Operator, Finsupp.single (x, y) c = r + s ∧
        Annihilates f r ∧ ev r = 0 ∧ ∀ i ∈ s.support, i.1 = 0 ∨ i.1 = 1 := by
  induction n with
  | zero =>
    intro x y c hx
    have hx0 : x = 0 := by omega
    refine ⟨0, Finsupp.single (x, y) c, by simp, fun _ => by simp, ev_zero, ?_⟩
    intro i hi
    have hieq := Finsupp.support_single_subset hi
    simp only [Finset.mem_singleton] at hieq
    left; rw [hieq]; exact hx0
  | succ n ih =>
    intro x y c hx
    by_cases h01 : x = 0 ∨ x = 1
    · refine ⟨0, Finsupp.single (x, y) c, by simp, fun _ => by simp, ev_zero, ?_⟩
      intro i hi
      have hieq := Finsupp.support_single_subset hi
      simp only [Finset.mem_singleton] at hieq
      rw [hieq]; exact h01
    · by_cases hpos : 2 ≤ x
      · set m := leftMonomial (c * tPower y) (x - 1, y) q
        have hm : m = Finsupp.single (x, y) c +
            Finsupp.single (x - 2, y - 1) (c * tPower (2 * y - 1)) := by
          simp only [m, leftMonomial_q]
          congr 1
          · congr 1
            · ext <;> simp
            · rw [mul_assoc, tPower_mul_tPower, add_neg_cancel, tPower_zero, mul_one]
          · congr 1
            · ext <;> simp <;> ring
            · rw [mul_assoc, tPower_mul_tPower]
              congr 2; ring
        have hstep : (x - 2).natAbs ≤ n := by omega
        rcases ih (x - 2) (y - 1) (-(c * tPower (2 * y - 1))) hstep with ⟨r', s', heq, hann, hev, hsupp⟩
        refine ⟨m + r', s', ?_, annihilates_add (annihilates_leftMonomial q_ann _ _) hann, ?_, hsupp⟩
        · rw [add_assoc, ← heq, hm, add_assoc, ← Finsupp.single_add, add_neg_cancel,
            Finsupp.single_zero, add_zero]
        · rw [ev_add, ev_leftMonomial, ev_q, mul_zero, zero_add, hev]
      · have hneg : x ≤ -1 := by omega
        set m := leftMonomial (c * tPower (-y)) (x + 1, y + 1) q
        have hm : m = Finsupp.single (x + 2, y + 1) (c * tPower (-2 * y - 1)) +
            Finsupp.single (x, y) c := by
          simp only [m, leftMonomial_q]
          congr 1
          · congr 1
            · ext <;> simp <;> ring
            · rw [mul_assoc, tPower_mul_tPower]
              congr 2; ring
          · congr 1
            · ext <;> simp
            · rw [mul_assoc, tPower_mul_tPower]
              have he : -y + (y + 1 - 1) = 0 := by ring
              rw [he, tPower_zero, mul_one]
        by_cases hx1 : x = -1
        · refine ⟨m, Finsupp.single (x + 2, y + 1) (-(c * tPower (-2 * y - 1))), ?_,
            annihilates_leftMonomial q_ann _ _, ?_, ?_⟩
          · rw [hm, add_comm (Finsupp.single (x + 2, y + 1) _), add_assoc, ← Finsupp.single_add,
              add_neg_cancel, Finsupp.single_zero, add_zero]
          · rw [ev_leftMonomial, ev_q, mul_zero]
          · intro i hi
            have hieq := Finsupp.support_single_subset hi
            simp only [Finset.mem_singleton] at hieq
            right; rw [hieq]; dsimp; omega
        · have hstep : (x + 2).natAbs ≤ n := by omega
          rcases ih (x + 2) (y + 1) (-(c * tPower (-2 * y - 1))) hstep with ⟨r', s', heq, hann, hev, hsupp⟩
          refine ⟨m + r', s', ?_, annihilates_add (annihilates_leftMonomial q_ann _ _) hann, ?_, hsupp⟩
          · rw [add_assoc, ← heq, hm, add_comm (Finsupp.single (x + 2, y + 1) _), add_assoc,
              ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, add_zero]
          · rw [ev_add, ev_leftMonomial, ev_q, mul_zero, zero_add, hev]

private lemma reduce_operator (p : Operator) :
    ∃ r s : Operator, p = r + s ∧ Annihilates f r ∧ ev r = 0 ∧
      ∀ i ∈ s.support, i.1 = 0 ∨ i.1 = 1 := by
  induction p using Finsupp.induction_linear with
  | zero =>
    exact ⟨0, 0, by simp, fun _ => by simp, ev_zero, by simp⟩
  | add p₁ p₂ h₁ h₂ =>
    rcases h₁ with ⟨r₁, s₁, heq₁, hann₁, hev₁, hsupp₁⟩
    rcases h₂ with ⟨r₂, s₂, heq₂, hann₂, hev₂, hsupp₂⟩
    refine ⟨r₁ + r₂, s₁ + s₂, ?_, annihilates_add hann₁ hann₂, ?_, ?_⟩
    · rw [heq₁, heq₂]; abel
    · rw [ev_add, hev₁, hev₂, add_zero]
    · intro i hi
      rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h
      · exact hsupp₁ i h
      · exact hsupp₂ i h
  | single i c =>
    exact reduce_single i.1.natAbs i.1 i.2 c le_rfl

private lemma coeff_mul_tPower (p : R) (n m : ℤ) :
    (p * tPower n).coeff m = p.coeff (m - n) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp [add_mul, h₁, h₂]
  | C_mul_T k a =>
    rw [tPower, LaurentPolynomial.mul_T_assoc, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single]
    by_cases h : k + n = m
    · have h' : k = m - n := by omega
      simp [h, h']
    · have h' : k ≠ m - n := by omega
      simp [h, h']

private lemma laurent_vanish (g : ℤ →₀ R)
    (hg : ∀ k : ℤ, g.sum (fun y c => c * tPower ((2 * k + 1) * y)) = 0) :
    g = 0 := by
  by_contra hne
  have hsupp : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  set ymax := g.support.max' hsupp
  have hymax_mem : ymax ∈ g.support := Finset.max'_mem g.support hsupp
  have hgy_ne : g ymax ≠ 0 := Finsupp.mem_support_iff.mp hymax_mem
  have hgy_coeff_ne : (g ymax).coeff ≠ 0 := by
    intro h0
    apply hgy_ne
    ext a
    simp [h0]
  have hgy_supp : (g ymax).coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hgy_coeff_ne
  rcases hgy_supp with ⟨d0, hd0⟩
  set S : Finset ℤ := g.support.biUnion (fun y => (g y).coeff.support)
  have hd0S : d0 ∈ S := Finset.mem_biUnion.mpr ⟨ymax, hymax_mem, hd0⟩
  have hSne : S.Nonempty := ⟨d0, hd0S⟩
  set M := S.max' hSne
  set k : ℤ := max 0 (M - d0) + 1
  have hk_big : M - d0 < 2 * k + 1 := by omega
  have hsum0 := congr_arg (fun r : R => r.coeff (d0 + (2 * k + 1) * ymax)) (hg k)
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_zero,
    Finsupp.finset_sum_apply, Finsupp.coe_zero, Pi.zero_apply] at hsum0
  rw [Finset.sum_eq_single ymax] at hsum0
  · rw [coeff_mul_tPower] at hsum0
    have heq : d0 + (2 * k + 1) * ymax - (2 * k + 1) * ymax = d0 := by ring
    rw [heq] at hsum0
    exact (Finsupp.mem_support_iff.mp hd0) hsum0
  · intro y hy hne_y
    rw [coeff_mul_tPower]
    have hyle : y ≤ ymax := Finset.le_max' g.support y hy
    have hylt : y < ymax := lt_of_le_of_ne hyle hne_y
    have hgtM : M < d0 + (2 * k + 1) * ymax - (2 * k + 1) * y := by
      have h1 : 1 ≤ ymax - y := by omega
      have h2 : 0 < 2 * k + 1 := by omega
      nlinarith
    by_contra hcoeff_ne
    have hmem : d0 + (2 * k + 1) * ymax - (2 * k + 1) * y ∈ (g y).coeff.support :=
      Finsupp.mem_support_iff.mpr hcoeff_ne
    have hmemS : d0 + (2 * k + 1) * ymax - (2 * k + 1) * y ∈ S :=
      Finset.mem_biUnion.mpr ⟨y, hy, hmem⟩
    have hleM : d0 + (2 * k + 1) * ymax - (2 * k + 1) * y ≤ M := Finset.le_max' S _ hmemS
    omega
  · intro hnot
    exact absurd hymax_mem hnot

private lemma strip_vanish (s : Operator) (hs : Annihilates f s)
    (hsupp : ∀ i ∈ s.support, i.1 = 0 ∨ i.1 = 1) : s = 0 := by
  let g0 : ℤ →₀ R := s.comapDomain (fun y => (0, y)) (by intro a b h; simpa using h)
  let g1 : ℤ →₀ R := s.comapDomain (fun y => (1, y)) (by intro a b h; simpa using h)
  have hg0_app : ∀ y, g0 y = s (0, y) := fun _ => rfl
  have hg1_app : ∀ y, g1 y = s (1, y) := fun _ => rfl
  have hg0 : g0 = 0 := by
    apply laurent_vanish
    intro k
    have h := hs (2 * k + 1)
    have hmul : g0.sum (fun y c => c * tPower ((2 * k + 1) * y)) * f (2 * k + 1) = 0 := by
      rw [← h]
      simp only [applyAt, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
        Finset.sum_mul]
      symm
      rw [← Finset.sum_subset (s₁ := g0.support.image (fun y => (0, y))) (s₂ := s.support)]
      · rw [Finset.sum_image (by intro a _ b _ hab; simpa using hab)]
        refine Finset.sum_congr rfl ?_
        intro y _
        rw [hg0_app]
        have h0 : 2 * k + 1 + (0 : ℤ) = 2 * k + 1 := by ring
        rw [h0]; ring
      · intro i hi
        rcases Finset.mem_image.mp hi with ⟨y, hy, rfl⟩
        rw [Finsupp.mem_support_iff, ← hg0_app]
        exact Finsupp.mem_support_iff.mp hy
      · intro i hi hni
        rcases hsupp i hi with hx0 | hx1
        · exfalso
          apply hni
          refine Finset.mem_image.mpr ⟨i.2, ?_, Prod.ext hx0.symm rfl⟩
          rw [Finsupp.mem_support_iff, hg0_app]
          have hi' : (0, i.2) = i := Prod.ext hx0.symm rfl
          rw [hi']
          exact Finsupp.mem_support_iff.mp hi
        · have hev : (2 * k + 1 + i.1) % 2 = 0 := by omega
          rw [f_even hev, mul_zero, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_right (f_odd_ne_zero k)
  have hg1 : g1 = 0 := by
    apply laurent_vanish
    intro k
    have h := hs (2 * k)
    have hmul : g1.sum (fun y c => c * tPower ((2 * k + 1) * y)) * f (2 * k + 1) = 0 := by
      rw [← h]
      simp only [applyAt, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
        Finset.sum_mul]
      symm
      rw [← Finset.sum_subset (s₁ := g1.support.image (fun y => (1, y))) (s₂ := s.support)]
      · rw [Finset.sum_image (by intro a _ b _ hab; simpa using hab)]
        refine Finset.sum_congr rfl ?_
        intro y _
        rw [hg1_app]; ring
      · intro i hi
        rcases Finset.mem_image.mp hi with ⟨y, hy, rfl⟩
        rw [Finsupp.mem_support_iff, ← hg1_app]
        exact Finsupp.mem_support_iff.mp hy
      · intro i hi hni
        rcases hsupp i hi with hx0 | hx1
        · have hev : (2 * k + i.1) % 2 = 0 := by omega
          rw [f_even hev, mul_zero, mul_zero]
        · exfalso
          apply hni
          refine Finset.mem_image.mpr ⟨i.2, ?_, Prod.ext hx1.symm rfl⟩
          rw [Finsupp.mem_support_iff, hg1_app]
          have hi' : (1, i.2) = i := Prod.ext hx1.symm rfl
          rw [hi']
          exact Finsupp.mem_support_iff.mp hi
    exact (mul_eq_zero.mp hmul).resolve_right (f_odd_ne_zero k)
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ s.support
  · rcases hsupp i hi with hx0 | hx1
    · have hi' : i = (0, i.2) := Prod.ext hx0 rfl
      rw [hi', ← hg0_app, hg0]; simp
    · have hi' : i = (1, i.2) := Prod.ext hx1 rfl
      rw [hi', ← hg1_app, hg1]; simp
  · exact Finsupp.notMem_support_iff.mp hi

private lemma ev_eq_zero_of_ann {p : Operator} (hp : Annihilates f p) : ev p = 0 := by
  rcases reduce_operator p with ⟨r, s, heq, hr_ann, hr_ev, hs_supp⟩
  have hs_ann : Annihilates f s := by
    have : s = p - r := by rw [heq]; abel
    rw [this]
    exact annihilates_sub hp hr_ann
  have hs0 : s = 0 := strip_vanish s hs_ann hs_supp
  rw [heq, hs0, add_zero, hr_ev]

private lemma phi_eq_zero_of_mem {p : Operator} (hp : p ∈ symmetricGenerated f) : phi p = 0 := by
  have hle : symmetricGenerated f ≤ phi.ker := by
    rw [symmetricGenerated, AddSubgroup.closure_le]
    rintro x ⟨c, i, y, hsym, hann, rfl⟩
    change phi (leftMonomial c i y) = 0
    rw [phi_leftMonomial, ev_eq_zero_of_ann hann, phi_eq_zero_of_symm hsym]
    ring
  exact hle hp

end OMA.P_mo_62145

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62145.main) := by
  intro h
  have hq : OMA.P_mo_62145.q ∈ symmetricGenerated OMA.P_mo_62145.f :=
    h OMA.P_mo_62145.f OMA.P_mo_62145.f_odd OMA.P_mo_62145.q OMA.P_mo_62145.q_ann
  have h0 : OMA.P_mo_62145.phi OMA.P_mo_62145.q = 0 := OMA.P_mo_62145.phi_eq_zero_of_mem hq
  rw [OMA.P_mo_62145.phi_q] at h0
  norm_num at h0
