import OMAStatements.S_mo_488591

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_488591_R1

open Finset
open OMA.S_mo_488591 (Coeff positive representations primes intervalSum)

def H1 : Prop :=
  ∀ (A : Coeff ℤ), positive A →
    (∀ i j, i ≠ j → A i j = 0) → (∀ i, Even (A i i)) →
    (∀ q : ℕ, (representations A q).Finite) ∧
    (∀ y x : ℝ, intervalSum A y x =
      if 2 ∈ primes ⌈y⌉₊ ⌊x⌋₊ then 2 * (univ.filter (fun i => A i i = 2)).card else 0) ∧
    (∀ n : ℕ, Odd n → ¬ (representations A n).Nonempty)

def H2 : Prop :=
  ∀ (A : Coeff ℤ), positive A →
    ¬ ((∀ i j, i ≠ j → A i j = 0) ∧ (∀ i, Even (A i i))) →
    (∀ q : ℕ, (representations A q).Finite) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → ∀ y : ℝ,
      (intervalSum A y x : ℝ) * Real.log (Real.log x) ≤ C * x^2) ∧
    (∀ p : ℕ, p.Prime → ∀ N : ℕ,
      (∀ n : ℕ, N ≤ n → n.Coprime p → (representations A n).Nonempty) →
      ∀ y x : ℝ, (N : ℝ) ≤ y →
        2 * ((primes ⌈y⌉₊ ⌊x⌋₊).erase p).card ≤ intervalSum A y x)

open OMA.S_mo_488591 (Four form r primeSum)

private theorem diag_eval {R : Type} [CommRing R] (A : Coeff R)
    (hd : ∀ i j, i ≠ j → A i j = 0) (v : Four R) :
    form A v = ∑ i, A i i * (v i)^2 := by
  have he : A = Matrix.diagonal (fun i => A i i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h, hd i j h]
  unfold form
  rw [he]
  unfold dotProduct
  apply sum_congr rfl
  intro i hi
  simp only [Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]
  ring

private theorem diag_single {R : Type} [CommRing R] (A : Coeff R)
    (hd : ∀ i j, i ≠ j → A i j = 0) (i : Fin 4) (a : R) :
    form A (Pi.single i a) = A i i * a^2 := by
  rw [diag_eval A hd, sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

private theorem sq_ge_one {z : ℤ} (h : z ≠ 0) : 1 ≤ z^2 := by
  have hn : 0 < z.natAbs := Int.natAbs_pos.mpr h
  have hh : (1 : ℤ).natAbs ≤ z.natAbs := by
    change 1 ≤ z.natAbs
    omega
  simpa using Int.natAbs_le_iff_sq_le.mp hh

/-- The even diagonal case: the only possible prime value is 2, with two
representations per coefficient equal to 2. -/
theorem evenDiagonal : H1 := by
  classical
  intro A hp hd he
  have ha (i : Fin 4) : 2 ≤ A i i := by
    have hm : ∀ i j, i ≠ j → (A.map (Int.cast : ℤ → ℝ)) i j = 0 := by
      intro i j hij
      simp [hd i j hij]
    have hne : (Pi.single i (1 : ℝ) : Four ℝ) ≠ 0 := by
      intro hh
      have := congrFun hh i
      simpa using this
    have hh := hp _ hne
    rw [diag_single _ hm] at hh
    have hc : 0 < (A i i : ℝ) := by simpa using hh
    exact (Int.two_le_iff_pos_of_even (he i)).2 (by exact_mod_cast hc)
  have hnonneg (v : Four ℤ) (i : Fin 4) : 0 ≤ A i i * (v i)^2 :=
    mul_nonneg (by have := ha i; omega) (sq_nonneg _)
  have hle (v : Four ℤ) (i : Fin 4) :
      A i i * (v i)^2 ≤ form A v := by
    rw [diag_eval A hd]
    exact single_le_sum (fun j _ => hnonneg v j) (mem_univ i)
  have hsq (v : Four ℤ) (i : Fin 4) : (v i)^2 ≤ form A v := by
    have hA : 1 ≤ A i i := by have := ha i; omega
    have hm := mul_le_mul_of_nonneg_right hA (sq_nonneg (v i))
    rw [one_mul] at hm
    exact hm.trans (hle v i)
  have hf (q : ℕ) : (representations A q).Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-(q : ℤ)) (q : ℤ))
      (fun _ => Set.finite_Icc _ _)).subset ?_
    intro v hv
    change form A v = (q : ℤ) at hv
    apply Set.mem_univ_pi.mpr
    intro i
    have hs := hsq v i
    rw [hv] at hs
    constructor
    · by_contra! h
      have hz : v i ≤ -1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -v i by omega) (show 0 ≤ -v i - 1 by omega)]
    · by_contra! h
      have hz : 1 ≤ v i := by omega
      nlinarith [mul_nonneg (show 0 ≤ v i by omega) (show 0 ≤ v i - 1 by omega)]
  have hval (q : ℕ) (v : Four ℤ) (hv : v ∈ representations A q) : Even q := by
    change form A v = (q : ℤ) at hv
    have hend : Even (form A v) := by
      rw [diag_eval A hd]
      exact Finset.even_sum _ fun i _ => (he i).mul_right _
    rw [hv] at hend
    simpa using hend.natAbs
  have hr2 : r A 2 = 2 * (univ.filter (fun i => A i i = 2)).card := by
    let f : ({i : Fin 4 // A i i = 2} × Bool) → representations A 2 := fun (i,b) =>
      ⟨Pi.single i.val (if b then 1 else -1), by
        change form A (Pi.single i.val (if b then 1 else -1)) = (2 : ℤ)
        rw [diag_single A hd, i.property]
        cases b <;> norm_num⟩
    have hsign (b : Bool) : (if b then (1 : ℤ) else -1) ≠ 0 := by
      cases b <;> norm_num
    have hinj : Function.Injective f := by
      rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨j, hj⟩, c⟩ hh
      have h := congrArg (fun w : representations A 2 => w.val i) hh
      change (Pi.single i (if b then (1 : ℤ) else -1) : Four ℤ) i =
        (Pi.single j (if c then (1 : ℤ) else -1) : Four ℤ) i at h
      have hij : i = j := by
        by_contra hn
        exact hsign b (by simpa [Pi.single_apply, hn, Ne.symm hn] using h)
      subst j
      have hbc : b = c := by
        simp only [Pi.single_eq_same] at h
        cases b <;> cases c <;> simp_all
      subst c
      rfl
    have hsurj : Function.Surjective f := by
      rintro ⟨v, hv⟩
      change form A v = (2 : ℤ) at hv
      have hex : ∃ i, v i ≠ 0 := by
        by_contra! hh
        simp [diag_eval A hd, hh] at hv
      obtain ⟨i, hi⟩ := hex
      have ht (j : Fin 4) (hj : v j ≠ 0) : 2 ≤ A j j * (v j)^2 := by
        simpa using mul_le_mul (ha j) (sq_ge_one hj) (by norm_num) (by have := ha j; omega)
      have hiA : A i i = 2 := by
        have hh := hle v i
        rw [hv] at hh
        have aux : A i i ≤ A i i * (v i)^2 := by
          simpa using mul_le_mul_of_nonneg_left (sq_ge_one hi)
            (show 0 ≤ A i i by have := ha i; omega)
        linarith [ha i]
      have hvi : v i = 1 ∨ v i = -1 := by
        have hh := hle v i
        rw [hv, hiA] at hh
        have heq : (v i)^2 = 1 := by linarith [sq_ge_one hi]
        have hprod : (v i - 1) * (v i + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hprod with h | h
        · left; omega
        · right; omega
      have hzero (j : Fin 4) (hji : j ≠ i) : v j = 0 := by
        by_contra hj
        have hm : j ∈ univ.erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
        have hb : A j j * (v j)^2 ≤ ∑ k ∈ univ.erase i, A k k * (v k)^2 :=
          single_le_sum (fun k _ => hnonneg v k) hm
        have hsum := sum_erase_add (univ : Finset (Fin 4)) (fun k => A k k * (v k)^2) (mem_univ i)
        rw [← diag_eval A hd, hv] at hsum
        linarith [ht i hi, ht j hj]
      let b : Bool := decide (v i = 1)
      have hb : (if b then (1 : ℤ) else -1) = v i := by
        rcases hvi with h | h <;> simp [b, h]
      refine ⟨(⟨i, hiA⟩, b), Subtype.ext ?_⟩
      change Pi.single i (if b then (1 : ℤ) else -1) = v
      funext j
      by_cases h : j = i
      · subst j
        simpa using hb
      · simp [h, hzero j h]
    let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
    unfold r
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e]
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_subtype]
    simp [Nat.mul_comm]
  have hr0 (q : ℕ) (hq : q.Prime) (hn : q ≠ 2) : r A q = 0 := by
    have hempty : representations A q = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun v hv => hn (hq.even_iff.mp (hval q v hv))
    simp [r, hempty]
  refine ⟨hf, ?_, ?_⟩
  · intro y x
    unfold intervalSum primeSum
    by_cases h : 2 ∈ primes ⌈y⌉₊ ⌊x⌋₊
    · rw [if_pos h, sum_eq_single 2, hr2]
      · intro q hq hn
        exact hr0 q (mem_filter.mp hq).2 hn
      · exact fun h' => (h' h).elim
    · rw [if_neg h]
      exact sum_eq_zero fun q hq => hr0 q (mem_filter.mp hq).2 (by
        rintro rfl
        exact h hq)
  · intro n hn ⟨v, hv⟩
    exact (Nat.not_even_iff_odd.mpr hn) (hval n v hv)

theorem main : H1 → H2 → type_of% @OMA.S_mo_488591.main := by
  intro h₁ h₂ A hp
  classical
  by_cases hd : (∀ i j, i ≠ j → A i j = 0) ∧ (∀ i, Even (A i i))
  · obtain ⟨hf, hs, ho⟩ := h₁ A hp hd.1 hd.2
    refine ⟨hf, ⟨8, by norm_num, ?_⟩, ?_⟩
    · intro x hx y
      have hcard : (univ.filter (fun i => A i i = 2)).card ≤ 4 := by
        simpa using (card_filter_le (s := (univ : Finset (Fin 4))) (fun i => A i i = 2))
      have hsum : intervalSum A y x ≤ 8 := by
        rw [hs]
        split <;> omega
      have hx₀ : 0 < x := by linarith
      have hlog₀ : 0 < Real.log x := Real.log_pos (by linarith)
      have hlog : Real.log (Real.log x) ≤ x^2 := by
        have h₀ := Real.log_le_sub_one_of_pos hx₀
        have h₁' := Real.log_le_sub_one_of_pos hlog₀
        nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 1 by linarith)]
      calc
        (intervalSum A y x : ℝ) * Real.log (Real.log x) ≤
            (intervalSum A y x : ℝ) * x^2 := by gcongr
        _ ≤ 8 * x^2 := by gcongr; exact_mod_cast hsum
    · intro p hp' N hr y x hy
      exfalso
      have hc : (2 * N * p + 1).Coprime p := by
        rw [Nat.coprime_comm]
        simpa using (Nat.coprime_one_right p).mul_add_right (2 * N)
      have hn : N ≤ 2 * N * p + 1 := by
        have hh := Nat.mul_le_mul_left (2 * N) hp'.one_lt.le
        omega
      obtain ⟨v, hv⟩ := hr _ hn hc
      exact ho _ ⟨N * p, by ring⟩ ⟨v, hv⟩
  · exact h₂ A hp hd

end OMA.R_mo_488591_R1
