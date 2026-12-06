import OMAStatements.S_oeis_a205534

open OMA.S_oeis_a205534 Polynomial

namespace OMA.P_oeis_a205534

lemma congruence {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ℤ)
    (h : jacobiSym (a^2-4) p = -1) :
    ((X+2 : (ZMod p)[X])^(p+1)) %ₘ (X^2-C (a : ZMod p)*X+1) =
      C (5+2*(a : ZMod p)) := by
  let f : (ZMod p)[X] := X^2-C (a : ZMod p)*X+1
  have hd : degree (-C (a : ZMod p)*X+1) < (2 : WithBot ℕ) := by
    apply lt_of_le_of_lt (degree_add_le _ _)
    simp only [max_lt_iff]
    constructor
    · rw [degree_mul_X, degree_neg]
      have hle : degree (C (a : ZMod p)) ≤ (0 : WithBot ℕ) := degree_C_le
      calc
        _ ≤ (0 : WithBot ℕ) + 1 := by gcongr
        _ < 2 := by decide
    · simp [degree_one]
  have hf : f.Monic := by
    rw [show f = X^2+(-C (a : ZMod p)*X+1) by dsimp [f]; ring]
    exact monic_X_pow_add hd
  have hfdeg : f.degree = 2 := by
    rw [show f = X^2+(-C (a : ZMod p)*X+1) by dsimp [f]; ring]
    rw [degree_add_eq_left_of_degree_lt (by simpa using hd), degree_X_pow]
    norm_num
  let _ : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f (by rw [hfdeg]; decide)
  let m := AdjoinRoot.of f
  let r := AdjoinRoot.root f
  let c := m (a : ZMod p)
  let _ : CharP (AdjoinRoot f) p :=
    CharP.of_ringHom_of_ne_zero m p (Fact.out : p.Prime).ne_zero
  have hr : r^2-c*r+1 = 0 := by
    have hr0 := AdjoinRoot.eval₂_root f
    change (X^2-C (a : ZMod p)*X+1).eval₂ m r = 0 at hr0
    simpa only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eval₂_one] using hr0
  have hd' : (2*r-c)^2 = m ((a^2-4 : ℤ) : ZMod p) := by
    push_cast
    simp only [map_sub, map_pow, map_ofNat]
    linear_combination 4*hr
  have he := legendreSym.eq_pow p (a^2-4)
  rw [jacobiSym.legendreSym.to_jacobiSym, h] at he
  have he' : (m ((a^2-4 : ℤ) : ZMod p))^(p/2) = -1 := by
    simpa using (congrArg m he).symm
  have ho := (Fact.out : p.Prime).odd_of_ne_two hp
  have hex : p = 2*(p/2)+1 := by rcases ho with ⟨k,hk⟩; omega
  have hpow : (2*r-c)^p = -(2*r-c) := by
    rw [show (2*r-c)^p = (2*r-c)^(2*(p/2)+1) from congrArg (fun n : ℕ => (2*r-c)^n) hex, pow_succ, pow_mul, hd']
    rw [he']
    ring
  have hc : c^p = c := by
    dsimp [c]
    rw [← map_pow, ZMod.pow_card]
  have htwo : (2 : AdjoinRoot f)^p = 2 := by
    have h := congrArg m (ZMod.pow_card (2 : ZMod p))
    simpa only [map_pow, map_ofNat] using h
  rw [sub_pow_char, mul_pow, htwo, hc] at hpow
  have hu : IsUnit (2 : AdjoinRoot f) := by
    have hn : (2 : ZMod p) ≠ 0 := by
      exact (ZMod.natCast_eq_zero_iff 2 p).not.mpr (fun h => hp ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : p.Prime).ne_one))
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hn).map m
  have hrp : r^p = c-r := by
    apply hu.mul_left_cancel
    linear_combination hpow
  have hresult : AdjoinRoot.mk f ((X+2)^(p+1)) =
      AdjoinRoot.mk f (C (5+2*(a : ZMod p))) := by
    simp only [map_pow, map_add, map_ofNat, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    change (r+2)^(p+1) = 5 + m (2*(a : ZMod p))
    rw [pow_succ, add_pow_char, hrp, htwo, map_mul, map_ofNat]
    change (c-r+2)*(r+2) = 5+2*c
    linear_combination -hr
  have hh := congrArg (AdjoinRoot.modByMonicHom hf) hresult
  rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hf).mpr (degree_C_le.trans_lt (by rw [hfdeg]; decide))] at hh
  exact hh

lemma pass {p y : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (h : jacobiSym ((y : ℤ)^2-4) p = -1) : test p y := by
  refine ⟨by simpa [kron, hp] using h, ?_, ?_⟩
  · simpa using congruence hp (y : ℤ) h
  · have hn : jacobiSym ((-(y : ℤ))^2-4) p = -1 := by simpa [neg_sq] using h
    simpa [sub_eq_add_neg, neg_mul, mul_neg] using congruence hp (-(y : ℤ)) hn

lemma upper {p y : ℕ} (hy : y ≤ p) (ht : test p y) : a205535 p ≤ y := by
  classical
  have h : ∃ z : ℕ, z ≤ p ∧ test p z := ⟨y,hy,ht⟩
  unfold a205535
  rw [dif_pos h]
  exact_mod_cast (@Nat.find_min' (fun z => z ≤ p ∧ test p z) (fun _ => Classical.propDecidable _) h y ⟨hy,ht⟩)

lemma bound (p : ℕ) : a205535 p ≤ p := by
  classical
  unfold a205535
  split
  · rename_i h
    exact_mod_cast (@Nat.find_spec (fun z => z ≤ p ∧ test p z) (fun _ => Classical.propDecidable _) h).1
  · omega

lemma kspec {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    1 ≤ leastNonres p ∧ leastNonres p < p ∧
    (jacobiSym (leastNonres p : ℤ) p = -1 ∨ jacobiSym (-(leastNonres p : ℤ)) p = -1) := by
  obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have hv : jacobiSym (x.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hx
  have hxpos : 1 ≤ x.val := by
    by_contra! h
    have : x = 0 := by rw [← ZMod.natCast_zmod_val x, show x.val = 0 by omega]; simp
    simp [this] at hx
  have hm : x.val ∈ {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨
      jacobiSym (-(k : ℤ)) p = -1)} := ⟨hxpos,Or.inl hv⟩
  have hs := Nat.sInf_mem ⟨x.val,hm⟩
  exact ⟨hs.1, lt_of_le_of_lt (Nat.sInf_le hm) x.val_lt, hs.2⟩

lemma small {p k : ℕ} (hk : 1 ≤ k) (hl : k < leastNonres p) :
    jacobiSym (k : ℤ) p ≠ -1 ∧ jacobiSym (-(k : ℤ)) p ≠ -1 := by
  constructor <;> intro h <;> exact (not_le_of_gt hl) (Nat.sInf_le
    (s := {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)})
      ⟨hk, by first | exact Or.inl h | exact Or.inr h⟩)

lemma smallone {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hl : k < leastNonres p) (hp : k < p) :
    jacobiSym (k : ℤ) p = 1 := by
  have hn : jacobiSym (k : ℤ) p ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, ne_eq, legendreSym.eq_zero_iff, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le_of_gt hp) (Nat.le_of_dvd (by omega) h)
  rcases jacobiSym.trichotomy (k : ℤ) p with h|h|h
  · contradiction
  · exact h
  · exact False.elim ((small hk hl).1 h)

lemma upperk {p : ℕ} [Fact p.Prime] (hp : 6 < p) :
    a205535 p ≤ max (6 : ℤ) ((leastNonres p : ℤ)-2) := by
  have hp2 : p ≠ 2 := by omega
  let k := leastNonres p
  have ⟨hk,hkp,hkn⟩ := kspec hp2
  change 1 ≤ k at hk
  change k < p at hkp
  change jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1 at hkn
  change a205535 p ≤ max 6 ((k : ℤ)-2)
  have htwo : jacobiSym (2 : ℤ) p ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, ne_eq, legendreSym.eq_zero_iff]
    have htwo' : (2 : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    simpa only [Int.cast_ofNat] using htwo'
  by_cases hn : jacobiSym (-1) p = -1
  · have h : jacobiSym ((0 : ℤ)^2-4) p = -1 := by
      rw [show (0 : ℤ)^2-4 = (-1)*2^2 by norm_num, jacobiSym.mul_left,
        jacobiSym.pow_left, hn]
      rcases jacobiSym.trichotomy 2 p with h|h|h <;> simp_all
    have := upper (y := 0) (Nat.zero_le p) (pass hp2 h)
    exact le_trans this (by simp)
  have hm : jacobiSym (-1) p = 1 := by
    have h := legendreSym.eq_zero_iff p (-1)
    rw [jacobiSym.legendreSym.to_jacobiSym] at h
    rcases jacobiSym.trichotomy (-1) p with hz|ho|hn'
    · simp [hz] at h
    · exact ho
    · contradiction
  have hpos : jacobiSym (k : ℤ) p = -1 := by
    rcases hkn with h|h
    · exact h
    · rw [show -(k : ℤ) = (-1)*(k : ℤ) by ring, jacobiSym.mul_left, hm, one_mul] at h
      exact h
  have hw : ∀ y : ℕ, y ≤ p → jacobiSym ((y : ℤ)^2-4) p = -1 →
      (y : ℤ) ≤ max 6 ((k : ℤ)-2) → a205535 p ≤ max 6 ((k : ℤ)-2) :=
    fun y hy h hy' => (upper hy (pass hp2 h)).trans hy'
  rcases lt_trichotomy k 4 with hlt|heq|hgt
  · interval_cases k
    · simp at hpos
    · apply hw 6 (by omega) _ (le_max_left _ _)
      change jacobiSym ((6 : ℤ)^2-4) p = -1
      rw [show (6 : ℤ)^2-4 = 2^5 by norm_num, jacobiSym.pow_left]
      norm_num at hpos ⊢
      simp [hpos]
    · apply hw 1 (by omega) _ (by exact le_trans (by norm_num) (le_max_left _ _))
      change jacobiSym ((1 : ℤ)^2-4) p = -1
      rw [show (1 : ℤ)^2-4 = (-1)*3 by norm_num, jacobiSym.mul_left, hm, one_mul]
      exact hpos
  · rw [heq] at hpos
    change jacobiSym (4 : ℤ) p = -1 at hpos
    rw [show (4 : ℤ) = 2^2 by norm_num, jacobiSym.pow_left] at hpos
    nlinarith
  · apply hw (k-2) (by omega) _ (by rw [Nat.cast_sub (by omega : 2 ≤ k)]; exact le_max_right _ _)
    have hsmall : jacobiSym ((k-4 : ℕ) : ℤ) p = 1 :=
      smallone (by omega) (by change k-4 < k; omega) (by omega)
    rw [show ((k-2 : ℕ) : ℤ)^2-4 = ((k-4 : ℕ) : ℤ)*(k : ℤ) by
      push_cast [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 4 ≤ k)]
      ring, jacobiSym.mul_left, hsmall, hpos]
    norm_num

lemma lowerk {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hk : 8 < leastNonres p) :
    (leastNonres p : ℤ)-2 ≤ a205535 p := by
  classical
  let k := leastNonres p
  have ⟨hk1,hkp,hkn⟩ := kspec hp
  change k < p at hkp
  change 8 < k at hk
  change jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1 at hkn
  have hm : jacobiSym (-1) p = 1 := by
    have h := smallone (p := p) (k := 1) (by decide) (by omega) (by omega)
    have hn := (small (p := p) (k := 1) (by decide) (by omega)).2
    have hz := legendreSym.eq_zero_iff p (-1)
    rw [jacobiSym.legendreSym.to_jacobiSym] at hz
    rcases jacobiSym.trichotomy (-1) p with hz'|ho|hn'
    · simp [hz'] at hz
    · exact ho
    · exact False.elim (hn hn')
  have hpos : jacobiSym (k : ℤ) p = -1 := by
    rcases hkn with h|h
    · exact h
    · rw [show -(k : ℤ) = (-1)*(k : ℤ) by ring, jacobiSym.mul_left, hm, one_mul] at h
      exact h
  have hw : test p (k-2) := by
    apply pass hp
    have hsmall : jacobiSym ((k-4 : ℕ) : ℤ) p = 1 :=
      smallone (by omega) (by change k-4 < k; omega) (by omega)
    rw [show ((k-2 : ℕ) : ℤ)^2-4 = ((k-4 : ℕ) : ℤ)*(k : ℤ) by
      push_cast [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 4 ≤ k)]
      ring, jacobiSym.mul_left, hsmall, hpos]
    norm_num
  have he : ∃ y : ℕ, y ≤ p ∧ test p y := ⟨k-2, by omega, hw⟩
  unfold a205535
  rw [dif_pos he]
  let y := @Nat.find (fun z => z ≤ p ∧ test p z) (fun _ => Classical.propDecidable _) he
  change (k : ℤ)-2 ≤ (y : ℤ)
  have ht := (@Nat.find_spec (fun z => z ≤ p ∧ test p z) (fun _ => Classical.propDecidable _) he).2.1
  rw [kron, if_neg hp] at ht
  change jacobiSym ((y : ℤ)^2-4) p = -1 at ht
  by_contra! h
  have hl : y+2 < k := by omega
  have hs := smallone (p := p) (k := y+2) (by omega) (by exact hl) (by omega)
  have hs' : jacobiSym ((y : ℤ)-2) p ≠ -1 := by
    by_cases hy : 2 ≤ y
    · change jacobiSym ((y : ℤ) - ((2 : ℕ) : ℤ)) p ≠ -1
      rw [← Nat.cast_sub hy]
      by_cases hz : y-2 = 0
      · rw [hz, Nat.cast_zero, jacobiSym.zero_left (Fact.out : p.Prime).one_lt]
        decide
      · exact (small (by omega) (by change y-2 < k; omega)).1
    · interval_cases y
      · norm_num
        exact (small (p := p) (k := 2) (by decide) (by omega)).2
      · norm_num
        exact (small (p := p) (k := 1) (by decide) (by omega)).2
  rw [show (y : ℤ)^2-4 = ((y : ℤ)-2)*((y : ℤ)+2) by ring, jacobiSym.mul_left,
    ← Nat.cast_ofNat (R := ℤ), ← Nat.cast_add, hs, mul_one] at ht
  exact hs' ht

end OMA.P_oeis_a205534

open OMA.P_oeis_a205534

theorem OMA.solution : type_of% @OMA.S_oeis_a205534.main := by
  intro p ⟨hp,hr⟩ ha
  let _ : Fact p.Prime := ⟨hp⟩
  have hp6 : 6 < p := by have := bound p; omega
  refine ⟨hp, by omega, ?_⟩
  have hup := upperk hp6
  have hk : 8 < leastNonres p := by omega
  intro q hq hq2 hqp
  let _ : Fact q.Prime := ⟨hq⟩
  by_contra! h
  have hqk : 8 < leastNonres q := by omega
  have hlow := lowerk hq2 hqk
  have hrec := hr q hq hqp
  omega
