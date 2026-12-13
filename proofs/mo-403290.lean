import OMAStatements.S_mo_403290
import Mathlib.Algebra.Ring.GeomSum

open OMA.S_mo_403290

namespace OMA.P_mo_403290

open ArithmeticFunction Finset

lemma sum_moebius_divisors_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  rw [coe_mul_zeta_apply] at h
  have hn1 : n ≠ 1 := by omega
  simpa [ArithmeticFunction.one_apply, hn1] using h

lemma card_zmod_mul_eq_zero (M : ℕ) [NeZero M] (a : ℤ) :
    (Finset.univ.filter fun x : ZMod M => (a : ZMod M) * x = 0).card = Nat.gcd a.natAbs M := by
  let g := Nat.gcd a.natAbs M
  have hM : 0 < M := NeZero.pos M
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hM
  let d := M / g
  let u := a.natAbs / g
  have hdg : d * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hug : u * g = a.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · rw [hd0, zero_mul] at hdg
      omega
    · exact hd0
  have hcop : Nat.Coprime u d := Nat.coprime_div_gcd_div_gcd hg
  have hmem : ∀ x : ZMod M, (a : ZMod M) * x = 0 ↔ d ∣ x.val := by
    intro x
    have hx : (a : ZMod M) * x = ((a * (x.val : ℤ) : ℤ) : ZMod M) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hx, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd_left]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    let v := x.val
    change M ∣ a.natAbs * v ↔ d ∣ v
    rw [← hdg, ← hug]
    constructor
    · intro hdiv
      have h1 : g * d ∣ g * (u * x.val) := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using hdiv
      have h2 : d ∣ u * x.val := (Nat.mul_dvd_mul_iff_left hg).mp h1
      exact hcop.symm.dvd_of_dvd_mul_left h2
    · intro hdiv
      have h2 : d ∣ u * x.val := dvd_mul_of_dvd_right hdiv u
      have h1 : g * d ∣ g * (u * x.val) := Nat.mul_dvd_mul_left g h2
      simpa [mul_comm, mul_assoc, mul_left_comm] using h1
  let f : ℕ → ZMod M := fun i => ((i * d : ℕ) : ZMod M)
  have hfilt : (Finset.univ.filter fun x : ZMod M => (a : ZMod M) * x = 0) =
      (Finset.range g).image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_, ?_⟩
      · have hlt : x.val < M := ZMod.val_lt x
        rw [hi, ← hdg] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      · dsimp only [f]
        rw [mul_comm i d, ← hi, ZMod.natCast_zmod_val]
    · rintro ⟨i, hi, rfl⟩
      have hlt : i * d < M := by
        rw [← hdg, mul_comm i d]
        exact Nat.mul_lt_mul_of_pos_left hi hd_pos
      rw [ZMod.val_natCast_of_lt hlt]
      exact ⟨i, mul_comm i d⟩
  rw [hfilt, Finset.card_image_of_injOn]
  · exact Finset.card_range g
  · intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    have hlti : i * d < M := by
      rw [← hdg, mul_comm i d]; exact Nat.mul_lt_mul_of_pos_left hi hd_pos
    have hltj : j * d < M := by
      rw [← hdg, mul_comm j d]; exact Nat.mul_lt_mul_of_pos_left hj hd_pos
    have hval := congr_arg ZMod.val hij
    simp only [f, ZMod.val_natCast_of_lt hlti, ZMod.val_natCast_of_lt hltj] at hval
    exact Nat.eq_of_mul_eq_mul_right hd_pos hval

def exactPeriodSet (M : ℕ) [NeZero M] (α : ℤ) (d : ℕ) : Finset (ZMod M) :=
  Finset.univ.filter fun x : ZMod M =>
    ((α : ZMod M) ^ d - 1) * x = 0 ∧
      ∀ k ∈ Finset.range d, 0 < k → ((α : ZMod M) ^ k - 1) * x ≠ 0

lemma pow_mul_fix {M : ℕ} (u x : ZMod M) (d q : ℕ) (h : u ^ d * x = x) :
    u ^ (d * q) * x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, mul_comm (u ^ (d * q)), mul_assoc, ih, h]

lemma coxeterFixedSet_eq_biUnion (M : ℕ) [NeZero M] (α : ℤ) {m : ℕ} (hm : 0 < m) :
    coxeterFixedSet M α m = m.divisors.biUnion (exactPeriodSet M α) := by
  ext x
  simp only [coxeterFixedSet, exactPeriodSet, Finset.mem_biUnion, Nat.mem_divisors,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · intro hx
    let S := (Finset.range (m + 1)).filter fun k => 0 < k ∧ ((α : ZMod M) ^ k - 1) * x = 0
    have hmS : m ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_self m, hm, hx⟩
    let d := S.min' ⟨m, hmS⟩
    have hdS : d ∈ S := Finset.min'_mem S ⟨m, hmS⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hdS
    rcases hdS with ⟨hdm, hd_pos, hxd⟩
    have hd_min : ∀ k, k < d → 0 < k → ((α : ZMod M) ^ k - 1) * x ≠ 0 := by
      intro k hkd hk_pos hxk
      have hkS : k ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_trans hkd hdm, hk_pos, hxk⟩
      have hle : d ≤ k := Finset.min'_le S k hkS
      omega
    have hd_dvd : d ∣ m := by
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra hmod
      have hmod_pos : 0 < m % d := Nat.pos_of_ne_zero hmod
      have hmod_lt : m % d < d := Nat.mod_lt m hd_pos
      have hfix_d : (α : ZMod M) ^ d * x = x := by
        simpa [sub_mul, sub_eq_zero] using hxd
      have hfix_m : (α : ZMod M) ^ m * x = x := by
        simpa [sub_mul, sub_eq_zero] using hx
      have hfix_dq : (α : ZMod M) ^ (d * (m / d)) * x = x :=
        pow_mul_fix (α : ZMod M) x d (m / d) hfix_d
      have hfix_r : (α : ZMod M) ^ (m % d) * x = x := by
        calc (α : ZMod M) ^ (m % d) * x
            = (α : ZMod M) ^ (m % d) * ((α : ZMod M) ^ (d * (m / d)) * x) := by rw [hfix_dq]
          _ = (α : ZMod M) ^ (m % d + d * (m / d)) * x := by rw [← mul_assoc, ← pow_add]
          _ = (α : ZMod M) ^ m * x := by rw [add_comm, Nat.div_add_mod m d]
          _ = x := hfix_m
      have hfix_r0 : ((α : ZMod M) ^ (m % d) - 1) * x = 0 := by
        simpa [sub_mul, sub_eq_zero] using hfix_r
      exact hd_min (m % d) hmod_lt hmod_pos hfix_r0
    exact ⟨d, ⟨hd_dvd, hm.ne'⟩, hxd, hd_min⟩
  · rintro ⟨d, ⟨⟨q, rfl⟩, _⟩, hxd, _⟩
    have hfix_d : (α : ZMod M) ^ d * x = x := by
      simpa [sub_mul, sub_eq_zero] using hxd
    have hfix_dq : (α : ZMod M) ^ (d * q) * x = x := pow_mul_fix (α : ZMod M) x d q hfix_d
    simpa [sub_mul, sub_eq_zero] using hfix_dq

lemma exactPeriodSet_disjoint (M : ℕ) [NeZero M] (α : ℤ) {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hne : d₁ ≠ d₂) :
    Disjoint (exactPeriodSet M α d₁) (exactPeriodSet M α d₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [exactPeriodSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    at hx₁ hx₂
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · exact hx₂.2 d₁ hlt hd₁ hx₁.1
  · exact hne rfl
  · exact hx₁.2 d₂ hgt hd₂ hx₂.1

lemma exactPeriodSet_eq_coxeterRegularSet (M : ℕ) [NeZero M] (α : ℤ) (h : ℕ)
    (hh : (α : ZMod M) ^ h = 1) :
    exactPeriodSet M α h = coxeterRegularSet M α h := by
  ext x
  simp [exactPeriodSet, coxeterRegularSet, hh]

lemma zmod_pow_mul_eq_zero_iff {M : ℕ} {u : ZMod M} {h : ℕ} (hh1 : 1 ≤ h) (hh : u ^ h = 1) :
    ∀ i : ℕ, ∀ y : ZMod M, u ^ i * y = 0 ↔ y = 0 := by
  have hu1 : ∀ y : ZMod M, u * y = 0 → y = 0 := by
    intro y hy
    have hinv : u ^ (h - 1) * u = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hh1, hh]
    calc y = (u ^ (h - 1) * u) * y := by rw [hinv, one_mul]
      _ = u ^ (h - 1) * (u * y) := mul_assoc _ _ _
      _ = 0 := by rw [hy, mul_zero]
  intro i
  induction i with
  | zero => intro y; simp
  | succ i ih =>
    intro y
    rw [pow_succ', mul_assoc]
    constructor
    · intro h0
      exact (ih y).mp (hu1 _ h0)
    · intro hy
      rw [(ih y).mpr hy, mul_zero]

lemma zmod_pow_mod {M : ℕ} {u : ZMod M} {h : ℕ} (hh : u ^ h = 1) (N : ℕ) :
    u ^ N = u ^ (N % h) := by
  conv_lhs => rw [← Nat.div_add_mod N h, pow_add, pow_mul, hh, one_pow, one_mul]

lemma part1_lemma (M : ℕ) [NeZero M] (α : ℤ) (h : ℕ) (hh1 : 1 ≤ h) (hh : (α : ZMod M) ^ h = 1) :
    (∀ k : ℕ, (coxeterFixedSet M α k).card = Nat.gcd (α ^ k - 1).natAbs M) ∧
    ((coxeterRegularSet M α h).card : ℤ) =
      ∑ d ∈ h.divisors,
        (moebius d : ℤ) * (Nat.gcd (α ^ (h / d) - 1).natAbs M : ℤ) ∧
    h ∣ (coxeterRegularSet M α h).card := by
  have hfix : ∀ k : ℕ, (coxeterFixedSet M α k).card = Nat.gcd (α ^ k - 1).natAbs M := by
    intro k
    have hcast : ((α ^ k - 1 : ℤ) : ZMod M) = (α : ZMod M) ^ k - 1 := by push_cast; rfl
    simpa only [coxeterFixedSet, hcast] using card_zmod_mul_eq_zero M (α ^ k - 1)
  refine ⟨hfix, ?_, ?_⟩
  · let f : ℕ → ℤ := fun d => ((exactPeriodSet M α d).card : ℤ)
    let g : ℕ → ℤ := fun m => ((coxeterFixedSet M α m).card : ℤ)
    have hfg : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := by
      intro m hm
      dsimp only [f, g]
      rw [coxeterFixedSet_eq_biUnion M α hm]
      rw [Finset.card_biUnion]
      · push_cast; rfl
      · intro d₁ hd₁ d₂ hd₂ hne
        exact exactPeriodSet_disjoint M α
          (Nat.pos_of_mem_divisors hd₁) (Nat.pos_of_mem_divisors hd₂) hne
    have hinv := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mp hfg h hh1
    simp only [Int.cast_id] at hinv
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y => (moebius x : ℤ) * g y)] at hinv
    rw [← exactPeriodSet_eq_coxeterRegularSet M α h hh]
    dsimp only [f] at hinv
    rw [← hinv]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [g]
    rw [hfix (h / d)]
  · let u : ZMod M := (α : ZMod M)
    let S := coxeterRegularSet M α h
    let orb : ZMod M → Finset (ZMod M) := fun x => (Finset.range h).image (fun i => u ^ i * x)
    let O := S.image orb
    have hpow_nz : ∀ i : ℕ, ∀ y : ZMod M, u ^ i * y = 0 ↔ y = 0 :=
      zmod_pow_mul_eq_zero_iff hh1 hh
    have horb_sub : ∀ x ∈ S, ∀ y ∈ orb x, y ∈ S := by
      intro x hx y hy
      simp only [orb, Finset.mem_image, Finset.mem_range] at hy
      rcases hy with ⟨i, _, rfl⟩
      simp only [S, coxeterRegularSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hx ⊢
      intro k hk hk_pos
      have hxk := hx k hk hk_pos
      rw [← mul_assoc, mul_comm (u ^ k - 1) (u ^ i), mul_assoc]
      intro h0
      exact hxk ((hpow_nz i _).mp h0)
    have horb_card : ∀ x ∈ S, (orb x).card = h := by
      intro x hx
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range h
      · intro i hi j hj hij
        rw [Finset.coe_range, Set.mem_Iio] at hi hj
        simp only [S, coxeterRegularSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hx
        dsimp only at hij
        rcases le_total i j with hij_le | hji_le
        · have h0 : u ^ i * ((u ^ (j - i) - 1) * x) = 0 := by
            have heq : u ^ i * ((u ^ (j - i) - 1) * x) = u ^ j * x - u ^ i * x := by
              rw [sub_mul, one_mul, mul_sub, ← mul_assoc, ← pow_add,
                Nat.add_sub_of_le hij_le]
            rw [heq, hij, sub_self]
          have h1 : (u ^ (j - i) - 1) * x = 0 := (hpow_nz i _).mp h0
          by_contra hne
          have hpos : 0 < j - i := by omega
          have hlt : j - i < h := by omega
          exact hx (j - i) hlt hpos h1
        · have h0 : u ^ j * ((u ^ (i - j) - 1) * x) = 0 := by
            have heq : u ^ j * ((u ^ (i - j) - 1) * x) = u ^ i * x - u ^ j * x := by
              rw [sub_mul, one_mul, mul_sub, ← mul_assoc, ← pow_add,
                Nat.add_sub_of_le hji_le]
            rw [heq, hij, sub_self]
          have h1 : (u ^ (i - j) - 1) * x = 0 := (hpow_nz j _).mp h0
          by_contra hne
          have hpos : 0 < i - j := by omega
          have hlt : i - j < h := by omega
          exact hx (i - j) hlt hpos h1
    have horb_disj : ∀ x ∈ S, ∀ y ∈ S, orb x ≠ orb y → Disjoint (orb x) (orb y) := by
      intro x _ y _ hne
      rw [Finset.disjoint_left]
      intro z hzx hzy
      simp only [orb, Finset.mem_image, Finset.mem_range] at hzx hzy
      rcases hzx with ⟨i, hi, rfl⟩
      rcases hzy with ⟨j, hj, hij⟩
      have horb_sub_xy : orb x ⊆ orb y := by
        intro w hw
        simp only [orb, Finset.mem_image, Finset.mem_range] at hw ⊢
        rcases hw with ⟨k, _, rfl⟩
        have hx_eq : x = u ^ (h - i + j) * y := by
          calc x = u ^ h * x := by rw [hh, one_mul]
            _ = u ^ ((h - i) + i) * x := by rw [Nat.sub_add_cancel hi.le]
            _ = u ^ (h - i) * (u ^ i * x) := by rw [pow_add, mul_assoc]
            _ = u ^ (h - i) * (u ^ j * y) := by rw [hij]
            _ = u ^ (h - i + j) * y := by rw [← mul_assoc, ← pow_add]
        refine ⟨(k + (h - i + j)) % h, Nat.mod_lt _ hh1, ?_⟩
        rw [← zmod_pow_mod hh (k + (h - i + j)), pow_add, mul_assoc, ← hx_eq]
      have horb_sub_yx : orb y ⊆ orb x := by
        intro w hw
        simp only [orb, Finset.mem_image, Finset.mem_range] at hw ⊢
        rcases hw with ⟨k, _, rfl⟩
        have hy_eq : y = u ^ (h - j + i) * x := by
          calc y = u ^ h * y := by rw [hh, one_mul]
            _ = u ^ ((h - j) + j) * y := by rw [Nat.sub_add_cancel hj.le]
            _ = u ^ (h - j) * (u ^ j * y) := by rw [pow_add, mul_assoc]
            _ = u ^ (h - j) * (u ^ i * x) := by rw [hij]
            _ = u ^ (h - j + i) * x := by rw [← mul_assoc, ← pow_add]
        refine ⟨(k + (h - j + i)) % h, Nat.mod_lt _ hh1, ?_⟩
        rw [← zmod_pow_mod hh (k + (h - j + i)), pow_add, mul_assoc, ← hy_eq]
      exact hne (Finset.Subset.antisymm horb_sub_xy horb_sub_yx)
    have hS_eq : S = O.biUnion id := by
      ext y
      simp only [O, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · intro hy
        refine ⟨orb y, ⟨y, hy, rfl⟩, ?_⟩
        simp only [orb, Finset.mem_image, Finset.mem_range]
        exact ⟨0, hh1, by simp⟩
      · rintro ⟨A, ⟨x, hx, rfl⟩, hy⟩
        exact horb_sub x hx y hy
    have hcard : S.card = O.card * h := by
      rw [hS_eq, Finset.card_biUnion]
      · have hsum : ∑ A ∈ O, (id A).card = ∑ _ ∈ O, h := by
          refine Finset.sum_congr rfl fun A hA => ?_
          dsimp only [O] at hA
          rw [Finset.mem_image] at hA
          rcases hA with ⟨x, hx, rfl⟩
          exact horb_card x hx
        rw [hsum, Finset.sum_const, smul_eq_mul]
      · intro A hA B hB hne
        rw [Finset.mem_coe] at hA hB
        dsimp only [O] at hA hB
        rw [Finset.mem_image] at hA hB
        rcases hA with ⟨x, hx, rfl⟩
        rcases hB with ⟨y, hy, rfl⟩
        exact horb_disj x hx y hy hne
    rw [hcard]
    exact dvd_mul_left h O.card

lemma part2_lemma (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) [NeZero (q ^ n - 1)] :
    ((coxeterRegularSet (q ^ n - 1) (q : ℤ) n).card : ℤ) = irredPolyCountNum q n := by
  have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
  have hpow : ((q : ℤ) : ZMod (q ^ n - 1)) ^ n = 1 := by
    have hcast : ((q : ℤ) : ZMod (q ^ n - 1)) ^ n = ((q ^ n : ℕ) : ZMod (q ^ n - 1)) := by
      push_cast; rfl
    rw [hcast, ← Nat.sub_add_cancel hqn_pos, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one]
  have hp1 := (part1_lemma (q ^ n - 1) (q : ℤ) n (by omega) hpow).2.1
  rw [hp1]
  have hterm : ∑ d ∈ n.divisors,
      (moebius d : ℤ) * (Nat.gcd ((q : ℤ) ^ (n / d) - 1).natAbs (q ^ n - 1) : ℤ) =
      ∑ d ∈ n.divisors, ((moebius d : ℤ) * (q ^ (n / d) : ℤ) - (moebius d : ℤ)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hqk_pos : 1 ≤ q ^ (n / d) := Nat.one_le_pow (n / d) q (by omega)
    have hnatAbs : ((q : ℤ) ^ (n / d) - 1).natAbs = q ^ (n / d) - 1 := by
      have h1 : (q : ℤ) ^ (n / d) - 1 = ((q ^ (n / d) - 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_sub hqk_pos]; push_cast; rfl
      rw [h1, Int.natAbs_natCast]
    have hdvd : q ^ (n / d) - 1 ∣ q ^ n - 1 :=
      Nat.pow_sub_one_dvd_pow_sub_one q (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    rw [hnatAbs, Nat.gcd_eq_left hdvd, Int.ofNat_sub hqk_pos]
    push_cast
    ring
  rw [hterm, Finset.sum_sub_distrib, sum_moebius_divisors_eq_zero hn, sub_zero]
  rfl

lemma part3_gcd (q n k : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : k ∣ n) :
    Nat.gcd (q ^ k - 1) ((q ^ n - 1) / (q - 1)) =
      ((q ^ k - 1) / (q - 1)) * Nat.gcd (q - 1) (n / k) := by
  let m := n / k
  have hkm : k * m = n := Nat.mul_div_cancel' hk
  let A := (q ^ k - 1) / (q - 1)
  have hq1_pos : 0 < q - 1 := by omega
  have hAq : A * (q - 1) = q ^ k - 1 :=
    Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one q k)
  let S := ∑ i ∈ Finset.range m, (q ^ k) ^ i
  have hqkn : (q ^ k - 1) * S = q ^ n - 1 := by
    have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
    zify [hqk_pos, hqn_pos]
    have hgeom := mul_geom_sum ((q : ℤ) ^ k) m
    rw [← pow_mul, hkm] at hgeom
    simpa [S] using hgeom
  have hM : (q ^ n - 1) / (q - 1) = A * S := by
    apply Nat.eq_of_mul_eq_mul_left hq1_pos
    calc (q - 1) * ((q ^ n - 1) / (q - 1))
        = q ^ n - 1 := Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q n)
      _ = (q ^ k - 1) * S := hqkn.symm
      _ = (A * (q - 1)) * S := by rw [hAq]
      _ = (q - 1) * (A * S) := by ring
  rw [hM, ← hAq, Nat.gcd_mul_left, Nat.mul_div_cancel _ hq1_pos]
  congr 1
  have hmS : m ≤ S := by
    calc m = ∑ _ ∈ Finset.range m, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range m, (q ^ k) ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Nat.one_le_pow i (q ^ k) (Nat.one_le_pow k q (by omega))
  have hmod : q - 1 ∣ S - m := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hq_mod : (q : ZMod (q - 1)) = 1 := by
      calc (q : ZMod (q - 1))
          = ((q - 1 + 1 : ℕ) : ZMod (q - 1)) := by congr 1; omega
        _ = ((q - 1 : ℕ) : ZMod (q - 1)) + 1 := by push_cast; rfl
        _ = 1 := by rw [ZMod.natCast_self, zero_add]
    rw [Nat.cast_sub hmS]
    have hS_mod : (S : ZMod (q - 1)) = (m : ZMod (q - 1)) := by
      simp only [S, Nat.cast_sum, Nat.cast_pow, hq_mod, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hS_mod, sub_self]
  rcases hmod with ⟨t, ht⟩
  have hS_eq : S = m + t * (q - 1) := by
    calc S = (S - m) + m := (Nat.sub_add_cancel hmS).symm
      _ = (q - 1) * t + m := by rw [ht]
      _ = m + t * (q - 1) := by ring
  rw [hS_eq, Nat.gcd_add_mul_right_right]

lemma part3_reg (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero ((q ^ n - 1) / (q - 1))] :
    ((coxeterRegularSet ((q ^ n - 1) / (q - 1)) (q : ℤ) n).card : ℤ) =
      ∑ d ∈ n.divisors,
        (moebius d : ℤ) * (((q ^ (n / d) - 1) / (q - 1) * Nat.gcd (q - 1) d : ℕ) : ℤ) := by
  let M := (q ^ n - 1) / (q - 1)
  have hM : M * (q - 1) = q ^ n - 1 := Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one q n)
  have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
  have hpow : ((q : ℤ) : ZMod M) ^ n = 1 := by
    have hcast : ((q : ℤ) : ZMod M) ^ n = ((q ^ n : ℕ) : ZMod M) := by push_cast; rfl
    rw [hcast, ← Nat.sub_add_cancel hqn_pos, ← hM, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  have hp1 := (part1_lemma M (q : ℤ) n hn hpow).2.1
  rw [hp1]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hqk_pos : 1 ≤ q ^ (n / d) := Nat.one_le_pow (n / d) q (by omega)
  have hnatAbs : ((q : ℤ) ^ (n / d) - 1).natAbs = q ^ (n / d) - 1 := by
    have h1 : (q : ℤ) ^ (n / d) - 1 = ((q ^ (n / d) - 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hqk_pos]; push_cast; rfl
    rw [h1, Int.natAbs_natCast]
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hkd : n / d ∣ n := Nat.div_dvd_of_dvd hd_dvd
  have hdiv_cancel : n / (n / d) = d := Nat.div_div_self hd_dvd (by omega)
  rw [hnatAbs, part3_gcd q n (n / d) hq hn hkd, hdiv_cancel]

lemma part3_n2 (q : ℕ) (hq : 2 ≤ q) [NeZero ((q ^ 2 - 1) / (q - 1))] :
    (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card / 2 =
      if q % 2 = 0 then q / 2 else (q - 1) / 2 := by
  have hreg := part3_reg q 2 hq (by omega)
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  rw [hdiv2, Finset.sum_pair (by decide)] at hreg
  have hmu1 : (moebius 1 : ℤ) = 1 := by simp
  have hmu2 : (moebius 2 : ℤ) = -1 := by
    rw [moebius_apply_prime Nat.prime_two]
  have hq1 : 0 < q - 1 := by omega
  have hdiv_q2 : (q ^ 2 - 1) / (q - 1) = q + 1 := by
    apply Nat.div_eq_of_eq_mul_left hq1
    have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
    zify [h1, (by omega : 1 ≤ q)]
    ring
  have hdiv_q1 : (q ^ 1 - 1) / (q - 1) = 1 := by
    rw [pow_one, Nat.div_self hq1]
  rw [hmu1, hmu2, Nat.div_one, Nat.div_self (by omega)] at hreg
  conv at hreg => rhs; rw [hdiv_q2, hdiv_q1]
  simp only [Nat.gcd_one_right, mul_one, one_mul, neg_mul] at hreg
  have hcard : (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card =
      q + 1 - Nat.gcd (q - 1) 2 := by omega
  rw [hcard]
  split_ifs with hev
  · have hgcd : Nat.gcd (q - 1) 2 = 1 := by
      have hdvd := Nat.gcd_dvd_right (q - 1) 2
      have hne2 : ¬ 2 ∣ q - 1 := by omega
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact h1
      · exfalso; apply hne2; rw [← h2]; exact Nat.gcd_dvd_left _ _
    rw [hgcd]
    simp
  · have hgcd : Nat.gcd (q - 1) 2 = 2 := by
      have hdvd2 : 2 ∣ q - 1 := by omega
      exact Nat.gcd_eq_right hdvd2
    rw [hgcd]
    have hsub : q + 1 - 2 = q - 1 := by omega
    rw [hsub]

lemma part4_lemma (q n : ℕ) (hq : 2 ≤ q) (hn : 3 ≤ n) (hodd : n % 2 = 1)
    [NeZero (q ^ n + 1)] :
    ((coxeterRegularSet (q ^ n + 1) (-(q : ℤ)) n).card : ℤ) = irredPolyCountNum q n := by
  have hodd_n : Odd n := Nat.odd_iff.mpr hodd
  have hpow : (Int.cast (-(q : ℤ)) : ZMod (q ^ n + 1)) ^ n = 1 := by
    have hcast : (Int.cast (-(q : ℤ)) : ZMod (q ^ n + 1)) = -((q : ℕ) : ZMod (q ^ n + 1)) := by
      push_cast; rfl
    rw [hcast, Odd.neg_pow hodd_n, ← Nat.cast_pow]
    have hqn : ((q ^ n : ℕ) : ZMod (q ^ n + 1)) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      calc ((q ^ n : ℕ) : ZMod (q ^ n + 1)) + 1
          = ((q ^ n + 1 : ℕ) : ZMod (q ^ n + 1)) := by push_cast; rfl
        _ = 0 := ZMod.natCast_self _
    rw [hqn, neg_neg]
  have hp1 := (part1_lemma (q ^ n + 1) (-(q : ℤ)) n (by omega) hpow).2.1
  rw [hp1]
  have hterm : ∑ d ∈ n.divisors,
      (moebius d : ℤ) * (Nat.gcd ((-(q : ℤ)) ^ (n / d) - 1).natAbs (q ^ n + 1) : ℤ) =
      ∑ d ∈ n.divisors, ((moebius d : ℤ) * (q ^ (n / d) : ℤ) + (moebius d : ℤ)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hkd : n / d ∣ n := Nat.div_dvd_of_dvd hd_dvd
    have hodd_d : Odd d := hodd_n.of_dvd_nat hd_dvd
    have hodd_k : Odd (n / d) := hodd_n.of_dvd_nat hkd
    have hnatAbs : ((-(q : ℤ)) ^ (n / d) - 1).natAbs = q ^ (n / d) + 1 := by
      rw [Odd.neg_pow hodd_k]
      have h1 : -((q : ℤ) ^ (n / d)) - 1 = -(((q ^ (n / d) + 1 : ℕ) : ℤ)) := by
        push_cast; ring
      rw [h1, Int.natAbs_neg, Int.natAbs_natCast]
    have hdvd : q ^ (n / d) + 1 ∣ q ^ n + 1 := by
      have hn_eq : n = (n / d) * d := (Nat.div_mul_cancel hd_dvd).symm
      conv_rhs => rw [hn_eq, pow_mul, ← one_pow d]
      exact Odd.nat_add_dvd_pow_add_pow (q ^ (n / d)) 1 hodd_d
    rw [hnatAbs, Nat.gcd_eq_left hdvd]
    push_cast
    ring
  rw [hterm, Finset.sum_add_distrib, sum_moebius_divisors_eq_zero (by omega), add_zero]
  rfl

lemma part5_gcd (q n k : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : k ∣ 2 * n) :
    Nat.gcd (q ^ k - 1) (q ^ n + 1) =
      if k ∣ n then Nat.gcd (q - 1) 2 else q ^ (k / 2) + 1 := by
  split_ifs with hkn
  · have hdvd : q ^ k - 1 ∣ q ^ n - 1 := Nat.pow_sub_one_dvd_pow_sub_one q hkn
    rcases hdvd with ⟨t, ht⟩
    have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
    have hqn1 : q ^ n + 1 = 2 + t * (q ^ k - 1) := by
      calc q ^ n + 1 = (q ^ n - 1) + 2 := by omega
        _ = (q ^ k - 1) * t + 2 := by rw [ht]
        _ = 2 + t * (q ^ k - 1) := by ring
    rw [hqn1, Nat.gcd_add_mul_right_right]
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkn hn
    have hpar : (2 ∣ q ^ k - 1) ↔ (2 ∣ q - 1) := by
      have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_sub hqk_pos, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_pow]
      have h2_cases : (q : ZMod 2) = 0 ∨ (q : ZMod 2) = 1 := by
        rcases Nat.mod_two_eq_zero_or_one q with h | h
        · left
          rw [← Nat.div_add_mod q 2, h, add_zero, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        · right
          rw [← Nat.div_add_mod q 2, h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
            zero_add, Nat.cast_one]
      rcases h2_cases with h0 | h1
      · simp [h0, hk_pos.ne']
      · simp [h1]
    have hdvd1 := Nat.gcd_dvd_right (q ^ k - 1) 2
    have hdvd2 := Nat.gcd_dvd_right (q - 1) 2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd1 with h1 | h1 <;>
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h2 | h2
    · rw [h1, h2]
    · exfalso
      have hdvd_q1 : 2 ∣ q - 1 := h2 ▸ Nat.gcd_dvd_left _ _
      have hdvd_qk : 2 ∣ q ^ k - 1 := hpar.mpr hdvd_q1
      have : 2 ∣ Nat.gcd (q ^ k - 1) 2 := Nat.dvd_gcd hdvd_qk (dvd_refl 2)
      omega
    · exfalso
      have hdvd_qk : 2 ∣ q ^ k - 1 := h1 ▸ Nat.gcd_dvd_left _ _
      have hdvd_q1 : 2 ∣ q - 1 := hpar.mp hdvd_qk
      have : 2 ∣ Nat.gcd (q - 1) 2 := Nat.dvd_gcd hdvd_q1 (dvd_refl 2)
      omega
    · rw [h1, h2]
  · have hk2 : 2 ∣ k := by
      by_contra h2
      have hcop : Nat.Coprime k 2 := Nat.prime_two.coprime_iff_not_dvd.mpr h2 |>.symm
      exact hkn (hcop.dvd_of_dvd_mul_left hk)
    let m := k / 2
    have hk_eq : k = 2 * m := (Nat.mul_div_cancel' hk2).symm
    have hmn : m ∣ n := by
      rw [hk_eq] at hk
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hk
    let d := n / m
    have hnd : m * d = n := Nat.mul_div_cancel' hmn
    have hodd_d : Odd d := by
      rw [Nat.odd_iff]
      by_contra hne
      have h2d : 2 ∣ d := by omega
      rcases h2d with ⟨r, hr⟩
      apply hkn
      refine ⟨r, ?_⟩
      rw [hk_eq, ← hnd, hr]
      ring
    have hm_pos : 1 ≤ m := by
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk (by omega)
      omega
    have hqm_pos : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have hqk_fac : q ^ k - 1 = (q ^ m + 1) * (q ^ m - 1) := by
      have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
      zify [h1, hqm_pos]
      rw [hk_eq, mul_comm 2 m, pow_mul]
      ring
    have hdvd_plus : q ^ m + 1 ∣ q ^ n + 1 := by
      conv_rhs => rw [← hnd, pow_mul, ← one_pow d]
      exact Odd.nat_add_dvd_pow_add_pow (q ^ m) 1 hodd_d
    let S := (q ^ n + 1) / (q ^ m + 1)
    have hS_eq : q ^ n + 1 = (q ^ m + 1) * S := (Nat.mul_div_cancel' hdvd_plus).symm
    rw [hqk_fac, hS_eq, Nat.gcd_mul_left]
    suffices hcop : Nat.gcd (q ^ m - 1) S = 1 by rw [hcop, mul_one]
    have hS_pos : 1 ≤ S := by
      rcases Nat.eq_zero_or_pos S with h0 | hpos
      · rw [h0, mul_zero] at hS_eq; omega
      · exact hpos
    have hS_mod : q ^ m - 1 ∣ S - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      let x : ℤ := (q : ℤ) ^ m
      let S' : ℤ := ∑ i ∈ Finset.range d, (-x) ^ i
      have hgeom : (x + 1) * S' = x ^ d + 1 := by
        have hg := mul_geom_sum (-x) d
        rw [Odd.neg_pow hodd_d] at hg
        have : -((x + 1) * S') = -(x ^ d + 1) := by
          calc -((x + 1) * S') = (-x - 1) * S' := by ring
            _ = -(x ^ d + 1) := by simpa [S', sub_eq_add_neg, add_comm] using hg
        linarith
      have hS_int : (S : ℤ) = S' := by
        have hmul : (x + 1) * (S : ℤ) = (x + 1) * S' := by
          rw [hgeom]
          have h1 : (x + 1) * (S : ℤ) = ((q ^ m + 1 : ℕ) : ℤ) * (S : ℤ) := by
            simp only [x]; push_cast; rfl
          rw [h1, ← Nat.cast_mul, ← hS_eq]
          simp only [x]
          rw [← hnd, pow_mul]
          push_cast; rfl
        exact mul_left_cancel₀ (by positivity : x + 1 ≠ 0) hmul
      have hx_mod : (x : ZMod (q ^ m - 1)) = 1 := by
        have h1 : (x : ZMod (q ^ m - 1)) = ((q ^ m : ℕ) : ZMod (q ^ m - 1)) := by
          simp only [x]; push_cast; rfl
        rw [h1, ← Nat.sub_add_cancel hqm_pos, Nat.cast_add, ZMod.natCast_self, zero_add,
          Nat.cast_one]
      rw [Nat.cast_sub hS_pos, Nat.cast_one, ← Int.cast_natCast S, hS_int]
      have hS'_mod : (S' : ZMod (q ^ m - 1)) = 1 := by
        simp only [S', Int.cast_sum, Int.cast_pow, Int.cast_neg, hx_mod, neg_one_geom_sum]
        rw [if_neg (Nat.not_even_iff_odd.mpr hodd_d)]
      rw [hS'_mod, sub_self]
    rcases hS_mod with ⟨t, ht⟩
    have hS1 : S = 1 + t * (q ^ m - 1) := by
      calc S = (S - 1) + 1 := by omega
        _ = (q ^ m - 1) * t + 1 := by rw [ht]
        _ = 1 + t * (q ^ m - 1) := by ring
    rw [hS1, Nat.gcd_add_mul_right_right, Nat.gcd_one_right]

lemma part5_reg (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero (q ^ n + 1)] :
    ((coxeterRegularSet (q ^ n + 1) (q : ℤ) (2 * n)).card : ℤ) =
      (∑ d ∈ n.divisors.filter (fun d => d % 2 = 1),
        (moebius d : ℤ) * ((q ^ (n / d) + 1 : ℕ) : ℤ)) +
      (Nat.gcd (q - 1) 2 : ℤ) *
        ∑ e ∈ n.divisors, (moebius (2 * e) : ℤ) := by
  have hpow : ((q : ℤ) : ZMod (q ^ n + 1)) ^ (2 * n) = 1 := by
    have hcast : ((q : ℤ) : ZMod (q ^ n + 1)) ^ (2 * n) =
        (((q ^ n : ℕ) : ZMod (q ^ n + 1))) ^ 2 := by
      rw [mul_comm 2 n, pow_mul]
      push_cast
      rfl
    have hqn : ((q ^ n : ℕ) : ZMod (q ^ n + 1)) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      calc ((q ^ n : ℕ) : ZMod (q ^ n + 1)) + 1
          = ((q ^ n + 1 : ℕ) : ZMod (q ^ n + 1)) := by push_cast; rfl
        _ = 0 := ZMod.natCast_self _
    rw [hcast, hqn, neg_one_sq]
  have hp1 := (part1_lemma (q ^ n + 1) (q : ℤ) (2 * n) (by omega) hpow).2.1
  rw [hp1]
  rw [← Finset.sum_filter_add_sum_filter_not (2 * n).divisors (fun c => c % 2 = 1)]
  congr 1
  · have hfilt : (2 * n).divisors.filter (fun c => c % 2 = 1) =
        n.divisors.filter (fun d => d % 2 = 1) := by
      ext c
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hc2n, _⟩, hc_odd⟩
        refine ⟨⟨?_, by omega⟩, hc_odd⟩
        have hcop : Nat.Coprime c 2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega) |>.symm
        exact hcop.dvd_of_dvd_mul_left hc2n
      · rintro ⟨⟨hcn, _⟩, hc_odd⟩
        exact ⟨⟨dvd_mul_of_dvd_right hcn 2, by omega⟩, hc_odd⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdn, _⟩, hd_odd⟩
    have hqk_pos : 1 ≤ q ^ (2 * n / d) := Nat.one_le_pow (2 * n / d) q (by omega)
    have hnatAbs : ((q : ℤ) ^ (2 * n / d) - 1).natAbs = q ^ (2 * n / d) - 1 := by
      have h1 : (q : ℤ) ^ (2 * n / d) - 1 = ((q ^ (2 * n / d) - 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_sub hqk_pos]; push_cast; rfl
      rw [h1, Int.natAbs_natCast]
    have hdiv_eq : 2 * n / d = 2 * (n / d) := Nat.mul_div_assoc 2 hdn
    have hdvd2n : 2 * n / d ∣ 2 * n := Nat.div_dvd_of_dvd (dvd_mul_of_dvd_right hdn 2)
    have hndvd : ¬ (2 * n / d ∣ n) := by
      rw [hdiv_eq]
      intro hdiv
      have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) (by omega)
      have h1 : 2 * (n / d) ∣ d * (n / d) := by rwa [Nat.mul_div_cancel' hdn]
      have h2 : 2 ∣ d := (Nat.mul_dvd_mul_iff_right hnd_pos).mp h1
      omega
    rw [hnatAbs, part5_gcd q n (2 * n / d) hq hn hdvd2n, if_neg hndvd, hdiv_eq,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  · have hfilt : (2 * n).divisors.filter (fun c => ¬ c % 2 = 1) =
        n.divisors.image (fun e => 2 * e) := by
      ext c
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨hc2n, _⟩, hc_ev⟩
        have h2c : 2 ∣ c := by omega
        rcases h2c with ⟨e, rfl⟩
        refine ⟨e, ⟨?_, by omega⟩, rfl⟩
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hc2n
      · rintro ⟨e, ⟨hen, _⟩, rfl⟩
        exact ⟨⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mpr hen, by omega⟩, by omega⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ hab => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hen : e ∣ n := Nat.dvd_of_mem_divisors he
    have hdiv_eq : 2 * n / (2 * e) = n / e := Nat.mul_div_mul_left n e (by decide : 0 < 2)
    have hqk_pos : 1 ≤ q ^ (n / e) := Nat.one_le_pow (n / e) q (by omega)
    have hnatAbs : ((q : ℤ) ^ (2 * n / (2 * e)) - 1).natAbs = q ^ (n / e) - 1 := by
      rw [hdiv_eq]
      have h1 : (q : ℤ) ^ (n / e) - 1 = ((q ^ (n / e) - 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_sub hqk_pos]; push_cast; rfl
      rw [h1, Int.natAbs_natCast]
    have hkd : n / e ∣ n := Nat.div_dvd_of_dvd hen
    have hk2d : n / e ∣ 2 * n := dvd_mul_of_dvd_right hkd 2
    rw [hnatAbs, part5_gcd q n (n / e) hq hn hk2d, if_pos hkd, mul_comm]

end OMA.P_mo_403290

theorem OMA.solution : type_of% @OMA.S_mo_403290.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M _ α h hh1 hh
    exact OMA.P_mo_403290.part1_lemma M α h hh1 hh
  · intro q n hq hn _
    exact OMA.P_mo_403290.part2_lemma q n hq hn
  · intro q n hq hn
    exact ⟨fun k hk => OMA.P_mo_403290.part3_gcd q n k hq hn hk,
      fun [NeZero ((q ^ n - 1) / (q - 1))] => OMA.P_mo_403290.part3_reg q n hq hn⟩
  · intro q hq _
    exact OMA.P_mo_403290.part3_n2 q hq
  · intro q n hq hn hodd _
    exact OMA.P_mo_403290.part4_lemma q n hq hn hodd
  · intro q n hq hn
    exact ⟨fun k hk => OMA.P_mo_403290.part5_gcd q n k hq hn hk,
      fun [NeZero (q ^ n + 1)] => OMA.P_mo_403290.part5_reg q n hq hn⟩
