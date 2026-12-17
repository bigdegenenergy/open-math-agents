import OMAStatements.S_mo_146936
import Mathlib

open OMA.S_mo_146936
open Finset

namespace OMA.P_mo_146936

theorem bf_mul_zero {K : Type} (F : BaseField K) (a : K) : F.mul a F.zero = F.zero := by
  have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (F.add (F.neg (F.mul a F.zero))) h1
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2.symm

def R {K : Type} (F : BaseField K) : CommRing K where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fun a => (F.add_comm a F.zero).trans (F.zero_add a)
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fun a => (F.mul_comm a F.one).trans (F.one_mul a)
  zero_mul := fun a => (F.mul_comm F.zero a).trans (bf_mul_zero F a)
  mul_zero := bf_mul_zero F
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  mul_comm := F.mul_comm
  nsmul := @nsmulRec K ⟨F.zero⟩ ⟨F.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec K ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec K ⟨F.zero⟩ ⟨F.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

structure Compat {K : Type} [CommRing K] (F : BaseField K) : Prop where
  add : ∀ a b : K, F.add a b = a + b
  mul : ∀ a b : K, F.mul a b = a * b
  neg : ∀ a : K, F.neg a = -a
  zero : F.zero = 0
  one : F.one = 1

theorem compatR {K : Type} (F : BaseField K) : @Compat K (R F) F :=
  @Compat.mk K (R F) F (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl rfl

section
variable {K : Type} [CommRing K] {F : BaseField K}

theorem msum (hF : Compat F) (n : Nat) (g : Nat → K) : matSum F n g = ∑ k ∈ range n, g k := by
  induction n with
  | zero => simp [matSum, hF.zero]
  | succ n ih =>
    show F.add (matSum F n g) (g n) = _
    rw [ih, hF.add, Finset.sum_range_succ]

theorem fsub (hF : Compat F) (a b : K) : fSub F a b = a - b := by
  simp [fSub, hF.add, hF.neg, sub_eq_add_neg]

theorem sgn (hF : Compat F) (r : Int) (a : K) :
    signTwist F r a = (if r % 2 = 0 then (1 : K) else -1) * a := by
  unfold signTwist; split_ifs <;> simp [hF.neg]

theorem s0 (hF : Compat F) (x : K) : signTwist F 0 x = x := by
  rw [sgn hF, if_pos (by decide)]; ring

theorem sm1 (hF : Compat F) (x : K) : signTwist F (-1) x = -x := by
  rw [sgn hF, if_neg (by decide)]; ring

theorem msum_congr (hF : Compat F) {n : Nat} {g g' : Nat → K} (h : ∀ a, a < n → g a = g' a) :
    matSum F n g = matSum F n g' := by
  rw [msum hF, msum hF]; exact Finset.sum_congr rfl (fun a ha => h a (Finset.mem_range.1 ha))

theorem msum_zero (hF : Compat F) {n : Nat} {g : Nat → K} (h : ∀ a, a < n → g a = 0) :
    matSum F n g = 0 := by
  rw [msum hF]; exact Finset.sum_eq_zero (fun a ha => h a (Finset.mem_range.1 ha))

theorem part1 (hF : Compat F) (T1 T2 : TwistedCpx F) (r : Int) (f : Nat → Nat → K) (i j : Nat)
    (hi : i < T2.size) (hj : j < T1.size) :
    twDiffMat F T1 T2 (r + 1) (twDiffMat F T1 T2 r f) i j = F.zero := by
  have mc2 : ∀ l, l < T2.size → ∑ k ∈ range T2.size, T2.delta i k * T2.delta k l = 0 := by
    intro l hl
    have := T2.mc_eq i l hi hl
    rw [msum hF, hF.zero] at this
    simpa only [hF.mul] using this
  have mc1 : ∀ l, l < T1.size → ∑ k ∈ range T1.size, T1.delta l k * T1.delta k j = 0 := by
    intro l hl
    have := T1.mc_eq l j hl hj
    rw [msum hF, hF.zero] at this
    simpa only [hF.mul] using this
  have hs : (if (r + 1) % 2 = 0 then (1 : K) else -1) = -(if r % 2 = 0 then (1 : K) else -1) := by
    rcases Int.emod_two_eq_zero_or_one r with h | h
    · have h' : ¬ ((r + 1) % 2 = 0) := by omega
      rw [if_pos h, if_neg h']
    · have h' : (r + 1) % 2 = 0 := by omega
      have h'' : ¬ (r % 2 = 0) := by omega
      rw [if_pos h', if_neg h'', neg_neg]
  simp only [twDiffMat, fsub hF, sgn hF, msum hF, hF.mul, hF.zero, hs]
  generalize (if r % 2 = 0 then (1 : K) else -1) = s
  have A : ∑ k ∈ range T2.size, T2.delta i k * ∑ l ∈ range T2.size, T2.delta k l * f l j = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun l hl => ?_)
    have := mc2 l (Finset.mem_range.1 hl)
    calc _ = (∑ k ∈ range T2.size, T2.delta i k * T2.delta k l) * f l j := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [this, zero_mul]
  have Bq : ∑ k ∈ range T1.size, (∑ l ∈ range T1.size, f i l * T1.delta l k) * T1.delta k j = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun l hl => ?_)
    have := mc1 l (Finset.mem_range.1 hl)
    calc _ = f i l * ∑ k ∈ range T1.size, T1.delta l k * T1.delta k j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [this, mul_zero]
  have XY : ∑ k ∈ range T2.size, T2.delta i k * ∑ l ∈ range T1.size, f k l * T1.delta l j =
      ∑ k ∈ range T1.size, (∑ l ∈ range T2.size, T2.delta i l * f l k) * T1.delta k j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have e1 : ∑ k ∈ range T2.size, T2.delta i k * (∑ l ∈ range T2.size, T2.delta k l * f l j -
      s * ∑ l ∈ range T1.size, f k l * T1.delta l j) =
      ∑ k ∈ range T2.size, T2.delta i k * ∑ l ∈ range T2.size, T2.delta k l * f l j -
      s * ∑ k ∈ range T2.size, T2.delta i k * ∑ l ∈ range T1.size, f k l * T1.delta l j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have e2 : ∑ k ∈ range T1.size, (∑ l ∈ range T2.size, T2.delta i l * f l k -
      s * ∑ l ∈ range T1.size, f i l * T1.delta l k) * T1.delta k j =
      ∑ k ∈ range T1.size, (∑ l ∈ range T2.size, T2.delta i l * f l k) * T1.delta k j -
      s * ∑ k ∈ range T1.size, (∑ l ∈ range T1.size, f i l * T1.delta l k) * T1.delta k j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e1, e2, A, Bq, XY]; ring

def enc (H : Int) (M : Nat) (n : Int) (a : Nat) : Nat := (H - n).toNat * M + a

theorem enc_div {H : Int} {M : Nat} {n : Int} {a : Nat} (hM : 0 < M) (ha : a < M) :
    enc H M n a / M = (H - n).toNat := by
  unfold enc
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem enc_mod {H : Int} {M : Nat} {n : Int} {a : Nat} (ha : a < M) : enc H M n a % M = a := by
  unfold enc
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

theorem toNat_cast {H n : Int} (h : n ≤ H) : (((H - n).toNat : Nat) : Int) = H - n :=
  Int.toNat_of_nonneg (by omega)

theorem decode (H : Int) {B M : Nat} (hM : 0 < M) {t : Nat} (ht : t < B * M) :
    ∃ n a, a < M ∧ n ≤ H ∧ H - B < n ∧ t = enc H M n a := by
  have hb : t / M < B := (Nat.div_lt_iff_lt_mul hM).2 ht
  have h0 : (0 : Int) ≤ ((t / M : Nat) : Int) := Int.natCast_nonneg _
  refine ⟨H - ((t / M : Nat) : Int), t % M, Nat.mod_lt _ hM, by omega, by omega, ?_⟩
  unfold enc
  rw [show H - (H - ((t / M : Nat) : Int)) = ((t / M : Nat) : Int) by ring, Int.toNat_natCast]
  exact (Nat.div_add_mod' t M).symm

theorem dim_pos (C : BoundedCpx F) (n : Int) (h : 0 < C.dim n) : C.lo ≤ n ∧ n ≤ C.hi := by
  by_contra h'
  have := C.bounded n (by omega)
  omega

theorem dsupp' (C : BoundedCpx F) (n : Int) (i j : Nat) (h : C.d n i j ≠ F.zero) :
    i < C.dim (n + 1) ∧ j < C.dim n := by
  by_contra h'
  exact h (C.d_supp n i j (by omega))

theorem fsupp' {C1 C2 : BoundedCpx F} (f : ChainMap F C1 C2) (n : Int) (i j : Nat)
    (h : f.f n i j ≠ F.zero) : i < C2.dim n ∧ j < C1.dim n := by
  by_contra h'
  exact h (f.supp n i j (by omega))

def tdelta (C : BoundedCpx F) (H : Int) (M : Nat) (t s : Nat) : K :=
  if t / M + 1 = s / M then C.d (H - ((s / M : Nat) : Int)) (t % M) (s % M) else F.zero

def tdeg (C : BoundedCpx F) (H : Int) (M : Nat) (E : Int) (t : Nat) : Int :=
  if t % M < C.dim (H - ((t / M : Nat) : Int)) then H - ((t / M : Nat) : Int) else E

theorem tdelta_ne (C : BoundedCpx F) (H : Int) (M : Nat) (t s : Nat)
    (h : tdelta C H M t s ≠ F.zero) :
    t / M + 1 = s / M ∧ t % M < C.dim (H - ((t / M : Nat) : Int)) ∧
      s % M < C.dim (H - ((s / M : Nat) : Int)) := by
  unfold tdelta at h
  split_ifs at h with h0
  · obtain ⟨h1, h2⟩ := dsupp' C _ _ _ h
    refine ⟨h0, ?_, h2⟩
    have e : H - ((t / M : Nat) : Int) = H - ((s / M : Nat) : Int) + 1 := by
      rw [← h0]; push_cast; ring
    rw [e]; exact h1
  · exact absurd rfl h

theorem tdelta_enc {C : BoundedCpx F} {H : Int} {M : Nat} {n n' : Int} {i j : Nat} (hM : 0 < M)
    (hi : i < M) (hj : j < M) (hn : n ≤ H) (hn' : n' ≤ H) :
    tdelta C H M (enc H M n' i) (enc H M n j) = if n' = n + 1 then C.d n i j else F.zero := by
  unfold tdelta
  rw [enc_div hM hi, enc_div hM hj, enc_mod hi, enc_mod hj, toNat_cast hn, sub_sub_cancel]
  have := toNat_cast hn
  have := toNat_cast hn'
  exact if_congr (by omega) rfl rfl

theorem tdelta_ne_left {C : BoundedCpx F} {H : Int} {M : Nat} {n' : Int} {i k : Nat} (hM : 0 < M)
    (hi : i < M) (hn' : n' ≤ H) (h : tdelta C H M (enc H M n' i) k ≠ F.zero) :
    H - ((k / M : Nat) : Int) = n' - 1 ∧ k % M < C.dim (n' - 1) := by
  obtain ⟨h1, -, h3⟩ := tdelta_ne C H M _ _ h
  rw [enc_div hM hi] at h1
  have e : H - ((k / M : Nat) : Int) = n' - 1 := by
    have := toNat_cast hn'
    omega
  exact ⟨e, by rw [← e]; exact h3⟩

theorem tdelta_ne_right {C : BoundedCpx F} {H : Int} {M : Nat} {n : Int} {j k : Nat} (hM : 0 < M)
    (hj : j < M) (hn : n ≤ H) (h : tdelta C H M k (enc H M n j) ≠ F.zero) :
    H - ((k / M : Nat) : Int) = n + 1 ∧ k % M < C.dim (n + 1) := by
  obtain ⟨h1, h2, -⟩ := tdelta_ne C H M _ _ h
  rw [enc_div hM hj] at h1
  have e : H - ((k / M : Nat) : Int) = n + 1 := by
    have := toNat_cast hn
    omega
  exact ⟨e, by rw [← e]; exact h2⟩

theorem tdeg_enc {C : BoundedCpx F} {H : Int} {M : Nat} {E n : Int} {i : Nat} (hM : 0 < M)
    (hi : i < M) (hn : n ≤ H) : tdeg C H M E (enc H M n i) = if i < C.dim n then n else E := by
  unfold tdeg
  rw [enc_div hM hi, enc_mod hi, toNat_cast hn, sub_sub_cancel]

theorem enc_lt (C : BoundedCpx F) (H : Int) (B M : Nat) (hdim : ∀ n, C.dim n ≤ M)
    (hr : ∀ n, 0 < C.dim n → H - B < n ∧ n ≤ H) {n : Int} {i : Nat} (hi : i < C.dim n) :
    enc H M n i < B * M := by
  have h1 := hr n (by omega)
  have hiM := lt_of_lt_of_le hi (hdim n)
  have hb : (H - n).toNat < B := by
    have := toNat_cast h1.2
    omega
  unfold enc
  have h3 : ((H - n).toNat + 1) * M ≤ B * M := Nat.mul_le_mul_right M hb
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

theorem blk (hF : Compat F) (C : BoundedCpx F) (H : Int) (B M : Nat) (hM : 0 < M)
    (hdim : ∀ n, C.dim n ≤ M) (hr : ∀ n, 0 < C.dim n → H - B < n ∧ n ≤ H)
    (m : Int) (g : Nat → K)
    (hg : ∀ k, g k ≠ 0 → H - ((k / M : Nat) : Int) = m ∧ k % M < C.dim m) :
    matSum F (B * M) g = matSum F (C.dim m) (fun a => g (enc H M m a)) := by
  rw [msum hF, msum hF]
  rcases Nat.eq_zero_or_pos (C.dim m) with h0 | hpos
  · rw [h0, Finset.sum_range_zero]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_contra hk
    have := (hg k hk).2
    omega
  · obtain ⟨hlo, hhi⟩ := hr m hpos
    have hc := toNat_cast hhi
    have hb : (H - m).toNat < B := by omega
    have hD := hdim m
    have hsub : image (enc H M m) (range (C.dim m)) ⊆ range (B * M) := by
      intro k hk
      simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
      obtain ⟨a, ha, rfl⟩ := hk
      unfold enc
      have h3 : ((H - m).toNat + 1) * M ≤ B * M := Nat.mul_le_mul_right M hb
      rw [Nat.add_mul, Nat.one_mul] at h3
      omega
    have hzero : ∀ k ∈ range (B * M), k ∉ image (enc H M m) (range (C.dim m)) → g k = 0 := by
      intro k _ hnot
      by_contra hgk
      obtain ⟨e1, e2⟩ := hg k hgk
      apply hnot
      simp only [Finset.mem_image, Finset.mem_range]
      refine ⟨k % M, e2, ?_⟩
      unfold enc
      have : (H - m).toNat = k / M := by omega
      rw [this]; exact Nat.div_add_mod' k M
    have hinj : Set.InjOn (enc H M m) (range (C.dim m) : Set Nat) := by
      intro a _ b _ hab
      simp only [enc] at hab
      omega
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image hinj]

theorem sumL (hF : Compat F) (C : BoundedCpx F) (H : Int) (B M : Nat) (hM : 0 < M)
    (hdim : ∀ n, C.dim n ≤ M) (hr : ∀ n, 0 < C.dim n → H - B < n ∧ n ≤ H)
    {n' : Int} {i : Nat} (hi : i < M) (hn' : n' ≤ H) (X : Nat → K) :
    matSum F (B * M) (fun k => F.mul (tdelta C H M (enc H M n' i) k) (X k)) =
    matSum F (C.dim (n' - 1)) (fun a => F.mul (C.d (n' - 1) i a) (X (enc H M (n' - 1) a))) := by
  rw [blk hF C H B M hM hdim hr (n' - 1) _ ?_]
  · apply msum_congr hF
    intro a ha
    have hrr := hr _ (by omega : 0 < C.dim (n' - 1))
    have haM : a < M := lt_of_lt_of_le ha (hdim _)
    try dsimp only
    rw [tdelta_enc hM hi haM hrr.2 hn', if_pos (by ring)]
  · intro k hk
    try dsimp only at hk
    rw [hF.mul] at hk
    have h1 : tdelta C H M (enc H M n' i) k ≠ F.zero := by
      rw [hF.zero]; exact left_ne_zero_of_mul hk
    exact tdelta_ne_left hM hi hn' h1

theorem sumR (hF : Compat F) (C : BoundedCpx F) (H : Int) (B M : Nat) (hM : 0 < M)
    (hdim : ∀ n, C.dim n ≤ M) (hr : ∀ n, 0 < C.dim n → H - B < n ∧ n ≤ H)
    {n : Int} {j : Nat} (hj : j < M) (hn : n ≤ H) (X : Nat → K) :
    matSum F (B * M) (fun k => F.mul (X k) (tdelta C H M k (enc H M n j))) =
    matSum F (C.dim (n + 1)) (fun a => F.mul (X (enc H M (n + 1) a)) (C.d n a j)) := by
  rw [blk hF C H B M hM hdim hr (n + 1) _ ?_]
  · apply msum_congr hF
    intro a ha
    have hrr := hr _ (by omega : 0 < C.dim (n + 1))
    have haM : a < M := lt_of_lt_of_le ha (hdim _)
    try dsimp only
    rw [tdelta_enc hM haM hj hn hrr.2, if_pos rfl]
  · intro k hk
    try dsimp only at hk
    rw [hF.mul] at hk
    have h1 : tdelta C H M k (enc H M n j) ≠ F.zero := by
      rw [hF.zero]; exact right_ne_zero_of_mul hk
    exact tdelta_ne_right hM hj hn h1

theorem d_sq_all (hF : Compat F) (C : BoundedCpx F) (n : Int) (i j : Nat) :
    matSum F (C.dim (n + 1)) (fun k => F.mul (C.d (n + 1) i k) (C.d n k j)) = F.zero := by
  by_cases hi : i < C.dim (n + 2)
  · by_cases hj : j < C.dim n
    · exact C.d_sq n i j hi hj
    · rw [hF.zero]; apply msum_zero hF; intro k _
      rw [C.d_supp n k j (Or.inr (by omega)), hF.mul, hF.zero, mul_zero]
  · rw [hF.zero]; apply msum_zero hF; intro k _
    rw [C.d_supp (n + 1) i k (Or.inl (by rw [show n + 1 + 1 = n + 2 by ring]; omega)), hF.mul,
      hF.zero, zero_mul]

theorem comm_all (hF : Compat F) {C1 C2 : BoundedCpx F} (f : ChainMap F C1 C2) (n : Int) (i j : Nat) :
    matSum F (C2.dim n) (fun k => F.mul (C2.d n i k) (f.f n k j)) =
    matSum F (C1.dim (n + 1)) (fun k => F.mul (f.f (n + 1) i k) (C1.d n k j)) := by
  by_cases hi : i < C2.dim (n + 1)
  · by_cases hj : j < C1.dim n
    · exact f.comm n i j hi hj
    · rw [msum_zero hF (n := C2.dim n), msum_zero hF (n := C1.dim (n + 1))]
      · intro k _; rw [C1.d_supp n k j (Or.inr (by omega)), hF.mul, hF.zero, mul_zero]
      · intro k _; rw [f.supp n k j (Or.inr (by omega)), hF.mul, hF.zero, mul_zero]
  · rw [msum_zero hF (n := C2.dim n), msum_zero hF (n := C1.dim (n + 1))]
    · intro k _; rw [f.supp (n + 1) i k (Or.inl (by omega)), hF.mul, hF.zero, zero_mul]
    · intro k _; rw [C2.d_supp n i k (Or.inl (by omega)), hF.mul, hF.zero, zero_mul]

def TC (C : BoundedCpx F) (H : Int) (B M : Nat) (E : Int) (hM : 0 < M)
    (hdim : ∀ n, C.dim n ≤ M) (hr : ∀ n, 0 < C.dim n → H - B < n ∧ n ≤ H)
    (hF : Compat F) : TwistedCpx F where
  size := B * M
  deg := tdeg C H M E
  delta := tdelta C H M
  supp := fun t s h => by
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := tdelta_ne C H M t s hne
    have a1 := hr _ (Nat.lt_of_le_of_lt (Nat.zero_le _) h2)
    have a2 := hr _ (Nat.lt_of_le_of_lt (Nat.zero_le _) h3)
    have b1 : t / M < B := by omega
    have b2 : s / M < B := by omega
    rcases h with h | h
    · exact absurd ((Nat.div_lt_iff_lt_mul hM).1 b1) (not_lt.2 h)
    · exact absurd ((Nat.div_lt_iff_lt_mul hM).1 b2) (not_lt.2 h)
  strict_tri := fun t s h => by
    obtain ⟨h1, -, -⟩ := tdelta_ne C H M t s h
    have := Nat.div_add_mod t M
    have := Nat.div_add_mod s M
    have := Nat.mod_lt t hM
    have e : M * (s / M) = M * (t / M) + M := by rw [← h1]; ring
    omega
  deg_one := fun t s h => by
    obtain ⟨h1, h2, h3⟩ := tdelta_ne C H M t s h
    unfold tdeg
    rw [if_pos h2, if_pos h3]
    omega
  mc_eq := fun t s ht hs => by
    obtain ⟨n', i, hi, hn', -, rfl⟩ := decode H hM ht
    obtain ⟨n, j, hj, hn, -, rfl⟩ := decode H hM hs
    rw [sumR hF C H B M hM hdim hr hj hn (tdelta C H M (enc H M n' i)), hF.zero]
    by_cases hc : n' = n + 1 + 1
    · rw [msum_congr hF (g' := fun a => F.mul (C.d (n + 1) i a) (C.d n a j)) ?_]
      · rw [d_sq_all hF C n i j, hF.zero]
      · intro a ha
        try dsimp only
        have := hr _ (by omega : 0 < C.dim (n + 1))
        rw [tdelta_enc hM hi (lt_of_lt_of_le ha (hdim _)) this.2 hn', if_pos hc]
    · apply msum_zero hF
      intro a ha
      try dsimp only
      have := hr _ (by omega : 0 < C.dim (n + 1))
      rw [tdelta_enc hM hi (lt_of_lt_of_le ha (hdim _)) this.2 hn', if_neg hc, hF.mul, hF.zero,
        zero_mul]

def bmat (H : Int) (M sh : Nat) (φ : Int → Nat → Nat → K) (z : K) (t s : Nat) : K :=
  if t / M = s / M + sh then φ (H - ((s / M : Nat) : Int)) (t % M) (s % M) else z

theorem bmat_enc {H : Int} {M sh : Nat} {φ : Int → Nat → Nat → K} {z : K} {n n' : Int} {i j : Nat}
    (hM : 0 < M) (hi : i < M) (hj : j < M) (hn : n ≤ H) (hn' : n' ≤ H) :
    bmat H M sh φ z (enc H M n' i) (enc H M n j) = if n' + (sh : Int) = n then φ n i j else z := by
  unfold bmat
  rw [enc_div hM hi, enc_div hM hj, enc_mod hi, enc_mod hj, toNat_cast hn, sub_sub_cancel]
  have := toNat_cast hn
  have := toNat_cast hn'
  exact if_congr (by omega) rfl rfl

theorem bmat_ne {H : Int} {M sh : Nat} {φ : Int → Nat → Nat → K} {z : K} {t s : Nat}
    (h : bmat H M sh φ z t s ≠ z) :
    t / M = s / M + sh ∧ φ (H - ((s / M : Nat) : Int)) (t % M) (s % M) ≠ z := by
  unfold bmat at h
  split_ifs at h with h0
  · exact ⟨h0, h⟩
  · exact absurd rfl h

theorem cm_ext {C1 C2 : BoundedCpx F} :
    ∀ {f g : ChainMap F C1 C2}, (∀ n i j, f.f n i j = g.f n i j) → f = g
  | ⟨f1, _, _⟩, ⟨f2, _, _⟩, h => by
    have : f1 = f2 := funext fun n => funext fun i => funext fun j => h n i j
    subst this; rfl

theorem tw_ext {T1 T2 : TwistedCpx F} {r : Int} :
    ∀ {f g : TwHom F T1 T2 r}, (∀ t s, f.mat t s = g.mat t s) → f = g
  | ⟨m1, _, _⟩, ⟨m2, _, _⟩, h => by
    have : m1 = m2 := funext fun t => funext fun s => h t s
    subst this; rfl

structure Env {K : Type} [CommRing K] (F : BaseField K) where
  C1 : BoundedCpx F
  C2 : BoundedCpx F
  H : Int
  B : Nat
  M : Nat
  hM : 0 < M
  hd1 : ∀ n, C1.dim n ≤ M
  hd2 : ∀ n, C2.dim n ≤ M
  hr1 : ∀ n, 0 < C1.dim n → H - B < n ∧ n ≤ H
  hr2 : ∀ n, 0 < C2.dim n → H - B < n ∧ n ≤ H
  hF : Compat F

def Env.T1 (e : Env F) : TwistedCpx F := TC e.C1 e.H e.B e.M (e.H + 1) e.hM e.hd1 e.hr1 e.hF
def Env.T2 (e : Env F) : TwistedCpx F := TC e.C2 e.H e.B e.M (e.H + 2) e.hM e.hd2 e.hr2 e.hF

theorem Env.T1_size (e : Env F) : e.T1.size = e.B * e.M := rfl
theorem Env.T2_size (e : Env F) : e.T2.size = e.B * e.M := rfl
theorem Env.T1_delta (e : Env F) : e.T1.delta = tdelta e.C1 e.H e.M := rfl
theorem Env.T2_delta (e : Env F) : e.T2.delta = tdelta e.C2 e.H e.M := rfl
theorem Env.T1_deg (e : Env F) : e.T1.deg = tdeg e.C1 e.H e.M (e.H + 1) := rfl
theorem Env.T2_deg (e : Env F) : e.T2.deg = tdeg e.C2 e.H e.M (e.H + 2) := rfl

def Env.toTw (e : Env F) (f : ChainMap F e.C1 e.C2) : TwHom F e.T1 e.T2 0 where
  mat := bmat e.H e.M 0 f.f F.zero
  supp := fun t s h => by
    by_contra hne
    obtain ⟨h1, h2⟩ := bmat_ne hne
    obtain ⟨a1, a2⟩ := fsupp' f _ _ _ h2
    have r := e.hr1 _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a2)
    have b2 : s / e.M < e.B := by omega
    have b1 : t / e.M < e.B := by omega
    rw [Env.T1_size, Env.T2_size] at h
    rcases h with h | h
    · exact absurd ((Nat.div_lt_iff_lt_mul e.hM).1 b1) (not_lt.2 h)
    · exact absurd ((Nat.div_lt_iff_lt_mul e.hM).1 b2) (not_lt.2 h)
  deg_ok := fun t s h => by
    obtain ⟨h1, h2⟩ := bmat_ne h
    obtain ⟨a1, a2⟩ := fsupp' f _ _ _ h2
    rw [Env.T1_deg, Env.T2_deg]
    have h1' : t / e.M = s / e.M := by omega
    unfold tdeg
    rw [h1', if_pos a1, if_pos a2]
    ring

theorem Env.toTw_mat (e : Env F) (f : ChainMap F e.C1 e.C2) :
    (e.toTw f).mat = bmat e.H e.M 0 f.f F.zero := rfl

theorem Env.toTw_closed (e : Env F) (f : ChainMap F e.C1 e.C2) : IsTwClosed F (e.toTw f) := by
  intro t s ht hs
  have hF := e.hF
  have ht' : t < e.B * e.M := ht
  have hs' : s < e.B * e.M := hs
  obtain ⟨n', i, hi, hn', -, rfl⟩ := decode e.H e.hM ht'
  obtain ⟨n, j, hj, hn, -, rfl⟩ := decode e.H e.hM hs'
  simp only [twDiffMat, fsub hF, s0 hF, Env.T1_size, Env.T2_size, Env.T1_delta, Env.T2_delta,
    Env.toTw_mat]
  rw [sumL hF e.C2 e.H e.B e.M e.hM e.hd2 e.hr2 hi hn', sumR hF e.C1 e.H e.B e.M e.hM e.hd1 e.hr1 hj hn,
    hF.zero]
  by_cases hc : n' = n + 1
  · subst n'
    simp only [add_sub_cancel_right]
    rw [msum_congr hF (n := e.C2.dim n) (g' := fun a => F.mul (e.C2.d n i a) (f.f n a j)) ?_,
      msum_congr hF (n := e.C1.dim (n + 1)) (g' := fun a => F.mul (f.f (n + 1) i a) (e.C1.d n a j)) ?_,
      comm_all hF f n i j, sub_self]
    swap
    · intro a ha
      try dsimp only
      rw [bmat_enc e.hM (lt_of_lt_of_le ha (e.hd2 _)) hj hn hn, if_pos (by simp)]
    · intro a ha
      try dsimp only
      have := e.hr1 _ (by omega : 0 < e.C1.dim (n + 1))
      rw [bmat_enc e.hM hi (lt_of_lt_of_le ha (e.hd1 _)) this.2 hn', if_pos (by simp)]
  · rw [msum_zero hF (n := e.C2.dim (n' - 1)) ?_, msum_zero hF (n := e.C1.dim (n + 1)) ?_, sub_self]
    swap
    · intro a ha
      try dsimp only
      have := e.hr2 _ (by omega : 0 < e.C2.dim (n' - 1))
      rw [bmat_enc e.hM (lt_of_lt_of_le ha (e.hd2 _)) hj hn this.2, if_neg (by push_cast; omega),
        hF.mul, mul_zero]
    · intro a ha
      try dsimp only
      have := e.hr1 _ (by omega : 0 < e.C1.dim (n + 1))
      rw [bmat_enc e.hM hi (lt_of_lt_of_le ha (e.hd1 _)) this.2 hn', if_neg (by push_cast; omega),
        hF.mul, zero_mul]

def Env.ofTw (e : Env F) (g : { f : TwHom F e.T1 e.T2 0 // IsTwClosed F f }) :
    ChainMap F e.C1 e.C2 where
  f := fun n i j => if i < e.C2.dim n ∧ j < e.C1.dim n then
    g.1.mat (enc e.H e.M n i) (enc e.H e.M n j) else F.zero
  supp := fun n i j h => by
    try dsimp only
    rw [if_neg (by omega)]
  comm := fun n i j hi hj => by
    have hF := e.hF
    have r2 := e.hr2 _ (by omega : 0 < e.C2.dim (n + 1))
    have r1 := e.hr1 _ (by omega : 0 < e.C1.dim n)
    have hiM := lt_of_lt_of_le hi (e.hd2 _)
    have hjM := lt_of_lt_of_le hj (e.hd1 _)
    have hc := g.2 _ _ (enc_lt e.C2 e.H e.B e.M e.hd2 e.hr2 hi) (enc_lt e.C1 e.H e.B e.M e.hd1 e.hr1 hj)
    simp only [twDiffMat, fsub hF, s0 hF, Env.T1_size, Env.T2_size, Env.T1_delta, Env.T2_delta] at hc
    rw [sumL hF e.C2 e.H e.B e.M e.hM e.hd2 e.hr2 hiM r2.2,
      sumR hF e.C1 e.H e.B e.M e.hM e.hd1 e.hr1 hjM r1.2, hF.zero, sub_eq_zero] at hc
    simp only [add_sub_cancel_right] at hc
    convert hc using 1
    · apply msum_congr hF
      intro a ha
      try dsimp only
      rw [if_pos ⟨ha, hj⟩]
    · apply msum_congr hF
      intro a ha
      try dsimp only
      rw [if_pos ⟨hi, ha⟩]

theorem Env.left_inv (e : Env F) (f : ChainMap F e.C1 e.C2) :
    e.ofTw ⟨e.toTw f, e.toTw_closed f⟩ = f := by
  apply cm_ext
  intro n i j
  show (if i < e.C2.dim n ∧ j < e.C1.dim n then
    bmat e.H e.M 0 f.f F.zero (enc e.H e.M n i) (enc e.H e.M n j) else F.zero) = f.f n i j
  split_ifs with hij
  · have r := e.hr2 n (by omega)
    rw [bmat_enc e.hM (lt_of_lt_of_le hij.1 (e.hd2 n)) (lt_of_lt_of_le hij.2 (e.hd1 n)) r.2 r.2,
      if_pos (by simp)]
  · exact (f.supp n i j (by omega)).symm

theorem Env.right_inv (e : Env F) (g : { f : TwHom F e.T1 e.T2 0 // IsTwClosed F f }) :
    (⟨e.toTw (e.ofTw g), e.toTw_closed _⟩ : { f : TwHom F e.T1 e.T2 0 // IsTwClosed F f }) = g := by
  apply Subtype.ext
  apply tw_ext
  intro t s
  show (e.toTw (e.ofTw g)).mat t s = g.1.mat t s
  by_cases hts : t < e.B * e.M ∧ s < e.B * e.M
  · obtain ⟨ht, hs⟩ := hts
    obtain ⟨n', i, hi, hn', -, rfl⟩ := decode e.H e.hM ht
    obtain ⟨n, j, hj, hn, -, rfl⟩ := decode e.H e.hM hs
    rw [Env.toTw_mat, bmat_enc e.hM hi hj hn hn']
    have key : g.1.mat (enc e.H e.M n' i) (enc e.H e.M n j) ≠ F.zero →
        n' = n ∧ i < e.C2.dim n ∧ j < e.C1.dim n := by
      intro hne
      have hd := g.1.deg_ok _ _ hne
      rw [Env.T1_deg, Env.T2_deg, tdeg_enc e.hM hi hn', tdeg_enc e.hM hj hn] at hd
      by_cases h1 : i < e.C2.dim n'
      · by_cases h2 : j < e.C1.dim n
        · rw [if_pos h1, if_pos h2] at hd
          have hnn : n' = n := by omega
          subst hnn
          exact ⟨rfl, h1, h2⟩
        · rw [if_pos h1, if_neg h2] at hd; omega
      · rw [if_neg h1] at hd
        by_cases h2 : j < e.C1.dim n
        · rw [if_pos h2] at hd; omega
        · rw [if_neg h2] at hd; omega
    by_cases hc : n' = n
    · subst n'
      rw [if_pos (by simp)]
      show (if i < e.C2.dim n ∧ j < e.C1.dim n then
        g.1.mat (enc e.H e.M n i) (enc e.H e.M n j) else F.zero) = g.1.mat (enc e.H e.M n i) (enc e.H e.M n j)
      split_ifs with hij
      · rfl
      · by_contra hne
        exact hij (key (Ne.symm hne)).2
    · rw [if_neg (by simpa using hc)]
      by_contra hne
      exact hc (key (Ne.symm hne)).1
  · have h' : e.T2.size ≤ t ∨ e.T1.size ≤ s := by
      rw [Env.T1_size, Env.T2_size]; omega
    rw [(e.toTw (e.ofTw g)).supp t s h', g.1.supp t s h']

theorem Env.homot (e : Env F) (f1 f2 : ChainMap F e.C1 e.C2) :
    ChainHomotopic F f1 f2 ↔ TwHomotopic F (e.toTw f1) (e.toTw f2) := by
  have hF := e.hF
  constructor
  · rintro ⟨h, hsupp, heq⟩
    have heq' : ∀ n i j, f1.f n i j - f2.f n i j =
        matSum F (e.C2.dim (n - 1)) (fun k => F.mul (e.C2.d (n - 1) i k) (h n k j)) +
        matSum F (e.C1.dim (n + 1)) (fun k => F.mul (h (n + 1) i k) (e.C1.d n k j)) := by
      intro n i j
      by_cases hij : i < e.C2.dim n ∧ j < e.C1.dim n
      · have := heq n i j hij.1 hij.2
        rw [fsub hF, hF.add] at this
        exact this
      · rw [f1.supp n i j (by omega), f2.supp n i j (by omega), hF.zero, sub_self,
          msum_zero hF (n := e.C2.dim (n - 1)), msum_zero hF (n := e.C1.dim (n + 1)), add_zero]
        swap
        · intro a _
          try dsimp only
          rcases not_and_or.1 hij with hi | hj
          · rw [e.C2.d_supp (n - 1) i a (Or.inl (by rw [sub_add_cancel]; omega)), hF.mul, hF.zero,
              zero_mul]
          · rw [hsupp n a j (Or.inr (by omega)), hF.mul, hF.zero, mul_zero]
        · intro a _
          try dsimp only
          rcases not_and_or.1 hij with hi | hj
          · rw [hsupp (n + 1) i a (Or.inl (by rw [add_sub_cancel_right]; omega)), hF.mul, hF.zero,
              zero_mul]
          · rw [e.C1.d_supp n a j (Or.inr (by omega)), hF.mul, hF.zero, mul_zero]
    refine ⟨⟨bmat e.H e.M 1 h F.zero, ?_, ?_⟩, ?_⟩
    · intro t s hts
      by_contra hne
      obtain ⟨h1, h2⟩ := bmat_ne hne
      have a : t % e.M < e.C2.dim (e.H - ((s / e.M : Nat) : Int) - 1) ∧
          s % e.M < e.C1.dim (e.H - ((s / e.M : Nat) : Int)) := by
        by_contra hc
        exact h2 (hsupp _ _ _ (by omega))
      have r1 := e.hr1 _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.2)
      have r2 := e.hr2 _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.1)
      have b2 : s / e.M < e.B := by omega
      have b1 : t / e.M < e.B := by omega
      rw [Env.T1_size, Env.T2_size] at hts
      rcases hts with hh | hh
      · exact absurd ((Nat.div_lt_iff_lt_mul e.hM).1 b1) (not_lt.2 hh)
      · exact absurd ((Nat.div_lt_iff_lt_mul e.hM).1 b2) (not_lt.2 hh)
    · intro t s hne
      obtain ⟨h1, h2⟩ := bmat_ne hne
      have a : t % e.M < e.C2.dim (e.H - ((s / e.M : Nat) : Int) - 1) ∧
          s % e.M < e.C1.dim (e.H - ((s / e.M : Nat) : Int)) := by
        by_contra hc
        exact h2 (hsupp _ _ _ (by omega))
      rw [Env.T1_deg, Env.T2_deg]
      unfold tdeg
      have ht : e.H - ((t / e.M : Nat) : Int) = e.H - ((s / e.M : Nat) : Int) - 1 := by
        rw [h1]; push_cast; ring
      rw [ht, if_pos a.1, if_pos a.2]
      ring
    · intro t s ht hs
      have ht' : t < e.B * e.M := ht
      have hs' : s < e.B * e.M := hs
      obtain ⟨n', i, hi, hn', -, rfl⟩ := decode e.H e.hM ht'
      obtain ⟨n, j, hj, hn, -, rfl⟩ := decode e.H e.hM hs'
      simp only [twDiffMat, fsub hF, sm1 hF, Env.T1_size, Env.T2_size, Env.T1_delta, Env.T2_delta,
        Env.toTw_mat]
      rw [sumL hF e.C2 e.H e.B e.M e.hM e.hd2 e.hr2 hi hn',
        sumR hF e.C1 e.H e.B e.M e.hM e.hd1 e.hr1 hj hn,
        bmat_enc e.hM hi hj hn hn', bmat_enc e.hM hi hj hn hn']
      by_cases hc : n' = n
      · subst n'
        rw [if_pos (by simp), if_pos (by simp)]
        rw [msum_congr hF (n := e.C2.dim (n - 1)) (g' := fun a => F.mul (e.C2.d (n - 1) i a) (h n a j)) ?_,
          msum_congr hF (n := e.C1.dim (n + 1)) (g' := fun a => F.mul (h (n + 1) i a) (e.C1.d n a j)) ?_]
        · rw [heq' n i j]; ring
        swap
        · intro a ha
          try dsimp only
          rw [bmat_enc e.hM (lt_of_lt_of_le ha (e.hd2 _)) hj hn (by omega), if_pos (by push_cast; ring)]
        · intro a ha
          try dsimp only
          have := e.hr1 _ (by omega : 0 < e.C1.dim (n + 1))
          rw [bmat_enc e.hM hi (lt_of_lt_of_le ha (e.hd1 _)) this.2 hn, if_pos (by push_cast; ring)]
      · rw [if_neg (by simpa using hc), if_neg (by simpa using hc), msum_zero hF (n := e.C2.dim (n' - 1)) ?_,
          msum_zero hF (n := e.C1.dim (n + 1)) ?_]
        · rw [hF.zero]; ring
        swap
        · intro a ha
          try dsimp only
          rw [bmat_enc e.hM (lt_of_lt_of_le ha (e.hd2 _)) hj hn (by omega), if_neg (by push_cast; omega),
            hF.mul, hF.zero, mul_zero]
        · intro a ha
          try dsimp only
          have := e.hr1 _ (by omega : 0 < e.C1.dim (n + 1))
          rw [bmat_enc e.hM hi (lt_of_lt_of_le ha (e.hd1 _)) this.2 hn', if_neg (by push_cast; omega),
            hF.mul, hF.zero, zero_mul]
  · rintro ⟨h', heq⟩
    refine ⟨fun n i j => if i < e.C2.dim (n - 1) ∧ j < e.C1.dim n then
      h'.mat (enc e.H e.M (n - 1) i) (enc e.H e.M n j) else F.zero, ?_, ?_⟩
    · intro n i j hh
      try dsimp only
      rw [if_neg (by omega)]
    · intro n i j hi hj
      have r2 := e.hr2 _ (by omega : 0 < e.C2.dim n)
      have r1 := e.hr1 _ (by omega : 0 < e.C1.dim n)
      have hiM := lt_of_lt_of_le hi (e.hd2 n)
      have hjM := lt_of_lt_of_le hj (e.hd1 n)
      have hc := heq _ _ (enc_lt e.C2 e.H e.B e.M e.hd2 e.hr2 hi) (enc_lt e.C1 e.H e.B e.M e.hd1 e.hr1 hj)
      simp only [twDiffMat, fsub hF, sm1 hF, Env.T1_size, Env.T2_size, Env.T1_delta, Env.T2_delta,
        Env.toTw_mat] at hc
      rw [sumL hF e.C2 e.H e.B e.M e.hM e.hd2 e.hr2 hiM r2.2,
        sumR hF e.C1 e.H e.B e.M e.hM e.hd1 e.hr1 hjM r1.2,
        bmat_enc e.hM hiM hjM r1.2 r2.2, bmat_enc e.hM hiM hjM r1.2 r2.2,
        if_pos (by simp), if_pos (by simp)] at hc
      rw [fsub hF, hF.add, hc, sub_neg_eq_add]
      congr 1
      · apply msum_congr hF
        intro a ha
        try dsimp only
        rw [if_pos ⟨ha, hj⟩]
      · apply msum_congr hF
        intro a ha
        try dsimp only
        rw [add_sub_cancel_right, if_pos ⟨hi, ha⟩]

theorem part2 (K : Type) (F : BaseField K) (C1 C2 : BoundedCpx F) :
    ∃ (T1 T2 : TwistedCpx F)
      (toTw : ChainMap F C1 C2 → { f : TwHom F T1 T2 0 // IsTwClosed F f })
      (ofTw : { f : TwHom F T1 T2 0 // IsTwClosed F f } → ChainMap F C1 C2),
      (∀ f, ofTw (toTw f) = f) ∧ (∀ g, toTw (ofTw g) = g) ∧
      (∀ f1 f2, ChainHomotopic F f1 f2 ↔ TwHomotopic F (toTw f1).1 (toTw f2).1) := by
  letI := R F
  have hF := compatR F
  obtain ⟨H, hH⟩ : ∃ H : Int, H = max C1.hi C2.hi := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Int, L = min C1.lo C2.lo := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Nat, B = (H - L + 1).toNat := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : Nat, M = 1 + ∑ b ∈ range B, (C1.dim (H - b) + C2.dim (H - b)) :=
    ⟨_, rfl⟩
  have hBL : H - L + 1 ≤ (B : Int) := by rw [hB]; exact Int.self_le_toNat _
  have hH1 : C1.hi ≤ H := by rw [hH]; exact le_max_left _ _
  have hH2 : C2.hi ≤ H := by rw [hH]; exact le_max_right _ _
  have hL1 : L ≤ C1.lo := by rw [hL]; exact min_le_left _ _
  have hL2 : L ≤ C2.lo := by rw [hL]; exact min_le_right _ _
  have hM : 0 < M := by omega
  have hr : ∀ C : BoundedCpx F, L ≤ C.lo → C.hi ≤ H → ∀ n, 0 < C.dim n → H - B < n ∧ n ≤ H := by
    intro C h1 h2 n hn
    have := dim_pos C n hn
    omega
  have hdim : ∀ n, C1.dim n + C2.dim n ≤ M := by
    intro n
    by_cases h0 : C1.dim n + C2.dim n = 0
    · omega
    · have hn : L ≤ n ∧ n ≤ H := by
        rcases Nat.eq_zero_or_pos (C1.dim n) with h | h
        · have := dim_pos C2 n (by omega); omega
        · have := dim_pos C1 n h; omega
      have hb : (H - n).toNat < B := by
        have := toNat_cast hn.2
        omega
      have hs := Finset.single_le_sum (f := fun b : Nat => C1.dim (H - b) + C2.dim (H - b))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hb)
      simp only [toNat_cast hn.2, sub_sub_cancel] at hs
      omega
  let e : Env F := ⟨C1, C2, H, B, M, hM, fun n => by have := hdim n; omega,
    fun n => by have := hdim n; omega, hr C1 hL1 hH1, hr C2 hL2 hH2, hF⟩
  exact ⟨e.T1, e.T2, fun f => ⟨e.toTw f, e.toTw_closed f⟩, e.ofTw, e.left_inv, e.right_inv, e.homot⟩

theorem part3 (hF : Compat F) :
    dualMul F (F.zero, F.one) (F.zero, F.one) = (F.zero, F.zero) ∧
    (∀ h : K, F.one ≠ simpleResCoboundary F h) ∧
    (∀ (P : FreeDualCpx F) (m : Int), -P.lo < m →
      ∀ (φ : FreeToSimpleMap F P m) (i : Fin (P.rank (-m))), φ i = F.zero) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dualMul, hF.mul, hF.add, hF.zero, hF.one]
    simp
  · intro h
    unfold simpleResCoboundary
    rw [hF.mul, hF.zero, zero_mul]
    have := F.one_ne_zero
    rw [hF.zero] at this
    exact this
  · intro P m hm φ i
    have := P.bounded (-m) (Or.inl (by omega))
    have := i.2
    omega

theorem part4a (hF : Compat F) (X : PeriodicCpx F) : shiftPeriodic F (shiftPeriodic F X) = X := by
  cases X
  simp only [shiftPeriodic, hF.neg, neg_neg]

theorem part4b (hF : Compat F) (m : Int) :
    ∃ f : PeriodicMap F (pointPeriodic F) (shiftPeriodicInt F (2 * m) (pointPeriodic F)),
      ¬ PeriodicHomotopic F f (zeroPeriodicMap F _ _) := by
  have e : shiftPeriodicInt F (2 * m) (pointPeriodic F) = pointPeriodic F := by
    unfold shiftPeriodicInt
    rw [if_pos (by omega)]
  rw [e]
  refine ⟨⟨fun i j => if i = 0 ∧ j = 0 then F.one else F.zero, fun _ _ => F.zero, ?_,
    fun _ _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro i j h
    change 1 ≤ i ∨ 1 ≤ j at h
    show (if i = 0 ∧ j = 0 then F.one else F.zero) = F.zero
    rw [if_neg (by omega)]
  · intro i j hi _
    change i < 0 at hi
    omega
  · intro i j _ hj
    change j < 0 at hj
    omega
  · rintro ⟨h0, h1, H0, -⟩
    have := H0 0 0 (by show 0 < 1; omega) (by show 0 < 1; omega)
    change fSub F (if (0 : Nat) = 0 ∧ (0 : Nat) = 0 then F.one else F.zero) F.zero =
      F.add F.zero F.zero at this
    rw [if_pos ⟨rfl, rfl⟩, fsub hF, hF.add, hF.zero, hF.one] at this
    apply F.one_ne_zero
    rw [hF.one, hF.zero]
    simpa using this

theorem part4c (X Y : BoundedCpx F) : ∃ N : Nat, ∀ n : Int,
    (n > (N : Int) ∨ n < -(N : Int)) →
    ∀ f : ChainMap F X (shiftBounded F n Y),
      ChainHomotopic F f (zeroChainMap F X (shiftBounded F n Y)) := by
  refine ⟨(Y.hi - X.lo).toNat + (X.hi - Y.lo).toNat, ?_⟩
  intro n hn f
  refine ⟨fun _ _ _ => F.zero, fun _ _ _ _ => rfl, ?_⟩
  intro k i j hi hj
  exfalso
  change i < Y.dim (k + n) at hi
  have h1 := dim_pos X k (by omega)
  have h2 := dim_pos Y (k + n) (by omega)
  have := Int.self_le_toNat (Y.hi - X.lo)
  have := Int.self_le_toNat (X.hi - Y.lo)
  omega

theorem part4d (X : PeriodicCpx F) : ¬ ∃ Phi : PeriodicCpx F → BoundedCpx F,
    (∀ (X : PeriodicCpx F) (m : Int),
      Phi (shiftPeriodicInt F (2 * m) X) = shiftBounded F (2 * m) (Phi X)) ∧
    (∀ (X Y : PeriodicCpx F),
      (∃ f : PeriodicMap F X Y, ¬ PeriodicHomotopic F f (zeroPeriodicMap F X Y)) →
      ∃ g : ChainMap F (Phi X) (Phi Y), ¬ ChainHomotopic F g (zeroChainMap F (Phi X) (Phi Y))) := by
  rintro ⟨Phi, hPhi, -⟩
  have e1 := hPhi X 1
  have e2 : shiftPeriodicInt F (2 * 1) X = X := by
    unfold shiftPeriodicInt
    rw [if_pos (by decide)]
  rw [e2] at e1
  have := congrArg BoundedCpx.lo e1
  change (Phi X).lo = (Phi X).lo - 2 * 1 at this
  omega

end

def bfBool : BaseField Bool where
  zero := false
  one := true
  add := Bool.xor
  neg := id
  mul := Bool.and
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide

theorem part5 : ∃ (K : Type), Nonempty (BaseField K) := ⟨Bool, ⟨bfBool⟩⟩

end OMA.P_mo_146936

open OMA.P_mo_146936

theorem OMA.solution : type_of% @OMA.S_mo_146936.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K F T1 T2 r f i j hi hj
    letI := R F
    exact part1 (compatR F) T1 T2 r f i j hi hj
  · intro K F C1 C2
    exact part2 K F C1 C2
  · intro K F
    letI := R F
    exact part3 (compatR F)
  · intro K F
    letI := R F
    have hF := compatR F
    exact ⟨part4a hF, part4b hF, part4c, part4d (pointPeriodic F)⟩
  · exact part5
