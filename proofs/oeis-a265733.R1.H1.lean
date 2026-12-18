import OMAReductions.R_oeis_a265733_R1
import Mathlib

/-!
Every `n`-digit prime with at least `n - 1` digits equal to `1` is the repunit
or a repunit with one digit changed. A prime above every factor of `m` is
coprime to `m`, so it survives the sieve `gcd x m = 1`. For each length
`4 ≤ n < 720` the kernel counts the survivors and finds at most `4n - 1`.
The modulus is the reduction's product of 17 primes up to 271, or the
product of all primes below 3967 for the 124 lengths where that is not enough.
The premise `4*n < bound n` of the hypothesis is not used.
-/

namespace OMA.P_a265733
open Finset

def rep : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 10 * rep n

lemma rep_formula (n : ℕ) : 9 * rep n + 1 = 10 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep, pow_succ, ← ih]
    ring

def raw (n i d : ℕ) : ℤ :=
  (rep n : ℤ) + ((d : ℤ) - 1) * (10 : ℤ)^i

lemma ofDigits_all_ones (l : List ℕ) (hl : l.length ≤ l.count 1) :
    @Nat.ofDigits ℕ _ 10 l = rep l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hd : d = 1
    · subst d
      simp only [List.length_cons, List.count_cons_self] at hl
      simp only [Nat.ofDigits, List.length_cons, rep]
      rw [ih (by omega)]
      rfl
    · rw [List.length_cons, List.count_cons_of_ne hd] at hl
      have h := List.count_le_length (a := 1) (l := l)
      omega

lemma ofDigits_almost_ones (l : List ℕ) (hl : l.length ≤ l.count 1 + 1)
    (hr : ∀ d ∈ l, d < 10) :
    (@Nat.ofDigits ℕ _ 10 l : ℤ) = rep l.length ∨
      ∃ i d : ℕ, i < l.length ∧ d < 10 ∧ d ≠ 1 ∧
        (@Nat.ofDigits ℕ _ 10 l : ℤ) = raw l.length i d := by
  induction l with
  | nil => exact Or.inl rfl
  | cons d l ih =>
    by_cases hd : d = 1
    · subst d
      simp only [List.length_cons, List.count_cons_self] at hl
      rcases ih (by omega) (fun x hx => hr x (List.mem_cons_of_mem _ hx)) with h | ⟨i,v,hi,hv,hv1,h⟩
      · left
        simp only [Nat.ofDigits, List.length_cons, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, h]
      · right
        refine ⟨i+1,v,by simp; omega,hv,hv1,?_⟩
        simp only [Nat.ofDigits, List.length_cons, raw, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, h, pow_succ]
        ring
    · right
      rw [List.length_cons, List.count_cons_of_ne hd] at hl
      refine ⟨0,d,by simp,hr d (List.mem_cons_self),hd,?_⟩
      simp only [Nat.ofDigits, List.length_cons, raw, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, pow_zero, mul_one]
      have ht := congrArg (fun x : ℕ => (x : ℤ)) (ofDigits_all_ones l (by omega))
      change (d : ℤ) + 10 * (@Nat.ofDigits ℕ _ 10 l : ℤ) = _
      rw [ht]
      ring

def R (n : ℕ) : ℕ := (10^n - 1) / 9

lemma rep_eq (n : ℕ) : rep n = R n := by
  have := rep_formula n
  unfold R
  omega

lemma pow_le_rep {n i : ℕ} (hi : i < n) : 10^i ≤ rep n := by
  have h1 := rep_formula n
  have h2 : 10^(i+1) ≤ 10^n := Nat.pow_le_pow_right (by norm_num) hi
  rw [pow_succ] at h2
  omega

def rawN (n i d : ℕ) : ℕ := if d = 0 then R n - 10^i else R n + (d-1)*10^i

lemma raw_eq {n i d : ℕ} (hi : i < n) (hd : d ≠ 1) : raw n i d = ((rawN n i d : ℕ) : ℤ) := by
  have h := pow_le_rep hi
  rw [rep_eq] at h
  unfold raw rawN
  rw [rep_eq]
  split_ifs with h0
  · subst h0
    rw [Nat.cast_sub h]
    push_cast
    ring
  · have h1 : 1 ≤ d := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1]
    push_cast
    ring

def Mo : ℕ := 7010469897851959709466739443
def M2 : ℕ := 245210307880111344136325151578831484375635640295957841653869232045468953155728548890169895529542597899283490586484369755401475755402978649255128484116066719676951875539330688044447121908219762558612854092410569959385344224755554083056450906116805565427524746465543925599392826390409427987337758449306584287265446007673839875372933919352277131776666367018165443834481792175311895762371221779517634111766881249838082232684195643473384384091557865411688027362105323534573477235260302411288578775883735682023604412463660966317640058620745120062521125155763977477829571578089756982704564173081629410141712064064290822459864936704094889068051304513350690574337892091688746196094602854147288078617557496925899546968337629676443069902855158996316215117247961360044878137556697721227506429627170203785393777010669920817521543452859738670314497122064720177615700401939585018535677236533183683313201108497458979621381535882591486470817754397965370743079335353050507140609484911337197418523811985973000361588895044135295760305941237415482355479595126403958152313783196006221224277867883905589205456228569107794529491135811131807200108749287900976110681497077601184526663541433470250268769107761673637601758267773203380791504319892426828109084079644557655690885271825436057199816222674731236308002111616115581867508090355169903162684354403352097263598495027469086081279371225774654498466954641685274670102520572651989891232970018888056961701448412282981166986801984877575566764526237301459320430304120739050725322684676996178748255332322828378839045696648511103398998946160335575876681167561429952055394420183623590054223334833401861167497546307971106483534108418451028306351612670385718836719744491950590
def L0 : List ℕ := [3, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 101, 137, 181, 211, 241, 271]
def L2 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947]

theorem Mo_eq : Mo = L0.prod := by decide +kernel
theorem M2_eq : M2 = L2.prod := by decide +kernel
theorem hL0 : ∀ a ∈ L0, 0 < a ∧ a < 1000 := by decide +kernel
theorem hL2 : ∀ a ∈ L2, 0 < a ∧ a < 3967 := by decide +kernel

lemma coprime_prod (L : List ℕ) (B p : ℕ) (hL : ∀ a ∈ L, 0 < a ∧ a < B) (hp : p.Prime)
    (hB : B ≤ p) : Nat.Coprime p L.prod := by
  apply (Nat.Prime.coprime_iff_not_dvd hp).2
  intro h
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).1 h
  have h1 := hL a ha
  have h2 := Nat.le_of_dvd h1.1 hpa
  omega

def b (m x : ℕ) : ℕ := if Nat.gcd x m = 1 then 1 else 0

def cd (m R v : ℕ) : ℕ :=
  b m (R - v) + b m (R + 1*v) + b m (R + 2*v) + b m (R + 3*v) + b m (R + 4*v) +
    b m (R + 5*v) + b m (R + 6*v) + b m (R + 7*v) + b m (R + 8*v)

def go (m Rv : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k+1, v, acc => go m Rv k (10*v) (acc + cd m Rv v)

def cnt (m n : ℕ) : ℕ := go m (R n) n 1 0

lemma go_eq (m Rv : ℕ) : ∀ k v acc, go m Rv k v acc = acc + ∑ j ∈ range k, cd m Rv (v*10^j)
  | 0, v, acc => by simp [go]
  | k+1, v, acc => by
      rw [go, go_eq m Rv k, sum_range_succ']
      have e : ∀ j, 10 * v * 10 ^ j = v * 10 ^ (j+1) := fun j => by ring
      simp only [e, pow_zero, mul_one]
      ring

lemma cnt_eq (m n : ℕ) : cnt m n = ∑ i ∈ range n, cd m (R n) (10^i) := by
  unfold cnt
  rw [go_eq]
  simp

lemma row (m n i : ℕ) :
    ((range 10).filter (fun d => d ≠ 1 ∧ Nat.gcd (rawN n i d) m = 1)).card = cd m (R n) (10^i) := by
  rw [card_filter]
  simp only [sum_range_succ, sum_range_zero, rawN, cd, b]
  norm_num

def good (m n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ range 10).filter (fun x => x.2 ≠ 1 ∧ Nat.gcd (rawN n x.1 x.2) m = 1)

lemma good_card (m n : ℕ) : (good m n).card = cnt m n := by
  rw [cnt_eq]
  unfold good
  rw [card_filter, sum_product]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← row m n i, card_filter]

lemma card_bound (m n : ℕ) (hn : 4 ≤ n)
    (hm : ∀ p, p.Prime → 10^(n-1) ≤ p → Nat.Coprime p m) :
    OMA.S_oeis_a265733.a n ≤ 1 + cnt m n := by
  rw [← good_card]
  let image := (good m n).image (fun x : ℕ × ℕ => rawN n x.1 x.2)
  unfold OMA.S_oeis_a265733.a
  calc
    _ ≤ (insert (rep n) image).card := by
      apply card_le_card
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpm,hprime,hcount⟩
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hpm
      have hd : (Nat.digits 10 p).length = n := by
        have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 hhi
        have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 hlo
        omega
      have hdl : (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count 1 + 1 := by omega
      rcases ofDigits_almost_ones (Nat.digits 10 p) hdl
        (fun d hm => Nat.digits_lt_base (by decide : 1 < 10) hm) with h | ⟨i,d,hi,hd',hd1,he⟩
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at h
        rw [Nat.ofDigits_digits, hd] at h
        exact mem_insert.mpr (Or.inl (by exact_mod_cast h))
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at he
        have hi' : i < n := by omega
        rw [Nat.ofDigits_digits, hd, raw_eq hi' hd1] at he
        have hpe : p = rawN n i d := by exact_mod_cast he
        have hc : Nat.gcd p m = 1 := hm p hprime hlo
        apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨(i,d), ?_, hpe.symm⟩
        simp only [good, mem_filter, mem_product, mem_range]
        exact ⟨⟨hi', hd'⟩, hd1, by rw [← hpe]; exact hc⟩
    _ ≤ image.card + 1 := card_insert_le _ _
    _ ≤ 1 + (good m n).card := by
      have h := card_image_le (s := good m n) (f := fun x : ℕ × ℕ => rawN n x.1 x.2)
      change image.card ≤ (good m n).card at h
      omega

def chk (n : ℕ) : Prop := cnt Mo n ≤ 4*n - 1 ∨ (5 ≤ n ∧ cnt M2 n ≤ 4*n - 1)

lemma chk_ok (n : ℕ) (hn : 4 ≤ n) (h : chk n) : OMA.S_oeis_a265733.a n ≤ 4*n := by
  rcases h with h | ⟨h5, h⟩
  · have hb := card_bound Mo n hn (fun p hp hlo => by
      have h3 : 10^3 ≤ 10^(n-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Mo_eq]
      exact coprime_prod L0 1000 p hL0 hp (by omega))
    omega
  · have hb := card_bound M2 n hn (fun p hp hlo => by
      have h4 : 10^4 ≤ 10^(n-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [M2_eq]
      exact coprime_prod L2 3967 p hL2 hp (by omega))
    omega

def allc (k : ℕ) : Prop := ∀ n, 4 ≤ n → n < k → chk n

lemma allc4 : allc 4 := fun _ _ h2 => absurd h2 (by omega)

lemma step {k : ℕ} (h : allc k) (hk : chk k) : allc (k+1) := fun n h1 h2 => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
  · exact h n h1 h3
  · exact h3 ▸ hk

theorem g4 : cnt Mo 4 ≤ 4*4 - 1 := by decide +kernel
theorem c4 : allc 5 := step allc4 (Or.inl g4)
theorem g5 : cnt Mo 5 ≤ 4*5 - 1 := by decide +kernel
theorem c5 : allc 6 := step c4 (Or.inl g5)
theorem g6 : cnt M2 6 ≤ 4*6 - 1 := by decide +kernel
theorem c6 : allc 7 := step c5 (Or.inr ⟨by norm_num, g6⟩)
theorem g7 : cnt Mo 7 ≤ 4*7 - 1 := by decide +kernel
theorem c7 : allc 8 := step c6 (Or.inl g7)
theorem g8 : cnt M2 8 ≤ 4*8 - 1 := by decide +kernel
theorem c8 : allc 9 := step c7 (Or.inr ⟨by norm_num, g8⟩)
theorem g9 : cnt Mo 9 ≤ 4*9 - 1 := by decide +kernel
theorem c9 : allc 10 := step c8 (Or.inl g9)
theorem g10 : cnt Mo 10 ≤ 4*10 - 1 := by decide +kernel
theorem c10 : allc 11 := step c9 (Or.inl g10)
theorem g11 : cnt Mo 11 ≤ 4*11 - 1 := by decide +kernel
theorem c11 : allc 12 := step c10 (Or.inl g11)
theorem g12 : cnt M2 12 ≤ 4*12 - 1 := by decide +kernel
theorem c12 : allc 13 := step c11 (Or.inr ⟨by norm_num, g12⟩)
theorem g13 : cnt Mo 13 ≤ 4*13 - 1 := by decide +kernel
theorem c13 : allc 14 := step c12 (Or.inl g13)
theorem g14 : cnt Mo 14 ≤ 4*14 - 1 := by decide +kernel
theorem c14 : allc 15 := step c13 (Or.inl g14)
theorem g15 : cnt Mo 15 ≤ 4*15 - 1 := by decide +kernel
theorem c15 : allc 16 := step c14 (Or.inl g15)
theorem g16 : cnt Mo 16 ≤ 4*16 - 1 := by decide +kernel
theorem c16 : allc 17 := step c15 (Or.inl g16)
theorem g17 : cnt Mo 17 ≤ 4*17 - 1 := by decide +kernel
theorem c17 : allc 18 := step c16 (Or.inl g17)
theorem g18 : cnt M2 18 ≤ 4*18 - 1 := by decide +kernel
theorem c18 : allc 19 := step c17 (Or.inr ⟨by norm_num, g18⟩)
theorem g19 : cnt Mo 19 ≤ 4*19 - 1 := by decide +kernel
theorem c19 : allc 20 := step c18 (Or.inl g19)
theorem g20 : cnt Mo 20 ≤ 4*20 - 1 := by decide +kernel
theorem c20 : allc 21 := step c19 (Or.inl g20)
theorem g21 : cnt Mo 21 ≤ 4*21 - 1 := by decide +kernel
theorem c21 : allc 22 := step c20 (Or.inl g21)
theorem g22 : cnt Mo 22 ≤ 4*22 - 1 := by decide +kernel
theorem c22 : allc 23 := step c21 (Or.inl g22)
theorem g23 : cnt Mo 23 ≤ 4*23 - 1 := by decide +kernel
theorem c23 : allc 24 := step c22 (Or.inl g23)
theorem g24 : cnt M2 24 ≤ 4*24 - 1 := by decide +kernel
theorem c24 : allc 25 := step c23 (Or.inr ⟨by norm_num, g24⟩)
theorem g25 : cnt Mo 25 ≤ 4*25 - 1 := by decide +kernel
theorem c25 : allc 26 := step c24 (Or.inl g25)
theorem g26 : cnt Mo 26 ≤ 4*26 - 1 := by decide +kernel
theorem c26 : allc 27 := step c25 (Or.inl g26)
theorem g27 : cnt Mo 27 ≤ 4*27 - 1 := by decide +kernel
theorem c27 : allc 28 := step c26 (Or.inl g27)
theorem g28 : cnt Mo 28 ≤ 4*28 - 1 := by decide +kernel
theorem c28 : allc 29 := step c27 (Or.inl g28)
theorem g29 : cnt Mo 29 ≤ 4*29 - 1 := by decide +kernel
theorem c29 : allc 30 := step c28 (Or.inl g29)
theorem g30 : cnt M2 30 ≤ 4*30 - 1 := by decide +kernel
theorem c30 : allc 31 := step c29 (Or.inr ⟨by norm_num, g30⟩)
theorem g31 : cnt Mo 31 ≤ 4*31 - 1 := by decide +kernel
theorem c31 : allc 32 := step c30 (Or.inl g31)
theorem g32 : cnt Mo 32 ≤ 4*32 - 1 := by decide +kernel
theorem c32 : allc 33 := step c31 (Or.inl g32)
theorem g33 : cnt Mo 33 ≤ 4*33 - 1 := by decide +kernel
theorem c33 : allc 34 := step c32 (Or.inl g33)
theorem g34 : cnt Mo 34 ≤ 4*34 - 1 := by decide +kernel
theorem c34 : allc 35 := step c33 (Or.inl g34)
theorem g35 : cnt Mo 35 ≤ 4*35 - 1 := by decide +kernel
theorem c35 : allc 36 := step c34 (Or.inl g35)
theorem g36 : cnt M2 36 ≤ 4*36 - 1 := by decide +kernel
theorem c36 : allc 37 := step c35 (Or.inr ⟨by norm_num, g36⟩)
theorem g37 : cnt Mo 37 ≤ 4*37 - 1 := by decide +kernel
theorem c37 : allc 38 := step c36 (Or.inl g37)
theorem g38 : cnt Mo 38 ≤ 4*38 - 1 := by decide +kernel
theorem c38 : allc 39 := step c37 (Or.inl g38)
theorem g39 : cnt Mo 39 ≤ 4*39 - 1 := by decide +kernel
theorem c39 : allc 40 := step c38 (Or.inl g39)
theorem g40 : cnt Mo 40 ≤ 4*40 - 1 := by decide +kernel
theorem c40 : allc 41 := step c39 (Or.inl g40)
theorem g41 : cnt Mo 41 ≤ 4*41 - 1 := by decide +kernel
theorem c41 : allc 42 := step c40 (Or.inl g41)
theorem g42 : cnt M2 42 ≤ 4*42 - 1 := by decide +kernel
theorem c42 : allc 43 := step c41 (Or.inr ⟨by norm_num, g42⟩)
theorem g43 : cnt Mo 43 ≤ 4*43 - 1 := by decide +kernel
theorem c43 : allc 44 := step c42 (Or.inl g43)
theorem g44 : cnt Mo 44 ≤ 4*44 - 1 := by decide +kernel
theorem c44 : allc 45 := step c43 (Or.inl g44)
theorem g45 : cnt Mo 45 ≤ 4*45 - 1 := by decide +kernel
theorem c45 : allc 46 := step c44 (Or.inl g45)
theorem g46 : cnt Mo 46 ≤ 4*46 - 1 := by decide +kernel
theorem c46 : allc 47 := step c45 (Or.inl g46)
theorem g47 : cnt Mo 47 ≤ 4*47 - 1 := by decide +kernel
theorem c47 : allc 48 := step c46 (Or.inl g47)
theorem g48 : cnt M2 48 ≤ 4*48 - 1 := by decide +kernel
theorem c48 : allc 49 := step c47 (Or.inr ⟨by norm_num, g48⟩)
theorem g49 : cnt Mo 49 ≤ 4*49 - 1 := by decide +kernel
theorem c49 : allc 50 := step c48 (Or.inl g49)
theorem g50 : cnt Mo 50 ≤ 4*50 - 1 := by decide +kernel
theorem c50 : allc 51 := step c49 (Or.inl g50)
theorem g51 : cnt Mo 51 ≤ 4*51 - 1 := by decide +kernel
theorem c51 : allc 52 := step c50 (Or.inl g51)
theorem g52 : cnt Mo 52 ≤ 4*52 - 1 := by decide +kernel
theorem c52 : allc 53 := step c51 (Or.inl g52)
theorem g53 : cnt Mo 53 ≤ 4*53 - 1 := by decide +kernel
theorem c53 : allc 54 := step c52 (Or.inl g53)
theorem g54 : cnt M2 54 ≤ 4*54 - 1 := by decide +kernel
theorem c54 : allc 55 := step c53 (Or.inr ⟨by norm_num, g54⟩)
theorem g55 : cnt Mo 55 ≤ 4*55 - 1 := by decide +kernel
theorem c55 : allc 56 := step c54 (Or.inl g55)
theorem g56 : cnt Mo 56 ≤ 4*56 - 1 := by decide +kernel
theorem c56 : allc 57 := step c55 (Or.inl g56)
theorem g57 : cnt Mo 57 ≤ 4*57 - 1 := by decide +kernel
theorem c57 : allc 58 := step c56 (Or.inl g57)
theorem g58 : cnt Mo 58 ≤ 4*58 - 1 := by decide +kernel
theorem c58 : allc 59 := step c57 (Or.inl g58)
theorem g59 : cnt Mo 59 ≤ 4*59 - 1 := by decide +kernel
theorem c59 : allc 60 := step c58 (Or.inl g59)
theorem g60 : cnt M2 60 ≤ 4*60 - 1 := by decide +kernel
theorem c60 : allc 61 := step c59 (Or.inr ⟨by norm_num, g60⟩)
theorem g61 : cnt Mo 61 ≤ 4*61 - 1 := by decide +kernel
theorem c61 : allc 62 := step c60 (Or.inl g61)
theorem g62 : cnt Mo 62 ≤ 4*62 - 1 := by decide +kernel
theorem c62 : allc 63 := step c61 (Or.inl g62)
theorem g63 : cnt Mo 63 ≤ 4*63 - 1 := by decide +kernel
theorem c63 : allc 64 := step c62 (Or.inl g63)
theorem g64 : cnt Mo 64 ≤ 4*64 - 1 := by decide +kernel
theorem c64 : allc 65 := step c63 (Or.inl g64)
theorem g65 : cnt Mo 65 ≤ 4*65 - 1 := by decide +kernel
theorem c65 : allc 66 := step c64 (Or.inl g65)
theorem g66 : cnt M2 66 ≤ 4*66 - 1 := by decide +kernel
theorem c66 : allc 67 := step c65 (Or.inr ⟨by norm_num, g66⟩)
theorem g67 : cnt Mo 67 ≤ 4*67 - 1 := by decide +kernel
theorem c67 : allc 68 := step c66 (Or.inl g67)
theorem g68 : cnt Mo 68 ≤ 4*68 - 1 := by decide +kernel
theorem c68 : allc 69 := step c67 (Or.inl g68)
theorem g69 : cnt Mo 69 ≤ 4*69 - 1 := by decide +kernel
theorem c69 : allc 70 := step c68 (Or.inl g69)
theorem g70 : cnt Mo 70 ≤ 4*70 - 1 := by decide +kernel
theorem c70 : allc 71 := step c69 (Or.inl g70)
theorem g71 : cnt Mo 71 ≤ 4*71 - 1 := by decide +kernel
theorem c71 : allc 72 := step c70 (Or.inl g71)
theorem g72 : cnt M2 72 ≤ 4*72 - 1 := by decide +kernel
theorem c72 : allc 73 := step c71 (Or.inr ⟨by norm_num, g72⟩)
theorem g73 : cnt Mo 73 ≤ 4*73 - 1 := by decide +kernel
theorem c73 : allc 74 := step c72 (Or.inl g73)
theorem g74 : cnt Mo 74 ≤ 4*74 - 1 := by decide +kernel
theorem c74 : allc 75 := step c73 (Or.inl g74)
theorem g75 : cnt Mo 75 ≤ 4*75 - 1 := by decide +kernel
theorem c75 : allc 76 := step c74 (Or.inl g75)
theorem g76 : cnt Mo 76 ≤ 4*76 - 1 := by decide +kernel
theorem c76 : allc 77 := step c75 (Or.inl g76)
theorem g77 : cnt Mo 77 ≤ 4*77 - 1 := by decide +kernel
theorem c77 : allc 78 := step c76 (Or.inl g77)
theorem g78 : cnt M2 78 ≤ 4*78 - 1 := by decide +kernel
theorem c78 : allc 79 := step c77 (Or.inr ⟨by norm_num, g78⟩)
theorem g79 : cnt Mo 79 ≤ 4*79 - 1 := by decide +kernel
theorem c79 : allc 80 := step c78 (Or.inl g79)
theorem g80 : cnt M2 80 ≤ 4*80 - 1 := by decide +kernel
theorem c80 : allc 81 := step c79 (Or.inr ⟨by norm_num, g80⟩)
theorem g81 : cnt Mo 81 ≤ 4*81 - 1 := by decide +kernel
theorem c81 : allc 82 := step c80 (Or.inl g81)
theorem g82 : cnt Mo 82 ≤ 4*82 - 1 := by decide +kernel
theorem c82 : allc 83 := step c81 (Or.inl g82)
theorem g83 : cnt Mo 83 ≤ 4*83 - 1 := by decide +kernel
theorem c83 : allc 84 := step c82 (Or.inl g83)
theorem g84 : cnt M2 84 ≤ 4*84 - 1 := by decide +kernel
theorem c84 : allc 85 := step c83 (Or.inr ⟨by norm_num, g84⟩)
theorem g85 : cnt Mo 85 ≤ 4*85 - 1 := by decide +kernel
theorem c85 : allc 86 := step c84 (Or.inl g85)
theorem g86 : cnt Mo 86 ≤ 4*86 - 1 := by decide +kernel
theorem c86 : allc 87 := step c85 (Or.inl g86)
theorem g87 : cnt Mo 87 ≤ 4*87 - 1 := by decide +kernel
theorem c87 : allc 88 := step c86 (Or.inl g87)
theorem g88 : cnt Mo 88 ≤ 4*88 - 1 := by decide +kernel
theorem c88 : allc 89 := step c87 (Or.inl g88)
theorem g89 : cnt Mo 89 ≤ 4*89 - 1 := by decide +kernel
theorem c89 : allc 90 := step c88 (Or.inl g89)
theorem g90 : cnt M2 90 ≤ 4*90 - 1 := by decide +kernel
theorem c90 : allc 91 := step c89 (Or.inr ⟨by norm_num, g90⟩)
theorem g91 : cnt Mo 91 ≤ 4*91 - 1 := by decide +kernel
theorem c91 : allc 92 := step c90 (Or.inl g91)
theorem g92 : cnt Mo 92 ≤ 4*92 - 1 := by decide +kernel
theorem c92 : allc 93 := step c91 (Or.inl g92)
theorem g93 : cnt Mo 93 ≤ 4*93 - 1 := by decide +kernel
theorem c93 : allc 94 := step c92 (Or.inl g93)
theorem g94 : cnt Mo 94 ≤ 4*94 - 1 := by decide +kernel
theorem c94 : allc 95 := step c93 (Or.inl g94)
theorem g95 : cnt Mo 95 ≤ 4*95 - 1 := by decide +kernel
theorem c95 : allc 96 := step c94 (Or.inl g95)
theorem g96 : cnt M2 96 ≤ 4*96 - 1 := by decide +kernel
theorem c96 : allc 97 := step c95 (Or.inr ⟨by norm_num, g96⟩)
theorem g97 : cnt Mo 97 ≤ 4*97 - 1 := by decide +kernel
theorem c97 : allc 98 := step c96 (Or.inl g97)
theorem g98 : cnt Mo 98 ≤ 4*98 - 1 := by decide +kernel
theorem c98 : allc 99 := step c97 (Or.inl g98)
theorem g99 : cnt Mo 99 ≤ 4*99 - 1 := by decide +kernel
theorem c99 : allc 100 := step c98 (Or.inl g99)
theorem g100 : cnt Mo 100 ≤ 4*100 - 1 := by decide +kernel
theorem c100 : allc 101 := step c99 (Or.inl g100)
theorem g101 : cnt Mo 101 ≤ 4*101 - 1 := by decide +kernel
theorem c101 : allc 102 := step c100 (Or.inl g101)
theorem g102 : cnt M2 102 ≤ 4*102 - 1 := by decide +kernel
theorem c102 : allc 103 := step c101 (Or.inr ⟨by norm_num, g102⟩)
theorem g103 : cnt Mo 103 ≤ 4*103 - 1 := by decide +kernel
theorem c103 : allc 104 := step c102 (Or.inl g103)
theorem g104 : cnt Mo 104 ≤ 4*104 - 1 := by decide +kernel
theorem c104 : allc 105 := step c103 (Or.inl g104)
theorem g105 : cnt Mo 105 ≤ 4*105 - 1 := by decide +kernel
theorem c105 : allc 106 := step c104 (Or.inl g105)
theorem g106 : cnt Mo 106 ≤ 4*106 - 1 := by decide +kernel
theorem c106 : allc 107 := step c105 (Or.inl g106)
theorem g107 : cnt Mo 107 ≤ 4*107 - 1 := by decide +kernel
theorem c107 : allc 108 := step c106 (Or.inl g107)
theorem g108 : cnt M2 108 ≤ 4*108 - 1 := by decide +kernel
theorem c108 : allc 109 := step c107 (Or.inr ⟨by norm_num, g108⟩)
theorem g109 : cnt Mo 109 ≤ 4*109 - 1 := by decide +kernel
theorem c109 : allc 110 := step c108 (Or.inl g109)
theorem g110 : cnt Mo 110 ≤ 4*110 - 1 := by decide +kernel
theorem c110 : allc 111 := step c109 (Or.inl g110)
theorem g111 : cnt Mo 111 ≤ 4*111 - 1 := by decide +kernel
theorem c111 : allc 112 := step c110 (Or.inl g111)
theorem g112 : cnt Mo 112 ≤ 4*112 - 1 := by decide +kernel
theorem c112 : allc 113 := step c111 (Or.inl g112)
theorem g113 : cnt Mo 113 ≤ 4*113 - 1 := by decide +kernel
theorem c113 : allc 114 := step c112 (Or.inl g113)
theorem g114 : cnt M2 114 ≤ 4*114 - 1 := by decide +kernel
theorem c114 : allc 115 := step c113 (Or.inr ⟨by norm_num, g114⟩)
theorem g115 : cnt Mo 115 ≤ 4*115 - 1 := by decide +kernel
theorem c115 : allc 116 := step c114 (Or.inl g115)
theorem g116 : cnt Mo 116 ≤ 4*116 - 1 := by decide +kernel
theorem c116 : allc 117 := step c115 (Or.inl g116)
theorem g117 : cnt Mo 117 ≤ 4*117 - 1 := by decide +kernel
theorem c117 : allc 118 := step c116 (Or.inl g117)
theorem g118 : cnt Mo 118 ≤ 4*118 - 1 := by decide +kernel
theorem c118 : allc 119 := step c117 (Or.inl g118)
theorem g119 : cnt Mo 119 ≤ 4*119 - 1 := by decide +kernel
theorem c119 : allc 120 := step c118 (Or.inl g119)
theorem g120 : cnt M2 120 ≤ 4*120 - 1 := by decide +kernel
theorem c120 : allc 121 := step c119 (Or.inr ⟨by norm_num, g120⟩)
theorem g121 : cnt Mo 121 ≤ 4*121 - 1 := by decide +kernel
theorem c121 : allc 122 := step c120 (Or.inl g121)
theorem g122 : cnt Mo 122 ≤ 4*122 - 1 := by decide +kernel
theorem c122 : allc 123 := step c121 (Or.inl g122)
theorem g123 : cnt Mo 123 ≤ 4*123 - 1 := by decide +kernel
theorem c123 : allc 124 := step c122 (Or.inl g123)
theorem g124 : cnt Mo 124 ≤ 4*124 - 1 := by decide +kernel
theorem c124 : allc 125 := step c123 (Or.inl g124)
theorem g125 : cnt Mo 125 ≤ 4*125 - 1 := by decide +kernel
theorem c125 : allc 126 := step c124 (Or.inl g125)
theorem g126 : cnt M2 126 ≤ 4*126 - 1 := by decide +kernel
theorem c126 : allc 127 := step c125 (Or.inr ⟨by norm_num, g126⟩)
theorem g127 : cnt Mo 127 ≤ 4*127 - 1 := by decide +kernel
theorem c127 : allc 128 := step c126 (Or.inl g127)
theorem g128 : cnt Mo 128 ≤ 4*128 - 1 := by decide +kernel
theorem c128 : allc 129 := step c127 (Or.inl g128)
theorem g129 : cnt Mo 129 ≤ 4*129 - 1 := by decide +kernel
theorem c129 : allc 130 := step c128 (Or.inl g129)
theorem g130 : cnt Mo 130 ≤ 4*130 - 1 := by decide +kernel
theorem c130 : allc 131 := step c129 (Or.inl g130)
theorem g131 : cnt Mo 131 ≤ 4*131 - 1 := by decide +kernel
theorem c131 : allc 132 := step c130 (Or.inl g131)
theorem g132 : cnt M2 132 ≤ 4*132 - 1 := by decide +kernel
theorem c132 : allc 133 := step c131 (Or.inr ⟨by norm_num, g132⟩)
theorem g133 : cnt Mo 133 ≤ 4*133 - 1 := by decide +kernel
theorem c133 : allc 134 := step c132 (Or.inl g133)
theorem g134 : cnt Mo 134 ≤ 4*134 - 1 := by decide +kernel
theorem c134 : allc 135 := step c133 (Or.inl g134)
theorem g135 : cnt Mo 135 ≤ 4*135 - 1 := by decide +kernel
theorem c135 : allc 136 := step c134 (Or.inl g135)
theorem g136 : cnt Mo 136 ≤ 4*136 - 1 := by decide +kernel
theorem c136 : allc 137 := step c135 (Or.inl g136)
theorem g137 : cnt Mo 137 ≤ 4*137 - 1 := by decide +kernel
theorem c137 : allc 138 := step c136 (Or.inl g137)
theorem g138 : cnt M2 138 ≤ 4*138 - 1 := by decide +kernel
theorem c138 : allc 139 := step c137 (Or.inr ⟨by norm_num, g138⟩)
theorem g139 : cnt Mo 139 ≤ 4*139 - 1 := by decide +kernel
theorem c139 : allc 140 := step c138 (Or.inl g139)
theorem g140 : cnt Mo 140 ≤ 4*140 - 1 := by decide +kernel
theorem c140 : allc 141 := step c139 (Or.inl g140)
theorem g141 : cnt Mo 141 ≤ 4*141 - 1 := by decide +kernel
theorem c141 : allc 142 := step c140 (Or.inl g141)
theorem g142 : cnt Mo 142 ≤ 4*142 - 1 := by decide +kernel
theorem c142 : allc 143 := step c141 (Or.inl g142)
theorem g143 : cnt Mo 143 ≤ 4*143 - 1 := by decide +kernel
theorem c143 : allc 144 := step c142 (Or.inl g143)
theorem g144 : cnt M2 144 ≤ 4*144 - 1 := by decide +kernel
theorem c144 : allc 145 := step c143 (Or.inr ⟨by norm_num, g144⟩)
theorem g145 : cnt Mo 145 ≤ 4*145 - 1 := by decide +kernel
theorem c145 : allc 146 := step c144 (Or.inl g145)
theorem g146 : cnt Mo 146 ≤ 4*146 - 1 := by decide +kernel
theorem c146 : allc 147 := step c145 (Or.inl g146)
theorem g147 : cnt Mo 147 ≤ 4*147 - 1 := by decide +kernel
theorem c147 : allc 148 := step c146 (Or.inl g147)
theorem g148 : cnt Mo 148 ≤ 4*148 - 1 := by decide +kernel
theorem c148 : allc 149 := step c147 (Or.inl g148)
theorem g149 : cnt Mo 149 ≤ 4*149 - 1 := by decide +kernel
theorem c149 : allc 150 := step c148 (Or.inl g149)
theorem g150 : cnt M2 150 ≤ 4*150 - 1 := by decide +kernel
theorem c150 : allc 151 := step c149 (Or.inr ⟨by norm_num, g150⟩)
theorem g151 : cnt Mo 151 ≤ 4*151 - 1 := by decide +kernel
theorem c151 : allc 152 := step c150 (Or.inl g151)
theorem g152 : cnt Mo 152 ≤ 4*152 - 1 := by decide +kernel
theorem c152 : allc 153 := step c151 (Or.inl g152)
theorem g153 : cnt Mo 153 ≤ 4*153 - 1 := by decide +kernel
theorem c153 : allc 154 := step c152 (Or.inl g153)
theorem g154 : cnt Mo 154 ≤ 4*154 - 1 := by decide +kernel
theorem c154 : allc 155 := step c153 (Or.inl g154)
theorem g155 : cnt Mo 155 ≤ 4*155 - 1 := by decide +kernel
theorem c155 : allc 156 := step c154 (Or.inl g155)
theorem g156 : cnt M2 156 ≤ 4*156 - 1 := by decide +kernel
theorem c156 : allc 157 := step c155 (Or.inr ⟨by norm_num, g156⟩)
theorem g157 : cnt Mo 157 ≤ 4*157 - 1 := by decide +kernel
theorem c157 : allc 158 := step c156 (Or.inl g157)
theorem g158 : cnt Mo 158 ≤ 4*158 - 1 := by decide +kernel
theorem c158 : allc 159 := step c157 (Or.inl g158)
theorem g159 : cnt Mo 159 ≤ 4*159 - 1 := by decide +kernel
theorem c159 : allc 160 := step c158 (Or.inl g159)
theorem g160 : cnt Mo 160 ≤ 4*160 - 1 := by decide +kernel
theorem c160 : allc 161 := step c159 (Or.inl g160)
theorem g161 : cnt Mo 161 ≤ 4*161 - 1 := by decide +kernel
theorem c161 : allc 162 := step c160 (Or.inl g161)
theorem g162 : cnt M2 162 ≤ 4*162 - 1 := by decide +kernel
theorem c162 : allc 163 := step c161 (Or.inr ⟨by norm_num, g162⟩)
theorem g163 : cnt Mo 163 ≤ 4*163 - 1 := by decide +kernel
theorem c163 : allc 164 := step c162 (Or.inl g163)
theorem g164 : cnt Mo 164 ≤ 4*164 - 1 := by decide +kernel
theorem c164 : allc 165 := step c163 (Or.inl g164)
theorem g165 : cnt Mo 165 ≤ 4*165 - 1 := by decide +kernel
theorem c165 : allc 166 := step c164 (Or.inl g165)
theorem g166 : cnt Mo 166 ≤ 4*166 - 1 := by decide +kernel
theorem c166 : allc 167 := step c165 (Or.inl g166)
theorem g167 : cnt Mo 167 ≤ 4*167 - 1 := by decide +kernel
theorem c167 : allc 168 := step c166 (Or.inl g167)
theorem g168 : cnt M2 168 ≤ 4*168 - 1 := by decide +kernel
theorem c168 : allc 169 := step c167 (Or.inr ⟨by norm_num, g168⟩)
theorem g169 : cnt Mo 169 ≤ 4*169 - 1 := by decide +kernel
theorem c169 : allc 170 := step c168 (Or.inl g169)
theorem g170 : cnt Mo 170 ≤ 4*170 - 1 := by decide +kernel
theorem c170 : allc 171 := step c169 (Or.inl g170)
theorem g171 : cnt Mo 171 ≤ 4*171 - 1 := by decide +kernel
theorem c171 : allc 172 := step c170 (Or.inl g171)
theorem g172 : cnt Mo 172 ≤ 4*172 - 1 := by decide +kernel
theorem c172 : allc 173 := step c171 (Or.inl g172)
theorem g173 : cnt Mo 173 ≤ 4*173 - 1 := by decide +kernel
theorem c173 : allc 174 := step c172 (Or.inl g173)
theorem g174 : cnt M2 174 ≤ 4*174 - 1 := by decide +kernel
theorem c174 : allc 175 := step c173 (Or.inr ⟨by norm_num, g174⟩)
theorem g175 : cnt Mo 175 ≤ 4*175 - 1 := by decide +kernel
theorem c175 : allc 176 := step c174 (Or.inl g175)
theorem g176 : cnt Mo 176 ≤ 4*176 - 1 := by decide +kernel
theorem c176 : allc 177 := step c175 (Or.inl g176)
theorem g177 : cnt Mo 177 ≤ 4*177 - 1 := by decide +kernel
theorem c177 : allc 178 := step c176 (Or.inl g177)
theorem g178 : cnt Mo 178 ≤ 4*178 - 1 := by decide +kernel
theorem c178 : allc 179 := step c177 (Or.inl g178)
theorem g179 : cnt Mo 179 ≤ 4*179 - 1 := by decide +kernel
theorem c179 : allc 180 := step c178 (Or.inl g179)
theorem g180 : cnt M2 180 ≤ 4*180 - 1 := by decide +kernel
theorem c180 : allc 181 := step c179 (Or.inr ⟨by norm_num, g180⟩)
theorem g181 : cnt Mo 181 ≤ 4*181 - 1 := by decide +kernel
theorem c181 : allc 182 := step c180 (Or.inl g181)
theorem g182 : cnt Mo 182 ≤ 4*182 - 1 := by decide +kernel
theorem c182 : allc 183 := step c181 (Or.inl g182)
theorem g183 : cnt Mo 183 ≤ 4*183 - 1 := by decide +kernel
theorem c183 : allc 184 := step c182 (Or.inl g183)
theorem g184 : cnt Mo 184 ≤ 4*184 - 1 := by decide +kernel
theorem c184 : allc 185 := step c183 (Or.inl g184)
theorem g185 : cnt Mo 185 ≤ 4*185 - 1 := by decide +kernel
theorem c185 : allc 186 := step c184 (Or.inl g185)
theorem g186 : cnt M2 186 ≤ 4*186 - 1 := by decide +kernel
theorem c186 : allc 187 := step c185 (Or.inr ⟨by norm_num, g186⟩)
theorem g187 : cnt Mo 187 ≤ 4*187 - 1 := by decide +kernel
theorem c187 : allc 188 := step c186 (Or.inl g187)
theorem g188 : cnt Mo 188 ≤ 4*188 - 1 := by decide +kernel
theorem c188 : allc 189 := step c187 (Or.inl g188)
theorem g189 : cnt Mo 189 ≤ 4*189 - 1 := by decide +kernel
theorem c189 : allc 190 := step c188 (Or.inl g189)
theorem g190 : cnt Mo 190 ≤ 4*190 - 1 := by decide +kernel
theorem c190 : allc 191 := step c189 (Or.inl g190)
theorem g191 : cnt Mo 191 ≤ 4*191 - 1 := by decide +kernel
theorem c191 : allc 192 := step c190 (Or.inl g191)
theorem g192 : cnt M2 192 ≤ 4*192 - 1 := by decide +kernel
theorem c192 : allc 193 := step c191 (Or.inr ⟨by norm_num, g192⟩)
theorem g193 : cnt Mo 193 ≤ 4*193 - 1 := by decide +kernel
theorem c193 : allc 194 := step c192 (Or.inl g193)
theorem g194 : cnt Mo 194 ≤ 4*194 - 1 := by decide +kernel
theorem c194 : allc 195 := step c193 (Or.inl g194)
theorem g195 : cnt Mo 195 ≤ 4*195 - 1 := by decide +kernel
theorem c195 : allc 196 := step c194 (Or.inl g195)
theorem g196 : cnt Mo 196 ≤ 4*196 - 1 := by decide +kernel
theorem c196 : allc 197 := step c195 (Or.inl g196)
theorem g197 : cnt Mo 197 ≤ 4*197 - 1 := by decide +kernel
theorem c197 : allc 198 := step c196 (Or.inl g197)
theorem g198 : cnt M2 198 ≤ 4*198 - 1 := by decide +kernel
theorem c198 : allc 199 := step c197 (Or.inr ⟨by norm_num, g198⟩)
theorem g199 : cnt Mo 199 ≤ 4*199 - 1 := by decide +kernel
theorem c199 : allc 200 := step c198 (Or.inl g199)
theorem g200 : cnt Mo 200 ≤ 4*200 - 1 := by decide +kernel
theorem c200 : allc 201 := step c199 (Or.inl g200)
theorem g201 : cnt Mo 201 ≤ 4*201 - 1 := by decide +kernel
theorem c201 : allc 202 := step c200 (Or.inl g201)
theorem g202 : cnt Mo 202 ≤ 4*202 - 1 := by decide +kernel
theorem c202 : allc 203 := step c201 (Or.inl g202)
theorem g203 : cnt Mo 203 ≤ 4*203 - 1 := by decide +kernel
theorem c203 : allc 204 := step c202 (Or.inl g203)
theorem g204 : cnt M2 204 ≤ 4*204 - 1 := by decide +kernel
theorem c204 : allc 205 := step c203 (Or.inr ⟨by norm_num, g204⟩)
theorem g205 : cnt Mo 205 ≤ 4*205 - 1 := by decide +kernel
theorem c205 : allc 206 := step c204 (Or.inl g205)
theorem g206 : cnt Mo 206 ≤ 4*206 - 1 := by decide +kernel
theorem c206 : allc 207 := step c205 (Or.inl g206)
theorem g207 : cnt Mo 207 ≤ 4*207 - 1 := by decide +kernel
theorem c207 : allc 208 := step c206 (Or.inl g207)
theorem g208 : cnt Mo 208 ≤ 4*208 - 1 := by decide +kernel
theorem c208 : allc 209 := step c207 (Or.inl g208)
theorem g209 : cnt Mo 209 ≤ 4*209 - 1 := by decide +kernel
theorem c209 : allc 210 := step c208 (Or.inl g209)
theorem g210 : cnt M2 210 ≤ 4*210 - 1 := by decide +kernel
theorem c210 : allc 211 := step c209 (Or.inr ⟨by norm_num, g210⟩)
theorem g211 : cnt Mo 211 ≤ 4*211 - 1 := by decide +kernel
theorem c211 : allc 212 := step c210 (Or.inl g211)
theorem g212 : cnt Mo 212 ≤ 4*212 - 1 := by decide +kernel
theorem c212 : allc 213 := step c211 (Or.inl g212)
theorem g213 : cnt Mo 213 ≤ 4*213 - 1 := by decide +kernel
theorem c213 : allc 214 := step c212 (Or.inl g213)
theorem g214 : cnt Mo 214 ≤ 4*214 - 1 := by decide +kernel
theorem c214 : allc 215 := step c213 (Or.inl g214)
theorem g215 : cnt Mo 215 ≤ 4*215 - 1 := by decide +kernel
theorem c215 : allc 216 := step c214 (Or.inl g215)
theorem g216 : cnt M2 216 ≤ 4*216 - 1 := by decide +kernel
theorem c216 : allc 217 := step c215 (Or.inr ⟨by norm_num, g216⟩)
theorem g217 : cnt Mo 217 ≤ 4*217 - 1 := by decide +kernel
theorem c217 : allc 218 := step c216 (Or.inl g217)
theorem g218 : cnt Mo 218 ≤ 4*218 - 1 := by decide +kernel
theorem c218 : allc 219 := step c217 (Or.inl g218)
theorem g219 : cnt Mo 219 ≤ 4*219 - 1 := by decide +kernel
theorem c219 : allc 220 := step c218 (Or.inl g219)
theorem g220 : cnt Mo 220 ≤ 4*220 - 1 := by decide +kernel
theorem c220 : allc 221 := step c219 (Or.inl g220)
theorem g221 : cnt Mo 221 ≤ 4*221 - 1 := by decide +kernel
theorem c221 : allc 222 := step c220 (Or.inl g221)
theorem g222 : cnt M2 222 ≤ 4*222 - 1 := by decide +kernel
theorem c222 : allc 223 := step c221 (Or.inr ⟨by norm_num, g222⟩)
theorem g223 : cnt Mo 223 ≤ 4*223 - 1 := by decide +kernel
theorem c223 : allc 224 := step c222 (Or.inl g223)
theorem g224 : cnt Mo 224 ≤ 4*224 - 1 := by decide +kernel
theorem c224 : allc 225 := step c223 (Or.inl g224)
theorem g225 : cnt Mo 225 ≤ 4*225 - 1 := by decide +kernel
theorem c225 : allc 226 := step c224 (Or.inl g225)
theorem g226 : cnt Mo 226 ≤ 4*226 - 1 := by decide +kernel
theorem c226 : allc 227 := step c225 (Or.inl g226)
theorem g227 : cnt Mo 227 ≤ 4*227 - 1 := by decide +kernel
theorem c227 : allc 228 := step c226 (Or.inl g227)
theorem g228 : cnt M2 228 ≤ 4*228 - 1 := by decide +kernel
theorem c228 : allc 229 := step c227 (Or.inr ⟨by norm_num, g228⟩)
theorem g229 : cnt Mo 229 ≤ 4*229 - 1 := by decide +kernel
theorem c229 : allc 230 := step c228 (Or.inl g229)
theorem g230 : cnt Mo 230 ≤ 4*230 - 1 := by decide +kernel
theorem c230 : allc 231 := step c229 (Or.inl g230)
theorem g231 : cnt Mo 231 ≤ 4*231 - 1 := by decide +kernel
theorem c231 : allc 232 := step c230 (Or.inl g231)
theorem g232 : cnt Mo 232 ≤ 4*232 - 1 := by decide +kernel
theorem c232 : allc 233 := step c231 (Or.inl g232)
theorem g233 : cnt Mo 233 ≤ 4*233 - 1 := by decide +kernel
theorem c233 : allc 234 := step c232 (Or.inl g233)
theorem g234 : cnt M2 234 ≤ 4*234 - 1 := by decide +kernel
theorem c234 : allc 235 := step c233 (Or.inr ⟨by norm_num, g234⟩)
theorem g235 : cnt Mo 235 ≤ 4*235 - 1 := by decide +kernel
theorem c235 : allc 236 := step c234 (Or.inl g235)
theorem g236 : cnt Mo 236 ≤ 4*236 - 1 := by decide +kernel
theorem c236 : allc 237 := step c235 (Or.inl g236)
theorem g237 : cnt Mo 237 ≤ 4*237 - 1 := by decide +kernel
theorem c237 : allc 238 := step c236 (Or.inl g237)
theorem g238 : cnt Mo 238 ≤ 4*238 - 1 := by decide +kernel
theorem c238 : allc 239 := step c237 (Or.inl g238)
theorem g239 : cnt Mo 239 ≤ 4*239 - 1 := by decide +kernel
theorem c239 : allc 240 := step c238 (Or.inl g239)
theorem g240 : cnt M2 240 ≤ 4*240 - 1 := by decide +kernel
theorem c240 : allc 241 := step c239 (Or.inr ⟨by norm_num, g240⟩)
theorem g241 : cnt Mo 241 ≤ 4*241 - 1 := by decide +kernel
theorem c241 : allc 242 := step c240 (Or.inl g241)
theorem g242 : cnt Mo 242 ≤ 4*242 - 1 := by decide +kernel
theorem c242 : allc 243 := step c241 (Or.inl g242)
theorem g243 : cnt Mo 243 ≤ 4*243 - 1 := by decide +kernel
theorem c243 : allc 244 := step c242 (Or.inl g243)
theorem g244 : cnt Mo 244 ≤ 4*244 - 1 := by decide +kernel
theorem c244 : allc 245 := step c243 (Or.inl g244)
theorem g245 : cnt Mo 245 ≤ 4*245 - 1 := by decide +kernel
theorem c245 : allc 246 := step c244 (Or.inl g245)
theorem g246 : cnt M2 246 ≤ 4*246 - 1 := by decide +kernel
theorem c246 : allc 247 := step c245 (Or.inr ⟨by norm_num, g246⟩)
theorem g247 : cnt Mo 247 ≤ 4*247 - 1 := by decide +kernel
theorem c247 : allc 248 := step c246 (Or.inl g247)
theorem g248 : cnt Mo 248 ≤ 4*248 - 1 := by decide +kernel
theorem c248 : allc 249 := step c247 (Or.inl g248)
theorem g249 : cnt Mo 249 ≤ 4*249 - 1 := by decide +kernel
theorem c249 : allc 250 := step c248 (Or.inl g249)
theorem g250 : cnt Mo 250 ≤ 4*250 - 1 := by decide +kernel
theorem c250 : allc 251 := step c249 (Or.inl g250)
theorem g251 : cnt Mo 251 ≤ 4*251 - 1 := by decide +kernel
theorem c251 : allc 252 := step c250 (Or.inl g251)
theorem g252 : cnt M2 252 ≤ 4*252 - 1 := by decide +kernel
theorem c252 : allc 253 := step c251 (Or.inr ⟨by norm_num, g252⟩)
theorem g253 : cnt Mo 253 ≤ 4*253 - 1 := by decide +kernel
theorem c253 : allc 254 := step c252 (Or.inl g253)
theorem g254 : cnt Mo 254 ≤ 4*254 - 1 := by decide +kernel
theorem c254 : allc 255 := step c253 (Or.inl g254)
theorem g255 : cnt Mo 255 ≤ 4*255 - 1 := by decide +kernel
theorem c255 : allc 256 := step c254 (Or.inl g255)
theorem g256 : cnt Mo 256 ≤ 4*256 - 1 := by decide +kernel
theorem c256 : allc 257 := step c255 (Or.inl g256)
theorem g257 : cnt Mo 257 ≤ 4*257 - 1 := by decide +kernel
theorem c257 : allc 258 := step c256 (Or.inl g257)
theorem g258 : cnt M2 258 ≤ 4*258 - 1 := by decide +kernel
theorem c258 : allc 259 := step c257 (Or.inr ⟨by norm_num, g258⟩)
theorem g259 : cnt Mo 259 ≤ 4*259 - 1 := by decide +kernel
theorem c259 : allc 260 := step c258 (Or.inl g259)
theorem g260 : cnt Mo 260 ≤ 4*260 - 1 := by decide +kernel
theorem c260 : allc 261 := step c259 (Or.inl g260)
theorem g261 : cnt Mo 261 ≤ 4*261 - 1 := by decide +kernel
theorem c261 : allc 262 := step c260 (Or.inl g261)
theorem g262 : cnt Mo 262 ≤ 4*262 - 1 := by decide +kernel
theorem c262 : allc 263 := step c261 (Or.inl g262)
theorem g263 : cnt Mo 263 ≤ 4*263 - 1 := by decide +kernel
theorem c263 : allc 264 := step c262 (Or.inl g263)
theorem g264 : cnt M2 264 ≤ 4*264 - 1 := by decide +kernel
theorem c264 : allc 265 := step c263 (Or.inr ⟨by norm_num, g264⟩)
theorem g265 : cnt Mo 265 ≤ 4*265 - 1 := by decide +kernel
theorem c265 : allc 266 := step c264 (Or.inl g265)
theorem g266 : cnt Mo 266 ≤ 4*266 - 1 := by decide +kernel
theorem c266 : allc 267 := step c265 (Or.inl g266)
theorem g267 : cnt Mo 267 ≤ 4*267 - 1 := by decide +kernel
theorem c267 : allc 268 := step c266 (Or.inl g267)
theorem g268 : cnt Mo 268 ≤ 4*268 - 1 := by decide +kernel
theorem c268 : allc 269 := step c267 (Or.inl g268)
theorem g269 : cnt Mo 269 ≤ 4*269 - 1 := by decide +kernel
theorem c269 : allc 270 := step c268 (Or.inl g269)
theorem g270 : cnt M2 270 ≤ 4*270 - 1 := by decide +kernel
theorem c270 : allc 271 := step c269 (Or.inr ⟨by norm_num, g270⟩)
theorem g271 : cnt Mo 271 ≤ 4*271 - 1 := by decide +kernel
theorem c271 : allc 272 := step c270 (Or.inl g271)
theorem g272 : cnt Mo 272 ≤ 4*272 - 1 := by decide +kernel
theorem c272 : allc 273 := step c271 (Or.inl g272)
theorem g273 : cnt Mo 273 ≤ 4*273 - 1 := by decide +kernel
theorem c273 : allc 274 := step c272 (Or.inl g273)
theorem g274 : cnt Mo 274 ≤ 4*274 - 1 := by decide +kernel
theorem c274 : allc 275 := step c273 (Or.inl g274)
theorem g275 : cnt Mo 275 ≤ 4*275 - 1 := by decide +kernel
theorem c275 : allc 276 := step c274 (Or.inl g275)
theorem g276 : cnt M2 276 ≤ 4*276 - 1 := by decide +kernel
theorem c276 : allc 277 := step c275 (Or.inr ⟨by norm_num, g276⟩)
theorem g277 : cnt Mo 277 ≤ 4*277 - 1 := by decide +kernel
theorem c277 : allc 278 := step c276 (Or.inl g277)
theorem g278 : cnt Mo 278 ≤ 4*278 - 1 := by decide +kernel
theorem c278 : allc 279 := step c277 (Or.inl g278)
theorem g279 : cnt Mo 279 ≤ 4*279 - 1 := by decide +kernel
theorem c279 : allc 280 := step c278 (Or.inl g279)
theorem g280 : cnt Mo 280 ≤ 4*280 - 1 := by decide +kernel
theorem c280 : allc 281 := step c279 (Or.inl g280)
theorem g281 : cnt Mo 281 ≤ 4*281 - 1 := by decide +kernel
theorem c281 : allc 282 := step c280 (Or.inl g281)
theorem g282 : cnt M2 282 ≤ 4*282 - 1 := by decide +kernel
theorem c282 : allc 283 := step c281 (Or.inr ⟨by norm_num, g282⟩)
theorem g283 : cnt Mo 283 ≤ 4*283 - 1 := by decide +kernel
theorem c283 : allc 284 := step c282 (Or.inl g283)
theorem g284 : cnt Mo 284 ≤ 4*284 - 1 := by decide +kernel
theorem c284 : allc 285 := step c283 (Or.inl g284)
theorem g285 : cnt Mo 285 ≤ 4*285 - 1 := by decide +kernel
theorem c285 : allc 286 := step c284 (Or.inl g285)
theorem g286 : cnt Mo 286 ≤ 4*286 - 1 := by decide +kernel
theorem c286 : allc 287 := step c285 (Or.inl g286)
theorem g287 : cnt Mo 287 ≤ 4*287 - 1 := by decide +kernel
theorem c287 : allc 288 := step c286 (Or.inl g287)
theorem g288 : cnt M2 288 ≤ 4*288 - 1 := by decide +kernel
theorem c288 : allc 289 := step c287 (Or.inr ⟨by norm_num, g288⟩)
theorem g289 : cnt Mo 289 ≤ 4*289 - 1 := by decide +kernel
theorem c289 : allc 290 := step c288 (Or.inl g289)
theorem g290 : cnt Mo 290 ≤ 4*290 - 1 := by decide +kernel
theorem c290 : allc 291 := step c289 (Or.inl g290)
theorem g291 : cnt Mo 291 ≤ 4*291 - 1 := by decide +kernel
theorem c291 : allc 292 := step c290 (Or.inl g291)
theorem g292 : cnt Mo 292 ≤ 4*292 - 1 := by decide +kernel
theorem c292 : allc 293 := step c291 (Or.inl g292)
theorem g293 : cnt Mo 293 ≤ 4*293 - 1 := by decide +kernel
theorem c293 : allc 294 := step c292 (Or.inl g293)
theorem g294 : cnt M2 294 ≤ 4*294 - 1 := by decide +kernel
theorem c294 : allc 295 := step c293 (Or.inr ⟨by norm_num, g294⟩)
theorem g295 : cnt Mo 295 ≤ 4*295 - 1 := by decide +kernel
theorem c295 : allc 296 := step c294 (Or.inl g295)
theorem g296 : cnt Mo 296 ≤ 4*296 - 1 := by decide +kernel
theorem c296 : allc 297 := step c295 (Or.inl g296)
theorem g297 : cnt Mo 297 ≤ 4*297 - 1 := by decide +kernel
theorem c297 : allc 298 := step c296 (Or.inl g297)
theorem g298 : cnt Mo 298 ≤ 4*298 - 1 := by decide +kernel
theorem c298 : allc 299 := step c297 (Or.inl g298)
theorem g299 : cnt Mo 299 ≤ 4*299 - 1 := by decide +kernel
theorem c299 : allc 300 := step c298 (Or.inl g299)
theorem g300 : cnt M2 300 ≤ 4*300 - 1 := by decide +kernel
theorem c300 : allc 301 := step c299 (Or.inr ⟨by norm_num, g300⟩)
theorem g301 : cnt Mo 301 ≤ 4*301 - 1 := by decide +kernel
theorem c301 : allc 302 := step c300 (Or.inl g301)
theorem g302 : cnt Mo 302 ≤ 4*302 - 1 := by decide +kernel
theorem c302 : allc 303 := step c301 (Or.inl g302)
theorem g303 : cnt Mo 303 ≤ 4*303 - 1 := by decide +kernel
theorem c303 : allc 304 := step c302 (Or.inl g303)
theorem g304 : cnt Mo 304 ≤ 4*304 - 1 := by decide +kernel
theorem c304 : allc 305 := step c303 (Or.inl g304)
theorem g305 : cnt Mo 305 ≤ 4*305 - 1 := by decide +kernel
theorem c305 : allc 306 := step c304 (Or.inl g305)
theorem g306 : cnt M2 306 ≤ 4*306 - 1 := by decide +kernel
theorem c306 : allc 307 := step c305 (Or.inr ⟨by norm_num, g306⟩)
theorem g307 : cnt Mo 307 ≤ 4*307 - 1 := by decide +kernel
theorem c307 : allc 308 := step c306 (Or.inl g307)
theorem g308 : cnt Mo 308 ≤ 4*308 - 1 := by decide +kernel
theorem c308 : allc 309 := step c307 (Or.inl g308)
theorem g309 : cnt Mo 309 ≤ 4*309 - 1 := by decide +kernel
theorem c309 : allc 310 := step c308 (Or.inl g309)
theorem g310 : cnt Mo 310 ≤ 4*310 - 1 := by decide +kernel
theorem c310 : allc 311 := step c309 (Or.inl g310)
theorem g311 : cnt Mo 311 ≤ 4*311 - 1 := by decide +kernel
theorem c311 : allc 312 := step c310 (Or.inl g311)
theorem g312 : cnt M2 312 ≤ 4*312 - 1 := by decide +kernel
theorem c312 : allc 313 := step c311 (Or.inr ⟨by norm_num, g312⟩)
theorem g313 : cnt Mo 313 ≤ 4*313 - 1 := by decide +kernel
theorem c313 : allc 314 := step c312 (Or.inl g313)
theorem g314 : cnt Mo 314 ≤ 4*314 - 1 := by decide +kernel
theorem c314 : allc 315 := step c313 (Or.inl g314)
theorem g315 : cnt Mo 315 ≤ 4*315 - 1 := by decide +kernel
theorem c315 : allc 316 := step c314 (Or.inl g315)
theorem g316 : cnt Mo 316 ≤ 4*316 - 1 := by decide +kernel
theorem c316 : allc 317 := step c315 (Or.inl g316)
theorem g317 : cnt Mo 317 ≤ 4*317 - 1 := by decide +kernel
theorem c317 : allc 318 := step c316 (Or.inl g317)
theorem g318 : cnt M2 318 ≤ 4*318 - 1 := by decide +kernel
theorem c318 : allc 319 := step c317 (Or.inr ⟨by norm_num, g318⟩)
theorem g319 : cnt Mo 319 ≤ 4*319 - 1 := by decide +kernel
theorem c319 : allc 320 := step c318 (Or.inl g319)
theorem g320 : cnt M2 320 ≤ 4*320 - 1 := by decide +kernel
theorem c320 : allc 321 := step c319 (Or.inr ⟨by norm_num, g320⟩)
theorem g321 : cnt Mo 321 ≤ 4*321 - 1 := by decide +kernel
theorem c321 : allc 322 := step c320 (Or.inl g321)
theorem g322 : cnt Mo 322 ≤ 4*322 - 1 := by decide +kernel
theorem c322 : allc 323 := step c321 (Or.inl g322)
theorem g323 : cnt Mo 323 ≤ 4*323 - 1 := by decide +kernel
theorem c323 : allc 324 := step c322 (Or.inl g323)
theorem g324 : cnt M2 324 ≤ 4*324 - 1 := by decide +kernel
theorem c324 : allc 325 := step c323 (Or.inr ⟨by norm_num, g324⟩)
theorem g325 : cnt Mo 325 ≤ 4*325 - 1 := by decide +kernel
theorem c325 : allc 326 := step c324 (Or.inl g325)
theorem g326 : cnt Mo 326 ≤ 4*326 - 1 := by decide +kernel
theorem c326 : allc 327 := step c325 (Or.inl g326)
theorem g327 : cnt Mo 327 ≤ 4*327 - 1 := by decide +kernel
theorem c327 : allc 328 := step c326 (Or.inl g327)
theorem g328 : cnt Mo 328 ≤ 4*328 - 1 := by decide +kernel
theorem c328 : allc 329 := step c327 (Or.inl g328)
theorem g329 : cnt Mo 329 ≤ 4*329 - 1 := by decide +kernel
theorem c329 : allc 330 := step c328 (Or.inl g329)
theorem g330 : cnt M2 330 ≤ 4*330 - 1 := by decide +kernel
theorem c330 : allc 331 := step c329 (Or.inr ⟨by norm_num, g330⟩)
theorem g331 : cnt Mo 331 ≤ 4*331 - 1 := by decide +kernel
theorem c331 : allc 332 := step c330 (Or.inl g331)
theorem g332 : cnt Mo 332 ≤ 4*332 - 1 := by decide +kernel
theorem c332 : allc 333 := step c331 (Or.inl g332)
theorem g333 : cnt Mo 333 ≤ 4*333 - 1 := by decide +kernel
theorem c333 : allc 334 := step c332 (Or.inl g333)
theorem g334 : cnt Mo 334 ≤ 4*334 - 1 := by decide +kernel
theorem c334 : allc 335 := step c333 (Or.inl g334)
theorem g335 : cnt Mo 335 ≤ 4*335 - 1 := by decide +kernel
theorem c335 : allc 336 := step c334 (Or.inl g335)
theorem g336 : cnt M2 336 ≤ 4*336 - 1 := by decide +kernel
theorem c336 : allc 337 := step c335 (Or.inr ⟨by norm_num, g336⟩)
theorem g337 : cnt Mo 337 ≤ 4*337 - 1 := by decide +kernel
theorem c337 : allc 338 := step c336 (Or.inl g337)
theorem g338 : cnt Mo 338 ≤ 4*338 - 1 := by decide +kernel
theorem c338 : allc 339 := step c337 (Or.inl g338)
theorem g339 : cnt Mo 339 ≤ 4*339 - 1 := by decide +kernel
theorem c339 : allc 340 := step c338 (Or.inl g339)
theorem g340 : cnt Mo 340 ≤ 4*340 - 1 := by decide +kernel
theorem c340 : allc 341 := step c339 (Or.inl g340)
theorem g341 : cnt Mo 341 ≤ 4*341 - 1 := by decide +kernel
theorem c341 : allc 342 := step c340 (Or.inl g341)
theorem g342 : cnt M2 342 ≤ 4*342 - 1 := by decide +kernel
theorem c342 : allc 343 := step c341 (Or.inr ⟨by norm_num, g342⟩)
theorem g343 : cnt Mo 343 ≤ 4*343 - 1 := by decide +kernel
theorem c343 : allc 344 := step c342 (Or.inl g343)
theorem g344 : cnt Mo 344 ≤ 4*344 - 1 := by decide +kernel
theorem c344 : allc 345 := step c343 (Or.inl g344)
theorem g345 : cnt Mo 345 ≤ 4*345 - 1 := by decide +kernel
theorem c345 : allc 346 := step c344 (Or.inl g345)
theorem g346 : cnt Mo 346 ≤ 4*346 - 1 := by decide +kernel
theorem c346 : allc 347 := step c345 (Or.inl g346)
theorem g347 : cnt Mo 347 ≤ 4*347 - 1 := by decide +kernel
theorem c347 : allc 348 := step c346 (Or.inl g347)
theorem g348 : cnt M2 348 ≤ 4*348 - 1 := by decide +kernel
theorem c348 : allc 349 := step c347 (Or.inr ⟨by norm_num, g348⟩)
theorem g349 : cnt Mo 349 ≤ 4*349 - 1 := by decide +kernel
theorem c349 : allc 350 := step c348 (Or.inl g349)
theorem g350 : cnt Mo 350 ≤ 4*350 - 1 := by decide +kernel
theorem c350 : allc 351 := step c349 (Or.inl g350)
theorem g351 : cnt Mo 351 ≤ 4*351 - 1 := by decide +kernel
theorem c351 : allc 352 := step c350 (Or.inl g351)
theorem g352 : cnt Mo 352 ≤ 4*352 - 1 := by decide +kernel
theorem c352 : allc 353 := step c351 (Or.inl g352)
theorem g353 : cnt Mo 353 ≤ 4*353 - 1 := by decide +kernel
theorem c353 : allc 354 := step c352 (Or.inl g353)
theorem g354 : cnt M2 354 ≤ 4*354 - 1 := by decide +kernel
theorem c354 : allc 355 := step c353 (Or.inr ⟨by norm_num, g354⟩)
theorem g355 : cnt Mo 355 ≤ 4*355 - 1 := by decide +kernel
theorem c355 : allc 356 := step c354 (Or.inl g355)
theorem g356 : cnt Mo 356 ≤ 4*356 - 1 := by decide +kernel
theorem c356 : allc 357 := step c355 (Or.inl g356)
theorem g357 : cnt Mo 357 ≤ 4*357 - 1 := by decide +kernel
theorem c357 : allc 358 := step c356 (Or.inl g357)
theorem g358 : cnt Mo 358 ≤ 4*358 - 1 := by decide +kernel
theorem c358 : allc 359 := step c357 (Or.inl g358)
theorem g359 : cnt Mo 359 ≤ 4*359 - 1 := by decide +kernel
theorem c359 : allc 360 := step c358 (Or.inl g359)
theorem g360 : cnt M2 360 ≤ 4*360 - 1 := by decide +kernel
theorem c360 : allc 361 := step c359 (Or.inr ⟨by norm_num, g360⟩)
theorem g361 : cnt Mo 361 ≤ 4*361 - 1 := by decide +kernel
theorem c361 : allc 362 := step c360 (Or.inl g361)
theorem g362 : cnt Mo 362 ≤ 4*362 - 1 := by decide +kernel
theorem c362 : allc 363 := step c361 (Or.inl g362)
theorem g363 : cnt Mo 363 ≤ 4*363 - 1 := by decide +kernel
theorem c363 : allc 364 := step c362 (Or.inl g363)
theorem g364 : cnt Mo 364 ≤ 4*364 - 1 := by decide +kernel
theorem c364 : allc 365 := step c363 (Or.inl g364)
theorem g365 : cnt Mo 365 ≤ 4*365 - 1 := by decide +kernel
theorem c365 : allc 366 := step c364 (Or.inl g365)
theorem g366 : cnt M2 366 ≤ 4*366 - 1 := by decide +kernel
theorem c366 : allc 367 := step c365 (Or.inr ⟨by norm_num, g366⟩)
theorem g367 : cnt Mo 367 ≤ 4*367 - 1 := by decide +kernel
theorem c367 : allc 368 := step c366 (Or.inl g367)
theorem g368 : cnt Mo 368 ≤ 4*368 - 1 := by decide +kernel
theorem c368 : allc 369 := step c367 (Or.inl g368)
theorem g369 : cnt Mo 369 ≤ 4*369 - 1 := by decide +kernel
theorem c369 : allc 370 := step c368 (Or.inl g369)
theorem g370 : cnt Mo 370 ≤ 4*370 - 1 := by decide +kernel
theorem c370 : allc 371 := step c369 (Or.inl g370)
theorem g371 : cnt Mo 371 ≤ 4*371 - 1 := by decide +kernel
theorem c371 : allc 372 := step c370 (Or.inl g371)
theorem g372 : cnt M2 372 ≤ 4*372 - 1 := by decide +kernel
theorem c372 : allc 373 := step c371 (Or.inr ⟨by norm_num, g372⟩)
theorem g373 : cnt Mo 373 ≤ 4*373 - 1 := by decide +kernel
theorem c373 : allc 374 := step c372 (Or.inl g373)
theorem g374 : cnt Mo 374 ≤ 4*374 - 1 := by decide +kernel
theorem c374 : allc 375 := step c373 (Or.inl g374)
theorem g375 : cnt Mo 375 ≤ 4*375 - 1 := by decide +kernel
theorem c375 : allc 376 := step c374 (Or.inl g375)
theorem g376 : cnt Mo 376 ≤ 4*376 - 1 := by decide +kernel
theorem c376 : allc 377 := step c375 (Or.inl g376)
theorem g377 : cnt Mo 377 ≤ 4*377 - 1 := by decide +kernel
theorem c377 : allc 378 := step c376 (Or.inl g377)
theorem g378 : cnt M2 378 ≤ 4*378 - 1 := by decide +kernel
theorem c378 : allc 379 := step c377 (Or.inr ⟨by norm_num, g378⟩)
theorem g379 : cnt Mo 379 ≤ 4*379 - 1 := by decide +kernel
theorem c379 : allc 380 := step c378 (Or.inl g379)
theorem g380 : cnt Mo 380 ≤ 4*380 - 1 := by decide +kernel
theorem c380 : allc 381 := step c379 (Or.inl g380)
theorem g381 : cnt Mo 381 ≤ 4*381 - 1 := by decide +kernel
theorem c381 : allc 382 := step c380 (Or.inl g381)
theorem g382 : cnt Mo 382 ≤ 4*382 - 1 := by decide +kernel
theorem c382 : allc 383 := step c381 (Or.inl g382)
theorem g383 : cnt Mo 383 ≤ 4*383 - 1 := by decide +kernel
theorem c383 : allc 384 := step c382 (Or.inl g383)
theorem g384 : cnt M2 384 ≤ 4*384 - 1 := by decide +kernel
theorem c384 : allc 385 := step c383 (Or.inr ⟨by norm_num, g384⟩)
theorem g385 : cnt Mo 385 ≤ 4*385 - 1 := by decide +kernel
theorem c385 : allc 386 := step c384 (Or.inl g385)
theorem g386 : cnt Mo 386 ≤ 4*386 - 1 := by decide +kernel
theorem c386 : allc 387 := step c385 (Or.inl g386)
theorem g387 : cnt Mo 387 ≤ 4*387 - 1 := by decide +kernel
theorem c387 : allc 388 := step c386 (Or.inl g387)
theorem g388 : cnt Mo 388 ≤ 4*388 - 1 := by decide +kernel
theorem c388 : allc 389 := step c387 (Or.inl g388)
theorem g389 : cnt Mo 389 ≤ 4*389 - 1 := by decide +kernel
theorem c389 : allc 390 := step c388 (Or.inl g389)
theorem g390 : cnt M2 390 ≤ 4*390 - 1 := by decide +kernel
theorem c390 : allc 391 := step c389 (Or.inr ⟨by norm_num, g390⟩)
theorem g391 : cnt Mo 391 ≤ 4*391 - 1 := by decide +kernel
theorem c391 : allc 392 := step c390 (Or.inl g391)
theorem g392 : cnt Mo 392 ≤ 4*392 - 1 := by decide +kernel
theorem c392 : allc 393 := step c391 (Or.inl g392)
theorem g393 : cnt Mo 393 ≤ 4*393 - 1 := by decide +kernel
theorem c393 : allc 394 := step c392 (Or.inl g393)
theorem g394 : cnt Mo 394 ≤ 4*394 - 1 := by decide +kernel
theorem c394 : allc 395 := step c393 (Or.inl g394)
theorem g395 : cnt Mo 395 ≤ 4*395 - 1 := by decide +kernel
theorem c395 : allc 396 := step c394 (Or.inl g395)
theorem g396 : cnt M2 396 ≤ 4*396 - 1 := by decide +kernel
theorem c396 : allc 397 := step c395 (Or.inr ⟨by norm_num, g396⟩)
theorem g397 : cnt Mo 397 ≤ 4*397 - 1 := by decide +kernel
theorem c397 : allc 398 := step c396 (Or.inl g397)
theorem g398 : cnt Mo 398 ≤ 4*398 - 1 := by decide +kernel
theorem c398 : allc 399 := step c397 (Or.inl g398)
theorem g399 : cnt Mo 399 ≤ 4*399 - 1 := by decide +kernel
theorem c399 : allc 400 := step c398 (Or.inl g399)
theorem g400 : cnt Mo 400 ≤ 4*400 - 1 := by decide +kernel
theorem c400 : allc 401 := step c399 (Or.inl g400)
theorem g401 : cnt Mo 401 ≤ 4*401 - 1 := by decide +kernel
theorem c401 : allc 402 := step c400 (Or.inl g401)
theorem g402 : cnt M2 402 ≤ 4*402 - 1 := by decide +kernel
theorem c402 : allc 403 := step c401 (Or.inr ⟨by norm_num, g402⟩)
theorem g403 : cnt Mo 403 ≤ 4*403 - 1 := by decide +kernel
theorem c403 : allc 404 := step c402 (Or.inl g403)
theorem g404 : cnt Mo 404 ≤ 4*404 - 1 := by decide +kernel
theorem c404 : allc 405 := step c403 (Or.inl g404)
theorem g405 : cnt Mo 405 ≤ 4*405 - 1 := by decide +kernel
theorem c405 : allc 406 := step c404 (Or.inl g405)
theorem g406 : cnt Mo 406 ≤ 4*406 - 1 := by decide +kernel
theorem c406 : allc 407 := step c405 (Or.inl g406)
theorem g407 : cnt Mo 407 ≤ 4*407 - 1 := by decide +kernel
theorem c407 : allc 408 := step c406 (Or.inl g407)
theorem g408 : cnt M2 408 ≤ 4*408 - 1 := by decide +kernel
theorem c408 : allc 409 := step c407 (Or.inr ⟨by norm_num, g408⟩)
theorem g409 : cnt Mo 409 ≤ 4*409 - 1 := by decide +kernel
theorem c409 : allc 410 := step c408 (Or.inl g409)
theorem g410 : cnt Mo 410 ≤ 4*410 - 1 := by decide +kernel
theorem c410 : allc 411 := step c409 (Or.inl g410)
theorem g411 : cnt Mo 411 ≤ 4*411 - 1 := by decide +kernel
theorem c411 : allc 412 := step c410 (Or.inl g411)
theorem g412 : cnt Mo 412 ≤ 4*412 - 1 := by decide +kernel
theorem c412 : allc 413 := step c411 (Or.inl g412)
theorem g413 : cnt Mo 413 ≤ 4*413 - 1 := by decide +kernel
theorem c413 : allc 414 := step c412 (Or.inl g413)
theorem g414 : cnt M2 414 ≤ 4*414 - 1 := by decide +kernel
theorem c414 : allc 415 := step c413 (Or.inr ⟨by norm_num, g414⟩)
theorem g415 : cnt Mo 415 ≤ 4*415 - 1 := by decide +kernel
theorem c415 : allc 416 := step c414 (Or.inl g415)
theorem g416 : cnt Mo 416 ≤ 4*416 - 1 := by decide +kernel
theorem c416 : allc 417 := step c415 (Or.inl g416)
theorem g417 : cnt Mo 417 ≤ 4*417 - 1 := by decide +kernel
theorem c417 : allc 418 := step c416 (Or.inl g417)
theorem g418 : cnt Mo 418 ≤ 4*418 - 1 := by decide +kernel
theorem c418 : allc 419 := step c417 (Or.inl g418)
theorem g419 : cnt Mo 419 ≤ 4*419 - 1 := by decide +kernel
theorem c419 : allc 420 := step c418 (Or.inl g419)
theorem g420 : cnt M2 420 ≤ 4*420 - 1 := by decide +kernel
theorem c420 : allc 421 := step c419 (Or.inr ⟨by norm_num, g420⟩)
theorem g421 : cnt Mo 421 ≤ 4*421 - 1 := by decide +kernel
theorem c421 : allc 422 := step c420 (Or.inl g421)
theorem g422 : cnt Mo 422 ≤ 4*422 - 1 := by decide +kernel
theorem c422 : allc 423 := step c421 (Or.inl g422)
theorem g423 : cnt Mo 423 ≤ 4*423 - 1 := by decide +kernel
theorem c423 : allc 424 := step c422 (Or.inl g423)
theorem g424 : cnt Mo 424 ≤ 4*424 - 1 := by decide +kernel
theorem c424 : allc 425 := step c423 (Or.inl g424)
theorem g425 : cnt Mo 425 ≤ 4*425 - 1 := by decide +kernel
theorem c425 : allc 426 := step c424 (Or.inl g425)
theorem g426 : cnt M2 426 ≤ 4*426 - 1 := by decide +kernel
theorem c426 : allc 427 := step c425 (Or.inr ⟨by norm_num, g426⟩)
theorem g427 : cnt Mo 427 ≤ 4*427 - 1 := by decide +kernel
theorem c427 : allc 428 := step c426 (Or.inl g427)
theorem g428 : cnt Mo 428 ≤ 4*428 - 1 := by decide +kernel
theorem c428 : allc 429 := step c427 (Or.inl g428)
theorem g429 : cnt Mo 429 ≤ 4*429 - 1 := by decide +kernel
theorem c429 : allc 430 := step c428 (Or.inl g429)
theorem g430 : cnt Mo 430 ≤ 4*430 - 1 := by decide +kernel
theorem c430 : allc 431 := step c429 (Or.inl g430)
theorem g431 : cnt Mo 431 ≤ 4*431 - 1 := by decide +kernel
theorem c431 : allc 432 := step c430 (Or.inl g431)
theorem g432 : cnt M2 432 ≤ 4*432 - 1 := by decide +kernel
theorem c432 : allc 433 := step c431 (Or.inr ⟨by norm_num, g432⟩)
theorem g433 : cnt Mo 433 ≤ 4*433 - 1 := by decide +kernel
theorem c433 : allc 434 := step c432 (Or.inl g433)
theorem g434 : cnt Mo 434 ≤ 4*434 - 1 := by decide +kernel
theorem c434 : allc 435 := step c433 (Or.inl g434)
theorem g435 : cnt Mo 435 ≤ 4*435 - 1 := by decide +kernel
theorem c435 : allc 436 := step c434 (Or.inl g435)
theorem g436 : cnt Mo 436 ≤ 4*436 - 1 := by decide +kernel
theorem c436 : allc 437 := step c435 (Or.inl g436)
theorem g437 : cnt Mo 437 ≤ 4*437 - 1 := by decide +kernel
theorem c437 : allc 438 := step c436 (Or.inl g437)
theorem g438 : cnt M2 438 ≤ 4*438 - 1 := by decide +kernel
theorem c438 : allc 439 := step c437 (Or.inr ⟨by norm_num, g438⟩)
theorem g439 : cnt Mo 439 ≤ 4*439 - 1 := by decide +kernel
theorem c439 : allc 440 := step c438 (Or.inl g439)
theorem g440 : cnt Mo 440 ≤ 4*440 - 1 := by decide +kernel
theorem c440 : allc 441 := step c439 (Or.inl g440)
theorem g441 : cnt Mo 441 ≤ 4*441 - 1 := by decide +kernel
theorem c441 : allc 442 := step c440 (Or.inl g441)
theorem g442 : cnt Mo 442 ≤ 4*442 - 1 := by decide +kernel
theorem c442 : allc 443 := step c441 (Or.inl g442)
theorem g443 : cnt Mo 443 ≤ 4*443 - 1 := by decide +kernel
theorem c443 : allc 444 := step c442 (Or.inl g443)
theorem g444 : cnt M2 444 ≤ 4*444 - 1 := by decide +kernel
theorem c444 : allc 445 := step c443 (Or.inr ⟨by norm_num, g444⟩)
theorem g445 : cnt Mo 445 ≤ 4*445 - 1 := by decide +kernel
theorem c445 : allc 446 := step c444 (Or.inl g445)
theorem g446 : cnt Mo 446 ≤ 4*446 - 1 := by decide +kernel
theorem c446 : allc 447 := step c445 (Or.inl g446)
theorem g447 : cnt Mo 447 ≤ 4*447 - 1 := by decide +kernel
theorem c447 : allc 448 := step c446 (Or.inl g447)
theorem g448 : cnt Mo 448 ≤ 4*448 - 1 := by decide +kernel
theorem c448 : allc 449 := step c447 (Or.inl g448)
theorem g449 : cnt Mo 449 ≤ 4*449 - 1 := by decide +kernel
theorem c449 : allc 450 := step c448 (Or.inl g449)
theorem g450 : cnt M2 450 ≤ 4*450 - 1 := by decide +kernel
theorem c450 : allc 451 := step c449 (Or.inr ⟨by norm_num, g450⟩)
theorem g451 : cnt Mo 451 ≤ 4*451 - 1 := by decide +kernel
theorem c451 : allc 452 := step c450 (Or.inl g451)
theorem g452 : cnt Mo 452 ≤ 4*452 - 1 := by decide +kernel
theorem c452 : allc 453 := step c451 (Or.inl g452)
theorem g453 : cnt Mo 453 ≤ 4*453 - 1 := by decide +kernel
theorem c453 : allc 454 := step c452 (Or.inl g453)
theorem g454 : cnt Mo 454 ≤ 4*454 - 1 := by decide +kernel
theorem c454 : allc 455 := step c453 (Or.inl g454)
theorem g455 : cnt Mo 455 ≤ 4*455 - 1 := by decide +kernel
theorem c455 : allc 456 := step c454 (Or.inl g455)
theorem g456 : cnt M2 456 ≤ 4*456 - 1 := by decide +kernel
theorem c456 : allc 457 := step c455 (Or.inr ⟨by norm_num, g456⟩)
theorem g457 : cnt Mo 457 ≤ 4*457 - 1 := by decide +kernel
theorem c457 : allc 458 := step c456 (Or.inl g457)
theorem g458 : cnt Mo 458 ≤ 4*458 - 1 := by decide +kernel
theorem c458 : allc 459 := step c457 (Or.inl g458)
theorem g459 : cnt Mo 459 ≤ 4*459 - 1 := by decide +kernel
theorem c459 : allc 460 := step c458 (Or.inl g459)
theorem g460 : cnt Mo 460 ≤ 4*460 - 1 := by decide +kernel
theorem c460 : allc 461 := step c459 (Or.inl g460)
theorem g461 : cnt Mo 461 ≤ 4*461 - 1 := by decide +kernel
theorem c461 : allc 462 := step c460 (Or.inl g461)
theorem g462 : cnt M2 462 ≤ 4*462 - 1 := by decide +kernel
theorem c462 : allc 463 := step c461 (Or.inr ⟨by norm_num, g462⟩)
theorem g463 : cnt Mo 463 ≤ 4*463 - 1 := by decide +kernel
theorem c463 : allc 464 := step c462 (Or.inl g463)
theorem g464 : cnt M2 464 ≤ 4*464 - 1 := by decide +kernel
theorem c464 : allc 465 := step c463 (Or.inr ⟨by norm_num, g464⟩)
theorem g465 : cnt Mo 465 ≤ 4*465 - 1 := by decide +kernel
theorem c465 : allc 466 := step c464 (Or.inl g465)
theorem g466 : cnt Mo 466 ≤ 4*466 - 1 := by decide +kernel
theorem c466 : allc 467 := step c465 (Or.inl g466)
theorem g467 : cnt Mo 467 ≤ 4*467 - 1 := by decide +kernel
theorem c467 : allc 468 := step c466 (Or.inl g467)
theorem g468 : cnt M2 468 ≤ 4*468 - 1 := by decide +kernel
theorem c468 : allc 469 := step c467 (Or.inr ⟨by norm_num, g468⟩)
theorem g469 : cnt Mo 469 ≤ 4*469 - 1 := by decide +kernel
theorem c469 : allc 470 := step c468 (Or.inl g469)
theorem g470 : cnt Mo 470 ≤ 4*470 - 1 := by decide +kernel
theorem c470 : allc 471 := step c469 (Or.inl g470)
theorem g471 : cnt Mo 471 ≤ 4*471 - 1 := by decide +kernel
theorem c471 : allc 472 := step c470 (Or.inl g471)
theorem g472 : cnt Mo 472 ≤ 4*472 - 1 := by decide +kernel
theorem c472 : allc 473 := step c471 (Or.inl g472)
theorem g473 : cnt Mo 473 ≤ 4*473 - 1 := by decide +kernel
theorem c473 : allc 474 := step c472 (Or.inl g473)
theorem g474 : cnt M2 474 ≤ 4*474 - 1 := by decide +kernel
theorem c474 : allc 475 := step c473 (Or.inr ⟨by norm_num, g474⟩)
theorem g475 : cnt Mo 475 ≤ 4*475 - 1 := by decide +kernel
theorem c475 : allc 476 := step c474 (Or.inl g475)
theorem g476 : cnt Mo 476 ≤ 4*476 - 1 := by decide +kernel
theorem c476 : allc 477 := step c475 (Or.inl g476)
theorem g477 : cnt Mo 477 ≤ 4*477 - 1 := by decide +kernel
theorem c477 : allc 478 := step c476 (Or.inl g477)
theorem g478 : cnt Mo 478 ≤ 4*478 - 1 := by decide +kernel
theorem c478 : allc 479 := step c477 (Or.inl g478)
theorem g479 : cnt Mo 479 ≤ 4*479 - 1 := by decide +kernel
theorem c479 : allc 480 := step c478 (Or.inl g479)
theorem g480 : cnt M2 480 ≤ 4*480 - 1 := by decide +kernel
theorem c480 : allc 481 := step c479 (Or.inr ⟨by norm_num, g480⟩)
theorem g481 : cnt Mo 481 ≤ 4*481 - 1 := by decide +kernel
theorem c481 : allc 482 := step c480 (Or.inl g481)
theorem g482 : cnt Mo 482 ≤ 4*482 - 1 := by decide +kernel
theorem c482 : allc 483 := step c481 (Or.inl g482)
theorem g483 : cnt Mo 483 ≤ 4*483 - 1 := by decide +kernel
theorem c483 : allc 484 := step c482 (Or.inl g483)
theorem g484 : cnt Mo 484 ≤ 4*484 - 1 := by decide +kernel
theorem c484 : allc 485 := step c483 (Or.inl g484)
theorem g485 : cnt Mo 485 ≤ 4*485 - 1 := by decide +kernel
theorem c485 : allc 486 := step c484 (Or.inl g485)
theorem g486 : cnt M2 486 ≤ 4*486 - 1 := by decide +kernel
theorem c486 : allc 487 := step c485 (Or.inr ⟨by norm_num, g486⟩)
theorem g487 : cnt Mo 487 ≤ 4*487 - 1 := by decide +kernel
theorem c487 : allc 488 := step c486 (Or.inl g487)
theorem g488 : cnt Mo 488 ≤ 4*488 - 1 := by decide +kernel
theorem c488 : allc 489 := step c487 (Or.inl g488)
theorem g489 : cnt Mo 489 ≤ 4*489 - 1 := by decide +kernel
theorem c489 : allc 490 := step c488 (Or.inl g489)
theorem g490 : cnt Mo 490 ≤ 4*490 - 1 := by decide +kernel
theorem c490 : allc 491 := step c489 (Or.inl g490)
theorem g491 : cnt Mo 491 ≤ 4*491 - 1 := by decide +kernel
theorem c491 : allc 492 := step c490 (Or.inl g491)
theorem g492 : cnt M2 492 ≤ 4*492 - 1 := by decide +kernel
theorem c492 : allc 493 := step c491 (Or.inr ⟨by norm_num, g492⟩)
theorem g493 : cnt Mo 493 ≤ 4*493 - 1 := by decide +kernel
theorem c493 : allc 494 := step c492 (Or.inl g493)
theorem g494 : cnt Mo 494 ≤ 4*494 - 1 := by decide +kernel
theorem c494 : allc 495 := step c493 (Or.inl g494)
theorem g495 : cnt Mo 495 ≤ 4*495 - 1 := by decide +kernel
theorem c495 : allc 496 := step c494 (Or.inl g495)
theorem g496 : cnt Mo 496 ≤ 4*496 - 1 := by decide +kernel
theorem c496 : allc 497 := step c495 (Or.inl g496)
theorem g497 : cnt Mo 497 ≤ 4*497 - 1 := by decide +kernel
theorem c497 : allc 498 := step c496 (Or.inl g497)
theorem g498 : cnt M2 498 ≤ 4*498 - 1 := by decide +kernel
theorem c498 : allc 499 := step c497 (Or.inr ⟨by norm_num, g498⟩)
theorem g499 : cnt Mo 499 ≤ 4*499 - 1 := by decide +kernel
theorem c499 : allc 500 := step c498 (Or.inl g499)
theorem g500 : cnt Mo 500 ≤ 4*500 - 1 := by decide +kernel
theorem c500 : allc 501 := step c499 (Or.inl g500)
theorem g501 : cnt Mo 501 ≤ 4*501 - 1 := by decide +kernel
theorem c501 : allc 502 := step c500 (Or.inl g501)
theorem g502 : cnt Mo 502 ≤ 4*502 - 1 := by decide +kernel
theorem c502 : allc 503 := step c501 (Or.inl g502)
theorem g503 : cnt Mo 503 ≤ 4*503 - 1 := by decide +kernel
theorem c503 : allc 504 := step c502 (Or.inl g503)
theorem g504 : cnt M2 504 ≤ 4*504 - 1 := by decide +kernel
theorem c504 : allc 505 := step c503 (Or.inr ⟨by norm_num, g504⟩)
theorem g505 : cnt Mo 505 ≤ 4*505 - 1 := by decide +kernel
theorem c505 : allc 506 := step c504 (Or.inl g505)
theorem g506 : cnt Mo 506 ≤ 4*506 - 1 := by decide +kernel
theorem c506 : allc 507 := step c505 (Or.inl g506)
theorem g507 : cnt Mo 507 ≤ 4*507 - 1 := by decide +kernel
theorem c507 : allc 508 := step c506 (Or.inl g507)
theorem g508 : cnt Mo 508 ≤ 4*508 - 1 := by decide +kernel
theorem c508 : allc 509 := step c507 (Or.inl g508)
theorem g509 : cnt Mo 509 ≤ 4*509 - 1 := by decide +kernel
theorem c509 : allc 510 := step c508 (Or.inl g509)
theorem g510 : cnt M2 510 ≤ 4*510 - 1 := by decide +kernel
theorem c510 : allc 511 := step c509 (Or.inr ⟨by norm_num, g510⟩)
theorem g511 : cnt Mo 511 ≤ 4*511 - 1 := by decide +kernel
theorem c511 : allc 512 := step c510 (Or.inl g511)
theorem g512 : cnt Mo 512 ≤ 4*512 - 1 := by decide +kernel
theorem c512 : allc 513 := step c511 (Or.inl g512)
theorem g513 : cnt Mo 513 ≤ 4*513 - 1 := by decide +kernel
theorem c513 : allc 514 := step c512 (Or.inl g513)
theorem g514 : cnt Mo 514 ≤ 4*514 - 1 := by decide +kernel
theorem c514 : allc 515 := step c513 (Or.inl g514)
theorem g515 : cnt Mo 515 ≤ 4*515 - 1 := by decide +kernel
theorem c515 : allc 516 := step c514 (Or.inl g515)
theorem g516 : cnt M2 516 ≤ 4*516 - 1 := by decide +kernel
theorem c516 : allc 517 := step c515 (Or.inr ⟨by norm_num, g516⟩)
theorem g517 : cnt Mo 517 ≤ 4*517 - 1 := by decide +kernel
theorem c517 : allc 518 := step c516 (Or.inl g517)
theorem g518 : cnt Mo 518 ≤ 4*518 - 1 := by decide +kernel
theorem c518 : allc 519 := step c517 (Or.inl g518)
theorem g519 : cnt Mo 519 ≤ 4*519 - 1 := by decide +kernel
theorem c519 : allc 520 := step c518 (Or.inl g519)
theorem g520 : cnt Mo 520 ≤ 4*520 - 1 := by decide +kernel
theorem c520 : allc 521 := step c519 (Or.inl g520)
theorem g521 : cnt Mo 521 ≤ 4*521 - 1 := by decide +kernel
theorem c521 : allc 522 := step c520 (Or.inl g521)
theorem g522 : cnt M2 522 ≤ 4*522 - 1 := by decide +kernel
theorem c522 : allc 523 := step c521 (Or.inr ⟨by norm_num, g522⟩)
theorem g523 : cnt Mo 523 ≤ 4*523 - 1 := by decide +kernel
theorem c523 : allc 524 := step c522 (Or.inl g523)
theorem g524 : cnt Mo 524 ≤ 4*524 - 1 := by decide +kernel
theorem c524 : allc 525 := step c523 (Or.inl g524)
theorem g525 : cnt Mo 525 ≤ 4*525 - 1 := by decide +kernel
theorem c525 : allc 526 := step c524 (Or.inl g525)
theorem g526 : cnt Mo 526 ≤ 4*526 - 1 := by decide +kernel
theorem c526 : allc 527 := step c525 (Or.inl g526)
theorem g527 : cnt Mo 527 ≤ 4*527 - 1 := by decide +kernel
theorem c527 : allc 528 := step c526 (Or.inl g527)
theorem g528 : cnt M2 528 ≤ 4*528 - 1 := by decide +kernel
theorem c528 : allc 529 := step c527 (Or.inr ⟨by norm_num, g528⟩)
theorem g529 : cnt Mo 529 ≤ 4*529 - 1 := by decide +kernel
theorem c529 : allc 530 := step c528 (Or.inl g529)
theorem g530 : cnt Mo 530 ≤ 4*530 - 1 := by decide +kernel
theorem c530 : allc 531 := step c529 (Or.inl g530)
theorem g531 : cnt Mo 531 ≤ 4*531 - 1 := by decide +kernel
theorem c531 : allc 532 := step c530 (Or.inl g531)
theorem g532 : cnt Mo 532 ≤ 4*532 - 1 := by decide +kernel
theorem c532 : allc 533 := step c531 (Or.inl g532)
theorem g533 : cnt Mo 533 ≤ 4*533 - 1 := by decide +kernel
theorem c533 : allc 534 := step c532 (Or.inl g533)
theorem g534 : cnt M2 534 ≤ 4*534 - 1 := by decide +kernel
theorem c534 : allc 535 := step c533 (Or.inr ⟨by norm_num, g534⟩)
theorem g535 : cnt Mo 535 ≤ 4*535 - 1 := by decide +kernel
theorem c535 : allc 536 := step c534 (Or.inl g535)
theorem g536 : cnt Mo 536 ≤ 4*536 - 1 := by decide +kernel
theorem c536 : allc 537 := step c535 (Or.inl g536)
theorem g537 : cnt Mo 537 ≤ 4*537 - 1 := by decide +kernel
theorem c537 : allc 538 := step c536 (Or.inl g537)
theorem g538 : cnt Mo 538 ≤ 4*538 - 1 := by decide +kernel
theorem c538 : allc 539 := step c537 (Or.inl g538)
theorem g539 : cnt Mo 539 ≤ 4*539 - 1 := by decide +kernel
theorem c539 : allc 540 := step c538 (Or.inl g539)
theorem g540 : cnt M2 540 ≤ 4*540 - 1 := by decide +kernel
theorem c540 : allc 541 := step c539 (Or.inr ⟨by norm_num, g540⟩)
theorem g541 : cnt Mo 541 ≤ 4*541 - 1 := by decide +kernel
theorem c541 : allc 542 := step c540 (Or.inl g541)
theorem g542 : cnt Mo 542 ≤ 4*542 - 1 := by decide +kernel
theorem c542 : allc 543 := step c541 (Or.inl g542)
theorem g543 : cnt Mo 543 ≤ 4*543 - 1 := by decide +kernel
theorem c543 : allc 544 := step c542 (Or.inl g543)
theorem g544 : cnt Mo 544 ≤ 4*544 - 1 := by decide +kernel
theorem c544 : allc 545 := step c543 (Or.inl g544)
theorem g545 : cnt Mo 545 ≤ 4*545 - 1 := by decide +kernel
theorem c545 : allc 546 := step c544 (Or.inl g545)
theorem g546 : cnt M2 546 ≤ 4*546 - 1 := by decide +kernel
theorem c546 : allc 547 := step c545 (Or.inr ⟨by norm_num, g546⟩)
theorem g547 : cnt Mo 547 ≤ 4*547 - 1 := by decide +kernel
theorem c547 : allc 548 := step c546 (Or.inl g547)
theorem g548 : cnt Mo 548 ≤ 4*548 - 1 := by decide +kernel
theorem c548 : allc 549 := step c547 (Or.inl g548)
theorem g549 : cnt Mo 549 ≤ 4*549 - 1 := by decide +kernel
theorem c549 : allc 550 := step c548 (Or.inl g549)
theorem g550 : cnt Mo 550 ≤ 4*550 - 1 := by decide +kernel
theorem c550 : allc 551 := step c549 (Or.inl g550)
theorem g551 : cnt Mo 551 ≤ 4*551 - 1 := by decide +kernel
theorem c551 : allc 552 := step c550 (Or.inl g551)
theorem g552 : cnt M2 552 ≤ 4*552 - 1 := by decide +kernel
theorem c552 : allc 553 := step c551 (Or.inr ⟨by norm_num, g552⟩)
theorem g553 : cnt Mo 553 ≤ 4*553 - 1 := by decide +kernel
theorem c553 : allc 554 := step c552 (Or.inl g553)
theorem g554 : cnt Mo 554 ≤ 4*554 - 1 := by decide +kernel
theorem c554 : allc 555 := step c553 (Or.inl g554)
theorem g555 : cnt Mo 555 ≤ 4*555 - 1 := by decide +kernel
theorem c555 : allc 556 := step c554 (Or.inl g555)
theorem g556 : cnt Mo 556 ≤ 4*556 - 1 := by decide +kernel
theorem c556 : allc 557 := step c555 (Or.inl g556)
theorem g557 : cnt Mo 557 ≤ 4*557 - 1 := by decide +kernel
theorem c557 : allc 558 := step c556 (Or.inl g557)
theorem g558 : cnt M2 558 ≤ 4*558 - 1 := by decide +kernel
theorem c558 : allc 559 := step c557 (Or.inr ⟨by norm_num, g558⟩)
theorem g559 : cnt Mo 559 ≤ 4*559 - 1 := by decide +kernel
theorem c559 : allc 560 := step c558 (Or.inl g559)
theorem g560 : cnt Mo 560 ≤ 4*560 - 1 := by decide +kernel
theorem c560 : allc 561 := step c559 (Or.inl g560)
theorem g561 : cnt Mo 561 ≤ 4*561 - 1 := by decide +kernel
theorem c561 : allc 562 := step c560 (Or.inl g561)
theorem g562 : cnt Mo 562 ≤ 4*562 - 1 := by decide +kernel
theorem c562 : allc 563 := step c561 (Or.inl g562)
theorem g563 : cnt Mo 563 ≤ 4*563 - 1 := by decide +kernel
theorem c563 : allc 564 := step c562 (Or.inl g563)
theorem g564 : cnt M2 564 ≤ 4*564 - 1 := by decide +kernel
theorem c564 : allc 565 := step c563 (Or.inr ⟨by norm_num, g564⟩)
theorem g565 : cnt Mo 565 ≤ 4*565 - 1 := by decide +kernel
theorem c565 : allc 566 := step c564 (Or.inl g565)
theorem g566 : cnt Mo 566 ≤ 4*566 - 1 := by decide +kernel
theorem c566 : allc 567 := step c565 (Or.inl g566)
theorem g567 : cnt Mo 567 ≤ 4*567 - 1 := by decide +kernel
theorem c567 : allc 568 := step c566 (Or.inl g567)
theorem g568 : cnt Mo 568 ≤ 4*568 - 1 := by decide +kernel
theorem c568 : allc 569 := step c567 (Or.inl g568)
theorem g569 : cnt Mo 569 ≤ 4*569 - 1 := by decide +kernel
theorem c569 : allc 570 := step c568 (Or.inl g569)
theorem g570 : cnt M2 570 ≤ 4*570 - 1 := by decide +kernel
theorem c570 : allc 571 := step c569 (Or.inr ⟨by norm_num, g570⟩)
theorem g571 : cnt Mo 571 ≤ 4*571 - 1 := by decide +kernel
theorem c571 : allc 572 := step c570 (Or.inl g571)
theorem g572 : cnt Mo 572 ≤ 4*572 - 1 := by decide +kernel
theorem c572 : allc 573 := step c571 (Or.inl g572)
theorem g573 : cnt Mo 573 ≤ 4*573 - 1 := by decide +kernel
theorem c573 : allc 574 := step c572 (Or.inl g573)
theorem g574 : cnt Mo 574 ≤ 4*574 - 1 := by decide +kernel
theorem c574 : allc 575 := step c573 (Or.inl g574)
theorem g575 : cnt Mo 575 ≤ 4*575 - 1 := by decide +kernel
theorem c575 : allc 576 := step c574 (Or.inl g575)
theorem g576 : cnt M2 576 ≤ 4*576 - 1 := by decide +kernel
theorem c576 : allc 577 := step c575 (Or.inr ⟨by norm_num, g576⟩)
theorem g577 : cnt Mo 577 ≤ 4*577 - 1 := by decide +kernel
theorem c577 : allc 578 := step c576 (Or.inl g577)
theorem g578 : cnt Mo 578 ≤ 4*578 - 1 := by decide +kernel
theorem c578 : allc 579 := step c577 (Or.inl g578)
theorem g579 : cnt Mo 579 ≤ 4*579 - 1 := by decide +kernel
theorem c579 : allc 580 := step c578 (Or.inl g579)
theorem g580 : cnt Mo 580 ≤ 4*580 - 1 := by decide +kernel
theorem c580 : allc 581 := step c579 (Or.inl g580)
theorem g581 : cnt Mo 581 ≤ 4*581 - 1 := by decide +kernel
theorem c581 : allc 582 := step c580 (Or.inl g581)
theorem g582 : cnt M2 582 ≤ 4*582 - 1 := by decide +kernel
theorem c582 : allc 583 := step c581 (Or.inr ⟨by norm_num, g582⟩)
theorem g583 : cnt Mo 583 ≤ 4*583 - 1 := by decide +kernel
theorem c583 : allc 584 := step c582 (Or.inl g583)
theorem g584 : cnt Mo 584 ≤ 4*584 - 1 := by decide +kernel
theorem c584 : allc 585 := step c583 (Or.inl g584)
theorem g585 : cnt Mo 585 ≤ 4*585 - 1 := by decide +kernel
theorem c585 : allc 586 := step c584 (Or.inl g585)
theorem g586 : cnt Mo 586 ≤ 4*586 - 1 := by decide +kernel
theorem c586 : allc 587 := step c585 (Or.inl g586)
theorem g587 : cnt Mo 587 ≤ 4*587 - 1 := by decide +kernel
theorem c587 : allc 588 := step c586 (Or.inl g587)
theorem g588 : cnt M2 588 ≤ 4*588 - 1 := by decide +kernel
theorem c588 : allc 589 := step c587 (Or.inr ⟨by norm_num, g588⟩)
theorem g589 : cnt Mo 589 ≤ 4*589 - 1 := by decide +kernel
theorem c589 : allc 590 := step c588 (Or.inl g589)
theorem g590 : cnt Mo 590 ≤ 4*590 - 1 := by decide +kernel
theorem c590 : allc 591 := step c589 (Or.inl g590)
theorem g591 : cnt Mo 591 ≤ 4*591 - 1 := by decide +kernel
theorem c591 : allc 592 := step c590 (Or.inl g591)
theorem g592 : cnt Mo 592 ≤ 4*592 - 1 := by decide +kernel
theorem c592 : allc 593 := step c591 (Or.inl g592)
theorem g593 : cnt Mo 593 ≤ 4*593 - 1 := by decide +kernel
theorem c593 : allc 594 := step c592 (Or.inl g593)
theorem g594 : cnt M2 594 ≤ 4*594 - 1 := by decide +kernel
theorem c594 : allc 595 := step c593 (Or.inr ⟨by norm_num, g594⟩)
theorem g595 : cnt Mo 595 ≤ 4*595 - 1 := by decide +kernel
theorem c595 : allc 596 := step c594 (Or.inl g595)
theorem g596 : cnt Mo 596 ≤ 4*596 - 1 := by decide +kernel
theorem c596 : allc 597 := step c595 (Or.inl g596)
theorem g597 : cnt Mo 597 ≤ 4*597 - 1 := by decide +kernel
theorem c597 : allc 598 := step c596 (Or.inl g597)
theorem g598 : cnt Mo 598 ≤ 4*598 - 1 := by decide +kernel
theorem c598 : allc 599 := step c597 (Or.inl g598)
theorem g599 : cnt Mo 599 ≤ 4*599 - 1 := by decide +kernel
theorem c599 : allc 600 := step c598 (Or.inl g599)
theorem g600 : cnt M2 600 ≤ 4*600 - 1 := by decide +kernel
theorem c600 : allc 601 := step c599 (Or.inr ⟨by norm_num, g600⟩)
theorem g601 : cnt Mo 601 ≤ 4*601 - 1 := by decide +kernel
theorem c601 : allc 602 := step c600 (Or.inl g601)
theorem g602 : cnt Mo 602 ≤ 4*602 - 1 := by decide +kernel
theorem c602 : allc 603 := step c601 (Or.inl g602)
theorem g603 : cnt Mo 603 ≤ 4*603 - 1 := by decide +kernel
theorem c603 : allc 604 := step c602 (Or.inl g603)
theorem g604 : cnt Mo 604 ≤ 4*604 - 1 := by decide +kernel
theorem c604 : allc 605 := step c603 (Or.inl g604)
theorem g605 : cnt Mo 605 ≤ 4*605 - 1 := by decide +kernel
theorem c605 : allc 606 := step c604 (Or.inl g605)
theorem g606 : cnt M2 606 ≤ 4*606 - 1 := by decide +kernel
theorem c606 : allc 607 := step c605 (Or.inr ⟨by norm_num, g606⟩)
theorem g607 : cnt Mo 607 ≤ 4*607 - 1 := by decide +kernel
theorem c607 : allc 608 := step c606 (Or.inl g607)
theorem g608 : cnt M2 608 ≤ 4*608 - 1 := by decide +kernel
theorem c608 : allc 609 := step c607 (Or.inr ⟨by norm_num, g608⟩)
theorem g609 : cnt Mo 609 ≤ 4*609 - 1 := by decide +kernel
theorem c609 : allc 610 := step c608 (Or.inl g609)
theorem g610 : cnt Mo 610 ≤ 4*610 - 1 := by decide +kernel
theorem c610 : allc 611 := step c609 (Or.inl g610)
theorem g611 : cnt Mo 611 ≤ 4*611 - 1 := by decide +kernel
theorem c611 : allc 612 := step c610 (Or.inl g611)
theorem g612 : cnt M2 612 ≤ 4*612 - 1 := by decide +kernel
theorem c612 : allc 613 := step c611 (Or.inr ⟨by norm_num, g612⟩)
theorem g613 : cnt Mo 613 ≤ 4*613 - 1 := by decide +kernel
theorem c613 : allc 614 := step c612 (Or.inl g613)
theorem g614 : cnt Mo 614 ≤ 4*614 - 1 := by decide +kernel
theorem c614 : allc 615 := step c613 (Or.inl g614)
theorem g615 : cnt Mo 615 ≤ 4*615 - 1 := by decide +kernel
theorem c615 : allc 616 := step c614 (Or.inl g615)
theorem g616 : cnt Mo 616 ≤ 4*616 - 1 := by decide +kernel
theorem c616 : allc 617 := step c615 (Or.inl g616)
theorem g617 : cnt Mo 617 ≤ 4*617 - 1 := by decide +kernel
theorem c617 : allc 618 := step c616 (Or.inl g617)
theorem g618 : cnt M2 618 ≤ 4*618 - 1 := by decide +kernel
theorem c618 : allc 619 := step c617 (Or.inr ⟨by norm_num, g618⟩)
theorem g619 : cnt Mo 619 ≤ 4*619 - 1 := by decide +kernel
theorem c619 : allc 620 := step c618 (Or.inl g619)
theorem g620 : cnt Mo 620 ≤ 4*620 - 1 := by decide +kernel
theorem c620 : allc 621 := step c619 (Or.inl g620)
theorem g621 : cnt Mo 621 ≤ 4*621 - 1 := by decide +kernel
theorem c621 : allc 622 := step c620 (Or.inl g621)
theorem g622 : cnt Mo 622 ≤ 4*622 - 1 := by decide +kernel
theorem c622 : allc 623 := step c621 (Or.inl g622)
theorem g623 : cnt Mo 623 ≤ 4*623 - 1 := by decide +kernel
theorem c623 : allc 624 := step c622 (Or.inl g623)
theorem g624 : cnt M2 624 ≤ 4*624 - 1 := by decide +kernel
theorem c624 : allc 625 := step c623 (Or.inr ⟨by norm_num, g624⟩)
theorem g625 : cnt Mo 625 ≤ 4*625 - 1 := by decide +kernel
theorem c625 : allc 626 := step c624 (Or.inl g625)
theorem g626 : cnt Mo 626 ≤ 4*626 - 1 := by decide +kernel
theorem c626 : allc 627 := step c625 (Or.inl g626)
theorem g627 : cnt Mo 627 ≤ 4*627 - 1 := by decide +kernel
theorem c627 : allc 628 := step c626 (Or.inl g627)
theorem g628 : cnt Mo 628 ≤ 4*628 - 1 := by decide +kernel
theorem c628 : allc 629 := step c627 (Or.inl g628)
theorem g629 : cnt Mo 629 ≤ 4*629 - 1 := by decide +kernel
theorem c629 : allc 630 := step c628 (Or.inl g629)
theorem g630 : cnt M2 630 ≤ 4*630 - 1 := by decide +kernel
theorem c630 : allc 631 := step c629 (Or.inr ⟨by norm_num, g630⟩)
theorem g631 : cnt Mo 631 ≤ 4*631 - 1 := by decide +kernel
theorem c631 : allc 632 := step c630 (Or.inl g631)
theorem g632 : cnt Mo 632 ≤ 4*632 - 1 := by decide +kernel
theorem c632 : allc 633 := step c631 (Or.inl g632)
theorem g633 : cnt Mo 633 ≤ 4*633 - 1 := by decide +kernel
theorem c633 : allc 634 := step c632 (Or.inl g633)
theorem g634 : cnt Mo 634 ≤ 4*634 - 1 := by decide +kernel
theorem c634 : allc 635 := step c633 (Or.inl g634)
theorem g635 : cnt Mo 635 ≤ 4*635 - 1 := by decide +kernel
theorem c635 : allc 636 := step c634 (Or.inl g635)
theorem g636 : cnt M2 636 ≤ 4*636 - 1 := by decide +kernel
theorem c636 : allc 637 := step c635 (Or.inr ⟨by norm_num, g636⟩)
theorem g637 : cnt Mo 637 ≤ 4*637 - 1 := by decide +kernel
theorem c637 : allc 638 := step c636 (Or.inl g637)
theorem g638 : cnt Mo 638 ≤ 4*638 - 1 := by decide +kernel
theorem c638 : allc 639 := step c637 (Or.inl g638)
theorem g639 : cnt Mo 639 ≤ 4*639 - 1 := by decide +kernel
theorem c639 : allc 640 := step c638 (Or.inl g639)
theorem g640 : cnt Mo 640 ≤ 4*640 - 1 := by decide +kernel
theorem c640 : allc 641 := step c639 (Or.inl g640)
theorem g641 : cnt Mo 641 ≤ 4*641 - 1 := by decide +kernel
theorem c641 : allc 642 := step c640 (Or.inl g641)
theorem g642 : cnt M2 642 ≤ 4*642 - 1 := by decide +kernel
theorem c642 : allc 643 := step c641 (Or.inr ⟨by norm_num, g642⟩)
theorem g643 : cnt Mo 643 ≤ 4*643 - 1 := by decide +kernel
theorem c643 : allc 644 := step c642 (Or.inl g643)
theorem g644 : cnt Mo 644 ≤ 4*644 - 1 := by decide +kernel
theorem c644 : allc 645 := step c643 (Or.inl g644)
theorem g645 : cnt Mo 645 ≤ 4*645 - 1 := by decide +kernel
theorem c645 : allc 646 := step c644 (Or.inl g645)
theorem g646 : cnt Mo 646 ≤ 4*646 - 1 := by decide +kernel
theorem c646 : allc 647 := step c645 (Or.inl g646)
theorem g647 : cnt Mo 647 ≤ 4*647 - 1 := by decide +kernel
theorem c647 : allc 648 := step c646 (Or.inl g647)
theorem g648 : cnt M2 648 ≤ 4*648 - 1 := by decide +kernel
theorem c648 : allc 649 := step c647 (Or.inr ⟨by norm_num, g648⟩)
theorem g649 : cnt Mo 649 ≤ 4*649 - 1 := by decide +kernel
theorem c649 : allc 650 := step c648 (Or.inl g649)
theorem g650 : cnt Mo 650 ≤ 4*650 - 1 := by decide +kernel
theorem c650 : allc 651 := step c649 (Or.inl g650)
theorem g651 : cnt Mo 651 ≤ 4*651 - 1 := by decide +kernel
theorem c651 : allc 652 := step c650 (Or.inl g651)
theorem g652 : cnt Mo 652 ≤ 4*652 - 1 := by decide +kernel
theorem c652 : allc 653 := step c651 (Or.inl g652)
theorem g653 : cnt Mo 653 ≤ 4*653 - 1 := by decide +kernel
theorem c653 : allc 654 := step c652 (Or.inl g653)
theorem g654 : cnt M2 654 ≤ 4*654 - 1 := by decide +kernel
theorem c654 : allc 655 := step c653 (Or.inr ⟨by norm_num, g654⟩)
theorem g655 : cnt Mo 655 ≤ 4*655 - 1 := by decide +kernel
theorem c655 : allc 656 := step c654 (Or.inl g655)
theorem g656 : cnt Mo 656 ≤ 4*656 - 1 := by decide +kernel
theorem c656 : allc 657 := step c655 (Or.inl g656)
theorem g657 : cnt Mo 657 ≤ 4*657 - 1 := by decide +kernel
theorem c657 : allc 658 := step c656 (Or.inl g657)
theorem g658 : cnt Mo 658 ≤ 4*658 - 1 := by decide +kernel
theorem c658 : allc 659 := step c657 (Or.inl g658)
theorem g659 : cnt Mo 659 ≤ 4*659 - 1 := by decide +kernel
theorem c659 : allc 660 := step c658 (Or.inl g659)
theorem g660 : cnt M2 660 ≤ 4*660 - 1 := by decide +kernel
theorem c660 : allc 661 := step c659 (Or.inr ⟨by norm_num, g660⟩)
theorem g661 : cnt Mo 661 ≤ 4*661 - 1 := by decide +kernel
theorem c661 : allc 662 := step c660 (Or.inl g661)
theorem g662 : cnt Mo 662 ≤ 4*662 - 1 := by decide +kernel
theorem c662 : allc 663 := step c661 (Or.inl g662)
theorem g663 : cnt Mo 663 ≤ 4*663 - 1 := by decide +kernel
theorem c663 : allc 664 := step c662 (Or.inl g663)
theorem g664 : cnt Mo 664 ≤ 4*664 - 1 := by decide +kernel
theorem c664 : allc 665 := step c663 (Or.inl g664)
theorem g665 : cnt Mo 665 ≤ 4*665 - 1 := by decide +kernel
theorem c665 : allc 666 := step c664 (Or.inl g665)
theorem g666 : cnt M2 666 ≤ 4*666 - 1 := by decide +kernel
theorem c666 : allc 667 := step c665 (Or.inr ⟨by norm_num, g666⟩)
theorem g667 : cnt Mo 667 ≤ 4*667 - 1 := by decide +kernel
theorem c667 : allc 668 := step c666 (Or.inl g667)
theorem g668 : cnt Mo 668 ≤ 4*668 - 1 := by decide +kernel
theorem c668 : allc 669 := step c667 (Or.inl g668)
theorem g669 : cnt Mo 669 ≤ 4*669 - 1 := by decide +kernel
theorem c669 : allc 670 := step c668 (Or.inl g669)
theorem g670 : cnt Mo 670 ≤ 4*670 - 1 := by decide +kernel
theorem c670 : allc 671 := step c669 (Or.inl g670)
theorem g671 : cnt Mo 671 ≤ 4*671 - 1 := by decide +kernel
theorem c671 : allc 672 := step c670 (Or.inl g671)
theorem g672 : cnt M2 672 ≤ 4*672 - 1 := by decide +kernel
theorem c672 : allc 673 := step c671 (Or.inr ⟨by norm_num, g672⟩)
theorem g673 : cnt Mo 673 ≤ 4*673 - 1 := by decide +kernel
theorem c673 : allc 674 := step c672 (Or.inl g673)
theorem g674 : cnt Mo 674 ≤ 4*674 - 1 := by decide +kernel
theorem c674 : allc 675 := step c673 (Or.inl g674)
theorem g675 : cnt Mo 675 ≤ 4*675 - 1 := by decide +kernel
theorem c675 : allc 676 := step c674 (Or.inl g675)
theorem g676 : cnt Mo 676 ≤ 4*676 - 1 := by decide +kernel
theorem c676 : allc 677 := step c675 (Or.inl g676)
theorem g677 : cnt Mo 677 ≤ 4*677 - 1 := by decide +kernel
theorem c677 : allc 678 := step c676 (Or.inl g677)
theorem g678 : cnt M2 678 ≤ 4*678 - 1 := by decide +kernel
theorem c678 : allc 679 := step c677 (Or.inr ⟨by norm_num, g678⟩)
theorem g679 : cnt Mo 679 ≤ 4*679 - 1 := by decide +kernel
theorem c679 : allc 680 := step c678 (Or.inl g679)
theorem g680 : cnt Mo 680 ≤ 4*680 - 1 := by decide +kernel
theorem c680 : allc 681 := step c679 (Or.inl g680)
theorem g681 : cnt Mo 681 ≤ 4*681 - 1 := by decide +kernel
theorem c681 : allc 682 := step c680 (Or.inl g681)
theorem g682 : cnt Mo 682 ≤ 4*682 - 1 := by decide +kernel
theorem c682 : allc 683 := step c681 (Or.inl g682)
theorem g683 : cnt Mo 683 ≤ 4*683 - 1 := by decide +kernel
theorem c683 : allc 684 := step c682 (Or.inl g683)
theorem g684 : cnt M2 684 ≤ 4*684 - 1 := by decide +kernel
theorem c684 : allc 685 := step c683 (Or.inr ⟨by norm_num, g684⟩)
theorem g685 : cnt Mo 685 ≤ 4*685 - 1 := by decide +kernel
theorem c685 : allc 686 := step c684 (Or.inl g685)
theorem g686 : cnt Mo 686 ≤ 4*686 - 1 := by decide +kernel
theorem c686 : allc 687 := step c685 (Or.inl g686)
theorem g687 : cnt Mo 687 ≤ 4*687 - 1 := by decide +kernel
theorem c687 : allc 688 := step c686 (Or.inl g687)
theorem g688 : cnt Mo 688 ≤ 4*688 - 1 := by decide +kernel
theorem c688 : allc 689 := step c687 (Or.inl g688)
theorem g689 : cnt Mo 689 ≤ 4*689 - 1 := by decide +kernel
theorem c689 : allc 690 := step c688 (Or.inl g689)
theorem g690 : cnt M2 690 ≤ 4*690 - 1 := by decide +kernel
theorem c690 : allc 691 := step c689 (Or.inr ⟨by norm_num, g690⟩)
theorem g691 : cnt Mo 691 ≤ 4*691 - 1 := by decide +kernel
theorem c691 : allc 692 := step c690 (Or.inl g691)
theorem g692 : cnt Mo 692 ≤ 4*692 - 1 := by decide +kernel
theorem c692 : allc 693 := step c691 (Or.inl g692)
theorem g693 : cnt Mo 693 ≤ 4*693 - 1 := by decide +kernel
theorem c693 : allc 694 := step c692 (Or.inl g693)
theorem g694 : cnt Mo 694 ≤ 4*694 - 1 := by decide +kernel
theorem c694 : allc 695 := step c693 (Or.inl g694)
theorem g695 : cnt Mo 695 ≤ 4*695 - 1 := by decide +kernel
theorem c695 : allc 696 := step c694 (Or.inl g695)
theorem g696 : cnt M2 696 ≤ 4*696 - 1 := by decide +kernel
theorem c696 : allc 697 := step c695 (Or.inr ⟨by norm_num, g696⟩)
theorem g697 : cnt Mo 697 ≤ 4*697 - 1 := by decide +kernel
theorem c697 : allc 698 := step c696 (Or.inl g697)
theorem g698 : cnt Mo 698 ≤ 4*698 - 1 := by decide +kernel
theorem c698 : allc 699 := step c697 (Or.inl g698)
theorem g699 : cnt Mo 699 ≤ 4*699 - 1 := by decide +kernel
theorem c699 : allc 700 := step c698 (Or.inl g699)
theorem g700 : cnt Mo 700 ≤ 4*700 - 1 := by decide +kernel
theorem c700 : allc 701 := step c699 (Or.inl g700)
theorem g701 : cnt Mo 701 ≤ 4*701 - 1 := by decide +kernel
theorem c701 : allc 702 := step c700 (Or.inl g701)
theorem g702 : cnt M2 702 ≤ 4*702 - 1 := by decide +kernel
theorem c702 : allc 703 := step c701 (Or.inr ⟨by norm_num, g702⟩)
theorem g703 : cnt Mo 703 ≤ 4*703 - 1 := by decide +kernel
theorem c703 : allc 704 := step c702 (Or.inl g703)
theorem g704 : cnt Mo 704 ≤ 4*704 - 1 := by decide +kernel
theorem c704 : allc 705 := step c703 (Or.inl g704)
theorem g705 : cnt Mo 705 ≤ 4*705 - 1 := by decide +kernel
theorem c705 : allc 706 := step c704 (Or.inl g705)
theorem g706 : cnt Mo 706 ≤ 4*706 - 1 := by decide +kernel
theorem c706 : allc 707 := step c705 (Or.inl g706)
theorem g707 : cnt Mo 707 ≤ 4*707 - 1 := by decide +kernel
theorem c707 : allc 708 := step c706 (Or.inl g707)
theorem g708 : cnt M2 708 ≤ 4*708 - 1 := by decide +kernel
theorem c708 : allc 709 := step c707 (Or.inr ⟨by norm_num, g708⟩)
theorem g709 : cnt Mo 709 ≤ 4*709 - 1 := by decide +kernel
theorem c709 : allc 710 := step c708 (Or.inl g709)
theorem g710 : cnt Mo 710 ≤ 4*710 - 1 := by decide +kernel
theorem c710 : allc 711 := step c709 (Or.inl g710)
theorem g711 : cnt Mo 711 ≤ 4*711 - 1 := by decide +kernel
theorem c711 : allc 712 := step c710 (Or.inl g711)
theorem g712 : cnt Mo 712 ≤ 4*712 - 1 := by decide +kernel
theorem c712 : allc 713 := step c711 (Or.inl g712)
theorem g713 : cnt Mo 713 ≤ 4*713 - 1 := by decide +kernel
theorem c713 : allc 714 := step c712 (Or.inl g713)
theorem g714 : cnt M2 714 ≤ 4*714 - 1 := by decide +kernel
theorem c714 : allc 715 := step c713 (Or.inr ⟨by norm_num, g714⟩)
theorem g715 : cnt Mo 715 ≤ 4*715 - 1 := by decide +kernel
theorem c715 : allc 716 := step c714 (Or.inl g715)
theorem g716 : cnt Mo 716 ≤ 4*716 - 1 := by decide +kernel
theorem c716 : allc 717 := step c715 (Or.inl g716)
theorem g717 : cnt Mo 717 ≤ 4*717 - 1 := by decide +kernel
theorem c717 : allc 718 := step c716 (Or.inl g717)
theorem g718 : cnt Mo 718 ≤ 4*718 - 1 := by decide +kernel
theorem c718 : allc 719 := step c717 (Or.inl g718)
theorem g719 : cnt Mo 719 ≤ 4*719 - 1 := by decide +kernel
theorem c719 : allc 720 := step c718 (Or.inl g719)

end OMA.P_a265733

open OMA.P_a265733 in
theorem OMA.solution : OMA.R_oeis_a265733_R1.H1 := by
  intro n h4 hp _
  have h720 : n < 720 := hp
  exact chk_ok n h4 (c719 n h4 h720)
