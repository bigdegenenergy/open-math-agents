import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib.Tactic
import Mathlib.Data.List.Dedup

/-! Supplier factors of the least remaining prime in a stripped unitary-perfect balance.

Port of the merged proof of the sibling `...R2.H2.R1.H2.R1.H2.R1.H2.R2.H3` on main (its
SupplierSearch framework: the kernel search of @PastaPastaPasta as replicated for @frabaey),
with the banned set, the two initial states (23 present or 31 present, 37 absent) and the
finite certificates regenerated for this case. -/
namespace SupplierSearch
open Finset

structure Node where
  num : ℕ
  den : ℕ
  floor : ℕ
  supplies : List ℕ
  deriving DecidableEq

def banned : Finset ℕ := {2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661}
def upProd (Q : Finset ℕ) : ℕ := ∏ q ∈ Q,(q+1)
def dnProd (Q : Finset ℕ) : ℕ := ∏ q ∈ Q,q

def lowerNum : ℕ := 1186569 * 2^128
def lowerDen : ℕ := 1048576 * (2^128+1)

structure Realizes (s : Node) (Q : Finset ℕ) : Prop where
  primes : ∀ q ∈ Q, q.Prime ∧ s.floor ≤ q ∧ q ∉ banned
  suppliers : ∀ p ∈ s.supplies,p.Prime
  den_pos : 0 < s.den
  lower : lowerNum * s.den * dnProd Q ≤ lowerDen * s.num * upProd Q
  upper : 1048576 * s.num * upProd Q < 1186569 * s.den * dnProd Q
  divides : ∃ k : ℕ, upProd Q ∣ 2^k * s.supplies.prod * dnProd Q

def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | p::ps => (splits ps).map (fun (d,F) => (d,p::F)) ++
      (splits ps).map (fun (d,F) => (p*d,F))

theorem split_exists (F : List ℕ) (hp : ∀ p ∈ F,p.Prime) {d : ℕ} (hd : d ∣ F.prod) :
    ∃ G, (d,G) ∈ splits F ∧ F.prod=d*G.prod ∧ ∀ p ∈ G,p.Prime := by
  induction F generalizing d with
  | nil =>
    have e : d=1 := Nat.dvd_one.mp hd
    subst d
    exact ⟨[],by simp [splits],by simp,by simp⟩
  | cons p F ih =>
    have prime := hp p (by simp)
    have primeF : ∀ r ∈ F,r.Prime := fun r hr => hp r (by simp [hr])
    rw [List.prod_cons] at hd
    by_cases h : p∣d
    · obtain ⟨t,rfl⟩ := h
      have hd' := (Nat.mul_dvd_mul_iff_left prime.pos).mp hd
      obtain ⟨G,hG,eq,pg⟩ := ih primeF hd'
      refine ⟨G,?_,?_,pg⟩
      · apply List.mem_append_right
        exact List.mem_map.mpr ⟨(t,G),hG,rfl⟩
      · simp [eq,Nat.mul_assoc]
    · have cop : p.Coprime d := prime.coprime_iff_not_dvd.mpr h
      have hd' := cop.symm.dvd_of_dvd_mul_left hd
      obtain ⟨G,hG,eq,pg⟩ := ih primeF hd'
      refine ⟨p::G,?_,?_,?_⟩
      · apply List.mem_append_left
        exact List.mem_map.mpr ⟨(d,G),hG,rfl⟩
      · simp [eq]; ring
      · simpa [prime] using pg

theorem least_supplies {s : Node} {Q : Finset ℕ} (h : Realizes s Q) {q : ℕ} (hq : q∈Q)
    (least : ∀ p∈Q,q≤p) : ∃ (i d : ℕ) (F : List ℕ),
      q+1=2^i*d ∧ 0 < i ∧ (d,F)∈splits s.supplies ∧ s.supplies.prod=d*F.prod ∧ ∀ p∈F,p.Prime := by
  obtain ⟨i,d,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (n:=q+1) (by omega)
  have qp := (h.primes q hq).1
  have q2 : q ≠ 2 := fun e => (h.primes q hq).2.2 (by simp [banned,e])
  have ip : 0 < i := by
    by_contra! hz
    have z : i=0 := by omega
    simp [z] at eq
    have ev := (qp.odd_of_ne_two q2).add_one
    exact (Nat.not_even_iff_odd.mpr odd) (eq ▸ ev)
  have dpos := odd.pos
  have twice : 2*d≤q+1 := calc
    _ ≤ 2^i*d := Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right (n:=2) (by decide) ip)
    _ = _ := eq.symm
  have dl : d<q := by have := qp.two_le; omega
  have copQ : d.Coprime (dnProd Q) := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((h.primes p hp).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dpos (dl.trans_le (least p hp)))).symm
  obtain ⟨k,hdiv⟩ := h.divides
  have dd : d∣upProd Q := dvd_trans (by rw [eq]; exact dvd_mul_left _ _) (Finset.dvd_prod_of_mem (fun p => p+1) hq)
  have cop2 := odd.coprime_two_left.symm.pow_right k
  have fdiv : d∣s.supplies.prod := by
    have j := copQ.dvd_of_dvd_mul_right (dd.trans hdiv)
    exact cop2.dvd_of_dvd_mul_left j
  obtain ⟨F,mem,pr,sp⟩ := split_exists _ h.suppliers fdiv
  exact ⟨i,d,F,eq,ip,mem,pr,sp⟩

end SupplierSearch

/- Uniform telescoping bound for primes one less than a power of two above a cutoff. -/
namespace SupplierSearch
open Finset
def term (k : ℕ) : ℚ := (2:ℚ)^k / ((2:ℚ)^k-2)
def cap (k : ℕ) : ℚ := (2:ℚ)^k / ((2:ℚ)^k-4)
def exponent (q : ℕ) := Nat.log 2 (q+1)
def pureTail (q : ℕ) : Prop := 2 ^ exponent q = q+1
instance (q : ℕ) : Decidable (pureTail q) := inferInstanceAs (Decidable (_ = _))
def tailPrice (q : ℕ) : ℚ := if pureTail q then term (exponent q) else 1

theorem powbig {k : ℕ} (hk : 3 ≤ k) : (8:ℚ) ≤ 2 ^ k := by
  calc
    _ = (2:ℚ)^3 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk

theorem one_term {k : ℕ} (hk : 3 ≤ k) : 1 ≤ term k := by
  have h := powbig hk
  apply (le_div_iff₀ (by linarith : 0 < (2:ℚ)^k-2)).mpr
  linarith

theorem one_cap {k : ℕ} (hk : 3 ≤ k) : 1 ≤ cap k := by
  have h := powbig hk
  apply (le_div_iff₀ (by linarith : 0 < (2:ℚ)^k-4)).mpr
  linarith

theorem pay {k : ℕ} (hk : 3 ≤ k) : term k * cap (k+1) ≤ cap k := by
  have h := powbig hk
  unfold term cap
  rw [pow_succ]
  set x := (2:ℚ)^k
  change 8 ≤ x at h
  have h1 : 0 < x-2 := by linarith
  have h2 : 0 < 2*x-4 := by linarith
  have h3 : 0 < x-4 := by linarith
  rw [mul_comm x 2]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
  nlinarith

theorem range_pay (K N : ℕ) (hk : 3≤K) (hn : K≤N) : (∏ k ∈ Ico K N, term k) * cap N ≤ cap K := by
  induction N,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn, mul_assoc]
    have hp : 0 ≤ ∏ k ∈ Ico K n, term k := Finset.prod_nonneg fun k hk =>
      (one_term (by have := (Finset.mem_Ico.mp hk).1; omega)).trans' (by norm_num)
    exact (mul_le_mul_of_nonneg_left (pay (by omega)) hp).trans ih

theorem price_index {k q : ℕ} (h : 2^k < q) (hp : pureTail q) : k+1 ≤ exponent q := by
  by_contra! e
  have small := Nat.pow_le_pow_right (n:=2) (by decide) (show exponent q ≤ k by omega)
  change 2 ^ exponent q = q+1 at hp
  omega

theorem tail_ge {k q : ℕ} (hk : 3≤k) (high : 2^k<q) : 1 ≤ tailPrice q := by
  unfold tailPrice
  split
  · exact one_term (by have := price_index high ‹pureTail q›; omega)
  · rfl

theorem total_tail (k : ℕ) (hk : 3≤k) (Q : Finset ℕ) (high : ∀ q∈Q, 2^k<q) : (∏ q ∈ Q,tailPrice q) ≤ cap (k+1) := by
  classical
  let U := Q.filter pureTail
  let K := U.image exponent
  let N := k+1+K.sup id+1
  have hN : k+1≤N := by dsimp [N]; omega
  have inc : K ⊆ Ico (k+1) N := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    have bound := Finset.le_sup (s:=K) (f:=id) hv
    exact Finset.mem_Ico.mpr ⟨price_index (high q (Finset.mem_filter.mp hq).1) (Finset.mem_filter.mp hq).2,by simpa [N] using (show exponent q < k+1+K.sup id+1 by dsimp at bound; omega)⟩
  have inj : Set.InjOn exponent (↑U : Set ℕ) := by
    intro a ha b hb he
    have h₁ : 2 ^ exponent a = a+1 := (Finset.mem_filter.mp ha).2
    have h₂ : 2 ^ exponent b = b+1 := (Finset.mem_filter.mp hb).2
    rw [he] at h₁
    omega
  calc
    _ = ∏ q ∈ U,term (exponent q) := by simp [U,tailPrice,Finset.prod_filter]
    _ = ∏ k ∈ K,term k := (Finset.prod_image inj).symm
    _ ≤ ∏ k ∈ Ico (k+1) N,term k := Finset.prod_le_prod_of_subset_of_one_le inc
      (fun k h => (one_term (by have := (Finset.mem_Ico.mp (inc h)).1; omega)).trans' (by norm_num))
      (fun k h _ => one_term (by have := (Finset.mem_Ico.mp h).1; omega))
    _ ≤ (∏ k ∈ Ico (k+1) N,term k)*cap N := by
      apply le_mul_of_one_le_right (Finset.prod_nonneg (fun k h => (one_term (by have := (Finset.mem_Ico.mp h).1; omega)).trans' (by norm_num))) (one_cap (by omega))
    _ ≤ cap (k+1) := range_pay (k+1) N (by omega) hN

end SupplierSearch

/- A uniform upper bound on the remaining abundance if every remaining prime exceeds a given cutoff. -/
namespace SupplierSearch
open Finset

def lim (b : ℕ) : ℚ := 1 + 2 / (b : ℚ)
def ordinary (n : ℕ) : ℚ := 1 + 1 / ((n-1 : ℕ) : ℚ)
def weight (b p : ℕ) : ℚ := if p=2 then 1 else min (lim b) (ordinary p)
def mass (b : ℕ) (n : ℕ) : ℚ := if n=0 then 0 else (n.primeFactorsList.map (weight b)).prod

theorem weight_ge (b p : ℕ) : 1 ≤ weight b p := by
  unfold weight ordinary lim
  split
  · exact le_rfl
  · exact le_min (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem mass_mul (bound : ℕ) (a b : ℕ) : mass bound (a*b) = mass bound a * mass bound b := by
  by_cases ha : a = 0
  · simp [ha,mass]
  by_cases hb : b = 0
  · simp [hb,mass]
  simp only [mass, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  have e := (Nat.perm_primeFactorsList_mul ha hb).map (weight bound)
  simpa using e.prod_eq

def Φ (b : ℕ) : ℕ →* ℚ where
  toFun := (mass b)
  map_one' := by simp [mass]
  map_mul' := (mass_mul b)

theorem prime_weight (b : ℕ) {p : ℕ} (h : p.Prime) : Φ b p = weight b p := by
  change mass b p = _
  simp [mass, h.ne_zero,Nat.primeFactorsList_prime h]

theorem mass_one_le (b : ℕ) (n : ℕ) (hn : n ≠ 0) : 1 ≤ Φ b n := by
  change 1 ≤ mass b n
  rw [mass,if_neg hn]
  generalize n.primeFactorsList = L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (weight_ge b p) ih

theorem weight_divisor (b : ℕ) {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ∣ n) : weight b p ≤ Φ b n := by
  obtain ⟨k,rfl⟩ := h
  rw [map_mul,prime_weight b hp]
  have := mass_one_le b k (fun h => hn (by simp [h]))
  have := weight_ge b p
  nlinarith


theorem proper_ratio {p q : ℕ} (hp : 2≤p) (hq : 2≤q) (h : 2*p≤q+1) :
    ((q:ℚ)+1)/((q:ℚ)-1) ≤ ordinary p := by
  unfold ordinary
  rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
  have hq' : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  have hp' : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have h1 := sub_pos.mpr hq'
  have h2 := sub_pos.mpr hp'
  have hv : 2*(p:ℚ)≤q+1 := by exact_mod_cast h
  have eq : 1+1/((p:ℚ)-1)=(p:ℚ)/((p:ℚ)-1) := by field_simp; ring
  rw [eq, div_le_div_iff₀ h1 h2]
  nlinarith


theorem weight_max (b p : ℕ) : weight b p ≤ lim b := by
  unfold weight; split
  · unfold lim; exact le_add_of_nonneg_right (by positivity)
  · apply min_le_left

theorem supply_budget (b : ℕ) (F : List ℕ) (h : ∀p∈F,p.Prime) :
    Φ b F.prod ≤ (lim b)^F.length := by
  induction F with
  | nil => simp
  | cons p F ih =>
    simp only [List.prod_cons,List.length_cons,map_mul,pow_succ]
    rw [prime_weight b (h p (by simp)),mul_comm ((lim b)^_)]
    exact mul_le_mul (weight_max b p) (ih (fun q hq => h q (by simp [hq])))
      ((mass_one_le b _ (List.prod_ne_zero (by simpa using (fun h0 => (h 0 (by simp [h0])).ne_zero rfl)))).trans' (by norm_num))
      (by unfold lim; positivity)

theorem local_price {k q : ℕ} (hk : 3≤k) (qp : q.Prime) (big : 2^k<q) :
    ((q:ℚ)+1)*weight (2^k) q ≤ (q:ℚ)*Φ (2^k) (q+1)*tailPrice q := by
  let b : ℕ := 2^k
  have bpos : 0<b := pow_pos (by decide) _
  have b8 : 8≤b := calc
    _ = 2^3 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have qb : b<q := big
  have qq : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  have denom := sub_pos.mpr qq
  have algebra : ((q:ℚ)+1)*ordinary q = q*(((q:ℚ)+1)/((q:ℚ)-1)) := by
    unfold ordinary
    rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    field_simp; ring
  have reduce : ((q:ℚ)+1)*weight b q ≤ q*(((q:ℚ)+1)/((q:ℚ)-1)) := by
    rw [← algebra,weight,if_neg (by omega : q≠2)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  apply reduce.trans
  have mass1 := mass_one_le b (q+1) (by omega)
  by_cases pure : pureTail q
  · have r : (2:ℚ)^(exponent q)=(q:ℚ)+1 := by exact_mod_cast (show 2^(exponent q)=q+1 from pure)
    have eq : tailPrice q=((q:ℚ)+1)/((q:ℚ)-1) := by
      rw [tailPrice,if_pos pure,term,r]; congr 1 <;> ring
    rw [← eq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) mass1) ((tail_ge hk big).trans' (by norm_num))
  have fac : ∃ p : ℕ, p.Prime ∧ p∣q+1 ∧ p≠2 := by
    by_contra! no
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) (n:=q+1) (by omega) (fun {d} hd h => no d hd h)
    apply pure
    unfold pureTail exponent
    conv_lhs => arg 2; rw [hpow, Nat.log_pow (by decide : 1<2)]
    exact hpow.symm
  obtain ⟨p,hp,hd,hn⟩ := fac
  have doubled : 2*p ∣ q+1 := (hp.odd_of_ne_two hn).coprime_two_left.mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (qp.odd_of_ne_two (by omega)).add_one) hd
  have ratio : ((q:ℚ)+1)/((q:ℚ)-1) ≤ weight b p := by
    rw [weight,if_neg hn]
    apply le_min _ (proper_ratio hp.two_le qp.two_le (Nat.le_of_dvd (by omega) doubled))
    unfold lim
    have bp : 0<(b:ℚ) := by exact_mod_cast bpos
    have small : (b:ℚ)+1≤q := by exact_mod_cast qb
    rw [div_le_iff₀ denom]; field_simp; nlinarith
  rw [tailPrice,if_neg pure,mul_one]
  exact mul_le_mul_of_nonneg_left (ratio.trans (weight_divisor b hp (by omega) hd)) (by positivity)

end SupplierSearch

/- A finite cutoff for the least remaining prime. -/
namespace SupplierSearch
open Finset

def budgetOK (s : Node) (k : ℕ) : Prop :=
  (s.num:ℚ) * (lim (2^k))^s.supplies.length * cap (k+1) * lowerDen < (s.den:ℚ) * lowerNum
instance (s : Node) (k : ℕ) : Decidable (budgetOK s k) := inferInstanceAs (Decidable (_ < _))

theorem below_cut {s : Node} {Q : Finset ℕ} (h : Realizes s Q) {k : ℕ} (hk : 3≤k)
    (budget : budgetOK s k) : ∃ q ∈ Q,q≤2^k := by
  classical
  by_contra! high
  let b := 2^k
  let A : ℚ := ∏ q ∈ Q,((q:ℚ)+1)
  let B : ℚ := ∏ q ∈ Q,(q:ℚ)
  let W : ℚ := ∏ q ∈ Q,weight b q
  let P : ℚ := ∏ q ∈ Q,Φ b (q+1)
  let T : ℚ := ∏ q ∈ Q,tailPrice q
  have bp : 0<B := Finset.prod_pos (fun q hq => by exact_mod_cast (h.primes q hq).1.pos)
  have wp : 0<W := Finset.prod_pos (fun q _ => lt_of_lt_of_le (by norm_num) (weight_ge b q))
  have tp : 0≤T := Finset.prod_nonneg (fun q hq => (tail_ge hk (high q hq)).trans' (by norm_num))
  have rhs : Φ b (dnProd Q)=W := by
    rw [dnProd,map_prod]; exact Finset.prod_congr rfl (fun q hq => prime_weight b (h.primes q hq).1)
  have lhs : Φ b (upProd Q)=P := by rw [upProd,map_prod]
  have ph2 : Φ b 2=1 := by rw [prime_weight b Nat.prime_two]; simp [weight]
  obtain ⟨j,e⟩ := h.divides
  obtain ⟨D,eq⟩ := e
  have posF : s.supplies.prod ≠ 0 := List.prod_ne_zero (by intro h0; exact (h.suppliers 0 h0).ne_zero rfl)
  have posB : dnProd Q ≠ 0 := (Finset.prod_ne_zero_iff.mpr (fun q hq => (h.primes q hq).1.ne_zero))
  have posD : D≠0 := by intro z; simp [z,pow_ne_zero j (by decide : 2≠0),posF,posB] at eq
  have weighted := congrArg (Φ b) eq
  simp only [map_mul,map_pow,ph2,one_pow,one_mul,lhs,rhs] at weighted
  have p0 : 0≤P := Finset.prod_nonneg (fun q _ => (mass_one_le _ _ (by omega)).trans' (by norm_num))
  have pm : P≤Φ b s.supplies.prod*W := by
    rw [weighted]; exact le_mul_of_one_le_right p0 (mass_one_le _ _ posD)
  have per : A*W ≤ B*P*T := by
    dsimp [A,W,B,P,T]
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun q _ => mul_nonneg (by positivity) ((weight_ge _ _).trans' (by norm_num)))
      (fun q hq => local_price hk (h.primes q hq).1 (high q hq))
  have aw : A*W ≤ (B*(Φ b s.supplies.prod*T))*W := calc
    _ ≤ B*P*T := per
    _ ≤ B*(Φ b s.supplies.prod*W)*T := by gcongr
    _ = _ := by ring
  have upper0 := (mul_le_mul_iff_left₀ wp).mp aw
  have upper : A ≤ B*((lim b)^s.supplies.length * cap (k+1)) := by
    apply upper0.trans
    have sB := supply_budget b s.supplies h.suppliers
    have tB := total_tail k hk Q high
    apply mul_le_mul_of_nonneg_left _ bp.le
    exact mul_le_mul sB tB tp (pow_nonneg (by unfold lim; positivity) _)
  have castA : (upProd Q : ℚ)=A := by simp [upProd,A]
  have castB : (dnProd Q : ℚ)=B := by simp [dnProd,B]
  have low : (lowerNum:ℚ)*s.den*B ≤ (lowerDen:ℚ)*s.num*A := by
    rw [←castA,←castB]; exact_mod_cast h.lower
  change (s.num:ℚ) * (lim b)^s.supplies.length * cap (k+1) * lowerDen < (s.den:ℚ)*lowerNum at budget
  have u := mul_le_mul_of_nonneg_left upper (show 0≤(lowerDen:ℚ)*s.num by positivity)
  have v := mul_lt_mul_of_pos_right budget bp
  nlinarith only [u,v,low]

end SupplierSearch

/- Peeling a prime preserves the stripped balance and both ratio inequalities. -/
namespace SupplierSearch
open Finset

def child (s : Node) (q : ℕ) (F : List ℕ) : Node :=
  ⟨s.num*(q+1),s.den*q,q+1,q::F⟩

theorem peel {s : Node} {Q : Finset ℕ} (h : Realizes s Q) {q i d : ℕ} {F : List ℕ}
    (hq : q∈Q) (least : ∀ r∈Q,q≤r) (eq : q+1=2^i*d)
    (feq : s.supplies.prod=d*F.prod) (fp : ∀ p∈F,p.Prime) :
    Realizes (child s q F) (Q.erase q) := by
  classical
  let R := Q.erase q
  have up : upProd Q=(q+1)*upProd R := (Finset.mul_prod_erase Q (fun r=>r+1) hq).symm
  have dn : dnProd Q=q*dnProd R := (Finset.mul_prod_erase Q id hq).symm
  have dp : 0<d := Nat.pos_of_ne_zero (by intro e; simp [e] at eq)
  have qp := (h.primes q hq).1
  constructor
  · intro r hr; obtain ⟨rn,rm⟩ := Finset.mem_erase.mp hr
    have l := least r rm
    exact ⟨(h.primes r rm).1,(show q+1≤r by omega),(h.primes r rm).2.2⟩
  · intro p hp; change p∈q::F at hp; rcases List.mem_cons.mp hp with rfl|mem
    · exact qp
    · exact fp p mem
  · exact Nat.mul_pos h.den_pos qp.pos
  · have u := h.lower; rw [up,dn] at u
    change lowerNum*(s.den*q)*dnProd R ≤ lowerDen*(s.num*(q+1))*upProd R
    simpa only [Nat.mul_assoc] using u
  · have u := h.upper; rw [up,dn] at u
    change 1048576*(s.num*(q+1))*upProd R < 1186569*(s.den*q)*dnProd R
    simpa only [Nat.mul_assoc] using u
  · obtain ⟨k,D,w⟩ := h.divides
    rw [up,dn,feq,eq] at w
    refine ⟨k,2^i*D,?_⟩
    change 2^k*(q*F.prod)*dnProd R=upProd R*(2^i*D)
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^k*(d*F.prod)*(q*dnProd R) := by ring
      _ = (2^i*d*upProd R)*D := w
      _ = _ := by ring

theorem strict_ratio {s : Node} {Q : Finset ℕ} (h : Realizes s Q) :
    1048576*s.num < 1186569*s.den := by
  have dn : 0<dnProd Q := Finset.prod_pos (fun q hq => (h.primes q hq).1.pos)
  have cmp : dnProd Q ≤ upProd Q := Finset.prod_le_prod' (fun q _ => Nat.le_succ q)
  exact (Nat.mul_lt_mul_right dn).mp ((Nat.mul_le_mul_left _ cmp).trans_lt h.upper)

end SupplierSearch


/- The exact initial supplier state after 23 and the mandatory factor 257 are stripped. -/
namespace SupplierSearch
open Finset

def rootA : Node := ⟨24,23,3,[3,3,3,3,19,23]⟩

theorem startA {m : ℕ} {Q : Finset ℕ} (hm : 128 ≤ m) (hm8 : m%16=8)
    (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3 ∧ q∉({5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ))
    (e : (2^m+1)*2097152*(∏ q∈Q,(q+1))=2^(m+1)*1186569*(∏ q∈Q,q))
    (yp : 23∈Q) (n1 : 31∉Q) (n2 : 37∉Q) :
    Realizes rootA (Q.erase 23) := by
  classical
  let R := Q.erase 23
  have up1 : upProd Q=24*upProd R := (mul_prod_erase Q (fun q : ℕ=>q+1) yp).symm
  have dn1 : dnProd Q=23*dnProd R := (mul_prod_erase Q id yp).symm
  change (2^m+1)*2097152*upProd Q=2^(m+1)*1186569*dnProd Q at e
  rw [up1,dn1] at e
  let X : ℕ := 2^m
  let A := 1048576*24*upProd R
  let B := 1186569*23*dnProd R
  have eq : (X+1)*A=X*B := by
    rw [pow_succ] at e
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    dsimp [X,A,B]; linarith only [e]
  have xp : 0<X := pow_pos (by decide) _
  have ap : 0<A := Nat.mul_pos (by decide) (Finset.prod_pos fun i _ => Nat.succ_pos i)
  have ab : A<B := (Nat.mul_lt_mul_left xp).mp (by rw [← eq]; simpa [Nat.add_mul] using (Nat.lt_add_of_pos_right ap : X*A<X*A+A))
  have xhi : 2^128≤X := Nat.pow_le_pow_right (by decide) hm
  have low : 2^128*B ≤ (2^128+1)*A := by
    apply (mul_le_mul_iff_right₀ xp).mp
    calc
      _ = 2^128*((X+1)*A) := by rw [eq]; ring
      _ ≤ X*((2^128+1)*A) := by
        have aux := Nat.mul_le_mul_right A xhi
        nlinarith only [aux]
  have div257 : 257∣2^m+1 := by
    have odd : Odd (2*(m/16)+1) := ⟨m/16,by omega⟩
    have h := odd.nat_add_dvd_pow_add_pow (256:ℕ) 1
    rw [one_pow] at h
    rw [show m=8*(2*(m/16)+1) by omega,pow_mul]
    exact h
  obtain ⟨t,ht⟩ := div257
  constructor
  · intro q hq
    obtain ⟨nep,hq0⟩ := mem_erase.mp hq
    obtain ⟨prime,n2',n3,hb⟩ := hQ q hq0
    refine ⟨prime,(by change 3≤q; have := prime.two_le; omega),?_⟩
    have na1 : q≠31 := fun z => n1 (z ▸ hq0)
    have na2 : q≠37 := fun z => n2 (z ▸ hq0)
    simp only [banned,mem_insert,mem_singleton,not_or] at hb ⊢
    tauto
  · intro p hp
    change p∈[3,3,3,3,19,23] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · decide
  · change lowerNum*23*dnProd R ≤ lowerDen*24*upProd R
    dsimp [A,B] at low; unfold lowerNum lowerDen; linarith only [low]
  · exact ab
  · refine ⟨m+1,t*16777216,?_⟩
    change 2^(m+1)*35397*dnProd R=upProd R*(t*16777216)
    rw [ht] at e
    linarith only [e]

end SupplierSearch


/- The exact initial supplier state after 31 and the mandatory factor 257 are stripped. -/
namespace SupplierSearch
open Finset

def rootB : Node := ⟨32,31,3,[3,3,3,3,3,19,31]⟩

theorem startB {m : ℕ} {Q : Finset ℕ} (hm : 128 ≤ m) (hm8 : m%16=8)
    (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3 ∧ q∉({5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ))
    (e : (2^m+1)*2097152*(∏ q∈Q,(q+1))=2^(m+1)*1186569*(∏ q∈Q,q))
    (yp : 31∈Q) (n1 : 23∉Q) (n2 : 37∉Q) :
    Realizes rootB (Q.erase 31) := by
  classical
  let R := Q.erase 31
  have up1 : upProd Q=32*upProd R := (mul_prod_erase Q (fun q : ℕ=>q+1) yp).symm
  have dn1 : dnProd Q=31*dnProd R := (mul_prod_erase Q id yp).symm
  change (2^m+1)*2097152*upProd Q=2^(m+1)*1186569*dnProd Q at e
  rw [up1,dn1] at e
  let X : ℕ := 2^m
  let A := 1048576*32*upProd R
  let B := 1186569*31*dnProd R
  have eq : (X+1)*A=X*B := by
    rw [pow_succ] at e
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    dsimp [X,A,B]; linarith only [e]
  have xp : 0<X := pow_pos (by decide) _
  have ap : 0<A := Nat.mul_pos (by decide) (Finset.prod_pos fun i _ => Nat.succ_pos i)
  have ab : A<B := (Nat.mul_lt_mul_left xp).mp (by rw [← eq]; simpa [Nat.add_mul] using (Nat.lt_add_of_pos_right ap : X*A<X*A+A))
  have xhi : 2^128≤X := Nat.pow_le_pow_right (by decide) hm
  have low : 2^128*B ≤ (2^128+1)*A := by
    apply (mul_le_mul_iff_right₀ xp).mp
    calc
      _ = 2^128*((X+1)*A) := by rw [eq]; ring
      _ ≤ X*((2^128+1)*A) := by
        have aux := Nat.mul_le_mul_right A xhi
        nlinarith only [aux]
  have div257 : 257∣2^m+1 := by
    have odd : Odd (2*(m/16)+1) := ⟨m/16,by omega⟩
    have h := odd.nat_add_dvd_pow_add_pow (256:ℕ) 1
    rw [one_pow] at h
    rw [show m=8*(2*(m/16)+1) by omega,pow_mul]
    exact h
  obtain ⟨t,ht⟩ := div257
  constructor
  · intro q hq
    obtain ⟨nep,hq0⟩ := mem_erase.mp hq
    obtain ⟨prime,n2',n3,hb⟩ := hQ q hq0
    refine ⟨prime,(by change 3≤q; have := prime.two_le; omega),?_⟩
    have na1 : q≠23 := fun z => n1 (z ▸ hq0)
    have na2 : q≠37 := fun z => n2 (z ▸ hq0)
    simp only [banned,mem_insert,mem_singleton,not_or] at hb ⊢
    tauto
  · intro p hp
    change p∈[3,3,3,3,3,19,31] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · decide
  · change lowerNum*31*dnProd R ≤ lowerDen*32*upProd R
    dsimp [A,B] at low; unfold lowerNum lowerDen; linarith only [low]
  · exact ab
  · refine ⟨m+1,t*67108864,?_⟩
    change 2^(m+1)*143127*dnProd R=upProd R*(t*67108864)
    rw [ht] at e
    linarith only [e]

end SupplierSearch

/- Compare the bound by natural-number products without constructing rational powers. -/
namespace SupplierSearch

def fastOK (s : Node) (k : ℕ) : Bool :=
  let b := 2^k
  let n := s.supplies.length
  decide (s.num*(b+2)^n*b*lowerDen < s.den*lowerNum*b^n*(b-2))

theorem fast_sound {s : Node} {k : ℕ} (hk : 3≤k) (ok : fastOK s k=true) : budgetOK s k := by
  let b : ℕ := 2^k
  let n := s.supplies.length
  have b8 : 8≤b := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have r8 : (8:ℚ)≤b := by exact_mod_cast b8
  have bpos : (0:ℚ)<b := by linarith
  have dpos : (0:ℚ)<(b:ℚ)-2 := by linarith
  have lf : lim b=((b:ℚ)+2)/b := by unfold lim; field_simp
  have capid : cap (k+1)=(b:ℚ)/((b:ℚ)-2) := by
    unfold cap; rw [pow_succ]
    have cast : (2:ℚ)^k=b := by dsimp [b]; norm_cast
    rw [cast]; apply (div_eq_div_iff (by linarith : (b:ℚ)*2-4≠0) (ne_of_gt dpos)).mpr; ring
  have h : s.num*(b+2)^n*b*lowerDen < s.den*lowerNum*b^n*(b-2) := of_decide_eq_true ok
  have cast := (show (s.num:ℚ)*((b:ℚ)+2)^n*b*lowerDen < (s.den:ℚ)*lowerNum*(b:ℚ)^n*((b-2:ℕ):ℚ) by exact_mod_cast h)
  rw [Nat.cast_sub (by omega : 2≤b),Nat.cast_ofNat] at cast
  change (s.num:ℚ)*(lim b)^n*cap (k+1)*lowerDen < (s.den:ℚ)*lowerNum
  rw [lf,capid,div_pow]
  field_simp
  linarith only [cast]

end SupplierSearch

/- A finite certificate checks every possible least prime of the remaining set. -/
namespace SupplierSearch
open Finset

def minQ (s : Node) : ℕ := max s.floor (1048576*s.num/(1186569*s.den-1048576*s.num)+1)

theorem minQ_le {s : Node} {R : Finset ℕ} {q : ℕ} {F : List ℕ}
    (parent : 1048576*s.num < 1186569*s.den) (lower : s.floor≤q)
    (rep : Realizes (child s q F) R) : minQ s ≤ q := by
  apply max_le lower
  have ratio := strict_ratio rep
  change 1048576*(s.num*(q+1)) < 1186569*(s.den*q) at ratio
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<1186569*s.den-1048576*s.num)).mpr
  rw [Nat.mul_sub]
  apply Nat.lt_sub_of_add_lt
  linarith only [ratio]

def possible (witness : ℕ → ℕ) (q : ℕ) : Bool :=
  let p := witness q
  !(decide (1<p ∧ p<q ∧ q%p=0))

theorem possible_prime (witness : ℕ → ℕ) {q : ℕ} (h : q.Prime) : possible witness q = true := by
  simp only [possible,Bool.not_eq_true',decide_eq_false_iff_not]
  rintro ⟨one,small,div⟩
  rcases h.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero div) with e|e <;> omega

def divisors : List ℕ → List ℕ
  | [] => [1]
  | p::F =>
    let tail := divisors F
    let choices := tail ++ tail.map (p*·)
    if p∈F then choices.dedup else choices

theorem divisor_mem (F : List ℕ) {d : ℕ} {G : List ℕ} (mem : (d,G)∈splits F) : d∈divisors F := by
  induction F generalizing d G with
  | nil => simpa [splits,divisors] using (show d=1 from congrArg Prod.fst (by simpa [splits] using mem : (d,G)=(1,[])))
  | cons p F ih =>
    change (d,G)∈_++_ at mem
    suffices j : d ∈ divisors F ++ (divisors F).map (p*·) by
      unfold divisors; split <;> simpa only [List.mem_dedup] using j
    rcases List.mem_append.mp mem with l|r
    · obtain ⟨⟨v,U⟩,hv,e⟩ := List.mem_map.mp l
      cases e; exact List.mem_append_left _ (ih hv)
    · obtain ⟨⟨v,U⟩,hv,e⟩ := List.mem_map.mp r
      cases e; exact List.mem_append_right _ (List.mem_map.mpr ⟨v,ih hv,rfl⟩)

def remainder : List ℕ → ℕ → List ℕ
  | [],_ => []
  | p::F,d => if d%p=0 then remainder F (d/p) else p::remainder F d

theorem remainder_exact (F : List ℕ) (hp : ∀ p ∈ F,p.Prime) {d : ℕ} (hd : d∣F.prod) :
    F.prod=d*(remainder F d).prod ∧ ∀ p∈remainder F d,p.Prime := by
  induction F generalizing d with
  | nil => have := Nat.dvd_one.mp hd; simp [this,remainder]
  | cons p F ih =>
    have prime := hp p (by simp)
    have primeF : ∀ r∈F,r.Prime := fun r hr => hp r (by simp [hr])
    rw [List.prod_cons] at hd ⊢
    by_cases h : p∣d
    · obtain ⟨t,rfl⟩ := h
      have h0 : (p*t)%p=0 := by simp
      rw [remainder,if_pos h0,Nat.mul_div_cancel_left t prime.pos]
      obtain ⟨e,hs⟩ := ih primeF ((Nat.mul_dvd_mul_iff_left prime.pos).mp hd)
      exact ⟨by rw [e,Nat.mul_assoc],hs⟩
    · have h0 : d%p≠0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
      rw [remainder,if_neg h0,List.prod_cons]
      obtain ⟨e,hs⟩ := ih primeF ((prime.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)
      exact ⟨by rw [e];ring, by simpa [prime] using hs⟩

def kids (witness : ℕ → ℕ) (s : Node) (k : ℕ) : List (ℕ × Node) :=
  let lo := minQ s
  let hi := 2^k
  (divisors s.supplies).flatMap fun d =>
    if hi+1 < 2*d then [] else
    let j := max 1 (Nat.log2 (lo/d))
    let u := Nat.log2 ((hi+1)/d)
    (List.range (u+1-j)).filterMap fun t =>
      let q := 2^(t+j)*d-1
      if lo≤q ∧ q≤hi ∧ q∉banned ∧ possible witness q then
        some (q,child s q (remainder s.supplies d)) else none

theorem next_mem (witness : ℕ → ℕ) {s : Node} {Q : Finset ℕ} (h : Realizes s Q)
    {k : ℕ} (hk : 3≤k) (cut : budgetOK s k) :
    ∃ q n, (q,n) ∈ kids witness s k ∧ Realizes n (Q.erase q) := by
  obtain ⟨r,hr,rb⟩ := below_cut h hk cut
  have ne : Q.Nonempty := ⟨r,hr⟩
  let q := Q.min' ne
  have hq := Q.min'_mem ne
  have least : ∀ p∈Q,q≤p := fun p hp => Q.min'_le p hp
  have small : q≤2^k := (least r hr).trans rb
  obtain ⟨i,d,F,eq,ipos,In,fs,fp⟩ := least_supplies h hq least
  have dr := remainder_exact s.supplies h.suppliers (Dvd.intro F.prod fs.symm)
  have rep := peel h hq least eq dr.1 dr.2
  have lo := minQ_le (strict_ratio h) (h.primes q hq).2.1 rep
  have dp : 0<d := Nat.pos_of_ne_zero (by intro e; simp [e] at eq)
  have dlow : minQ s / d ≤ 2^i := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm d,←eq]; exact lo.trans (Nat.le_succ q)
  have jlo : Nat.log 2 (minQ s / d) ≤ i := by simpa only [Nat.log_pow (by decide : 1<2)] using Nat.log_mono_right (b:=2) dlow
  have phigh : 2^i ≤ q+1 := by rw [eq]; exact Nat.le_mul_of_pos_right _ dp
  have kpos : 0 < 2^k := pow_pos (by decide) _
  have ilim : i≤k+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_succ]; omega
  have tw : 2*d≤2^k+1 := calc
    _ ≤ 2^i*d := Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right (n:=2) (by decide) ipos)
    _ = q+1 := eq.symm
    _ ≤ _ := Nat.succ_le_succ small
  have ipow : 2^i ≤ (2^k+1)/d := (Nat.le_div_iff_mul_le dp).mpr (by rw [←eq]; exact Nat.succ_le_succ small)
  have ub : i ≤ Nat.log2 ((2^k+1)/d) := by
    rw [Nat.log2_eq_log_two]; simpa only [Nat.log_pow (by decide : 1<2)] using Nat.log_mono_right (b:=2) ipow
  have lb : max 1 (Nat.log2 (minQ s/d)) ≤ i := max_le ipos (by simpa [Nat.log2_eq_log_two] using jlo)
  refine ⟨q,child s q (remainder s.supplies d),?_,rep⟩
  apply List.mem_flatMap.mpr
  refine ⟨d,divisor_mem _ In,?_⟩
  simp only [if_neg (not_lt.mpr tw)]
  apply List.mem_filterMap.mpr
  refine ⟨i-max 1 (Nat.log2 (minQ s/d)),List.mem_range.mpr (by omega),?_⟩
  have qeq : 2^i*d-1=q := by omega
  simp only [Nat.sub_add_cancel lb,qeq]
  simp [lo,small,(h.primes q hq).2.2,possible_prime witness (h.primes q hq).1]

end SupplierSearch

/- Each finite subtree may refer to smaller subtrees which have already been checked. -/
namespace SupplierSearch

inductive Certificate where
  | known (i : ℕ)
  | node (k : ℕ) (branches : List (ℕ × Certificate))

def verify (witness : ℕ → ℕ) (stops : List Node) : ℕ → Node → Certificate → Bool
  | 0,_,_ => false
  | _+1,s,.known i => stops[i]? == some s
  | fuel+1,s,.node k edges => decide (3≤k) && fastOK s k &&
      (kids witness s k).all (fun (q,n) =>
        match edges.lookup q with
        | none => false
        | some c => verify witness stops fuel n c)

def EmptyState (s : Node) : Prop := ∀ Q, Realizes s Q → False

theorem verify_sound (witness : ℕ → ℕ) (stops : List Node) (done : ∀ n ∈ stops, EmptyState n)
    (fuel : ℕ) (s : Node) (code : Certificate) (ok : verify witness stops fuel s code = true) : EmptyState s := by
  intro Q h
  induction fuel generalizing s code Q with
  | zero => simp [verify] at ok
  | succ fuel ih =>
    cases code with
    | known i =>
      have eq : stops[i]? = some s := by simpa [verify] using ok
      exact done _ (List.mem_iff_getElem?.mpr ⟨i,eq⟩) Q h
    | node k edges =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨q,n,mem,rep⟩ := next_mem witness h ok.1.1 (fast_sound ok.1.1 ok.1.2)
      have each := List.all_eq_true.mp ok.2 (q,n) mem
      change (match edges.lookup q with | none => false | some c => verify witness stops fuel n c)=true at each
      split at each
      · contradiction
      · exact ih _ _ each _ rep

end SupplierSearch

namespace SupplierSearch
def extraFactor : ℕ → ℕ
  | 15 => 3
  | 35 => 5
  | 91 => 7
  | 93 => 3
  | 95 => 5
  | 105 => 3
  | 123 => 3
  | 141 => 3
  | 143 => 11
  | 161 => 7
  | 185 => 5
  | 187 => 11
  | 215 => 5
  | 247 => 13
  | 253 => 11
  | 255 => 3
  | 273 => 3
  | 287 => 7
  | 301 => 7
  | 323 => 17
  | 341 => 11
  | 451 => 11
  | 455 => 5
  | 561 => 3
  | 731 => 17
  | 851 => 23
  | 903 => 3
  | 1015 => 5
  | 1023 => 3
  | 1131 => 3
  | 1265 => 5
  | 1463 => 7
  | 1785 => 3
  | 2415 => 3
  | 3003 => 3
  | 3055 => 5
  | 3367 => 7
  | 3895 => 5
  | _ => 1

def factor (q : ℕ) : ℕ :=
  let p := q.gcd 614889782588491410
  if 1<p ∧ p<q then p else extraFactor q

end SupplierSearch

namespace SupplierSearch

def sa0 : Node := ⟨147456,137287,128,[127,47,3,3,3,19,23]⟩
def tra0 : Certificate := .node 9 [(367,.node 9 [(383,.node 9 []),(431,.node 8 [])]),(151,.node 9 [(367,.node 9 [(383,.node 9 []),(431,.node 9 [])]),(191,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 []),(281,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]),(383,.node 9 []),(431,.node 9 []),(281,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]),(191,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 []),(227,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 []),(281,.node 9 [(367,.node 9 [])])]),(281,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]),(383,.node 9 []),(137,.node 9 [(151,.node 9 [(191,.node 9 [(383,.node 9 []),(281,.node 9 [])]),(383,.node 9 []),(281,.node 9 [(383,.node 9 [])])]),(191,.node 9 [(383,.node 9 []),(227,.node 9 []),(281,.node 9 [])]),(383,.node 9 []),(227,.node 9 [(383,.node 9 []),(281,.node 9 [])]),(281,.node 9 [(383,.node 9 [])])]),(227,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 []),(281,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]),(431,.node 8 []),(281,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem donea0 : EmptyState sa0 :=
  verify_sound factor [] (by simp) 6 sa0 tra0 (by decide +kernel)

def sa1 : Node := ⟨1613758464,1471853927,152,[151,127,71,47,3,23]⟩
def tra1 : Certificate := .node 9 [(367,.node 9 [(383,.node 10 [(751,.node 10 []),(733,.node 10 [(751,.node 10 [])])])]),(191,.node 10 [(367,.node 10 [(751,.node 10 []),(733,.node 10 [(751,.node 10 [])])]),(751,.node 10 []),(283,.node 10 [(367,.node 10 [(751,.node 10 []),(733,.node 10 [(751,.node 10 [])])]),(751,.node 10 [])])]),(383,.node 9 []),(281,.node 9 [(367,.node 9 []),(283,.node 9 [(367,.node 10 [(733,.node 10 [])])])]),(283,.node 9 [(367,.node 10 [(383,.node 10 [(751,.node 10 []),(733,.node 10 [(751,.node 10 [])])]),(751,.node 10 [(761,.node 10 [])]),(563,.node 9 []),(761,.node 9 []),(733,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])])]),(383,.node 10 [(751,.node 10 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem donea1 : EmptyState sa1 :=
  verify_sound factor [] (by simp) 6 sa1 tra1 (by decide +kernel)

def sa2 : Node := ⟨10616832,9747377,128,[127,71,47,3,19,23]⟩
def tra2 : Certificate := .node 9 [(367,.node 9 [(383,.node 9 [])]),(151,.known 0),(191,.node 9 [(367,.node 9 []),(283,.node 9 [(367,.node 10 [(607,.node 10 [(751,.node 10 []),(733,.node 10 [(751,.node 10 [])])]),(751,.node 10 []),(733,.node 10 [(751,.node 10 [])])])])]),(383,.node 9 []),(137,.node 9 [(151,.node 9 [(283,.node 10 [(751,.node 10 []),(547,.node 10 [(751,.node 10 [])])])]),(283,.node 9 [])]),(227,.node 9 [(367,.node 9 []),(283,.node 9 [(367,.node 9 [])])]),(281,.node 9 [(367,.node 9 []),(283,.node 9 [(367,.node 9 [])])]),(283,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem donea2 : EmptyState sa2 :=
  verify_sound factor [sa1] (by simp [donea1]) 7 sa2 tra2 (by decide +kernel)

def sa3 : Node := ⟨82944,76751,72,[71,47,3,19,23]⟩
def tra3 : Certificate := .node 9 [(127,.known 0),(367,.node 9 [(383,.node 9 [])]),(151,.node 9 [(367,.node 9 [(383,.node 9 [])]),(191,.node 9 [(367,.node 9 []),(283,.node 9 [(367,.node 9 [])])]),(383,.node 9 []),(281,.node 9 [(367,.node 9 []),(283,.node 9 [(367,.node 9 [])])]),(283,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]),(191,.node 9 [(367,.node 9 []),(283,.node 9 [(367,.node 9 [])])]),(383,.node 9 []),(137,.node 9 [(151,.node 9 [(283,.node 9 [])]),(283,.node 9 [])]),(113,.node 9 [(127,.node 9 [(367,.node 9 []),(283,.node 9 [(367,.node 10 [(751,.node 10 []),(733,.node 10 [(751,.node 10 [])])])])]),(367,.node 9 []),(283,.node 9 [(367,.node 9 [])])]),(227,.node 8 []),(281,.node 8 []),(283,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem donea3 : EmptyState sa3 :=
  verify_sound factor [sa2] (by simp [donea2]) 7 sa3 tra3 (by decide +kernel)

def sa4 : Node := ⟨62208,57293,54,[53,47,19,23]⟩
def tra4 : Certificate := .node 8 [(127,.node 9 [(367,.node 9 []),(151,.node 9 [(367,.node 9 []),(211,.node 10 [(367,.node 10 [(751,.node 10 []),(421,.node 10 [(751,.node 10 []),(733,.node 10 [(751,.node 10 [])])]),(733,.node 10 [(751,.node 10 [])])]),(751,.node 10 []),(421,.node 10 [(751,.node 10 [])])])]),(211,.node 9 [(367,.node 9 [(421,.node 9 [])]),(421,.node 9 [])])]),(151,.node 9 [(367,.node 9 []),(211,.node 9 [(367,.node 9 [(421,.node 9 [])]),(421,.node 9 [])])]),(211,.node 9 [(367,.node 9 [(421,.node 9 [])]),(421,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem donea4 : EmptyState sa4 :=
  verify_sound factor [] (by simp) 8 sa4 tra4 (by decide +kernel)

def sa5 : Node := ⟨1152,1081,48,[47,3,3,3,19,23]⟩
def tra5 : Certificate := .node 8 [(127,.known 0),(151,.node 9 [(367,.node 9 [(383,.node 9 []),(431,.node 8 [])]),(191,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 []),(281,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]),(383,.node 9 []),(431,.node 8 []),(281,.node 8 [])]),(191,.node 8 [(227,.node 8 [])]),(137,.node 8 [(151,.node 9 [(191,.node 9 [(383,.node 9 []),(281,.node 9 [])]),(383,.node 9 []),(281,.node 8 [])]),(191,.node 8 [(227,.node 8 [])]),(227,.node 8 [])]),(113,.node 8 [(127,.node 9 [(367,.node 9 [(383,.node 9 [])]),(191,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 []),(281,.node 9 [(367,.node 9 [])])]),(383,.node 9 []),(137,.node 9 [(191,.node 9 []),(383,.node 9 []),(281,.node 9 [])]),(281,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]),(191,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 []),(281,.node 8 [])]),(137,.node 8 [(191,.node 9 [])])]),(227,.node 8 []),(71,.known 1),(53,.known 2),(107,.node 8 [(127,.node 9 [(367,.node 9 []),(151,.node 9 [(367,.node 9 [])])]),(151,.node 8 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem donea5 : EmptyState sa5 :=
  verify_sound factor [sa0,sa3,sa4] (by simp [donea0,donea3,donea4]) 6 sa5 tra5 (by decide +kernel)

def sa6 : Node := ⟨221184,207391,128,[127,71,3,3,19,23]⟩
def tra6 : Certificate := .node 8 [(151,.node 9 [(367,.node 9 [(383,.node 9 [])]),(191,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 []),(283,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]),(383,.node 9 []),(283,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]),(191,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 []),(227,.node 8 []),(283,.node 9 [(367,.node 9 [(383,.node 9 [])]),(383,.node 9 [])])]),(137,.node 8 [(151,.node 9 [(191,.node 9 [(283,.node 9 [])]),(383,.node 9 []),(283,.node 9 [(383,.node 9 [])])]),(191,.node 9 [(283,.node 9 [])]),(227,.node 8 [])]),(227,.node 8 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem donea6 : EmptyState sa6 :=
  verify_sound factor [] (by simp) 6 sa6 tra6 (by decide +kernel)

def sa7 : Node := ⟨1296,1219,54,[53,3,19,23]⟩
def tra7 : Certificate := .node 8 [(127,.node 8 [(151,.node 8 [(191,.node 9 [(367,.node 9 []),(211,.node 9 [(367,.node 9 [(421,.node 9 [])]),(421,.node 9 [])])]),(211,.node 9 [(367,.node 9 [(383,.node 9 [(421,.node 9 [])]),(421,.node 9 [])]),(383,.node 9 [(421,.node 9 [])]),(421,.node 9 [])])]),(191,.node 8 [(211,.node 9 [(367,.node 9 [(421,.node 9 [])]),(421,.node 9 [])])]),(137,.node 8 [(151,.node 8 [(211,.node 9 [(421,.node 9 [])])]),(211,.node 8 [])]),(227,.node 8 []),(211,.node 8 [(227,.node 8 [])])]),(151,.node 8 [(191,.node 8 [(211,.node 8 [])]),(211,.node 8 [])]),(191,.node 8 [(211,.node 8 [])]),(137,.node 8 [(151,.node 8 [(211,.node 8 [])]),(211,.node 8 [])]),(113,.node 8 [(127,.node 8 [(211,.node 8 [])]),(211,.node 8 [])]),(227,.node 8 []),(211,.node 8 [(227,.node 8 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem donea7 : EmptyState sa7 :=
  verify_sound factor [] (by simp) 7 sa7 tra7 (by decide +kernel)

def sa8 : Node := ⟨24,23,3,[3,3,3,3,19,23]⟩
def tra8 : Certificate := .node 8 [(127,.node 8 [(151,.node 8 [(191,.node 9 [(367,.node 9 [(383,.node 9 []),(431,.node 8 [])]),(383,.node 9 []),(431,.node 8 [])])]),(191,.node 8 [(227,.node 8 [])]),(137,.node 8 [(151,.node 8 [(191,.node 9 [(383,.node 9 [])])]),(191,.node 8 [(227,.node 8 [])]),(227,.node 8 [])]),(227,.node 8 [])]),(151,.node 8 [(191,.node 8 [])]),(47,.known 0),(191,.node 8 [(227,.node 8 [])]),(137,.node 8 [(151,.node 8 [(191,.node 8 [])]),(191,.node 8 [(227,.node 8 [])]),(227,.node 8 [])]),(113,.node 8 [(127,.node 8 [(191,.node 8 []),(137,.node 8 [(191,.node 8 [])])]),(191,.node 8 []),(137,.node 8 [(191,.node 8 [])])]),(227,.node 8 []),(71,.node 8 [(127,.known 1),(151,.node 8 [(191,.node 8 [])]),(191,.node 8 [(227,.node 8 [])]),(137,.node 8 [(151,.node 8 [(191,.node 8 [])]),(191,.node 8 []),(227,.node 8 [])]),(113,.node 8 [(127,.node 8 [(191,.node 9 [(367,.node 9 []),(283,.node 9 [(367,.node 9 [])])]),(137,.node 8 [])]),(191,.node 8 []),(137,.node 8 [])]),(227,.node 8 [])]),(53,.known 2),(107,.node 8 [(127,.node 8 [(151,.node 8 [(191,.node 8 [])]),(191,.node 8 []),(137,.node 8 [(151,.node 8 [])]),(227,.node 8 [])]),(151,.node 8 [(191,.node 8 [])]),(191,.node 8 []),(137,.node 7 []),(113,.node 7 [(127,.node 8 [])]),(227,.node 7 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem donea8 : EmptyState sa8 :=
  verify_sound factor [sa5,sa6,sa7] (by simp [donea5,donea6,donea7]) 7 sa8 tra8 (by decide +kernel)

def sb0 : Node := ⟨253952,240157,128,[127,61,3,3,3,3,3,19]⟩
def trb0 : Certificate := .node 9 [(151,.node 9 [(191,.node 9 [(383,.node 9 [(431,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(383,.node 9 [(431,.node 8 []),(487,.node 9 [])]),(431,.node 8 []),(487,.node 9 [])]),(191,.node 9 [(383,.node 9 [(431,.node 8 []),(487,.node 9 [])]),(227,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 8 []),(487,.node 9 [])]),(431,.node 8 []),(487,.node 9 [])]),(383,.node 9 [(431,.node 8 []),(487,.node 9 [])]),(227,.node 8 []),(431,.node 8 []),(487,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb0 : EmptyState sb0 :=
  verify_sound factor [] (by simp) 6 sb0 trb0 (by decide +kernel)

def sb1 : Node := ⟨18284544,17051147,128,[127,71,61,3,3,3,19]⟩
def trb1 : Certificate := .node 9 [(151,.node 9 [(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]),(383,.node 9 [(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]),(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(227,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]),(383,.node 9 [(487,.node 9 [])]),(227,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]),(431,.node 8 []),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 8 []),(487,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb1 : EmptyState sb1 :=
  verify_sound factor [] (by simp) 6 sb1 trb1 (by decide +kernel)

def sb2 : Node := ⟨142848,134261,72,[71,61,3,3,3,19]⟩
def trb2 : Certificate := .node 8 [(127,.known 0),(151,.node 8 [(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])])]),(191,.node 8 [(227,.node 8 [])]),(113,.node 8 [(127,.node 9 [(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]),(383,.node 9 [(487,.node 9 [])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]),(191,.node 8 [])]),(227,.node 8 []),(107,.node 8 [(127,.node 9 [(151,.node 9 [(487,.node 9 []),(283,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(283,.node 9 [(487,.node 9 [])])]),(151,.node 8 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb2 : EmptyState sb2 :=
  verify_sound factor [sb1] (by simp [doneb1]) 7 sb2 trb2 (by decide +kernel)

def sb3 : Node := ⟨1984,1891,62,[61,3,3,3,3,3,19]⟩
def trb3 : Certificate := .node 8 [(127,.known 0),(151,.node 8 [(191,.node 8 [])]),(191,.node 8 [(227,.node 8 [])]),(113,.node 8 [(127,.node 9 [(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 8 []),(487,.node 9 [])]),(383,.node 9 [(431,.node 8 []),(487,.node 9 [])]),(431,.node 8 []),(487,.node 9 [])]),(191,.node 8 [])]),(227,.node 8 []),(71,.known 1),(107,.node 8 [(127,.node 8 [(151,.node 9 [(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(227,.node 8 []),(487,.node 9 [])]),(227,.node 8 [])]),(151,.node 8 [(191,.node 8 [])]),(191,.node 8 [(227,.node 8 [])]),(113,.node 8 [(127,.node 8 [(191,.node 9 [(487,.node 9 [])])]),(191,.node 8 [])]),(227,.node 8 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb3 : EmptyState sb3 :=
  verify_sound factor [sb0,sb2] (by simp [doneb0,doneb2]) 7 sb3 trb3 (by decide +kernel)

def sb4 : Node := ⟨196608,185039,128,[127,47,3,3,3,3,19,31]⟩
def trb4 : Certificate := .node 9 [(151,.node 9 [(191,.node 9 [(383,.node 9 []),(431,.node 9 []),(281,.node 9 [(383,.node 9 [])])]),(383,.node 9 [(431,.node 9 [])]),(431,.node 9 []),(281,.node 9 [(383,.node 9 []),(431,.node 8 [])])]),(191,.node 9 [(383,.node 9 []),(227,.node 9 [(383,.node 9 []),(281,.node 9 [(383,.node 9 [])])]),(431,.node 8 []),(281,.node 9 [(383,.node 9 [])])]),(383,.node 9 [(431,.node 8 [])]),(227,.node 9 [(383,.node 9 []),(431,.node 8 []),(281,.node 8 [])]),(431,.node 8 []),(281,.node 9 [(383,.node 9 []),(431,.node 8 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb4 : EmptyState sb4 :=
  verify_sound factor [] (by simp) 5 sb4 trb4 (by decide +kernel)

def sb5 : Node := ⟨355744088064,325539297739,192,[191,151,127,61,47,3,3,3]⟩
def trb5 : Certificate := .node 10 [(383,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 [(761,.node 9 [])]),(487,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(761,.node 10 [])]),(431,.node 9 [(487,.node 9 [])]),(863,.node 9 []),(751,.node 10 [(863,.node 9 []),(761,.node 9 [])]),(281,.node 9 [(383,.node 10 [(487,.node 10 [(761,.node 10 [])]),(761,.node 9 [])]),(487,.node 10 [(761,.node 9 [])])]),(563,.node 9 []),(487,.node 10 [(863,.node 9 []),(751,.node 10 [(863,.node 9 []),(761,.node 10 [])]),(563,.node 10 [(761,.node 9 [])]),(761,.node 9 [])]),(761,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb5 : EmptyState sb5 :=
  verify_sound factor [] (by simp) 5 sb5 trb5 (by decide +kernel)

def sb6 : Node := ⟨12189696,11287379,128,[127,61,47,3,3,3,3,19]⟩
def trb6 : Certificate := .node 9 [(151,.node 9 [(191,.known 0),(383,.node 9 [(431,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]),(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(227,.node 9 [(383,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]),(383,.node 9 [(431,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(227,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb6 : EmptyState sb6 :=
  verify_sound factor [sb5] (by simp [doneb5]) 6 sb6 trb6 (by decide +kernel)

def sb7 : Node := ⟨1389625344,1275473827,128,[127,113,61,47,3,3,3]⟩
def trb7 : Certificate := .node 9 [(191,.node 9 [(383,.node 10 [(751,.node 10 [(761,.node 9 [])]),(563,.node 9 []),(487,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(677,.node 10 [(751,.node 10 [])]),(761,.node 10 [])]),(677,.node 9 []),(761,.node 9 [])]),(281,.node 9 [(383,.node 10 [(487,.node 10 [])]),(487,.node 10 [(677,.node 9 []),(761,.node 9 [])])]),(487,.node 10 [(751,.node 10 [(761,.node 9 [])]),(563,.node 9 []),(677,.node 9 []),(761,.node 9 [])])]),(383,.node 9 [(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb7 : EmptyState sb7 :=
  verify_sound factor [] (by simp) 6 sb7 trb7 (by decide +kernel)

def sb8 : Node := ⟨25613574340608,23113290139469,192,[191,151,127,71,61,47,3]⟩
def trb8 : Certificate := .node 10 [(383,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 11 [(1531,.node 11 [])])])]),(751,.node 10 [(761,.node 10 [])]),(281,.node 10 [(487,.node 10 []),(283,.node 10 [(487,.node 11 [(1123,.node 11 [])])])]),(563,.node 10 []),(487,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(761,.node 10 [])]),(283,.node 10 [(383,.node 11 [(751,.node 11 [(1951,.node 11 []),(1531,.node 11 [(1951,.node 11 [])])]),(487,.node 11 [(751,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [])]),(1951,.node 11 []),(1531,.node 11 [(1951,.node 11 [])])]),(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(487,.node 11 [(751,.node 11 [(761,.node 11 []),(1523,.node 11 []),(1811,.node 11 []),(1697,.node 11 [])]),(563,.node 11 []),(761,.node 10 []),(1523,.node 10 []),(1811,.node 10 []),(1697,.node 10 [])]),(761,.node 10 [])]),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb8 : EmptyState sb8 :=
  verify_sound factor [] (by simp) 6 sb8 trb8 (by decide +kernel)

def sb9 : Node := ⟨133404033024,121011990259,152,[151,127,71,61,47,3,3]⟩
def trb9 : Certificate := .node 10 [(191,.known 0),(383,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(487,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(761,.node 10 [])]),(761,.node 10 [])]),(751,.node 10 [(761,.node 10 [])]),(281,.node 10 [(383,.node 10 [(487,.node 10 [])]),(487,.node 10 [(761,.node 10 [])]),(283,.node 10 [(383,.node 10 [(487,.node 10 [])]),(487,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(761,.node 10 [])]),(563,.node 10 [(761,.node 10 [])]),(487,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(283,.node 10 [(383,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(487,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(761,.node 10 [])]),(761,.node 10 [])]),(751,.node 10 [(761,.node 10 [])]),(563,.node 10 [(761,.node 10 [])]),(487,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(761,.node 10 [])]),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb9 : EmptyState sb9 :=
  verify_sound factor [sb8] (by simp [doneb8]) 6 sb9 trb9 (by decide +kernel)

def sb10 : Node := ⟨47856941531136,43318285493177,284,[283,191,127,61,47,3,19]⟩
def trb10 : Certificate := .node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(383,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 []),(487,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 [])])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(563,.node 10 [(607,.node 10 [])]),(487,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(563,.node 10 [(607,.node 10 [])]),(761,.node 10 [])]),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb10 : EmptyState sb10 :=
  verify_sound factor [] (by simp) 5 sb10 trb10 (by decide +kernel)

def sb11 : Node := ⟨168510357504,153068146619,192,[191,127,71,61,47,3,19]⟩
def trb11 : Certificate := .node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(383,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 []),(487,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 [])])]),(227,.node 10 [(751,.node 10 [(907,.node 10 [])]),(487,.node 10 [(751,.node 10 [(907,.node 10 [])]),(907,.node 10 [])]),(283,.node 10 [(751,.node 10 [(907,.node 10 [])]),(487,.node 10 [(751,.node 10 [(907,.node 10 [])]),(907,.node 10 [])]),(907,.node 10 [])]),(907,.node 10 [])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(281,.node 10 [(607,.node 10 []),(487,.node 10 [(607,.node 10 [])]),(283,.node 10 [(607,.node 10 []),(487,.node 10 [(607,.node 10 [])])])]),(563,.node 10 [(607,.node 10 [])]),(487,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(563,.node 10 [(607,.node 10 [])]),(761,.node 10 [])]),(283,.known 0),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb11 : EmptyState sb11 :=
  verify_sound factor [sb10] (by simp [doneb10]) 6 sb11 trb11 (by decide +kernel)

def sb12 : Node := ⟨200106049536,181918687343,228,[227,127,71,61,47,3]⟩
def trb12 : Certificate := .node 9 [(383,.node 10 [(751,.node 10 [(907,.node 10 [])]),(487,.node 10 [(751,.node 10 [(907,.node 10 [])]),(907,.node 10 [])]),(907,.node 10 [])]),(281,.node 9 [(487,.node 10 [(907,.node 10 [])]),(283,.node 10 [(487,.node 10 [(907,.node 10 [])]),(907,.node 10 [])])]),(487,.node 10 [(751,.node 10 [(761,.node 9 []),(907,.node 10 [])]),(563,.node 9 []),(761,.node 9 []),(907,.node 10 [])]),(283,.node 10 [(383,.node 10 [(751,.node 10 [(907,.node 10 [])]),(487,.node 10 [(751,.node 10 [(907,.node 10 [])]),(907,.node 10 [])]),(907,.node 10 [])]),(751,.node 10 [(761,.node 10 [(907,.node 10 [])]),(907,.node 10 [])]),(563,.node 10 [(907,.node 10 [])]),(487,.node 10 [(751,.node 10 [(761,.node 10 [(907,.node 10 [])]),(907,.node 10 [])]),(563,.node 10 [(907,.node 10 [])]),(761,.node 10 [(907,.node 10 [])]),(907,.node 10 [])]),(761,.node 9 []),(907,.node 10 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb12 : EmptyState sb12 :=
  verify_sound factor [] (by simp) 6 sb12 trb12 (by decide +kernel)

def sb13 : Node := ⟨249254903808,226797306247,284,[283,127,61,47,3,3,19]⟩
def trb13 : Certificate := .node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(383,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(563,.node 10 [(607,.node 10 [])]),(487,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(563,.node 10 [(607,.node 10 [])]),(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 9 []),(683,.node 9 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [(911,.node 9 [])])]),(563,.node 9 []),(487,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 10 []),(683,.node 9 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [(911,.node 9 [])])]),(563,.node 10 [(607,.node 10 [(761,.node 10 [])]),(911,.node 9 []),(761,.node 9 [])]),(761,.node 10 [(911,.node 9 [])])]),(761,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb13 : EmptyState sb13 :=
  verify_sound factor [] (by simp) 6 sb13 trb13 (by decide +kernel)

def sb14 : Node := ⟨877658112,801403909,128,[127,71,61,47,3,3,19]⟩
def trb14 : Certificate := .node 9 [(151,.known 0),(191,.known 1),(383,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 9 []),(751,.node 10 [(911,.node 9 []),(761,.node 9 [])]),(563,.node 9 []),(487,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(563,.node 10 [(607,.node 10 [])]),(761,.node 10 [])]),(761,.node 9 [])]),(227,.known 2),(281,.node 9 [(383,.node 10 [(607,.node 10 []),(487,.node 10 [(607,.node 10 [])])]),(487,.node 10 [(607,.node 10 [(761,.node 9 [])]),(911,.node 9 []),(761,.node 9 [])]),(283,.node 10 [(607,.node 10 [(761,.node 10 [])]),(383,.node 10 [(607,.node 10 []),(487,.node 10 [(607,.node 10 [])])]),(911,.node 9 []),(487,.node 10 [(607,.node 10 [(761,.node 10 [])]),(911,.node 10 []),(761,.node 10 [])]),(761,.node 9 [])])]),(487,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 9 [])]),(911,.node 9 []),(683,.node 9 []),(751,.node 10 [(911,.node 9 []),(761,.node 9 [])]),(563,.node 9 []),(761,.node 9 [])]),(283,.known 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb14 : EmptyState sb14 :=
  verify_sound factor [sb9,sb11,sb12,sb13] (by simp [doneb9,doneb11,doneb12,doneb13]) 6 sb14 trb14 (by decide +kernel)

def sb15 : Node := ⟨1042219008,952850317,152,[151,71,61,47,3,3]⟩
def trb15 : Certificate := .node 9 [(191,.node 9 [(383,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])])]),(281,.node 9 [(487,.node 10 []),(283,.node 10 [(487,.node 10 [])])]),(487,.node 10 [(751,.node 10 []),(563,.node 9 [])]),(283,.node 10 [(383,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])])]),(751,.node 10 []),(563,.node 9 []),(487,.node 10 [(751,.node 10 []),(563,.node 10 [])])])]),(383,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 10 [])]),(487,.node 9 [])])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 10 [(751,.node 10 []),(563,.node 9 [])])]),(487,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb15 : EmptyState sb15 :=
  verify_sound factor [] (by simp) 6 sb15 trb15 (by decide +kernel)

def sb16 : Node := ⟨100053024768,90558641717,128,[127,113,71,61,47,3]⟩
def trb16 : Certificate := .node 10 [(191,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])]),(283,.node 10 [(751,.node 10 []),(487,.node 11 [(751,.node 11 [])])])]),(383,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])])]),(751,.node 10 [(761,.node 10 [])]),(281,.node 10 [(487,.node 10 []),(283,.node 10 [(487,.node 10 [])])]),(563,.node 10 []),(487,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(677,.node 10 [(751,.node 10 [])]),(761,.node 10 [])]),(283,.node 10 [(383,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])])]),(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(487,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(677,.node 10 [(751,.node 10 [])]),(761,.node 10 [])]),(677,.node 10 [(751,.node 10 [])]),(761,.node 10 [])]),(677,.node 10 [(751,.node 10 [])]),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb16 : EmptyState sb16 :=
  verify_sound factor [] (by simp) 5 sb16 trb16 (by decide +kernel)

def sb17 : Node := ⟨6856704,6310267,72,[71,61,47,3,3,19]⟩
def trb17 : Certificate := .node 9 [(127,.known 0),(151,.known 1),(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(227,.node 9 [(487,.node 9 []),(283,.node 9 [(487,.node 9 [])])]),(281,.node 9 [(487,.node 9 []),(283,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 [])])]),(487,.node 9 [])])]),(383,.node 9 [(487,.node 9 [])]),(113,.node 9 [(127,.known 2),(191,.node 9 [(487,.node 9 []),(283,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])])])]),(383,.node 9 [(487,.node 9 [])]),(281,.node 9 [(487,.node 9 []),(283,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]),(227,.node 9 [(383,.node 9 [(487,.node 9 [])]),(281,.node 9 [(487,.node 9 []),(283,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]),(487,.node 9 []),(283,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb17 : EmptyState sb17 :=
  verify_sound factor [sb14,sb15,sb16] (by simp [doneb14,doneb15,doneb16]) 7 sb17 trb17 (by decide +kernel)

def sb18 : Node := ⟨10285056,9509839,108,[107,61,47,3,19]⟩
def trb18 : Certificate := .node 9 [(127,.node 9 [(151,.node 9 [(191,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])])]),(383,.node 9 [(487,.node 10 [(751,.node 10 [])])]),(281,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(191,.node 9 [(487,.node 9 [])]),(383,.node 9 [(487,.node 9 [])]),(227,.node 9 [(487,.node 9 [])]),(281,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(151,.node 9 [(191,.node 9 [(487,.node 9 [])]),(383,.node 9 [(487,.node 9 [])]),(281,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(191,.node 9 [(487,.node 9 [])]),(383,.node 9 [(487,.node 9 [])]),(113,.node 9 [(127,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(227,.node 8 []),(281,.node 8 []),(487,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb18 : EmptyState sb18 :=
  verify_sound factor [] (by simp) 6 sb18 trb18 (by decide +kernel)

def sb19 : Node := ⟨95232,88877,62,[61,47,3,3,3,3,19]⟩
def trb19 : Certificate := .node 9 [(127,.known 0),(151,.node 9 [(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]),(383,.node 9 [(431,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(431,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 8 []),(487,.node 9 [])]),(487,.node 9 [])]),(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(227,.node 9 [(383,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]),(431,.node 8 []),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]),(383,.node 9 [(431,.node 8 []),(487,.node 9 [])]),(113,.node 9 [(127,.known 1),(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]),(383,.node 9 [(487,.node 9 [])]),(431,.node 8 []),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]),(227,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 8 []),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]),(71,.known 2),(107,.known 3),(431,.node 8 []),(281,.node 9 [(383,.node 9 [(487,.node 9 [])]),(431,.node 8 []),(487,.node 9 [])]),(487,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb19 : EmptyState sb19 :=
  verify_sound factor [sb6,sb7,sb17,sb18] (by simp [doneb6,doneb7,doneb17,doneb18]) 6 sb19 trb19 (by decide +kernel)

def sb20 : Node := ⟨14155776,13137769,128,[127,71,47,3,3,19,31]⟩
def trb20 : Certificate := .node 9 [(151,.node 9 [(191,.node 9 [(383,.node 9 []),(281,.node 9 [(283,.node 9 [])]),(283,.node 9 [(383,.node 10 [(991,.node 10 []),(751,.node 10 [(991,.node 10 [])])])])]),(383,.node 9 []),(281,.node 9 [(383,.node 9 []),(283,.node 9 [(383,.node 9 [])])]),(283,.node 9 [(383,.node 9 [])])]),(191,.node 9 [(383,.node 9 []),(227,.node 9 [(283,.node 9 [])]),(281,.node 9 [(283,.node 9 [])]),(283,.node 9 [(383,.node 9 [])])]),(383,.node 9 []),(227,.node 9 [(383,.node 9 []),(281,.node 9 [(283,.node 9 [])]),(283,.node 9 [(383,.node 9 [])])]),(281,.node 9 [(383,.node 9 []),(283,.node 9 [(383,.node 9 [])])]),(283,.node 9 [(383,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb20 : EmptyState sb20 :=
  verify_sound factor [] (by simp) 7 sb20 trb20 (by decide +kernel)

def sb21 : Node := ⟨110592,103447,72,[71,47,3,3,19,31]⟩
def trb21 : Certificate := .node 8 [(127,.known 0),(151,.node 9 [(191,.node 9 [(383,.node 9 []),(281,.node 9 [(283,.node 9 [])]),(283,.node 9 [(383,.node 9 [])])]),(383,.node 9 []),(281,.node 9 [(383,.node 9 []),(283,.node 9 [(383,.node 9 [])])]),(283,.node 9 [(383,.node 9 [])])]),(191,.node 9 [(383,.node 9 []),(227,.node 8 []),(281,.node 8 []),(283,.node 9 [(383,.node 9 [])])]),(113,.node 8 [(127,.node 9 [(191,.node 9 [(283,.node 9 [])]),(383,.node 9 []),(281,.node 9 [(283,.node 9 [])]),(283,.node 9 [(383,.node 9 [])])]),(191,.node 9 [(283,.node 9 [])])]),(227,.node 8 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb21 : EmptyState sb21 :=
  verify_sound factor [sb20] (by simp [doneb20]) 5 sb21 trb21 (by decide +kernel)

def sb22 : Node := ⟨10616832,9807067,128,[127,53,47,3,19,31]⟩
def trb22 : Certificate := .node 9 [(151,.node 9 [(191,.node 9 [(211,.node 9 [(421,.node 10 [(991,.node 10 []),(751,.node 10 [(991,.node 10 [])])])])]),(383,.node 9 []),(281,.node 9 []),(211,.node 9 [(383,.node 9 [(421,.node 9 [])]),(281,.node 9 [(421,.node 9 [])]),(421,.node 9 [])]),(317,.node 9 [])]),(191,.node 9 [(211,.node 9 [(421,.node 9 [])])]),(383,.node 9 []),(227,.node 9 []),(281,.node 9 []),(211,.node 9 [(383,.node 9 [(421,.node 9 [])]),(227,.node 9 [(421,.node 9 [])]),(281,.node 9 [(421,.node 9 [])]),(421,.node 9 [])]),(317,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb22 : EmptyState sb22 :=
  verify_sound factor [] (by simp) 7 sb22 trb22 (by decide +kernel)

def sb23 : Node := ⟨21211241250816,19060240662907,212,[211,151,127,61,47,3]⟩
def trb23 : Certificate := .node 10 [(383,.node 10 [(751,.node 11 [(1951,.node 11 []),(1531,.node 11 [(1951,.node 11 [])])]),(487,.node 11 [(751,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [])]),(421,.node 11 [(751,.node 11 [(1951,.node 11 []),(1531,.node 11 [(1951,.node 11 [])])]),(487,.node 11 [(751,.node 11 [(1531,.node 11 [])]),(1531,.node 11 [])]),(1951,.node 11 []),(1531,.node 11 [(1951,.node 11 [])])])]),(751,.node 10 [(761,.node 10 [])]),(281,.node 10 [(487,.node 11 [(1123,.node 11 [])]),(421,.node 11 [(487,.node 11 [(1123,.node 11 [])]),(1951,.node 11 []),(1123,.node 11 [(1951,.node 11 [])])])]),(563,.node 10 []),(487,.node 10 [(751,.node 11 [(761,.node 10 []),(1523,.node 10 []),(1811,.node 10 [])]),(563,.node 10 []),(761,.node 10 [])]),(761,.node 10 []),(421,.node 10 [(751,.node 11 [(1951,.node 11 []),(761,.node 11 [(1951,.node 11 [])]),(1523,.node 10 []),(1811,.node 10 [])]),(563,.node 10 []),(487,.node 11 [(751,.node 11 [(761,.node 11 []),(1523,.node 11 []),(1811,.node 11 [])]),(563,.node 11 []),(761,.node 11 []),(1523,.node 11 []),(1811,.node 10 [])]),(761,.node 10 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb23 : EmptyState sb23 :=
  verify_sound factor [] (by simp) 6 sb23 trb23 (by decide +kernel)

def sb24 : Node := ⟨100053024768,90332894137,152,[151,127,61,53,47,3]⟩
def trb24 : Certificate := .node 10 [(191,.node 10 [(751,.node 10 []),(211,.node 11 [(751,.node 11 [(1951,.node 11 [])]),(487,.node 11 [(751,.node 11 [])]),(1951,.node 11 []),(421,.node 11 [(751,.node 11 [(1951,.node 11 [])]),(487,.node 11 [(751,.node 12 [])]),(1951,.node 11 [])])]),(487,.node 10 [(751,.node 11 [])])]),(383,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])])]),(751,.node 10 [(761,.node 10 [])]),(281,.node 10 [(487,.node 10 [])]),(563,.node 10 []),(211,.known 0),(317,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])])]),(487,.node 10 [(751,.node 10 [(761,.node 10 [])]),(563,.node 10 []),(761,.node 10 [])]),(761,.node 10 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb24 : EmptyState sb24 :=
  verify_sound factor [sb23] (by simp [doneb23]) 6 sb24 trb24 (by decide +kernel)

def sb25 : Node := ⟨126382768128,114262137617,192,[191,127,61,53,47,19]⟩
def trb25 : Certificate := .node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 []),(211,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 []),(487,.node 10 [(607,.node 10 [(751,.node 11 [(1213,.node 11 [])])]),(751,.node 10 [])]),(421,.node 10 [(607,.node 10 [(751,.node 11 [(1951,.node 11 []),(1213,.node 11 [(1951,.node 11 [])])])]),(751,.node 10 []),(487,.node 11 [(607,.node 11 [(751,.node 11 [(1213,.node 11 [])]),(1213,.node 11 [])]),(751,.node 11 [])])])]),(487,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb25 : EmptyState sb25 :=
  verify_sound factor [] (by simp) 7 sb25 trb25 (by decide +kernel)

def sb26 : Node := ⟨139547639808,126226759357,212,[211,127,61,47,3,19]⟩
def trb26 : Certificate := .node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(383,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 []),(487,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 [])]),(421,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 []),(487,.node 10 [(607,.node 10 [(751,.node 11 [(1531,.node 11 []),(1213,.node 11 [(1531,.node 11 [])])])]),(751,.node 10 [])])])]),(227,.node 10 [(751,.node 10 [(907,.node 10 [])]),(487,.node 10 [(751,.node 10 [(907,.node 10 [])]),(907,.node 10 [])]),(421,.node 10 [(751,.node 10 [(907,.node 10 [])]),(487,.node 10 [(751,.node 10 [(907,.node 10 [])]),(907,.node 10 [])]),(907,.node 10 [])]),(907,.node 10 [])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(281,.node 10 [(607,.node 10 []),(487,.node 10 [(607,.node 10 [])]),(421,.node 10 [(607,.node 10 []),(487,.node 10 [(607,.node 10 [])])])]),(563,.node 10 [(607,.node 10 [])]),(487,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(563,.node 10 [(607,.node 10 [])]),(761,.node 10 [])]),(761,.node 10 []),(421,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(563,.node 10 [(607,.node 10 [])]),(487,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 10 []),(751,.node 10 [(911,.node 10 []),(761,.node 10 [])]),(563,.node 10 [(607,.node 10 [])]),(761,.node 10 [])]),(761,.node 10 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb26 : EmptyState sb26 :=
  verify_sound factor [] (by simp) 8 sb26 trb26 (by decide +kernel)

def sb27 : Node := ⟨658243584,598231087,128,[127,61,53,47,3,19]⟩
def trb27 : Certificate := .node 9 [(151,.known 0),(191,.known 1),(383,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 []),(487,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 [])])]),(227,.node 9 [(487,.node 10 [(751,.node 10 [(907,.node 10 [])]),(907,.node 10 [])])]),(281,.node 9 [(487,.node 10 [(607,.node 10 [])])]),(211,.known 2),(317,.node 9 [(487,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 [])])]),(487,.node 10 [(607,.node 10 [(751,.node 10 [(761,.node 10 [])]),(761,.node 10 [])]),(911,.node 9 []),(751,.node 10 [(911,.node 9 []),(761,.node 10 [])]),(563,.node 9 []),(761,.node 9 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb27 : EmptyState sb27 :=
  verify_sound factor [sb24,sb25,sb26] (by simp [doneb24,doneb25,doneb26]) 5 sb27 trb27 (by decide +kernel)

def sb28 : Node := ⟨781664256,711282631,152,[151,61,53,47,3]⟩
def trb28 : Certificate := .node 9 [(191,.node 9 [(211,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])]),(421,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])])])]),(487,.node 10 [(751,.node 10 [])])]),(383,.node 9 [(487,.node 9 [])]),(281,.node 9 [(487,.node 9 [])]),(211,.node 9 [(383,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])]),(421,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 10 [])])])]),(281,.node 9 [(487,.node 10 []),(421,.node 10 [(487,.node 10 [])])]),(487,.node 10 [(751,.node 10 []),(563,.node 9 [])]),(421,.node 10 [(751,.node 10 []),(563,.node 9 []),(487,.node 10 [(751,.node 10 []),(563,.node 10 [])])])]),(317,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb28 : EmptyState sb28 :=
  verify_sound factor [] (by simp) 6 sb28 trb28 (by decide +kernel)

def sb29 : Node := ⟨5142528,4710481,62,[61,53,47,3,19]⟩
def trb29 : Certificate := .node 9 [(127,.known 0),(151,.known 1),(191,.node 9 [(211,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 10 [(607,.node 10 [(751,.node 10 [])]),(751,.node 10 [])])])]),(487,.node 9 [])]),(383,.node 9 [(487,.node 9 [])]),(113,.node 9 [(127,.node 10 [(751,.node 10 []),(211,.node 10 [(751,.node 10 []),(487,.node 10 [(751,.node 11 [])]),(421,.node 10 [(751,.node 11 [(1951,.node 11 [])]),(487,.node 11 [(751,.node 11 [])])])]),(487,.node 10 [(751,.node 10 [])])]),(211,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 10 [(751,.node 10 [])])])]),(487,.node 9 [])]),(227,.node 9 [(487,.node 9 [])]),(281,.node 9 [(487,.node 9 [])]),(211,.node 9 [(383,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(227,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(281,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(317,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb29 : EmptyState sb29 :=
  verify_sound factor [sb27,sb28] (by simp [doneb27,doneb28]) 7 sb29 trb29 (by decide +kernel)

def sb30 : Node := ⟨1536,1457,48,[47,3,3,3,3,19,31]⟩
def trb30 : Certificate := .node 8 [(127,.known 0),(61,.known 1),(151,.node 8 [(191,.node 9 [(383,.node 9 []),(431,.node 8 []),(281,.node 8 [])])]),(191,.node 8 [(227,.node 8 [])]),(113,.node 8 [(127,.node 9 [(191,.node 9 [(383,.node 9 []),(281,.node 9 [(383,.node 9 [])])]),(383,.node 9 []),(431,.node 8 []),(281,.node 9 [(383,.node 9 [])])]),(191,.node 8 [])]),(227,.node 8 []),(71,.known 2),(53,.node 8 [(127,.known 3),(61,.known 4),(151,.node 9 [(191,.node 9 [(211,.node 9 [(421,.node 9 [])])]),(383,.node 9 []),(281,.node 8 []),(211,.node 9 [(383,.node 9 [(421,.node 9 [])]),(281,.node 9 [(421,.node 9 [])]),(421,.node 9 [])]),(317,.node 8 [])]),(191,.node 8 [(211,.node 9 [(421,.node 9 [])])]),(113,.node 8 [(127,.node 9 [(211,.node 9 [(421,.node 9 [])])]),(211,.node 9 [(421,.node 9 [])])]),(227,.node 8 []),(211,.node 8 [(227,.node 8 [])])]),(107,.node 8 [(127,.node 9 [(151,.node 9 [(191,.node 9 []),(383,.node 9 []),(281,.node 9 [])]),(191,.node 9 []),(383,.node 9 []),(227,.node 8 []),(281,.node 8 [])]),(151,.node 8 [(191,.node 8 [])]),(191,.node 8 []),(113,.node 8 [(127,.node 9 [])]),(227,.node 8 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb30 : EmptyState sb30 :=
  verify_sound factor [sb4,sb19,sb21,sb22,sb29] (by simp [doneb4,doneb19,doneb21,doneb22,doneb29]) 6 sb30 trb30 (by decide +kernel)

def sb31 : Node := ⟨2084438016,1921976471,152,[151,127,61,53,3,3]⟩
def trb31 : Certificate := .node 9 [(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(211,.node 9 [(383,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 10 [])])]),(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(317,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(383,.node 9 [(487,.node 9 [])]),(211,.node 9 [(383,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(317,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb31 : EmptyState sb31 :=
  verify_sound factor [] (by simp) 6 sb31 trb31 (by decide +kernel)

def sb32 : Node := ⟨13713408,12728321,128,[127,61,53,3,3,19]⟩
def trb32 : Certificate := .node 9 [(151,.known 0),(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(227,.node 9 [(487,.node 9 [])]),(211,.node 9 [(383,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(227,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(317,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(383,.node 9 [(487,.node 9 [])]),(227,.node 9 [(383,.node 9 [(487,.node 9 [])]),(317,.node 8 []),(487,.node 9 [])]),(211,.node 9 [(383,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(227,.node 9 [(383,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(317,.node 9 [(383,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(487,.node 9 [])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb32 : EmptyState sb32 :=
  verify_sound factor [sb31] (by simp [doneb31]) 6 sb32 trb32 (by decide +kernel)

def sb33 : Node := ⟨7713792,7115833,72,[71,61,53,19]⟩
def trb33 : Certificate := .node 8 [(127,.node 9 [(151,.node 9 [(211,.node 9 [(487,.node 10 []),(283,.node 10 [(487,.node 10 []),(421,.node 10 [(487,.node 10 [])])]),(421,.node 10 [(487,.node 10 [])])]),(487,.node 9 []),(283,.node 9 [(487,.node 10 [])])]),(211,.node 9 [(487,.node 9 []),(283,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 10 [(607,.node 10 [])])])]),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(283,.node 9 [(487,.node 9 [])])]),(151,.node 9 [(211,.node 9 [(487,.node 9 []),(283,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(283,.node 9 [(487,.node 9 [])])]),(211,.node 9 [(487,.node 9 []),(283,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(421,.node 9 [(487,.node 9 [])])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb33 : EmptyState sb33 :=
  verify_sound factor [] (by simp) 7 sb33 trb33 (by decide +kernel)

def sb34 : Node := ⟨107136,100223,62,[61,53,3,3,19]⟩
def trb34 : Certificate := .node 8 [(127,.known 0),(151,.node 8 [(191,.node 9 [(383,.node 9 [(487,.node 9 [])]),(211,.node 9 [(383,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(317,.node 8 []),(487,.node 9 [])]),(211,.node 9 [(383,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])])]),(191,.node 8 [(227,.node 8 []),(211,.node 8 [(227,.node 8 [])])]),(113,.node 8 [(127,.node 9 [(191,.node 9 [(211,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 [])]),(383,.node 9 [(487,.node 9 [])]),(211,.node 9 [(383,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])]),(317,.node 9 [(487,.node 9 [])]),(487,.node 9 [])]),(191,.node 8 [(211,.node 9 [(487,.node 9 []),(421,.node 9 [(487,.node 9 [])])])]),(211,.node 8 [])]),(227,.node 8 []),(71,.known 1),(211,.node 8 [(227,.node 8 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb34 : EmptyState sb34 :=
  verify_sound factor [sb32,sb33] (by simp [doneb32,doneb33]) 7 sb34 trb34 (by decide +kernel)

def sb35 : Node := ⟨1728,1643,54,[53,3,3,19,31]⟩
def trb35 : Certificate := .node 8 [(127,.node 8 [(151,.node 8 [(191,.node 9 [(383,.node 9 []),(211,.node 9 [(383,.node 9 [(421,.node 9 [])]),(421,.node 9 [])]),(317,.node 8 [])]),(211,.node 9 [(383,.node 9 [(421,.node 9 [])]),(421,.node 9 [])])]),(191,.node 8 [(227,.node 8 []),(211,.node 8 [(227,.node 8 [])])]),(227,.node 8 []),(211,.node 8 [(227,.node 8 [])])]),(61,.known 0),(151,.node 8 [(191,.node 8 [(211,.node 8 [])]),(211,.node 8 [])]),(191,.node 8 [(227,.node 8 []),(211,.node 8 [(227,.node 8 [])])]),(113,.node 8 [(127,.node 8 [(191,.node 8 [(211,.node 9 [(421,.node 9 [])])]),(211,.node 8 [])]),(191,.node 8 [(211,.node 8 [])]),(211,.node 8 [])]),(227,.node 8 []),(71,.node 8 [(127,.node 8 [(151,.node 9 [(211,.node 9 [(283,.node 9 [(421,.node 9 [])]),(421,.node 9 [])]),(283,.node 9 [])]),(211,.node 9 [(283,.node 9 [(421,.node 9 [])]),(421,.node 9 [])])]),(151,.node 8 [(211,.node 8 [])]),(211,.node 8 [])]),(211,.node 8 [(227,.node 8 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb35 : EmptyState sb35 :=
  verify_sound factor [sb34] (by simp [doneb34]) 7 sb35 trb35 (by decide +kernel)

def sb36 : Node := ⟨32,31,3,[3,3,3,3,3,19,31]⟩
def trb36 : Certificate := .node 8 [(127,.node 8 [(151,.node 8 [(191,.node 8 [])]),(191,.node 8 [(227,.node 8 [])]),(227,.node 8 [])]),(61,.known 0),(151,.node 8 [(191,.node 8 [])]),(47,.known 1),(191,.node 8 [(227,.node 8 [])]),(113,.node 8 [(127,.node 8 [(191,.node 8 [])]),(191,.node 8 [])]),(227,.node 8 []),(71,.node 8 [(127,.node 8 [(151,.node 8 [(191,.node 9 [(383,.node 9 []),(283,.node 9 [(383,.node 9 [])])])]),(191,.node 8 [(227,.node 8 [])]),(227,.node 8 [])]),(151,.node 8 [(191,.node 8 [])]),(191,.node 8 [(227,.node 8 [])]),(113,.node 8 [(127,.node 8 [(191,.node 8 [])]),(191,.node 8 [])]),(227,.node 8 []),(107,.node 8 [(127,.node 8 [(151,.node 8 [])]),(151,.node 8 [])])]),(53,.known 2),(107,.node 8 [(127,.node 8 [(151,.node 8 [(191,.node 8 [])]),(191,.node 8 [(227,.node 8 [])]),(227,.node 8 [])]),(151,.node 8 [(191,.node 8 [])]),(191,.node 8 [(227,.node 8 [])]),(113,.node 8 [(127,.node 8 [(191,.node 8 [])]),(191,.node 8 [])]),(227,.node 7 [])])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem doneb36 : EmptyState sb36 :=
  verify_sound factor [sb3,sb30,sb35] (by simp [doneb3,doneb30,doneb35]) 7 sb36 trb36 (by decide +kernel)

end SupplierSearch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro m Q hm hm8 hQ eq n37 h
  rcases h with ⟨y23,n31⟩|⟨y31,n23⟩
  · exact SupplierSearch.donea8 _ (SupplierSearch.startA hm hm8 hQ eq y23 n31 n37)
  · exact SupplierSearch.doneb36 _ (SupplierSearch.startB hm hm8 hQ eq y31 n23 n37)
