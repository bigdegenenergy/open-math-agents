import OMAStatements.S_mo_187277
import Mathlib

open OMA.S_mo_187277
open Finset

namespace OMA.P_mo_187277

def ev (w : Int → Int) (p : LPoly) : Int :=
  (p.map fun x => x.1 * w x.2).sum

lemma ev_sum (w : Int → Int) (p : LPoly) (S : Finset Int)
    (h : ∀ x ∈ p, x.2 ∈ S) : ev w p = ∑ k ∈ S, coeff p k * w k := by
  induction p with
  | nil => simp [ev, coeff]
  | cons x p ih =>
    obtain ⟨c,e⟩ := x
    have he : e ∈ S := h (c,e) (by simp)
    rw [show ev w ((c,e) :: p) = c * w e + ev w p from rfl,
      ih (fun x hx => h x (by simp [hx]))]
    simp only [coeff, add_mul, sum_add_distrib]
    congr 1
    rw [sum_eq_single_of_mem e he] <;> simp_all [Ne.symm]

lemma ev_eq (w : Int → Int) {p q : LPoly} (h : lEq p q) : ev w p = ev w q := by
  let S := (p.map Prod.snd).toFinset ∪ (q.map Prod.snd).toFinset
  rw [ev_sum w p S (fun x hx => mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))),
    ev_sum w q S (fun x hx => mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx)))]
  exact sum_congr rfl (fun k _ => congrArg (· * w k) (h k))

lemma ev_map (w : Int → Int) (g : Int → Int) (a b : Int) (p : LPoly)
    (h : ∀ e, w (g e) = b * w e) :
    ev w (p.map fun x => (a * x.1, g x.2)) = a * b * ev w p := by
  induction p with
  | nil => simp [ev]
  | cons x p ih =>
    simp only [List.map_cons, ev, List.sum_cons, h] at ih ⊢
    rw [ih]
    ring

lemma ev_mul (w : Int → Int) (h : ∀ x y, w (x + y) = w x * w y)
    (p q : LPoly) : ev w (lMul p q) = ev w p * ev w q := by
  induction p with
  | nil => simp [lMul, ev]
  | cons x p ih =>
    obtain ⟨c,e⟩ := x
    simp only [lMul]
    rw [show ∀ u v : LPoly, ev w (u ++ v) = ev w u + ev w v by
      intros; simp [ev], ev_map w (e + ·) c (w e) q (h e), ih]
    simp [ev, add_mul]

lemma sign_add (x y : Int) : signPow (x + y) = signPow x * signPow y := by
  unfold signPow
  split <;> split <;> split <;> norm_num at * <;> omega

lemma sign_neg (x : Int) : signPow (-x) = signPow x := by
  unfold signPow
  split <;> split <;> first | rfl | omega

lemma ev_one (p : LPoly) : ev (fun _ => 1) p = eval1 p := by
  induction p with
  | nil => rfl
  | cons x p ih => obtain ⟨c,e⟩ := x; simpa [ev, eval1] using congrArg (c + ·) ih

lemma ev_sign (p : LPoly) : ev signPow p = evalNeg1 p := by
  induction p with
  | nil => rfl
  | cons x p ih => obtain ⟨c,e⟩ := x; simpa [ev, evalNeg1] using congrArg (c * signPow e + ·) ih

lemma ev_fm (w : Int → Int) (hm : ∀ x y, w (x+y) = w x * w y)
    (hi : ∀ x, w (-x) = w x) (f : LPoly) (k : Int) :
    ev w (lShift k (lMul f (lInv f))) = w k * (ev w f * ev w f) := by
  have hs (p : LPoly) : ev w (lShift k p) = w k * ev w p := by
    simpa [lShift] using ev_map w (· + k) 1 (w k) p (fun e => by rw [add_comm]; exact hm k e)
  have hv : ev w (lInv f) = ev w f := by
    simpa [lInv] using ev_map w Neg.neg 1 1 f (by simpa using hi)
  rw [hs, ev_mul w hm, hv]

lemma ev_neg (w : Int → Int) (p : LPoly) : ev w (lNeg p) = -ev w p := by
  simpa [lNeg, neg_mul] using ev_map w id (-1) 1 p (by simp)

lemma fm_sq {Δ : LPoly} (h : isFoxMilnor Δ) :
    ∃ f : LPoly,
      (evalNeg1 Δ = evalNeg1 f * evalNeg1 f ∨ evalNeg1 Δ = -(evalNeg1 f * evalNeg1 f)) ∧
      (eval1 Δ = eval1 f * eval1 f ∨ eval1 Δ = -(eval1 f * eval1 f)) := by
  obtain ⟨f,k,h | h⟩ := h
  all_goals
    refine ⟨f, ?_, ?_⟩
    · have he := ev_eq signPow h
      rw [ev_sign] at he
      simp only [ev_neg, ev_fm signPow sign_add sign_neg, ev_sign] at he
      unfold signPow at he
      split at he <;> simp_all
    · have he := ev_eq (fun _ => 1) h
      rw [ev_one] at he
      simp only [ev_neg, ev_fm (fun _ => 1) (by simp) (by simp), one_mul, ev_one] at he
      tauto

lemma eval_parity (p : LPoly) : evalNeg1 p % 2 = eval1 p % 2 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨c,e⟩ := x
    simp only [evalNeg1, eval1, signPow]
    split <;> simp only [mul_one, mul_neg, mul_one] <;> omega

lemma odd_square (s : Int) (h : s % 2 = 1) : (s*s) % 8 = 1 := by
  rw [Int.mul_emod]
  have hr : s % 8 % 2 = 1 := by omega
  have hb : 0 ≤ s % 8 := Int.emod_nonneg _ (by decide)
  have ht : s % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  interval_cases s % 8 <;> first | decide | omega

lemma twist_eval (a : Int) : evalNeg1 (twistAlex a) = 1 - 4*a := by
  norm_num [evalNeg1, twistAlex, signPow] <;> ring

lemma residue_square (s : Int) : (s*s) % 4 = 0 ∨ (s*s) % 4 = 1 := by
  rw [Int.mul_emod]
  have hb : 0 ≤ s % 4 := Int.emod_nonneg _ (by decide)
  have ht : s % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  interval_cases s % 4 <;> decide

lemma pronic_twist (a : Int) : isFoxMilnor (twistAlex a) ↔
    ∃ m : Nat, a = -((m : Int) * ((m : Int) + 1)) := by
  constructor
  · intro h
    obtain ⟨f, hs, _⟩ := fm_sq h
    let s := evalNeg1 f
    change evalNeg1 (twistAlex a) = s*s ∨ evalNeg1 (twistAlex a) = -(s*s) at hs
    rw [twist_eval] at hs
    have hr := residue_square s
    have hp : 1 - 4*a = s*s := by rcases hs with h | h <;> omega
    have ho : s % 2 = 1 := by
      have hm := Int.mul_emod s s 2
      by_contra hn
      have hz : s % 2 = 0 := by omega
      simp [hz] at hm
      omega
    let u := |s|
    have hu : u*u = s*s := by simp [u, ← abs_mul, abs_of_nonneg (mul_self_nonneg s)]
    have hpos : 1 ≤ u := by
      by_cases h : 0 ≤ s
      · rw [show u = s from abs_of_nonneg h]; omega
      · rw [show u = -s from abs_of_neg (by omega)]; omega
    have huo : u % 2 = 1 := by
      by_cases h : 0 ≤ s
      · simpa [u, abs_of_nonneg h] using ho
      · simp only [u, abs_of_neg (show s < 0 by omega)]; omega
    let m := ((u-1)/2).toNat
    have hm : (m : Int) = (u-1)/2 := Int.toNat_of_nonneg (by omega)
    have he : u = 2*(m : Int)+1 := by omega
    refine ⟨m, ?_⟩
    rw [he] at hu
    nlinarith
  · rintro ⟨m,rfl⟩
    let z : Int := m
    refine ⟨[(z,0), (-(z+1),1)], 0, Or.inl ?_⟩
    intro k
    change coeff (twistAlex (-(z*(z+1)))) k = _
    norm_num [twistAlex, lShift, lMul, lInv, coeff]
    rcases (show k = 1 ∨ k = 0 ∨ k = -1 ∨ (1 ≠ k ∧ 0 ≠ k ∧ -1 ≠ k) by omega)
      with rfl | rfl | rfl | ⟨h₁,h₂,h₃⟩ <;> simp [*] <;> ring

lemma has_pronic (k r : Nat) : hasPronic k r = true ↔
    ∃ m ≤ r, m*(m+1) = k := by
  induction r with
  | zero => simp [hasPronic]
  | succ r ih =>
    simp only [hasPronic, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨m,hm,he⟩)
      · exact ⟨r+1, by omega, h⟩
      · exact ⟨m, by omega, he⟩
    · rintro ⟨m,hm,he⟩
      by_cases h : m ≤ r
      · exact Or.inr ⟨m,h,he⟩
      · have : m = r+1 := by omega
        subst m
        exact Or.inl he

lemma neg_pronic (a : Int) : isNegPronic a = true ↔
    ∃ m : Nat, a = -((m : Int) * ((m : Int) + 1)) := by
  unfold isNegPronic
  split_ifs with h
  · rw [has_pronic]
    have hz : ((-a).toNat : Int) = -a := Int.toNat_of_nonneg (by omega)
    constructor
    · rintro ⟨m,_,hm⟩
      exact ⟨m, by exact_mod_cast (show -a = (↑(m*(m+1)) : Int) by rw [hm,hz]) |> neg_eq_iff_eq_neg.mp⟩
    · rintro ⟨m,hm⟩
      have he : m*(m+1) = (-a).toNat := by
        exact_mod_cast (show (↑(m*(m+1)) : Int) = ↑(-a).toNat by push_cast; rw [hz, hm]; ring)
      refine ⟨m, ?_, he⟩
      rw [← he]
      nlinarith
  · constructor
    · simp
    · rintro ⟨m,hm⟩
      have hz : 0 ≤ (m : Int) := by positivity
      nlinarith

lemma count_range (P : Int → Bool) (lo : Int) (n : Nat) :
    countInRange lo n P = ((Ico lo (lo+n)).filter fun x => P x = true).card := by
  induction n generalizing lo with
  | zero => simp [countInRange]
  | succ n ih =>
    have hh : lo < lo + (↑(n+1) : Int) := by omega
    rw [← insert_Ico_add_one_left_eq_Ico hh, filter_insert]
    have he : lo + (↑(n+1) : Int) = lo + 1 + n := by omega
    rw [he, countInRange, ih]
    have hn : lo ∉ (Ico (lo+1) (lo+1+n)).filter (fun x => P x = true) := by simp
    cases hp : P lo <;> simp [hp, hn, card_insert_of_notMem, Nat.add_comm]

lemma count_bound (N B : Nat) (h : N < B*(B+1)) : countFMTwist N ≤ B := by
  classical
  unfold countFMTwist
  rw [count_range]
  let m (a : Int) : Nat := if ha : isNegPronic a = true then Classical.choose ((neg_pronic a).mp ha) else 0
  have hm (a : Int) (ha : isNegPronic a = true) :
      a = -((m a : Int) * ((m a : Int)+1)) := by
    simpa [m, ha] using Classical.choose_spec ((neg_pronic a).mp ha)
  rw [← card_range B]
  apply card_le_card_of_injOn m
  · intro a ha
    obtain ⟨ha,ht⟩ := mem_filter.mp ha
    have hlo := (mem_Ico.mp ha).1
    have he := hm a ht
    apply mem_range.mpr
    by_contra! hb
    have hh : B*(B+1) ≤ m a*(m a+1) := Nat.mul_le_mul hb (by omega)
    have hn : m a*(m a+1) ≤ N := by
      exact_mod_cast (show (↑(m a*(m a+1)) : Int) ≤ (N : Int) by push_cast; nlinarith)
    omega
  · intro a ha b hb e
    rw [hm a (mem_filter.mp ha).2, hm b (mem_filter.mp hb).2, e]

lemma no_square (d j : Int) (h₁ : j*j < |d|) (h₂ : |d| < (j+1)*(j+1))
    (hj : 0 ≤ j) (s : Int) : d ≠ s*s ∧ d ≠ -(s*s) := by
  have hs : 0 ≤ |s| := abs_nonneg _
  have hss : |s| * |s| = s*s := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  have hn : |d| ≠ s*s := by
    intro h
    by_cases hb : |s| ≤ j
    · have := mul_le_mul hb hb hs hj
      linarith
    · have hb' : j+1 ≤ |s| := by omega
      have := mul_le_mul hb' hb' (show 0 ≤ j+1 by omega) hs
      linarith
  constructor <;> intro h <;> apply hn <;>
    simp [h, abs_of_nonneg (mul_self_nonneg s)]

end OMA.P_mo_187277

open OMA.P_mo_187277

theorem OMA.solution : type_of% @OMA.S_mo_187277.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, count_bound, ?_⟩
  · intro Δ h
    obtain ⟨f,hf,_⟩ := fm_sq h
    exact ⟨_,hf⟩
  · intro Δ hd h
    obtain ⟨f,hf,hg⟩ := fm_sq h
    have hs : eval1 f * eval1 f = 1 := by
      rcases hd with hd | hd <;> rcases hg with hg | hg <;>
        nlinarith [mul_self_nonneg (eval1 f)]
    have hm := Int.mul_emod (eval1 f) (eval1 f) 2
    rw [hs] at hm
    have hp : eval1 f % 2 = 1 := by
      by_contra hn
      have : eval1 f % 2 = 0 := by omega
      simp [this] at hm
    exact ⟨_, hf, odd_square _ ((eval_parity f).trans hp)⟩
  · intro a
    exact ⟨pronic_twist a, (neg_pronic a).trans (pronic_twist a).symm⟩
  · have obstruct (Δ : LPoly) (j : Int) (h₁ : j*j < |evalNeg1 Δ|)
        (h₂ : |evalNeg1 Δ| < (j+1)*(j+1)) (hj : 0 ≤ j) : ¬isFoxMilnor Δ := by
      intro h
      obtain ⟨f,hf,_⟩ := fm_sq h
      have hn := no_square _ j h₁ h₂ hj (evalNeg1 f)
      exact hf.elim hn.1 hn.2
    refine ⟨obstruct _ 1 (by decide) (by decide) (by decide),
      obstruct _ 2 (by decide) (by decide) (by decide),
      obstruct _ 2 (by decide) (by decide) (by decide),
      obstruct _ 2 (by decide) (by decide) (by decide),
      (pronic_twist _).mpr ⟨1, by decide⟩,
      obstruct _ 3 (by decide) (by decide) (by decide),
      obstruct _ 3 (by decide) (by decide) (by decide)⟩
  · intro D hD N hN
    have hb : N < (N/D+1)*(N/D+1+1) := by
      have hq := Nat.div_add_mod N D
      have hr := Nat.mod_lt N hD
      have hle : D ≤ N/D := (Nat.le_div_iff_mul_le hD).mpr hN
      nlinarith [Nat.mul_le_mul_right (N/D) hle]
    have hc := Nat.mul_le_mul_left D (count_bound N _ hb)
    have hq := Nat.div_add_mod N D
    have hD' : D ≤ N := by nlinarith
    have hqle : D * (N/D) ≤ N := by omega
    have hle : D * (N/D+1) ≤ N + D := by rw [Nat.mul_add, Nat.mul_one]; omega
    omega
