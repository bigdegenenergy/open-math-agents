import OMAStatements.S_mo_328196
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Normed.Group.Uniform

open OMA.S_mo_328196

namespace OMA.P_mo_328196

lemma absBound (x : Nat → ℝ) (k i : Nat) (hi : i ≤ k) : |x i| ≤ maxAbsUpTo x k := by
  induction k with
  | zero => simpa [Nat.eq_zero_of_le_zero hi, maxAbsUpTo]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

lemma absZero (x : Nat → ℝ) (k : Nat) (h : ∀ i ≤ k, x i = 0) : maxAbsUpTo x k = 0 := by
  induction k with
  | zero => simp [maxAbsUpTo, h 0 (by omega)]
  | succ k ih => simp [maxAbsUpTo, ih (fun i hi => h i (by omega)), h (k + 1) (by omega)]

lemma slZero (x : Nat → sl2) (k : Nat) (h : ∀ i ≤ k, x i = sl2.zero) :
    maxSL2NormUpTo x k = 0 := by
  induction k with
  | zero => simp [maxSL2NormUpTo, h 0 (by omega), sl2.norm, sl2.zero]
  | succ k ih =>
    simp [maxSL2NormUpTo, ih (fun i hi => h i (by omega)), h (k + 1) (by omega), sl2.norm, sl2.zero]

def spike (k : Nat) (i : Nat) : ℝ := if i = k + 1 then 1 else 0

lemma spike_ne (k : Nat) : spike k ≠ seqFrechet.zero := by
  intro h
  have he := congrFun h (k + 1)
  change spike k (k + 1) = 0 at he
  simp [spike] at he

lemma traceBound (x : sl2) : -2 ≤ (expSL2 x).mat.a + (expSL2 x).mat.d := by
  unfold expSL2
  dsimp only
  split_ifs
  · dsimp only
    linarith [Real.one_le_cosh (Real.sqrt (x.a * x.a + x.b * x.c))]
  · dsimp only
    linarith [Real.neg_one_le_cos (Real.sqrt (-(x.a * x.a + x.b * x.c)))]
  · norm_num

lemma circleHalf : Quot.mk circleRel (1 / 2) ≠ Quot.mk circleRel 0 := by
  let s : Setoid ℝ := ⟨circleRel, fun x => ⟨0, by simp⟩,
    fun ⟨z, hz⟩ => ⟨-z, by push_cast; linarith⟩,
    fun ⟨z, hz⟩ ⟨w, hw⟩ => ⟨z + w, by push_cast; linarith⟩⟩
  intro h
  have hq : Quotient.mk s (1 / 2) = Quotient.mk s 0 := h
  obtain ⟨z, hz⟩ : circleRel (1 / 2) 0 := Quotient.exact hq
  have hp : (0 : ℝ) < (z : ℝ) := by linarith
  have hl : (z : ℝ) < (1 : ℝ) := by linarith
  have hp' : (0 : ℤ) < z := by exact_mod_cast hp
  have hl' : z < (1 : ℤ) := by exact_mod_cast hl
  omega

end OMA.P_mo_328196

open OMA.P_mo_328196

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_328196.main := by
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G H φ ψ h g hg
    induction hg with
    | of_exp X => rw [φ.map_exp, ψ.map_exp, h]
    | mul _ _ ih ih' => rw [φ.map_mul, ψ.map_mul, ih, ih']
  · rintro ⟨N, hn, _, _, hz, ⟨k, C, _, hC⟩, _⟩
    have hp := absZero (spike k) k (fun i hi => by simp [spike, show i ≠ k + 1 by omega])
    have hb := hC (spike k)
    change N (spike k) ≤ C * maxAbsUpTo (spike k) k at hb
    rw [hp, mul_zero] at hb
    exact spike_ne k (hz _ (le_antisymm hb (hn _)))
  · rintro ⟨N, hn, _, _, hz, ⟨k, C, _, hC⟩, _⟩
    let x : Nat → sl2 := fun i => if i = k + 1 then ⟨1, 0, 0⟩ else sl2.zero
    have hp := slZero x k (fun i hi => by simp [x, show i ≠ k + 1 by omega])
    have hb := hC x
    change N x ≤ C * maxSL2NormUpTo x k at hb
    rw [hp, mul_zero] at hb
    have he := congrArg sl2.a (congrFun (hz x (le_antisymm hb (hn x))) (k + 1))
    change (x (k + 1)).a = 0 at he
    simp [x] at he
  · intro k ε hε
    let a : SL2 := ⟨⟨-2, 0, 0, -1 / 2⟩, by norm_num [Mat2.det]⟩
    refine ⟨fun i => if i = k + 1 then a else SL2.one, ?_, ?_⟩
    · intro i hi
      change (if i = k + 1 then a else SL2.one).distOne < ε
      simpa [show i ≠ k + 1 by omega, SL2.distOne, SL2.one, Mat2.id] using hε
    · rintro ⟨x, hx⟩
      have he := congrFun hx (k + 1)
      change expSL2 (x (k + 1)) = (if k + 1 = k + 1 then a else SL2.one) at he
      simp only [if_pos rfl] at he
      have ht := traceBound (x (k + 1))
      rw [he] at ht
      norm_num [a] at ht
  · intro k ε hε
    refine ⟨spike k, spike_ne k, ?_, ?_⟩
    · change maxAbsUpTo (spike k) k < ε
      rwa [absZero _ _ (fun i hi => by simp [spike, show i ≠ k + 1 by omega])]
    · funext i
      change Quot.mk circleRel (spike k i) = Quot.mk circleRel 0
      by_cases h : i = k + 1
      · exact Quot.sound ⟨1, by simp [spike, h]⟩
      · simp [spike, h]
  · intro k ε hε
    refine ⟨fun a => ∀ i ≤ k, a i = infTorusGroup.one i, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb i hi
      change Circle.add (a i) (b i) = Quot.mk circleRel 0
      rw [ha i hi, hb i hi]
      exact congrFun (infTorusGroup.one_mul infTorusGroup.one) i
    · intro a ha i hi
      change Circle.neg (a i) = Quot.mk circleRel 0
      rw [ha i hi]
      exact congrArg (Quot.mk circleRel) (neg_zero : -(0 : ℝ) = 0)
    · refine ⟨fun i => if i = k + 1 then Quot.mk circleRel (1 / 2) else infTorusGroup.one i,
        fun i hi => if_neg (by omega), ?_⟩
      intro h
      have he : (if k + 1 = k + 1 then Quot.mk circleRel (1 / 2)
        else Quot.mk circleRel 0) = Quot.mk circleRel 0 := congrFun h (k + 1)
      exact circleHalf ((if_pos (rfl : k + 1 = k + 1)).symm.trans he)
    · exact fun a ha i hi => ⟨0, by simpa using hε, ha i hi⟩
  · exact fun _ => ⟨0, by simp [seqAddGroup, seqFrechet]⟩
  · intro x y hx hy i
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by change x i + y i = _; simp [ha, hb]⟩
  · intro x hx i
    obtain ⟨a, ha⟩ := hx i
    exact ⟨-a, by change -(x i) = _; simp [ha]⟩
  · intro s L hs hL i
    have ht : Filter.Tendsto (fun n => s n i) Filter.atTop (nhds (L i)) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := hL i ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_eq_add_neg]
      exact (absBound (fun j => s n j + -(L j)) i i le_rfl).trans_lt (hN n hn)
    have hm := Real.isClosed_range_intCast.mem_of_tendsto ht
      (Filter.Eventually.of_forall (fun n => (hs n i).imp (fun _ h => h.symm)))
    exact hm.imp (fun _ h => h.symm)
  · intro v hv
    funext i
    change v i = 0
    by_contra h
    obtain ⟨z, hz⟩ := hv (1 / 2 / v i) i
    have he : (Quot.mk circleRel (1 / 2)) = Quot.mk circleRel 0 :=
      Quot.sound ⟨z, by
        change (1 / 2 / v i) * v i = (z : ℝ) at hz
        rw [div_mul_cancel₀ _ h] at hz
        simpa only [sub_zero] using hz⟩
    exact circleHalf he
  · intro k ε hε
    refine ⟨spike k, fun i => ?_, spike_ne k, ?_⟩
    · by_cases h : i = k + 1
      · exact ⟨1, by simp [spike, h]⟩
      · exact ⟨0, by simp [spike, h]⟩
    · change maxAbsUpTo (spike k) k < ε
      rwa [absZero _ _ (fun i hi => by simp [spike, show i ≠ k + 1 by omega])]
  · intro k
    let p : (Nat → ℝ) → Nat → ℝ := fun x i => if i ≤ k then x i else 0
    refine ⟨⟨p, fun x y => ?_, fun c x => ?_, fun m => ⟨m, 1, zero_le_one, fun x => ?_⟩⟩, ?_, ?_⟩
    · funext i
      change p (fun j => x j + y j) i = p x i + p y i
      by_cases h : i ≤ k <;> simp [p, h]
    · funext i
      change p (fun j => c * x j) i = c * p x i
      by_cases h : i ≤ k <;> simp [p, h]
    · change maxAbsUpTo (p x) m ≤ 1 * maxAbsUpTo x m
      rw [one_mul]
      induction m with
      | zero =>
        change |p x 0| ≤ |x 0|
        by_cases h : 0 ≤ k <;> simp [p, h]
      | succ m ih =>
        apply max_le_max ih
        by_cases h : m + 1 ≤ k <;> simp [p, h]
    · intro x
      apply absZero
      intro i hi
      change p x i + -(x i) = 0
      simp [p, hi]
    · refine ⟨spike k, spike_ne k, ?_⟩
      funext i
      change p (spike k) i = 0
      by_cases h : i ≤ k
      · simp [p, h, spike, show i ≠ k + 1 by omega]
      · simp [p, h]
