import OMAStatements.S_mo_319756
import Mathlib

open OMA.S_mo_319756

namespace OMA.P_mo_319756

set_option maxHeartbeats 2000000 in
lemma cover : FanCoversOctant sigmaFan := by
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change 0 ≤ z at hz
  by_cases h₁ : 0 ≤ 9 * x + 0 * y + -63 * z ∧ 0 ≤ 0 * x + 9 * y + -45 * z ∧ 0 ≤ 0 * x + 0 * y + 81 * z
  · refine ⟨⟨rayE1, rayE2, rayV3⟩, by decide +kernel, 81, (9 * x + 0 * y + -63 * z), (0 * x + 9 * y + -45 * z), (0 * x + 0 * y + 81 * z), by omega, by omega, by omega, by omega, ?_⟩
    simp only [Vec3.smul, Vec3.add, rayE1, rayE2, rayV3]
    congr 1 <;> ring
  · by_cases h₂ : 0 ≤ 45 * x + -63 * y + 0 * z ∧ 0 ≤ 0 * x + -9 * y + 45 * z ∧ 0 ≤ 0 * x + 81 * y + 0 * z
    · by_cases h₁ : 0 ≤ 9 * x + -45 * y + 0 * z ∧ 0 ≤ 0 * x + -18 * y + 9 * z ∧ 0 ≤ 0 * x + 81 * y + 0 * z
      · refine ⟨⟨rayE1, rayE3, rayV4⟩, by decide +kernel, 81, (9 * x + -45 * y + 0 * z), (0 * x + -18 * y + 9 * z), (0 * x + 81 * y + 0 * z), by omega, by omega, by omega, by omega, ?_⟩
        simp only [Vec3.smul, Vec3.add, rayE1, rayE3, rayV4]
        congr 1 <;> ring
      · by_cases h₂ : 0 ≤ 9 * x + -9 * y + -18 * z ∧ 0 ≤ 0 * x + 18 * y + -9 * z ∧ 0 ≤ 0 * x + -9 * y + 45 * z
        · refine ⟨⟨rayE1, rayV3, rayV4⟩, by decide +kernel, 81, (9 * x + -9 * y + -18 * z), (0 * x + 18 * y + -9 * z), (0 * x + -9 * y + 45 * z), by omega, by omega, by omega, by omega, ?_⟩
          simp only [Vec3.smul, Vec3.add, rayE1, rayV3, rayV4]
          congr 1 <;> ring
        · have h₃ : 0 ≤ -9 * x + 9 * y + 18 * z ∧ 0 ≤ -9 * x + 45 * y + 0 * z ∧ 0 ≤ 45 * x + -63 * y + 0 * z := by omega
          by_cases h₁ : 0 ≤ -27 * x + 36 * y + 9 * z ∧ 0 ≤ -27 * x + 54 * y + 0 * z ∧ 0 ≤ 45 * x + -63 * y + 0 * z
          · refine ⟨⟨rayE3, rayV3, rayV6⟩, by decide +kernel, 81, (-27 * x + 36 * y + 9 * z), (-27 * x + 54 * y + 0 * z), (45 * x + -63 * y + 0 * z), by omega, by omega, by omega, by omega, ?_⟩
            simp only [Vec3.smul, Vec3.add, rayE3, rayV3, rayV6]
            congr 1 <;> ring
          · by_cases h₂ : 0 ≤ 0 * x + -18 * y + 9 * z ∧ 0 ≤ 27 * x + -54 * y + 0 * z ∧ 0 ≤ -9 * x + 45 * y + 0 * z
            · refine ⟨⟨rayE3, rayV4, rayV6⟩, by decide +kernel, 81, (0 * x + -18 * y + 9 * z), (27 * x + -54 * y + 0 * z), (-9 * x + 45 * y + 0 * z), by omega, by omega, by omega, by omega, ?_⟩
              simp only [Vec3.smul, Vec3.add, rayE3, rayV4, rayV6]
              congr 1 <;> ring
            · have h₃ : 0 ≤ 0 * x + 18 * y + -9 * z ∧ 0 ≤ 27 * x + -36 * y + -9 * z ∧ 0 ≤ -9 * x + 9 * y + 18 * z := by omega
              refine ⟨⟨rayV3, rayV4, rayV6⟩, by decide +kernel, 81, (0 * x + 18 * y + -9 * z), (27 * x + -36 * y + -9 * z), (-9 * x + 9 * y + 18 * z), by omega, by omega, by omega, by omega, ?_⟩
              simp only [Vec3.smul, Vec3.add, rayV3, rayV4, rayV6]
              congr 1 <;> ring
    · have h₃ : 0 ≤ -45 * x + 63 * y + 0 * z ∧ 0 ≤ -9 * x + 0 * y + 63 * z ∧ 0 ≤ 81 * x + 0 * y + 0 * z := by omega
      by_cases h₁ : 0 ≤ -18 * x + 9 * y + 0 * z ∧ 0 ≤ -36 * x + 0 * y + 9 * z ∧ 0 ≤ 81 * x + 0 * y + 0 * z
      · refine ⟨⟨rayE2, rayE3, rayV2⟩, by decide +kernel, 81, (-18 * x + 9 * y + 0 * z), (-36 * x + 0 * y + 9 * z), (81 * x + 0 * y + 0 * z), by omega, by omega, by omega, by omega, ?_⟩
        simp only [Vec3.smul, Vec3.add, rayE2, rayE3, rayV2]
        congr 1 <;> ring
      · by_cases h₂ : 0 ≤ -18 * x + 27 * y + -9 * z ∧ 0 ≤ 36 * x + 0 * y + -9 * z ∧ 0 ≤ -9 * x + 0 * y + 63 * z
        · by_cases h₁ : 0 ≤ -9 * x + 18 * y + -27 * z ∧ 0 ≤ 27 * x + 0 * y + -27 * z ∧ 0 ≤ -9 * x + 0 * y + 63 * z
          · by_cases h₁ : 0 ≤ 0 * x + 9 * y + -45 * z ∧ 0 ≤ 18 * x + 0 * y + -45 * z ∧ 0 ≤ -9 * x + 0 * y + 63 * z
            · refine ⟨⟨rayE2, rayV3, rayV7⟩, by decide +kernel, 81, (0 * x + 9 * y + -45 * z), (18 * x + 0 * y + -45 * z), (-9 * x + 0 * y + 63 * z), by omega, by omega, by omega, by omega, ?_⟩
              simp only [Vec3.smul, Vec3.add, rayE2, rayV3, rayV7]
              congr 1 <;> ring
            · by_cases h₂ : 0 ≤ -18 * x + 9 * y + 0 * z ∧ 0 ≤ -18 * x + 0 * y + 45 * z ∧ 0 ≤ 27 * x + 0 * y + -27 * z
              · refine ⟨⟨rayE2, rayV5, rayV7⟩, by decide +kernel, 81, (-18 * x + 9 * y + 0 * z), (-18 * x + 0 * y + 45 * z), (27 * x + 0 * y + -27 * z), by omega, by omega, by omega, by omega, ?_⟩
                simp only [Vec3.smul, Vec3.add, rayE2, rayV5, rayV7]
                congr 1 <;> ring
              · have h₃ : 0 ≤ 18 * x + -9 * y + 0 * z ∧ 0 ≤ 0 * x + -9 * y + 45 * z ∧ 0 ≤ -9 * x + 18 * y + -27 * z := by omega
                refine ⟨⟨rayV3, rayV5, rayV7⟩, by decide +kernel, 81, (18 * x + -9 * y + 0 * z), (0 * x + -9 * y + 45 * z), (-9 * x + 18 * y + -27 * z), by omega, by omega, by omega, by omega, ?_⟩
                simp only [Vec3.smul, Vec3.add, rayV3, rayV5, rayV7]
                congr 1 <;> ring
          · by_cases h₂ : 0 ≤ -18 * x + 9 * y + 0 * z ∧ 0 ≤ -27 * x + 0 * y + 27 * z ∧ 0 ≤ 36 * x + 0 * y + -9 * z
            · refine ⟨⟨rayE2, rayV2, rayV5⟩, by decide +kernel, 81, (-18 * x + 9 * y + 0 * z), (-27 * x + 0 * y + 27 * z), (36 * x + 0 * y + -9 * z), by omega, by omega, by omega, by omega, ?_⟩
              simp only [Vec3.smul, Vec3.add, rayE2, rayV2, rayV5]
              congr 1 <;> ring
            · have h₃ : 0 ≤ 18 * x + -9 * y + 0 * z ∧ 0 ≤ 9 * x + -18 * y + 27 * z ∧ 0 ≤ -18 * x + 27 * y + -9 * z := by omega
              refine ⟨⟨rayV3, rayV2, rayV5⟩, by decide +kernel, 81, (18 * x + -9 * y + 0 * z), (9 * x + -18 * y + 27 * z), (-18 * x + 27 * y + -9 * z), by omega, by omega, by omega, by omega, ?_⟩
              simp only [Vec3.smul, Vec3.add, rayV3, rayV2, rayV5]
              congr 1 <;> ring
        · have h₃ : 0 ≤ 18 * x + -27 * y + 9 * z ∧ 0 ≤ 18 * x + -9 * y + 0 * z ∧ 0 ≤ -45 * x + 63 * y + 0 * z := by omega
          refine ⟨⟨rayE3, rayV3, rayV2⟩, by decide +kernel, 81, (18 * x + -27 * y + 9 * z), (18 * x + -9 * y + 0 * z), (-45 * x + 63 * y + 0 * z), by omega, by omega, by omega, by omega, ?_⟩
          simp only [Vec3.smul, Vec3.add, rayE3, rayV3, rayV2]
          congr 1 <;> ring

lemma bounds (m : InvariantMonomial) :
    1 ≤ tauVal2 m ∧ 1 ≤ tauVal3 m ∧
    2 ≤ (tauStrictExp m).1 + (tauStrictExp m).2.1 + (tauStrictExp m).2.2 := by
  rcases m with ⟨a,b,c,hi,hn⟩
  have hm := Nat.mod_eq_zero_of_dvd hi
  simp only [tauStrictExp, tauVal1, tauVal2, tauVal3]
  omega

lemma zeroMul (R : CommRingData) (x : R.carrier) : R.mul R.zero x = R.zero := by
  have h : R.add (R.mul R.zero x) (R.mul R.zero x) = R.mul R.zero x := by
    rw [R.mul_comm R.zero x, ← R.left_distrib, R.zero_add]
  have h' := congrArg (fun y => R.add y (R.neg (R.mul R.zero x))) h
  simpa only [R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] using h'

lemma mulZero (R : CommRingData) (x : R.carrier) : R.mul x R.zero = R.zero := by
  rw [R.mul_comm, zeroMul]

lemma termZero (R : CommRingData) (a : R.carrier) (i j k : Nat)
    (h : 0 < i + j + k) :
    R.mul a (R.mul (powR R R.zero i) (R.mul (powR R R.zero j) (powR R R.zero k))) =
      R.zero := by
  cases i <;> cases j <;> cases k <;>
    first | omega | simp [powR, zeroMul, mulZero]

lemma jac (R : CommRingData) (p : Poly3 R)
    (hd : ∀ t ∈ p, 2 ≤ t.2.1 + t.2.2.1 + t.2.2.2) :
    evalPoly3 R p R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial1 R p) R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial2 R p) R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial3 R p) R.zero R.zero R.zero = R.zero := by
  induction p with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons t p ih =>
    obtain ⟨a,i,j,k⟩ := t
    have ht := hd (a,i,j,k) (List.mem_cons_self ..)
    obtain ⟨h0,h1,h2,h3⟩ := ih (fun t hm => hd t (List.mem_cons_of_mem _ hm))
    refine ⟨?_, ?_, ?_, ?_⟩
    · change R.add _ (evalPoly3 R p R.zero R.zero R.zero) = R.zero
      rw [termZero R a i j k (by dsimp at ht; omega), h0, R.zero_add]
    · cases i <;> simp only [partial1, List.map_cons, evalPoly3, List.foldr_cons]
      all_goals first
        | exact (congrArg (fun v => R.add R.zero v) h1).trans (R.zero_add _)
        | rw [zeroMul, R.zero_add]; exact h1
        | rw [termZero R _ _ _ _ (by dsimp at ht; omega), R.zero_add]; exact h1
    · cases j <;> simp only [partial2, List.map_cons, evalPoly3, List.foldr_cons]
      all_goals first
        | rw [zeroMul, R.zero_add]; exact h2
        | rw [termZero R _ _ _ _ (by dsimp at ht; omega), R.zero_add]; exact h2
    · cases k <;> simp only [partial3, List.map_cons, evalPoly3, List.foldr_cons]
      all_goals first
        | rw [zeroMul, R.zero_add]; exact h3
        | rw [termZero R _ _ _ _ (by dsimp at ht; omega), R.zero_add]; exact h3

end OMA.P_mo_319756

open OMA.P_mo_319756

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_319756.main := by
  refine ⟨?_, ?_, ?_, by decide +kernel, ?_, by decide +kernel,
    cover, ?_, ?_, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro k m hk - ⟨hx,hy,hz⟩
    have hki : (0 : Int) < k := by exact_mod_cast hk
    exact ⟨nonneg_of_mul_nonneg_right hx hki, nonneg_of_mul_nonneg_right hy hki,
      nonneg_of_mul_nonneg_right hz hki⟩
  · rintro ⟨a,b,c⟩ ⟨x,y,z⟩ ⟨t,ht⟩ ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    change a + 2*b + 4*c = 9*t at ht
    change y - 2*x = 9*p at hp
    change z - 4*x = 9*q at hq
    have h : (9 : Int) ∣ a*x + b*y + c*z := by
      refine ⟨t*x + b*p + c*q, ?_⟩
      linear_combination x * ht + b * hp + c * hq
    change a*x + b*y + c*z = 9 * ((a*x + b*y + c*z) / 9)
    rw [mul_comm 9, Int.ediv_mul_cancel h]
  · unfold Cone3.isSmoothInN inLattice9N inOctant
    decide +kernel
  · intro st hs
    simp only [resolutionSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h|h|h|h|h|h <;> subst st <;>
      unfold StellarStep.valid <;> decide +kernel
  · intro c hc
    change c ∈ [⟨rayE1, rayE2, rayV3⟩,
      ⟨rayE1, rayE3, rayV4⟩,
      ⟨rayE1, rayV3, rayV4⟩,
      ⟨rayE3, rayV3, rayV6⟩,
      ⟨rayE3, rayV4, rayV6⟩,
      ⟨rayV3, rayV4, rayV6⟩,
      ⟨rayE2, rayE3, rayV2⟩,
      ⟨rayE2, rayV3, rayV7⟩,
      ⟨rayE2, rayV5, rayV7⟩,
      ⟨rayV3, rayV5, rayV7⟩,
      ⟨rayE2, rayV2, rayV5⟩,
      ⟨rayV3, rayV2, rayV5⟩,
      ⟨rayE3, rayV3, rayV2⟩] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst c <;>
      unfold Cone3.isSmoothInN inLattice9N inOctant <;> decide +kernel
  · intro r hr
    simp only [interiorRays, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h|h|h|h|h|h <;> subst r <;> unfold inStrictInterior <;> decide +kernel
  · intro m
    refine ⟨?_, ?_, ?_, bounds m⟩
    · simp [tauVal1, latticePairing, dot3, InvariantMonomial.toVec3, tauCone, rayE3]
    · simp [tauVal2, latticePairing, dot3, InvariantMonomial.toVec3, tauCone, rayV3,
        Int.natCast_ediv, mul_comm]
    · simp [tauVal3, latticePairing, dot3, InvariantMonomial.toVec3, tauCone, rayV2,
        Int.natCast_ediv, mul_comm]
  · intro R h
    simp only [tauPullback, timesExceptional, residualOnTau, List.map_map]
    apply List.map_congr_left
    intro t _
    obtain ⟨a,m⟩ := t
    obtain ⟨h2,h3,_⟩ := bounds m
    simp [Function.comp, tauStrictExp, Nat.sub_add_cancel h2, Nat.sub_add_cancel h3]
  · intro R h t
    have he : tauTest R ((t, mon102) :: h) = R.add t (tauTest R h) := by
      have hOne : R.mul t R.one = t := (R.mul_comm t R.one).trans (R.one_mul t)
      simp [hOne, tauTest, residualOnTau, evalPoly3, tauStrictExp, tauVal1, tauVal2, tauVal3,
        mon102, powR, R.one_mul, R.mul_comm]
    refine ⟨he, ?_⟩
    rw [he]
    constructor
    · intro h0
      have hh := congrArg (fun x => R.add x (R.neg (tauTest R h))) h0
      simpa only [R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] using hh
    · rintro rfl
      rw [R.add_comm, R.add_neg]
  · intro R h ht
    constructor <;> rintro ⟨q,hq⟩ <;> apply ht <;>
      exact (hq R.one R.zero R.zero).trans (zeroMul R _)
  · intro R h
    apply jac
    intro t ht
    rcases List.mem_map.mp ht with ⟨⟨a,m⟩,_,rfl⟩
    exact (bounds m).2.2
  · intro R
    simp [residualOnTau, evalPoly3, tauStrictExp, tauVal1, tauVal2, tauVal3, mon102,
      powR, R.one_mul, R.add_comm, R.zero_add]
  · intro R
    simp [residualOnChart1, chart1StrictExp, evalPoly3, mon900, powR, R.one_mul,
      R.add_comm, R.zero_add]
