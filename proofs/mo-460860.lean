import OMAStatements.S_mo_460860
import Mathlib

open OMA.S_mo_460860
open Finset

namespace OMA.P_mo_460860

lemma sum_eq {A : Type} [AddCommMonoid A] (n : Nat) (f : Fin n → A) :
    finSumR (· + ·) 0 n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumR]
  | succ n ih => rw [finSumR, ih, Fin.sum_univ_castSucc]; rfl

lemma lattice (N : Nat) (hN : 0 < N) (lam : Fin N → Nat) (k : Nat) :
    finSumR (· + ·) 0 N lam = N * k ↔
    ∃ c : Fin N → Int, c ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0 ∧
      ∀ i : Fin N, (lam i : Int) - (k : Int) =
        c i - (if h : 0 < i.val then c ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0) := by
  let f (n : Nat) : Int := if hn : n < N then (lam ⟨n, hn⟩ : Int) - k else 0
  let s (n : Nat) : Int := ∑ j ∈ range n, f j
  have hs (n : Nat) (hn : n < N) : s (n + 1) = s n + ((lam ⟨n, hn⟩ : Int) - k) := by
    simp [s, f, sum_range_succ, hn]
  have hs0 : s 0 = 0 := by simp [s]
  have hlast : N - 1 + 1 = N := by omega
  have he : s N = 0 ↔ finSumR (· + ·) 0 N lam = N * k := by
    change (∑ j ∈ range N, f j) = 0 ↔ _
    rw [← Fin.sum_univ_eq_sum_range, sum_eq]
    simp only [f, Fin.isLt, dite_true, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_eq_zero]
    exact_mod_cast (Iff.rfl : (∑ i, lam i) = N * k ↔ _)
  rw [← he]
  constructor
  · intro h
    refine ⟨fun i => s (i.val + 1), by simpa only [hlast] using h, ?_⟩
    rintro ⟨n, hn⟩
    change _ = s (n + 1) - (if 0 < n then s (n - 1 + 1) else 0)
    cases n with
    | zero => simp only [Nat.lt_irrefl, if_false]; rw [hs 0 hn, hs0]; omega
    | succ n => simp only [Nat.zero_lt_succ, if_true, Nat.add_sub_cancel]; rw [hs (n + 1) hn]; omega
  · rintro ⟨c, hc, hr⟩
    have hp : ∀ n (hn : n < N), c ⟨n, hn⟩ = s (n + 1) := by
      intro n
      induction n with
      | zero =>
        intro hn
        have h := hr ⟨0, hn⟩
        simp only [Fin.val_mk, Nat.lt_irrefl, dite_false, sub_zero] at h
        rw [hs 0 hn, hs0, zero_add, h]
      | succ n ih =>
        intro hn
        have h := hr ⟨n + 1, hn⟩
        simp only [Fin.val_mk, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel] at h
        rw [ih (by omega : n < N)] at h
        rw [hs (n + 1) hn]
        omega
    rw [← hlast, ← hp (N - 1) (by omega), hc]

lemma gi_assoc : Std.Associative giMul := ⟨fun a b c => by
  apply Prod.ext <;> simp only [giMul] <;> ring⟩

lemma gi_comm : Std.Commutative giMul := ⟨fun a b => by
  apply Prod.ext <;> simp only [giMul] <;> ring⟩

lemma separate (q₁ q₂ : Int) (d₁ d₂ : Fin 3 → Int × Int) (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0)
    (he : ∀ i j, torusAct giMul d₁ d₂ u9Mat i j =
      giMul (q₁ * q₂, 0) (conjMat giConj u9Mat i j)) : False := by
  letI := gi_assoc
  letI := gi_comm
  let s : Int × Int := (q₁ * q₂, 0)
  let v := conjMat giConj u9Mat
  have cross (i j k l : Fin 3) :
      giMul (giMul s s) (giMul (giMul (v i k) (v j l)) (giMul (u9Mat i l) (u9Mat j k))) =
      giMul (giMul s s) (giMul (giMul (v i l) (v j k)) (giMul (u9Mat i k) (u9Mat j l))) := by
    calc
      _ = giMul (giMul (giMul s (v i k)) (giMul s (v j l))) (giMul (u9Mat i l) (u9Mat j k)) := by ac_rfl
      _ = giMul (giMul (giMul s (v i l)) (giMul s (v j k))) (giMul (u9Mat i k) (u9Mat j l)) := by
        change giMul (giMul (giMul _ (conjMat _ _ _ _)) (giMul _ (conjMat _ _ _ _))) _ =
          giMul (giMul (giMul _ (conjMat _ _ _ _)) (giMul _ (conjMat _ _ _ _))) _
        dsimp only [s]
        rw [← he i k, ← he j l, ← he i l, ← he j k]
        unfold torusAct
        ac_rfl
      _ = _ := by ac_rfl
  have hi := congrArg Prod.snd (cross 0 1 0 1)
  change (q₁*q₂ * (q₁*q₂) - 0*0) * (-288) + (q₁*q₂*0 + 0*(q₁*q₂)) * (-296) =
    (q₁*q₂ * (q₁*q₂) - 0*0) * 288 + (q₁*q₂*0 + 0*(q₁*q₂)) * (-296) at hi
  have hz : (q₁ * q₂) * (q₁ * q₂) = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero h₁ h₂) (mul_ne_zero h₁ h₂) hz

end OMA.P_mo_460860

open OMA.P_mo_460860

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_460860.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R add mul neg cj z o h N U hU
    obtain ⟨_, _, _, _, ma, mc, mo, _, _, cm, _, _, _, ci⟩ := h
    letI : Std.Associative mul := ⟨ma⟩
    letI : Std.Commutative mul := ⟨mc⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d e hd he
      constructor
      · intro i j
        simp only [modSqMat, torusAct, cm]
        calc
          _ = mul (mul (d i) (cj (d i))) (mul (mul (e j) (cj (e j))) (mul (U i j) (cj (U i j)))) := by ac_rfl
          _ = _ := by rw [hd i, he j, mo, mo]
      · intro i k j l
        simp only [jarlskog, torusAct, cm]
        calc
          _ = mul (mul (d i) (cj (d i))) (mul (mul (d k) (cj (d k)))
              (mul (mul (e j) (cj (e j))) (mul (mul (e l) (cj (e l)))
                (mul (mul (U i j) (U k l)) (mul (cj (U i l)) (cj (U k j))))))) := by ac_rfl
          _ = _ := by rw [hd i, hd k, he j, he l]; simp only [mo]
    · intro i
      simpa only [modSqMat, if_pos rfl, if_true] using hU.1 i i
    · intro j
      simpa only [modSqMat, mc (cj (U _ j)) (U _ j), if_pos rfl, if_true] using hU.2 j j
    · intro i j
      simp only [modSqMat, conjMat, ci]
      exact mc _ _
    · intro i k j l
      simp only [jarlskog, conjMat, cm, ci]
  · intro R add mul neg cj z o h
    obtain ⟨aa, ac, az, an, ma, mc, mo, md, _, cm, cn, _, _, ci⟩ := h
    letI : Add R := ⟨add⟩
    letI : Mul R := ⟨mul⟩
    letI : Neg R := ⟨neg⟩
    letI : Zero R := ⟨z⟩
    letI : One R := ⟨o⟩
    letI : CommRing R := CommRing.ofMinimalAxioms aa az an ma mc mo md
    have mn (a b : R) : mul a (neg b) = neg (mul a b) := mul_neg a b
    have nm (a b : R) : mul (neg a) b = neg (mul a b) := neg_mul a b
    have nn (a : R) : neg (neg a) = a := neg_neg a
    have cancel (a : R) : add a (neg a) = z := add_neg_cancel a
    have fs (f : Fin 2 → R) : finSumR add z 2 f = add (f 0) (f 1) :=
      congrArg (fun t => add t (f 1)) (az (f 0))
    constructor
    · intro a b hab
      have hba := (ac (mul b (cj b)) (mul a (cj a))).trans hab
      constructor
      · have h00 : su2Mat neg cj a b 0 0 = a := rfl
        have h01 : su2Mat neg cj a b 0 1 = neg (cj b) := rfl
        have h10 : su2Mat neg cj a b 1 0 = b := rfl
        have h11 : su2Mat neg cj a b 1 1 = cj a := rfl
        simp only [IsUnitaryMat, Fin.forall_fin_two, fs, h00, h01, h10, h11,
          if_pos rfl, if_neg (by decide : (0 : Fin 2) ≠ 1), if_neg (by decide : (1 : Fin 2) ≠ 0),
          ci, cn, mn, nm, nn]
        simp only [mc] at hab hba ⊢
        simp only [an, cancel, hab, hba, if_true, eq_self, and_self]
      · change mul (mul a (cj a)) (mul (cj (neg (cj b))) (cj b)) = _
        rw [cn, ci, nm, mn]
    · intro a b a' b' p q hp hq ha hb
      have hca := congrArg cj ha
      have hcb := congrArg cj hb
      simp only [cm, ci] at hca hcb
      refine ⟨?_, ?_, ?_⟩
      · norm_num [IsTorusDiag, Fin.forall_fin_two, ci, hp, mc (cj p) p]
      · norm_num [IsTorusDiag, Fin.forall_fin_two, ci, hq, mc (cj q) q]
      · simp only [Fin.forall_fin_two]
        change (_ ∧ _) ∧ (_ ∧ _)
        constructor <;> constructor <;> norm_num [torusAct, su2Mat, mn, nm, ha, hb, hca, hcb]
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, ?_⟩
    rintro ⟨q, r, d, e, hq, hr, _, _, he⟩
    exact separate q r d e hq hr he
  · refine ⟨?_, ?_, lattice, by unfold IsSSYT21; decide +kernel⟩
    · intro R T add mul neg z o d wt chi id aa ac az an mc mo md nd hid h0 hn c
      letI : Add R := ⟨add⟩
      letI : Zero R := ⟨z⟩
      letI : Neg R := ⟨neg⟩
      letI : AddGroup R := AddGroup.ofLeftAxioms aa az an
      have mz x : mul x z = z := by
        have he := md x z z
        rw [az] at he
        exact (add_left_cancel ((add_zero (mul x z)).trans he)).symm
      have dist x y v : mul (add x y) v = add (mul x v) (mul y v) := by
        rw [mc (add x y) v, md, mc v x, mc v y]
      have hd x v (hv : mul x v = v) : x = o ∨ v = z := by
        have he : mul (add (neg o) x) v = z := calc
          _ = add (mul (neg o) v) (mul o v) := by rw [dist, hv, mo]
          _ = z := by rw [← dist, an, mc z v, mz]
        rcases nd _ _ he with hx | hz
        · exact Or.inl (add_left_cancel (hx.trans (an o).symm))
        · exact Or.inr hz
      constructor
      · intro h a b hw
        rcases hw with ha | hb
        · obtain ⟨t, ht⟩ := hn _ ha
          exact (hd _ _ (by simpa only [hid, mc (chi (wt a) t) o, mo] using h t id a b)).resolve_left ht
        · obtain ⟨t, ht⟩ := hn _ hb
          exact (hd _ _ (by simpa only [hid, mo] using h id t a b)).resolve_left ht
      · intro h t u a b
        by_cases hw : wt a ≠ 0 ∨ wt b ≠ 0
        · rw [h a b hw, mz]
        · push_neg at hw
          rw [hw.1, hw.2, h0, h0, mo, mo]
    · intro n
      unfold su2ZeroWeightMult
      split
      · exact ⟨fun _ => rfl, fun _ => ⟨n / 2, by omega, by omega⟩⟩
      · exact ⟨fun ⟨j, _, hj⟩ => by omega, fun h => by omega⟩
