import OMAStatements.S_mo_135865
import Mathlib

open OMA.S_mo_135865

namespace OMA.P_mo_135865

private theorem evalSum {R : Type} (C : CommRingData R) {r n : Nat}
    (F : Fin n → ProjBundleElem R r) (i : Fin r) :
    pbFinSum C F i = finSum C (fun k => F k i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pbFinSum, finSum, pbAdd, ih]

private theorem deltaSum {R : Type} (C : CommRingData R) {n : Nat}
    (v : Fin n → R) (i : Fin n) :
    finSum C (fun k => if i.val = k.val then v k else C.zero) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [finSum]
    by_cases h : i.val < n
    · have e : i.val ≠ n := by omega
      simp only [if_neg e, C.add_zero]
      exact ih (fun k => v k.castSucc) ⟨i.val, h⟩
    · have e : i.val = n := by omega
      have z (m : Nat) : finSum C (fun _ : Fin m => C.zero) = C.zero := by
        induction m with
        | zero => rfl
        | succ m hm => simp only [finSum, hm, C.zero_add]
      rw [if_pos e]
      have hz (k : Fin n) : (if i.val = k.val then v k.castSucc else C.zero) = C.zero :=
        if_neg (by omega)
      have hf : (fun k : Fin n => if i.val = k.val then v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
          else C.zero) = fun _ => C.zero := funext hz
      rw [hf, z, C.zero_add]
      have he : Fin.last n = i := Fin.ext e.symm
      exact congrArg v he

private theorem xiBasis {R : Type} (C : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (k : Nat) (hk : k < r) (i : Fin r) :
    xiPow C hr a k i = if i.val = k then C.one else C.zero := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have htop : r - 1 ≠ k := by omega
    change mulXi C hr a (xiPow C hr a k) i = _
    by_cases hi : i.val = 0
    · have hn : i.val ≠ k + 1 := by omega
      simp only [mulXi, dif_pos hi, ih (by omega), if_neg htop, C.mul_zero, if_neg hn]
    · have e : i.val - 1 = k ↔ i.val = k + 1 := by omega
      simp only [mulXi, dif_neg hi, ih (by omega), if_neg htop, C.mul_zero,
        C.add_zero, e]

private theorem expand {R : Type} (C : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (f : ProjBundleElem R r) :
    pbFinSum C (fun k : Fin r => pbSmul C (f k) (xiPow C hr a k.val)) = f := by
  funext i
  rw [evalSum]
  simpa only [pbSmul, xiBasis C hr a _ (Fin.isLt _), apply_ite (C.mul _), C.mul_one, C.mul_zero]
    using deltaSum C f i

private theorem pullXi {G R : Type} (H : CohomRing G R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (ha : ∀ k, IsGInvariant H (a k)) (g : G) (f : ProjBundleElem R r) :
    pbPull H g (mulXi H.ring hr a f) = mulXi H.ring hr a (pbPull H g f) := by
  funext i
  by_cases h : i.val = 0 <;>
    simp only [pbPull, mulXi, h, dite_true, dite_false, H.pull_add, H.pull_ring_mul, ha i g]

private theorem negUnique {R : Type} (C : CommRingData R) {a b : R}
    (h : C.add a b = C.zero) : a = C.neg b := by
  have e := congrArg (fun x => C.add x (C.neg b)) h
  simpa only [C.add_assoc, C.add_comm b (C.neg b), C.add_left_neg, C.add_zero, C.zero_add] using e

private theorem negNeg {R : Type} (C : CommRingData R) (x : R) : C.neg (C.neg x) = x :=
  (negUnique C ((C.add_comm x (C.neg x)).trans (C.add_left_neg x))).symm

private theorem subAddSame {R : Type} (C : CommRingData R) (x y z : R) :
    C.sub (C.add x z) (C.add y z) = C.sub x y := by
  have h : C.neg (C.add y z) = C.add (C.neg z) (C.neg y) := by
    symm
    apply negUnique C
    rw [C.add_assoc, ← C.add_assoc (C.neg y), C.add_left_neg, C.zero_add, C.add_left_neg]
  simp only [CommRingData.sub, h, ← C.add_assoc, C.add_assoc x, C.add_comm z (C.neg z),
    C.add_left_neg, C.add_zero]

private theorem traceSum {n : Nat} (M : Fin n → Fin n → Int) :
    matTrace M = ∑ i, M i i := by
  unfold matTrace
  induction n with
  | zero => simp [finSum, intCommRing]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, finSum]
    exact congrArg (fun x : Int => x + M (Fin.last n) (Fin.last n))
      (ih (fun i j => M i.castSucc j.castSucc))

private theorem traceDirect {m n : Nat} (A : Fin m → Fin m → Int) (B : Fin n → Fin n → Int) :
    matTrace (directSumMat A B) = matTrace A + matTrace B := by
  simp only [traceSum, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [directSumMat, i.isLt]
  · apply Finset.sum_congr rfl
    intro i _
    have h : ¬ (Fin.natAdd m i).val < m := by simp
    simp [directSumMat, h]

private theorem traceCopies (k n : Nat) (M : Fin n → Fin n → Int) :
    matTrace (copiesMat k n M) = (k : Int) * matTrace M := by
  simp only [traceSum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  trans ∑ _ : Fin k, ∑ j : Fin n, M j j
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    simp [copiesMat, hn, finProdFinEquiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  · simp [nsmul_eq_mul]

end OMA.P_mo_135865

open OMA.P_mo_135865

theorem OMA.solution : type_of% @OMA.S_mo_135865.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G R H r hr a ha
    have hOne g : pbPull H g (pbOne H.ring r) = pbOne H.ring r := by
      funext i
      by_cases h : i.val = 0 <;> simp [pbPull, pbOne, h, H.pull_one_ring, H.pull_zero]
    have hp g k f : pbPull H g (mulXiPow H.ring hr a k f) =
        mulXiPow H.ring hr a k (pbPull H g f) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [mulXiPow, mulXiPow, pullXi H hr a ha, ih]
    have hs g {n : Nat} (F : Fin n → R) :
        H.pull g (finSum H.ring F) = finSum H.ring (fun k => H.pull g (F k)) := by
      induction n with
      | zero => exact H.pull_zero g
      | succ n ih => simp only [finSum, H.pull_add, ih]
    refine ⟨fun f => funext fun i => H.pull_one _, fun g h f => funext fun i => H.pull_mul g h _,
      ?_, ?_, hOne, fun g f₁ f₂ => funext fun i => H.pull_add g _ _, ?_, ?_, ?_, ?_, ?_,
      expand H.ring hr a, ?_, fun h g f => funext fun i => h g _⟩
    · intro g f
      funext i
      simp only [pbPull, ← H.pull_mul, H.grp.mul_right_inv, H.pull_one]
    · intro g f
      funext i
      simp only [pbPull, ← H.pull_mul, H.grp.mul_left_inv, H.pull_one]
    · intro g f₁ f₂
      funext i
      simp only [pbMul, pbPull, evalSum, hs, pbSmul, H.pull_ring_mul]
      congr 1
      funext j
      rw [← hp]
      rfl
    · intro g
      simp only [xiClass, xiPow, hp, hOne]
    · intro g k
      simp only [xiPow, hp, hOne]
    · intro g x
      funext i
      by_cases h : i.val = 0 <;> simp [pbPull, pPull, h, H.pull_zero]
    · rw [expand]
      funext i
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      have htop : xiPow H.ring hr a s ⟨s + 1 - 1, Nat.sub_lt hr Nat.one_pos⟩ = H.ring.one := by
        rw [xiBasis H.ring hr a s (by omega)]
        simp
      by_cases hi : i.val = 0
      · change mulXi H.ring hr a (xiPow H.ring hr a s) i = a i
        simp only [mulXi, dif_pos hi, htop, H.ring.mul_one]
      · have hz : i.val - 1 ≠ s := by omega
        change mulXi H.ring hr a (xiPow H.ring hr a s) i = a i
        simp only [mulXi, dif_neg hi, htop, H.ring.mul_one, xiBasis H.ring hr a s (by omega),
          if_neg hz, H.ring.zero_add]
    · intro f₁ f₂ e
      simpa only [expand H.ring hr a] using e
  · intro G RX RY RZ r hr D
    have hPhi b (k : Fin (r - 1)) :
        D.jPull (blowupPhi D b) ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = D.HZ.ring.neg (b k) := by
      have ht : ¬ r - 1 < r - 1 := Nat.lt_irrefl _
      simp [blowupPhi, D.self_intersection, pbNeg, mulXi, embedLower, ht, k.isLt,
        D.HZ.ring.mul_zero, D.HZ.ring.add_zero]
    have hTheta x b : D.piPush (blowupTheta D x b) = x := by
      simp only [blowupTheta, blowupPhi, D.piPush_add, D.piPush_piPull, D.piPush_jPush_lower,
        D.HX.ring.add_zero]
    have hPos x b (k : Fin (r - 1)) :
        D.jPull (blowupTheta D x b) ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = D.HZ.ring.neg (b k) := by
      simp only [blowupTheta, D.jPull_add, pbAdd, D.jPull_piPull_pos, hPhi, D.HZ.ring.zero_add]
    have hPsi y (k : Fin (r - 1)) :
        blowupPsi D y k = D.HZ.ring.neg (D.jPull y ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) := by
      have hz : D.HZ.ring.neg D.HZ.ring.zero = D.HZ.ring.zero := by
        simpa only [D.HZ.ring.add_zero] using D.HZ.ring.add_left_neg D.HZ.ring.zero
      simp only [blowupPsi, CommRingData.sub, D.jPull_add, D.jPull_neg, pbAdd, pbNeg,
        D.jPull_piPull_pos, hz, D.HZ.ring.add_zero]
    have hinv y : blowupTheta D (D.piPush y) (blowupPsi D y) = y := by
      let t := blowupTheta D (D.piPush y) (blowupPsi D y)
      have hz : D.HY.ring.sub t y = D.HY.ring.zero := by
        apply D.blowup_exact
        · simp only [t, CommRingData.sub, D.piPush_add, D.piPush_neg, hTheta,
            D.HX.ring.add_comm (D.piPush y), D.HX.ring.add_left_neg]
        · intro k
          simp only [t, CommRingData.sub, D.jPull_add, D.jPull_neg, pbAdd, pbNeg, hPos, hPsi,
            negNeg, D.HZ.ring.add_comm (D.jPull y _), D.HZ.ring.add_left_neg]
      exact (negUnique D.HY.ring hz).trans (negNeg D.HY.ring y)
    have hEqPhi g b : D.HY.pull g (blowupPhi D b) = blowupPhi D (compPull D.HZ g b) := by
      rw [blowupPhi, D.jPush_equiv, blowupPhi]
      congr 1
      funext i
      by_cases hi : i.val < r - 1 <;> simp [pbPull, compPull, embedLower, hi, D.HZ.pull_zero]
    have hEqTheta g x b : D.HY.pull g (blowupTheta D x b) =
        blowupTheta D (D.HX.pull g x) (compPull D.HZ g b) := by
      simp only [blowupTheta, D.HY.pull_add, D.piPull_equiv, hEqPhi]
    refine ⟨hTheta, fun x b => funext fun k => by rw [hPsi, hPos, negNeg], hinv,
      hEqPhi, hEqTheta, ?_, ?_⟩
    · intro g y
      funext k
      have e := congrFun (D.jPull_equiv g y) ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
      simp only [pbPull] at e
      simp only [compPull, hPsi, D.HZ.pull_neg, e]
    · intro h
      have hb g (b : BlowupComp RZ r) : compPull D.HZ g b = b := funext fun i => h g _
      have hy g y : D.HY.pull g y =
          blowupTheta D (D.HX.pull g (D.piPush y)) (blowupPsi D y) := by
        calc
          _ = D.HY.pull g (blowupTheta D (D.piPush y) (blowupPsi D y)) :=
            congrArg (D.HY.pull g) (hinv y).symm
          _ = _ := by rw [hEqTheta, hb]
      refine ⟨fun g b => (hEqPhi g b).trans (congrArg (blowupPhi D) (hb g b)), ?_, ?_⟩
      · intro g y hz
        rw [hy, hz, D.HX.pull_zero, ← hz, hinv]
      · intro g y
        calc
          _ = D.HY.ring.sub (blowupTheta D (D.HX.pull g (D.piPush y)) (blowupPsi D y))
              (blowupTheta D (D.piPush y) (blowupPsi D y)) :=
            congrArg₂ D.HY.ring.sub (hy g y) (hinv y).symm
          _ = _ := by
            rw [blowupTheta, blowupTheta, subAddSame]
            simp only [CommRingData.sub, D.piPull_add, D.piPull_neg]
  · refine ⟨?_, ⟨(1, 1), by change ¬ ((1 : Int) * 1 = 1 * (-1)); decide⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    intro g p q h
    cases g <;> simpa [z2ActNormal, ProjEquiv] using h
  · refine ⟨⟨fun _ => (0, 1), ?_⟩, ⟨fun _ => (0, 1), ?_⟩, ?_⟩
    · intro h
      have e := congrArg Prod.fst (congrFun h (0 : Fin 3))
      exact (by decide : (1 : Int) ≠ 0) e
    · intro h
      have e := congrArg Prod.fst (congrFun h (0 : Fin 2))
      exact (by decide : (1 : Int) ≠ 0) e
    · intro b
      refine ⟨funext fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
        simp [intProdRing, CommRingData.sub, compPull, twoPtCohomZ2, swapPull, Prod.ext_iff] <;> omega
  · have ht m n k (AX : Fin m → Fin m → Int) (AZ : Fin n → Fin n → Int) :
        matTrace (directSumMat AX (copiesMat k n AZ)) = matTrace AX + (k : Int) * matTrace AZ := by
      rw [traceDirect, traceCopies]
    exact ⟨ht, fun m n k AX => by simp [ht, traceSum, idMat]⟩
