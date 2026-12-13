import OMAStatements.S_mo_173009

open OMA.S_mo_173009

namespace OMA.P_mo_173009

lemma natPow_zpow {K : Type} [Field K] (x : K) (n : ℕ) (s : ℤ) :
    (x ^ n) ^ s = x ^ (s * (n : ℤ)) := by
  rw [zpow_mul', zpow_natCast]

lemma factorProduct {K : Type} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ)
    (a b : Fin (m + 1) → K) (r : ℕ) :
    (∏ i, (a i ^ r * b i ^ c i) ^ ((-1 : ℤ) ^ i.val)) =
      (∏ i, a i ^ ((-1 : ℤ) ^ i.val)) ^ r *
        ∏ i, b i ^ ((-1 : ℤ) ^ i.val * (c i : ℤ)) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (mul_zpow _ _ _).trans
    (congrArg₂ (· * ·)
      (by rw [natPow_zpow, zpow_mul, zpow_natCast])
      (natPow_zpow _ _ _))

lemma factorTwist {K : Type} [Field K] {m r : ℕ} (c : Fin (m + 1) → ℕ)
    (D : ∀ i, Matrix (Fin (c i)) (Fin (c i)) K)
    (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K) :
    twistedComplexDet (twistByLocalSystem D M) =
      complexDet D ^ r * ∏ i, (M i).det ^ ((-1 : ℤ) ^ i.val * (c i : ℤ)) := by
  simpa only [twistedComplexDet, twistByLocalSystem, complexDet, Matrix.det_kronecker,
    Fintype.card_fin] using
      factorProduct c (fun i => (D i).det) (fun i => (M i).det) r

lemma prod_const_zpow {K : Type} [Field K] {ι : Type*} (x : K) (hx : x ≠ 0)
    (s : Finset ι) (e : ι → ℤ) : (∏ i ∈ s, x ^ e i) = x ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hx]

lemma shiftedSign (m : ℕ) (i : Fin (m + 1)) :
    (-1 : ℤ) ^ i.val * (-1) = (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ i.rev.val := by
  have hsum : i.val + i.rev.val = m := by
    have hi := i.isLt
    simp only [Fin.val_rev]
    omega
  have hp : (-1 : ℤ) ^ (m + 1) = ((-1 : ℤ) ^ i.val * (-1)) * (-1 : ℤ) ^ i.rev.val := by
    calc
      (-1 : ℤ) ^ (m + 1) = (-1 : ℤ) ^ ((i.val + i.rev.val) + 1) :=
        congrArg ((-1 : ℤ) ^ ·) (by omega)
      _ = _ := by rw [pow_succ, pow_add]; ring
  rw [hp, mul_assoc]
  rcases neg_one_pow_eq_or ℤ i.rev.val with h | h <;> rw [h] <;> norm_num

lemma oddSign {m : ℕ} (hm : m % 2 = 1) (i : Fin (m + 1)) :
    (-1 : ℤ) ^ i.rev.val = -((-1 : ℤ) ^ i.val) := by
  have he : (-1 : ℤ) ^ (m + 1) = 1 := by
    rw [neg_one_pow_eq_pow_mod_two, show (m + 1) % 2 = 0 by omega, pow_zero]
  simpa [he] using (shiftedSign m i).symm

lemma oddSymmetricSq {K : Type} [Field K] {m : ℕ} (hm : m % 2 = 1)
    (f : Fin (m + 1) → K) (hn : ∀ i, f i ≠ 0)
    (hs : ∀ i, f i.rev = f i) :
    (∏ i, f i ^ ((-1 : ℤ) ^ i.val)) ^ 2 = 1 := by
  let g : Fin (m + 1) → K := fun i => f i ^ ((-1 : ℤ) ^ i.val)
  change (∏ i, g i) ^ 2 = 1
  calc
    (∏ i, g i) ^ 2 = (∏ i, g i) * ∏ i, g (Fin.revPerm i) := by
      rw [Equiv.prod_comp, pow_two]
    _ = ∏ i, g i * g (Fin.revPerm i) := Finset.prod_mul_distrib.symm
    _ = 1 := by
      apply Finset.prod_eq_one
      intro i _
      change f i ^ ((-1 : ℤ) ^ i.val) * f i.rev ^ ((-1 : ℤ) ^ i.rev.val) = 1
      rw [hs, oddSign hm, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (hn i))]

end OMA.P_mo_173009

open OMA.P_mo_173009

theorem OMA.solution : type_of% @OMA.S_mo_173009.main := by
  refine ⟨?_, ?_, ?_, shiftedSign, ?_, ?_, ?_⟩
  · intro K _ m c
    refine ⟨?_, ?_, ?_⟩
    · simp [complexDet]
    · intro A B
      simp only [complexDet, Matrix.det_mul, mul_zpow, Finset.prod_mul_distrib]
    · intro D
      simp only [complexDet, Matrix.det_transpose]
  · intro K _ m r c D M
    refine ⟨factorTwist c D M, fun hr => ?_⟩
    let B : Fin (m + 1) → Matrix (Fin 1) (Fin 1) K := fun i _ _ => (M i).det
    change twistedComplexDet (twistByLocalSystem D M) =
      complexDet D ^ (r - 1) * twistedComplexDet (twistByLocalSystem D B)
    rw [factorTwist c D M, factorTwist c D B]
    have hB (i : Fin (m + 1)) : (B i).det = (M i).det := Matrix.det_fin_one (B i)
    simp only [hB, pow_one, ← mul_assoc, ← pow_succ]
    rw [Nat.sub_add_cancel hr]
  · intro K _ m r c D M hM
    rw [factorTwist c D (fun _ => M)]
    exact congrArg (fun x => complexDet D ^ r * x)
      (prod_const_zpow M.det hM Finset.univ (fun i => (-1 : ℤ) ^ i.val * (c i : ℤ)))
  · intro m c hm hc
    let f : Fin (m + 1) → ℤ := fun i => (-1 : ℤ) ^ i.val * (c i : ℤ)
    change (∑ i, f i) = 0
    have h : (∑ i, f i) = -(∑ i, f i) := calc
      (∑ i, f i) = ∑ i, f (Fin.revPerm i) := (Equiv.sum_comp Fin.revPerm f).symm
      _ = -(∑ i, f i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change (-1 : ℤ) ^ i.rev.val * (c i.rev : ℤ) = -((-1 : ℤ) ^ i.val * (c i : ℤ))
        rw [hc, oddSign hm, neg_mul]
    omega
  · intro K _ m c D hm hn hs
    exact oddSymmetricSq hm (fun i => (D i).det) hn hs
  · intro K _ m c D hm hn hs
    have h := oddSymmetricSq hm (fun i => (D i).det ^ 2)
      (fun i => pow_ne_zero 2 (hn i)) hs
    simp_rw [natPow_zpow, zpow_mul, zpow_natCast, Finset.prod_pow, ← pow_mul] at h
    exact h
