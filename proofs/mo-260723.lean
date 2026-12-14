import OMAStatements.S_mo_260723
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_260723

namespace OMA.P_mo_260723

open MvPolynomial

section SymAndShift

variable (K : Type*) [Field K]

noncomputable def toSym (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n => X i + C (i : K))

noncomputable def fromSym (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n => X i - C (i : K))

lemma algHom_C {σ τ : Type*} (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (c : K) :
    φ (C c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

lemma toSym_fromSym (n : ℕ) (p : MvPolynomial (Fin n) K) :
    toSym K n (fromSym K n p) = p := by
  have h : (toSym K n).comp (fromSym K n) = AlgHom.id K (MvPolynomial (Fin n) K) := by
    ext i
    simp [toSym, fromSym]
  exact congr_arg (fun f => f p) h

lemma fromSym_toSym (n : ℕ) (p : MvPolynomial (Fin n) K) :
    fromSym K n (toSym K n p) = p := by
  have h : (fromSym K n).comp (toSym K n) = AlgHom.id K (MvPolynomial (Fin n) K) := by
    ext i
    simp [toSym, fromSym]
  exact congr_arg (fun f => f p) h

lemma toSym_injective (n : ℕ) : Function.Injective (toSym K n) := by
  intro a b hab
  have h := congr_arg (fromSym K n) hab
  rwa [fromSym_toSym, fromSym_toSym] at h

lemma toSym_shift (n : ℕ) (p : MvPolynomial (Fin n) K) (c : K) :
    toSym K n (aeval (fun i : Fin n => X i + C c) p) =
      aeval (fun i : Fin n => X i + C c) (toSym K n p) := by
  have h : (toSym K n).comp (aeval (fun i : Fin n => X i + C c)) =
      (aeval (fun i : Fin n => X i + C c)).comp (toSym K n) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, map_add, algHom_C]
    simp only [toSym, aeval_X, map_add, algHom_C]
    ring
  exact congr_arg (fun f => f p) h

lemma isTranslationInvariant_toSym_iff (n : ℕ) (p : MvPolynomial (Fin n) K) :
    isTranslationInvariant (toSym K n p) ↔ isTranslationInvariant p := by
  constructor
  · intro h c
    apply toSym_injective K n
    rw [toSym_shift]
    exact h c
  · intro h c
    rw [← toSym_shift, h c]

lemma isSlCenter_iff_toSym (n : ℕ) (p : MvPolynomial (Fin n) K) :
    isSlCenter p ↔ (toSym K n p).IsSymmetric ∧ isTranslationInvariant (toSym K n p) := by
  rw [isSlCenter, isShiftedSymmetric, isTranslationInvariant_toSym_iff]
  rfl

lemma toSym_constSpec (n : ℕ) (a : K) (f : MvPolynomial (Fin (n + 1)) K) :
    toSym K n (constSpec n a f) = constSpec n (a - (n : K)) (toSym K (n + 1) f) := by
  have h : (toSym K n).comp (constSpec n a) =
      (constSpec n (a - (n : K))).comp (toSym K (n + 1)) := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [toSym, constSpec]
    · intro i
      simp [toSym, constSpec]
  exact congr_arg (fun g => g f) h

lemma isTranslationInvariant_C (n : ℕ) (c : K) :
    isTranslationInvariant (C c : MvPolynomial (Fin n) K) := by
  intro d
  simp

lemma isTranslationInvariant_add (n : ℕ) {p q : MvPolynomial (Fin n) K}
    (hp : isTranslationInvariant p) (hq : isTranslationInvariant q) :
    isTranslationInvariant (p + q) := by
  intro d
  rw [map_add, hp d, hq d]

lemma isTranslationInvariant_mul (n : ℕ) {p q : MvPolynomial (Fin n) K}
    (hp : isTranslationInvariant p) (hq : isTranslationInvariant q) :
    isTranslationInvariant (p * q) := by
  intro d
  rw [map_mul, hp d, hq d]

lemma isTranslationInvariant_aeval {m n : ℕ} (g : Fin m → MvPolynomial (Fin n) K)
    (hg : ∀ i, isTranslationInvariant (g i)) (P : MvPolynomial (Fin m) K) :
    isTranslationInvariant (aeval g P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_eq]
    exact isTranslationInvariant_C K n c
  | add p q hp hq =>
    rw [map_add]
    exact isTranslationInvariant_add K n hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact isTranslationInvariant_mul K n hp (hg i)

lemma isSymmetric_aeval {σ : Type*} {m : ℕ} (g : Fin m → MvPolynomial σ K)
    (hg : ∀ i, (g i).IsSymmetric) (P : MvPolynomial (Fin m) K) :
    (aeval g P).IsSymmetric := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_eq]
    exact IsSymmetric.C c
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact hp.mul (hg i)

end SymAndShift

section Part1

variable (K : Type*) [Field K]

lemma esymm_gt_card (n k : ℕ) (hk : n < k) :
    esymm (Fin n) K k = 0 := by
  rw [esymm, Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

lemma constSpec_esymm_succ (n : ℕ) (b : K) (k : ℕ) :
    constSpec n b (esymm (Fin (n + 1)) K (k + 1)) =
      esymm (Fin n) K (k + 1) + C b * esymm (Fin n) K k := by
  obtain hkn | hnk := le_or_gt k n
  · have hprod : Polynomial.map (constSpec n b).toRingHom
        (∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (X i)) :
          Polynomial (MvPolynomial (Fin (n + 1)) K)) =
        (∏ i : Fin n, (Polynomial.X + Polynomial.C (X i)) :
          Polynomial (MvPolynomial (Fin n) K)) *
          (Polynomial.X + Polynomial.C (C b)) := by
      rw [Polynomial.map_prod, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [constSpec]
      · simp [constSpec]
    have hcoeff := congr_arg (constSpec n b)
      (MvPolynomial.prod_X_add_C_coeff K (Fin (n + 1)) (n - k) (by simp; omega))
    rw [Fintype.card_fin] at hcoeff
    have hsub1 : n + 1 - (n - k) = k + 1 := by omega
    change (constSpec n b).toRingHom _ = _ at hcoeff
    rw [hsub1, ← Polynomial.coeff_map, hprod] at hcoeff
    rw [← hcoeff]
    set Q : Polynomial (MvPolynomial (Fin n) K) :=
      ∏ i : Fin n, (Polynomial.X + Polynomial.C (X i))
    have hQ : ∀ m ≤ n, Q.coeff m = esymm (Fin n) K (n - m) := by
      intro m hm
      simpa using MvPolynomial.prod_X_add_C_coeff K (Fin n) m (by simpa using hm)
    by_cases hkn_eq : k = n
    · subst hkn_eq
      rw [Nat.sub_self, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
        zero_add, Polynomial.coeff_mul_C, hQ 0 (Nat.zero_le _),
        Nat.sub_zero, esymm_gt_card K k (k + 1) (Nat.lt_succ_self k), zero_add, mul_comm]
    · have hk_lt : k < n := lt_of_le_of_ne hkn hkn_eq
      have hnk_eq : n - k = (n - (k + 1)) + 1 := by omega
      rw [hnk_eq, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C,
        hQ (n - (k + 1)) (Nat.sub_le _ _), hQ (n - (k + 1) + 1) (by omega)]
      have h1 : n - (n - (k + 1)) = k + 1 := by omega
      have h2 : n - (n - (k + 1) + 1) = k := by omega
      rw [h1, h2, mul_comm (esymm (Fin n) K k) (C b)]
  · rw [esymm_gt_card K (n + 1) (k + 1) (by omega),
      esymm_gt_card K n (k + 1) (by omega),
      esymm_gt_card K n k hnk, map_zero, mul_zero, add_zero]

noncomputable def liftEsymm (n : ℕ) (b : K) : ℕ → MvPolynomial (Fin (n + 1)) K
  | 0 => 1
  | k + 1 => esymm (Fin (n + 1)) K (k + 1) - C b * liftEsymm n b k

lemma liftEsymm_isSymmetric (n : ℕ) (b : K) (k : ℕ) :
    (liftEsymm K n b k).IsSymmetric := by
  induction k with
  | zero => exact IsSymmetric.one
  | succ k ih =>
    rw [liftEsymm]
    exact (esymm_isSymmetric (Fin (n + 1)) K (k + 1)).sub ((IsSymmetric.C b).mul ih)

lemma constSpec_liftEsymm (n : ℕ) (b : K) (k : ℕ) :
    constSpec n b (liftEsymm K n b k) = esymm (Fin n) K k := by
  induction k with
  | zero =>
    rw [liftEsymm, esymm_zero, map_one]
  | succ k ih =>
    rw [liftEsymm, map_sub, map_mul, algHom_C,
      constSpec_esymm_succ, ih, add_sub_cancel_right]

theorem part1 (n : ℕ) (a : K) (g : MvPolynomial (Fin n) K)
    (hg : isShiftedSymmetric g) :
    ∃ f : MvPolynomial (Fin (n + 1)) K, isShiftedSymmetric f ∧ constSpec n a f = g := by
  obtain ⟨P, hP⟩ := (esymmAlgHom_fin_bijective K n).2 ⟨toSym K n g, hg⟩
  have hP' : aeval (fun i : Fin n => esymm (Fin n) K (i.val + 1)) P = toSym K n g := by
    have := congr_arg Subtype.val hP
    simpa [esymmAlgHom_apply] using this
  let q' : MvPolynomial (Fin (n + 1)) K :=
    aeval (fun i : Fin n => liftEsymm K n (a - (n : K)) (i.val + 1)) P
  refine ⟨fromSym K (n + 1) q', ?_, ?_⟩
  · change (toSym K (n + 1) (fromSym K (n + 1) q')).IsSymmetric
    rw [toSym_fromSym]
    exact isSymmetric_aeval K _ (fun i => liftEsymm_isSymmetric K n (a - (n : K)) _) P
  · apply toSym_injective K n
    rw [toSym_constSpec, toSym_fromSym]
    dsimp [q']
    rw [comp_aeval_apply]
    calc aeval (fun i : Fin n => constSpec n (a - (n : K)) (liftEsymm K n (a - (n : K)) (i.val + 1))) P
        = aeval (fun i : Fin n => esymm (Fin n) K (i.val + 1)) P :=
            congr_arg (fun h => aeval h P)
              (funext fun i => constSpec_liftEsymm K n (a - (n : K)) (i.val + 1))
      _ = toSym K n g := hP'

end Part1

section Part2

variable (K : Type*) [Field K] [CharZero K]

lemma constSpec_sub_eq_of_inv (n : ℕ) (b c : K)
    (q : MvPolynomial (Fin (n + 1)) K)
    (hq : isTranslationInvariant q)
    (hqc : isTranslationInvariant (constSpec n b q)) :
    constSpec n (b - c) q = constSpec n b q := by
  have hcomp : (aeval (fun i : Fin n => X i + C c)).comp
      ((constSpec n b).comp (aeval (fun j : Fin (n + 1) => X j + C (-c)))) =
      constSpec n (b - c) := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, map_add, algHom_C,
        constSpec, Fin.snoc_last, aeval_C, algebraMap_eq]
      rw [← C_add, sub_eq_add_neg]
    · intro i
      simp [constSpec]
  calc constSpec n (b - c) q
      = aeval (fun i : Fin n => X i + C c)
          (constSpec n b (aeval (fun j : Fin (n + 1) => X j + C (-c)) q)) :=
          (congr_arg (fun g => g q) hcomp).symm
    _ = aeval (fun i : Fin n => X i + C c) (constSpec n b q) := by rw [hq (-c)]
    _ = constSpec n b q := hqc c

lemma constSpec_all_eq (n : ℕ) (b : K)
    (q : MvPolynomial (Fin (n + 1)) K)
    (hconst : ∀ c : K, constSpec n (b - c) q = constSpec n b q) :
    ∀ d : K, constSpec n d q = constSpec n b q := by
  let Q : Polynomial (MvPolynomial (Fin n) K) :=
    aeval (Fin.snoc (fun i : Fin n => Polynomial.C (X i)) Polynomial.X) q
  have hQ : ∀ (p : MvPolynomial (Fin (n + 1)) K) (d : K),
      Polynomial.eval (C d) (aeval (Fin.snoc (fun i : Fin n => Polynomial.C (X i)) Polynomial.X) p) =
        constSpec n d p := by
    intro p d
    induction p using MvPolynomial.induction_on with
    | C c => simp [constSpec]
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
    | mul_X p j hp =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, hp]
      congr 1
      refine Fin.lastCases ?_ ?_ j
      · simp [constSpec]
      · intro i
        simp [constSpec]
  have hroot : Q - Polynomial.C (constSpec n b q) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : (Set.range (fun c : K => (C (b - c) : MvPolynomial (Fin n) K))).Infinite := by
      refine Set.infinite_range_of_injective ?_
      intro c₁ c₂ hc
      simpa using hc
    refine hinf.mono ?_
    rintro _ ⟨c, rfl⟩
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C]
    dsimp [Q]
    rw [hQ q (b - c), hconst c, sub_self]
  intro d
  have hd := congr_arg (Polynomial.eval (C d)) (sub_eq_zero.mp hroot)
  rw [Polynomial.eval_C] at hd
  dsimp [Q] at hd
  rwa [hQ q d] at hd

lemma eval_snoc_cast (n : ℕ) (x : Fin (n + 1) → K) :
    Fin.snoc (fun i : Fin n => x i.castSucc) (x (Fin.last n)) = x := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i
    simp

lemma eval_constSpec (n : ℕ) (y : Fin n → K) (d : K) (q : MvPolynomial (Fin (n + 1)) K) :
    eval y (constSpec n d q) = eval (Fin.snoc y d) q := by
  have hcomp : (eval y).comp (constSpec n d).toRingHom = eval (Fin.snoc y d) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [constSpec]
      · intro i
        simp [constSpec]
  exact congr_arg (fun g => g q) hcomp

theorem part2 (n : ℕ) (a : K) (f : MvPolynomial (Fin (n + 1)) K)
    (hf : isSlCenter f) (hfc : isSlCenter (constSpec n a f)) :
    ∃ c : K, f = C c := by
  let q := toSym K (n + 1) f
  have hqsym : q.IsSymmetric := hf.1
  have hqinv : isTranslationInvariant q := (isTranslationInvariant_toSym_iff K (n + 1) f).mpr hf.2
  have hqcinv : isTranslationInvariant (constSpec n (a - (n : K)) q) := by
    rw [← toSym_constSpec]
    exact (isTranslationInvariant_toSym_iff K n (constSpec n a f)).mpr hfc.2
  have hconst : ∀ d : K, constSpec n d q = constSpec n (a - (n : K)) q :=
    constSpec_all_eq K n (a - (n : K)) q
      (fun c => constSpec_sub_eq_of_inv K n (a - (n : K)) c q hqinv hqcinv)
  have hlast : ∀ x : Fin (n + 1) → K,
      eval x q = eval (Function.update x (Fin.last n) 0) q := by
    intro x
    calc eval x q
        = eval (Fin.snoc (fun i : Fin n => x i.castSucc) (x (Fin.last n))) q := by
            rw [eval_snoc_cast]
      _ = eval (fun i : Fin n => x i.castSucc) (constSpec n (x (Fin.last n)) q) :=
            (eval_constSpec K n _ _ q).symm
      _ = eval (fun i : Fin n => x i.castSucc) (constSpec n 0 q) := by
            rw [hconst (x (Fin.last n)), hconst 0]
      _ = eval (Fin.snoc (fun i : Fin n => x i.castSucc) 0) q :=
            eval_constSpec K n _ _ q
      _ = eval (Function.update x (Fin.last n) 0) q := by
            refine congr_arg (fun v => eval v q) (funext fun j => ?_)
            refine Fin.lastCases ?_ ?_ j
            · simp
            · intro i
              have hne : i.castSucc ≠ Fin.last n := fun h => by
                have := congr_arg Fin.val h
                simp only [Fin.val_castSucc, Fin.val_last] at this
                omega
              simp [Function.update, hne]
  have hupd : ∀ (i : Fin (n + 1)) (x : Fin (n + 1) → K),
      eval x q = eval (Function.update x i 0) q := by
    intro i x
    let σ := Equiv.swap i (Fin.last n)
    have h1 : eval x q = eval (x ∘ σ) q := by
      conv_lhs => rw [← hqsym σ]
      rw [eval_rename]
    have h2 : eval (x ∘ σ) q = eval (Function.update (x ∘ σ) (Fin.last n) 0) q := hlast (x ∘ σ)
    have h3 : Function.update (x ∘ σ) (Fin.last n) 0 = (Function.update x i 0) ∘ σ := by
      ext j
      by_cases hj : j = Fin.last n
      · subst hj
        simp [σ]
      · have hne : σ j ≠ i := by
          intro h
          apply hj
          apply σ.injective
          rw [h]
          simp [σ]
        simp [Function.update, hj, hne]
    have h4 : eval ((Function.update x i 0) ∘ σ) q = eval (Function.update x i 0) q := by
      rw [← eval_rename, hqsym σ]
    rw [h1, h2, h3, h4]
  have hzero : ∀ (k : ℕ) (hk : k ≤ n + 1) (x : Fin (n + 1) → K),
      eval x q = eval (fun i : Fin (n + 1) => if i.val < k then 0 else x i) q := by
    intro k
    induction k with
    | zero =>
      intro _ x
      simp
    | succ k ih =>
      intro hk x
      rw [ih (Nat.le_of_succ_le hk) x]
      have hk_lt : k < n + 1 := hk
      rw [hupd ⟨k, hk_lt⟩]
      refine congr_arg (fun v => eval v q) (funext fun i => ?_)
      by_cases hi : i = ⟨k, hk_lt⟩
      · subst hi
        simp
      · have hval : i.val ≠ k := fun h => hi (Fin.ext h)
        have hiff : i.val < k + 1 ↔ i.val < k := by omega
        simp [Function.update, hi, hiff]
  have hqC : q = C (eval 0 q) := by
    apply MvPolynomial.funext
    intro x
    have h0 : (fun i : Fin (n + 1) => if i.val < n + 1 then (0 : K) else x i) = 0 :=
      funext fun i => by simp [i.isLt]
    rw [hzero (n + 1) le_rfl x, h0, eval_C]
  refine ⟨eval 0 q, ?_⟩
  calc f = fromSym K (n + 1) q := (fromSym_toSym K (n + 1) f).symm
    _ = fromSym K (n + 1) (C (eval 0 q)) := congr_arg (fromSym K (n + 1)) hqC
    _ = C (eval 0 q) := algHom_C K (fromSym K (n + 1)) (eval 0 q)

end Part2

section Part3

variable (K : Type*) [Field K]

noncomputable def ybar (n : ℕ) : MvPolynomial (Fin n) K :=
  C ((n : K)⁻¹) * ∑ j : Fin n, X j

noncomputable def centeredY (n : ℕ) (i : Fin n) : MvPolynomial (Fin n) K :=
  X i - ybar K n

noncomputable def centeredEsymm (n k : ℕ) : MvPolynomial (Fin n) K :=
  aeval (centeredY K n) (esymm (Fin n) K k)

lemma toSym_centeredShiftedEsymm (n k : ℕ) :
    toSym K n (centeredShiftedEsymm (K := K) n k) = centeredEsymm K n k := by
  rw [centeredShiftedEsymm, centeredEsymm, comp_aeval_apply]
  refine congr_arg (fun h => aeval h (esymm (Fin n) K k)) (funext fun i => ?_)
  simp only [toSym, centeredY, ybar, map_sub, map_mul, algHom_C, map_sum, aeval_X,
    add_sub_cancel_right]

lemma fromSym_centeredEsymm (n k : ℕ) :
    fromSym K n (centeredEsymm K n k) = centeredShiftedEsymm (K := K) n k := by
  rw [← toSym_centeredShiftedEsymm, fromSym_toSym]

lemma rename_ybar (n : ℕ) (e : Equiv.Perm (Fin n)) :
    rename e (ybar K n) = ybar K n := by
  simp only [ybar, map_mul, rename_C, map_sum, rename_X]
  congr 1
  exact Equiv.sum_comp e (fun j : Fin n => (X j : MvPolynomial (Fin n) K))

lemma centeredEsymm_isSymmetric (n k : ℕ) :
    (centeredEsymm K n k).IsSymmetric := by
  intro e
  rw [centeredEsymm]
  change ((rename e).comp (aeval (centeredY K n))) (esymm (Fin n) K k) = _
  have h1 : (rename e).comp (aeval (centeredY K n)) =
      (aeval (centeredY K n)).comp (rename e) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [centeredY, rename_ybar]
  rw [h1, AlgHom.comp_apply]
  congr 1
  exact esymm_isSymmetric (Fin n) K k e

lemma centeredEsymm_isTranslationInvariant (n : ℕ) (hn : 1 ≤ n) [CharZero K] (k : ℕ) :
    isTranslationInvariant (centeredEsymm K n k) := by
  intro c
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hybar : aeval (fun i : Fin n => X i + C c) (ybar K n) = ybar K n + C c := by
    simp only [ybar, map_mul, aeval_C, algebraMap_eq, map_sum, aeval_X,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_add, ← mul_assoc, ← map_natCast C n, ← C_mul, inv_mul_cancel₀ hn0, C_1, one_mul]
  have hcomp : (aeval (fun i : Fin n => X i + C c)).comp (aeval (centeredY K n)) =
      aeval (centeredY K n) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [centeredY, hybar]
  exact congr_arg (fun g => g (esymm (Fin n) K k)) hcomp

lemma centeredEsymm_one_eq_zero (n : ℕ) (hn : 1 ≤ n) [CharZero K] :
    centeredEsymm K n 1 = 0 := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [centeredEsymm, esymm_one, map_sum, aeval_X, centeredY, ybar,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← map_natCast C n, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hn0, C_1, one_mul, sub_self]

lemma aeval_centeredY_eq_self [CharZero K] (n : ℕ) (q : MvPolynomial (Fin n) K)
    (hq : isTranslationInvariant q) :
    aeval (centeredY K n) q = q := by
  let R : Polynomial (MvPolynomial (Fin n) K) :=
    aeval (fun i : Fin n => Polynomial.C (X i) + Polynomial.X) q
  have hR : ∀ (p s : MvPolynomial (Fin n) K),
      Polynomial.eval s (aeval (fun i : Fin n => Polynomial.C (X i) + Polynomial.X) p) =
        aeval (fun i : Fin n => X i + s) p := by
    intro p s
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
    | mul_X p i hp =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, hp]
  have hroot : R - Polynomial.C q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : (Set.range (fun c : K => (C c : MvPolynomial (Fin n) K))).Infinite := by
      refine Set.infinite_range_of_injective ?_
      intro c₁ c₂ hc
      exact C_injective (Fin n) K hc
    refine hinf.mono ?_
    rintro _ ⟨c, rfl⟩
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C]
    dsimp [R]
    rw [hR q (C c), hq c, sub_self]
  have heval := congr_arg (Polynomial.eval (-ybar K n)) (sub_eq_zero.mp hroot)
  rw [Polynomial.eval_C, hR q (-ybar K n)] at heval
  have hcy : (fun i : Fin n => X i + -ybar K n) = centeredY K n :=
    funext fun i => (sub_eq_add_neg _ _).symm
  rwa [hcy] at heval

lemma centeredEsymm_eq_sum (n r : ℕ) (hr : r ≤ n) :
    centeredEsymm K n r =
      ∑ j ∈ Finset.range (r + 1),
        C (Nat.choose (n - j) (r - j) : K) * (-ybar K n) ^ (r - j) * esymm (Fin n) K j := by
  have hprod : Polynomial.map (aeval (centeredY K n)).toRingHom
      (∏ i : Fin n, (Polynomial.X + Polynomial.C (X i)) : Polynomial (MvPolynomial (Fin n) K)) =
      (∏ i : Fin n, (Polynomial.X + Polynomial.C (X i)) : Polynomial (MvPolynomial (Fin n) K)).comp
        (Polynomial.X + Polynomial.C (-ybar K n)) := by
    rw [Polynomial.map_prod, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [centeredY, sub_eq_add_neg, add_assoc]
    ring
  have hlhs := congr_arg (aeval (centeredY K n))
    (MvPolynomial.prod_X_add_C_coeff K (Fin n) (n - r) (by simp))
  rw [Fintype.card_fin] at hlhs
  have hsub : n - (n - r) = r := by omega
  change (aeval (centeredY K n)).toRingHom _ = _ at hlhs
  rw [hsub, ← Polynomial.coeff_map, hprod, MvPolynomial.prod_C_add_X_eq_sum_esymm,
    Fintype.card_fin, Polynomial.sum_comp] at hlhs
  rw [centeredEsymm, ← hlhs, Polynomial.finset_sum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((Polynomial.C (esymm (Fin n) K j) * Polynomial.X ^ (n - j)).comp
        (Polynomial.X + Polynomial.C (-ybar K n))).coeff (n - r) =
      if j ≤ r then
        C (Nat.choose (n - j) (r - j) : K) * (-ybar K n) ^ (r - j) * esymm (Fin n) K j
      else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    by_cases hjr : j ≤ r
    · rw [if_pos hjr]
      have h1 : n - j - (n - r) = r - j := by omega
      have h2 : (n - j).choose (n - r) = (n - j).choose (r - j) := by
        rw [← Nat.choose_symm (show n - r ≤ n - j by omega), h1]
      rw [h1, h2]
      simp [mul_comm, mul_left_comm]
    · rw [if_neg hjr]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine (Finset.sum_congr ?_ fun _ _ => rfl).symm
  ext j
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

lemma vars_add_subset_of (n : ℕ) {p q : MvPolynomial (Fin n) K} {m : ℕ}
    (hp : ∀ j ∈ p.vars, j.val < m) (hq : ∀ j ∈ q.vars, j.val < m) :
    ∀ j ∈ (p + q).vars, j.val < m := by
  intro j hj
  rcases Finset.mem_union.mp (vars_add_subset p q hj) with h | h
  · exact hp j h
  · exact hq j h

lemma vars_mul_subset_of (n : ℕ) {p q : MvPolynomial (Fin n) K} {m : ℕ}
    (hp : ∀ j ∈ p.vars, j.val < m) (hq : ∀ j ∈ q.vars, j.val < m) :
    ∀ j ∈ (p * q).vars, j.val < m := by
  intro j hj
  rcases Finset.mem_union.mp (vars_mul p q hj) with h | h
  · exact hp j h
  · exact hq j h

lemma vars_aeval_lt (n m : ℕ) (ψ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)
    (hψ : ∀ i : Fin n, i.val < m → ∀ j ∈ (ψ (X i)).vars, j.val < m)
    (p : MvPolynomial (Fin n) K) (hp : ∀ j ∈ p.vars, j.val < m) :
    ∀ j ∈ (ψ p).vars, j.val < m := by
  intro j hj
  rw [p.as_sum, map_sum] at hj
  rcases Finset.mem_biUnion.mp (vars_sum_subset p.support _ hj) with ⟨d, hd, hjd⟩
  have hd_sub : ∀ i ∈ d.support, i.val < m := fun i hi =>
    hp i ((mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩)
  clear hp hd hj
  rw [monomial_eq, map_mul, algHom_C, map_finsuppProd] at hjd
  rcases Finset.mem_union.mp (vars_mul _ _ hjd) with hC | hprod
  · rw [vars_C] at hC; simp at hC
  · dsimp [Finsupp.prod] at hprod
    have hprod' := vars_prod (s := d.support) (f := fun i => ψ (X i ^ d i)) hprod
    rcases Finset.mem_biUnion.mp hprod' with ⟨i, hi, hji⟩
    rw [map_pow] at hji
    exact hψ i (hd_sub i hi) j (vars_pow _ _ hji)

lemma triangular_injective (n : ℕ)
    (φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)
    (hφ : ∀ i : Fin n, ∃ (a : K) (p : MvPolynomial (Fin n) K),
      a ≠ 0 ∧ φ (X i) = C a * X i + p ∧ ∀ j ∈ p.vars, j.val < i.val) :
    Function.Injective φ := by
  suffices h : ∀ m ≤ n, ∃ ψ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K,
      (∀ i : Fin n, i.val < m → ψ (φ (X i)) = X i) ∧
      (∀ i : Fin n, m ≤ i.val → ψ (X i) = X i) ∧
      (∀ i : Fin n, i.val < m → ∀ j ∈ (ψ (X i)).vars, j.val < m) by
    obtain ⟨ψ, hleft, _, _⟩ := h n le_rfl
    have hcomp : ψ.comp φ = AlgHom.id K (MvPolynomial (Fin n) K) := by
      apply MvPolynomial.algHom_ext
      intro i
      exact hleft i i.isLt
    intro x y hxy
    have hxy' := congr_arg ψ hxy
    change (ψ.comp φ) x = (ψ.comp φ) y at hxy'
    rwa [hcomp] at hxy'
  intro m hm
  induction m with
  | zero =>
    refine ⟨AlgHom.id K _, fun i hi => by omega, fun i _ => rfl, fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨ψ, hψ_left, hψ_right, hψ_vars⟩ := ih (Nat.le_of_succ_le hm)
    let i₀ : Fin n := ⟨m, hm⟩
    obtain ⟨a, p, ha, hφi₀, hpvars⟩ := hφ i₀
    let δ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      aeval (fun i : Fin n => if i = i₀ then C (a⁻¹) * (X i₀ - ψ p) else X i)
    let ψ' := δ.comp ψ
    have hψp_vars : ∀ j ∈ (ψ p).vars, j.val < m :=
      vars_aeval_lt K n m ψ hψ_vars p hpvars
    have hδ_fix : ∀ q : MvPolynomial (Fin n) K, (∀ j ∈ q.vars, j.val < m) → δ q = q := by
      intro q hq
      apply hom_congr_vars (f₁ := δ.toRingHom) (f₂ := RingHom.id _)
      · ext r
        simp [algHom_C]
      · intro j hj _
        have hj_ne : j ≠ i₀ := fun h => by have := hq j hj; rw [h] at this; exact Nat.lt_irrefl m this
        simp [δ, hj_ne]
      · rfl
    refine ⟨ψ', ?_, ?_, ?_⟩
    · intro i hi
      by_cases him : i.val < m
      · rw [AlgHom.coe_comp, Function.comp_apply, hψ_left i him]
        have hi_ne : i ≠ i₀ := fun h => by rw [h] at him; exact Nat.lt_irrefl m him
        simp [δ, hi_ne]
      · have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
        subst hi_eq
        rw [AlgHom.coe_comp, Function.comp_apply, hφi₀, map_add, map_mul, algHom_C,
          hψ_right i₀ le_rfl, map_add, map_mul, algHom_C,
          hδ_fix (ψ p) hψp_vars]
        have hδi₀ : δ (X i₀) = C (a⁻¹) * (X i₀ - ψ p) := by simp [δ]
        rw [hδi₀, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
    · intro i hi
      have him : m ≤ i.val := by omega
      have hi_ne : i ≠ i₀ := fun h => by rw [h] at hi; exact Nat.not_succ_le_self m hi
      rw [AlgHom.coe_comp, Function.comp_apply, hψ_right i him]
      simp [δ, hi_ne]
    · intro i hi j hj
      by_cases him : i.val < m
      · rw [AlgHom.coe_comp, Function.comp_apply, hδ_fix (ψ (X i)) (hψ_vars i him)] at hj
        exact Nat.lt_succ_of_lt (hψ_vars i him j hj)
      · have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
        subst hi_eq
        rw [AlgHom.coe_comp, Function.comp_apply, hψ_right i₀ le_rfl] at hj
        have hδi₀ : δ (X i₀) = C (a⁻¹) * (X i₀ - ψ p) := by simp [δ]
        rw [hδi₀] at hj
        rcases Finset.mem_union.mp (vars_mul _ _ hj) with hC | hsub
        · simp [vars_C] at hC
        · rw [sub_eq_add_neg] at hsub
          rcases Finset.mem_union.mp (vars_add_subset _ _ hsub) with hX | hneg
          · have hX' : j ∈ (X i₀ : MvPolynomial (Fin n) K).vars := hX
            rw [vars_X] at hX'
            rcases Finset.mem_singleton.mp hX' with rfl
            exact Nat.lt_succ_self m
          · rw [← neg_one_mul, ← C_1, ← C_neg] at hneg
            rcases Finset.mem_union.mp (vars_mul _ _ hneg) with hC' | hpj
            · simp [vars_C] at hC'
            · exact Nat.lt_succ_of_lt (hψp_vars j hpj)

theorem part3 [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (slBasisMap (K := K) n) ∧
    ∀ f : MvPolynomial (Fin n) K,
      isSlCenter f ↔ ∃ P : MvPolynomial (Fin (n - 1)) K, slBasisMap n P = f := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · let E : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      aeval (fun i : Fin n => esymm (Fin n) K (i.val + 1))
    have hE_inj : Function.Injective E := by
      have h := esymmAlgHom_fin_injective K (m := n) (n := n) le_rfl
      intro a b hab
      apply h
      ext1
      simpa [E, esymmAlgHom_apply] using hab
    let Φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      aeval (fun i : Fin n =>
        if hi : i.val = 0 then C ((n : K)⁻¹) * X i
        else ∑ j ∈ Finset.range (i.val + 2),
          C (Nat.choose (n - j) (i.val + 1 - j) : K) *
            (-(C ((n : K)⁻¹) * X ⟨0, hn⟩)) ^ (i.val + 1 - j) *
            (if hj : 0 < j ∧ j ≤ n then X ⟨j - 1, by omega⟩ else 1))
    have hΦ_inj : Function.Injective Φ := by
      apply triangular_injective K n Φ
      intro i
      by_cases hi0 : i.val = 0
      · refine ⟨(n : K)⁻¹, 0, inv_ne_zero hn0, ?_, by simp⟩
        simp [Φ, hi0]
      · refine ⟨1, ∑ j ∈ Finset.range (i.val + 1),
          C (Nat.choose (n - j) (i.val + 1 - j) : K) *
            (-(C ((n : K)⁻¹) * X ⟨0, hn⟩)) ^ (i.val + 1 - j) *
            (if hj : 0 < j ∧ j ≤ n then X ⟨j - 1, by omega⟩ else 1), one_ne_zero, ?_, ?_⟩
        · dsimp [Φ]
          rw [aeval_X, if_neg hi0, Finset.sum_range_succ, one_mul, add_comm]
          congr 1
          have hj_cond : 0 < i.val + 1 ∧ i.val + 1 ≤ n := ⟨Nat.succ_pos _, i.isLt⟩
          have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
          simp [hj_cond, hfin]
        · intro j hj
          have hj_sum := vars_sum_subset (Finset.range (i.val + 1)) _ hj
          rcases Finset.mem_biUnion.mp hj_sum with ⟨k, hk, hjk⟩
          rw [Finset.mem_range] at hk
          rcases Finset.mem_union.mp (vars_mul _ _ hjk) with hmul1 | hlast
          · rcases Finset.mem_union.mp (vars_mul _ _ hmul1) with hC | hpow
            · rw [vars_C] at hC; simp at hC
            · have hneg := vars_pow _ _ hpow
              rw [← neg_one_mul, ← C_1, ← C_neg] at hneg
              rcases Finset.mem_union.mp (vars_mul _ _ hneg) with hC1 | hmul2
              · rw [vars_C] at hC1; simp at hC1
              · rcases Finset.mem_union.mp (vars_mul _ _ hmul2) with hC2 | hX0
                · rw [vars_C] at hC2; simp at hC2
                · rw [vars_X] at hX0
                  rcases Finset.mem_singleton.mp hX0 with rfl
                  exact Nat.pos_of_ne_zero hi0
          · by_cases hkcond : 0 < k ∧ k ≤ n
            · rw [dif_pos hkcond] at hlast
              rw [vars_X] at hlast
              rcases Finset.mem_singleton.mp hlast with rfl
              change k - 1 < i.val
              omega
            · rw [dif_neg hkcond, vars_one] at hlast
              simp at hlast
    have hEΦ : ∀ i : Fin n,
        E (Φ (X i)) = if i.val = 0 then ybar K n else centeredEsymm K n (i.val + 1) := by
      intro i
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0]
        simp [Φ, hi0, E, esymm_one, ybar]
      · rw [if_neg hi0]
        dsimp [Φ]
        rw [aeval_X, if_neg hi0, map_sum, centeredEsymm_eq_sum K n (i.val + 1) i.isLt]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [map_mul, map_mul, algHom_C, map_pow, map_neg,
          map_mul, algHom_C]
        have hE0 : E (X ⟨0, hn⟩) = ∑ l : Fin n, X l := by
          simp [E, esymm_one]
        rw [hE0]
        have htail : E (if hj0 : 0 < j ∧ j ≤ n then X ⟨j - 1, by omega⟩ else (1 : MvPolynomial (Fin n) K)) =
            esymm (Fin n) K j := by
          by_cases hj0 : j = 0
          · subst hj0
            have hcond : ¬ (0 < 0 ∧ 0 ≤ n) := by omega
            rw [dif_neg hcond, map_one, esymm_zero]
          · have hcond : 0 < j ∧ j ≤ n := ⟨Nat.pos_of_ne_zero hj0, by omega⟩
            rw [dif_pos hcond]
            simp only [E, aeval_X]
            have hsucc : j - 1 + 1 = j := by omega
            rw [hsucc]
        rw [htail]
        rfl
    let emb : Fin (n - 1) → Fin n := fun k => ⟨k.val + 1, by omega⟩
    have hemb_inj : Function.Injective emb := fun a b hab => by
      ext
      have := congr_arg Fin.val hab
      dsimp [emb] at this
      omega
    have hcomp : (toSym K n).comp (slBasisMap n) = (E.comp Φ).comp (rename emb) := by
      ext k
      simp only [AlgHom.coe_comp, Function.comp_apply, slBasisMap, aeval_X,
        toSym_centeredShiftedEsymm, rename_X]
      rw [hEΦ (emb k)]
      simp [emb]
    intro P₁ P₂ hP
    apply (rename_injective emb hemb_inj)
    apply hΦ_inj
    apply hE_inj
    have h := congr_arg (toSym K n) hP
    change ((toSym K n).comp (slBasisMap n)) P₁ = ((toSym K n).comp (slBasisMap n)) P₂ at h
    rwa [hcomp] at h
  · intro f
    constructor
    · intro hf
      rw [isSlCenter_iff_toSym] at hf
      obtain ⟨Q, hQ⟩ := (esymmAlgHom_fin_bijective K n).2 ⟨toSym K n f, hf.1⟩
      have hQ' : aeval (fun i : Fin n => esymm (Fin n) K (i.val + 1)) Q = toSym K n f := by
        have := congr_arg Subtype.val hQ
        simpa [esymmAlgHom_apply] using this
      have hcenter : aeval (fun i : Fin n => centeredEsymm K n (i.val + 1)) Q = toSym K n f := by
        calc aeval (fun i : Fin n => centeredEsymm K n (i.val + 1)) Q
            = aeval (centeredY K n) (aeval (fun i : Fin n => esymm (Fin n) K (i.val + 1)) Q) := by
                rw [comp_aeval_apply]; rfl
          _ = aeval (centeredY K n) (toSym K n f) := by rw [hQ']
          _ = toSym K n f := aeval_centeredY_eq_self K n (toSym K n f) hf.2
      let P : MvPolynomial (Fin (n - 1)) K :=
        aeval (fun i : Fin n => if hi : i.val = 0 then 0 else X ⟨i.val - 1, by omega⟩) Q
      refine ⟨P, ?_⟩
      apply toSym_injective K n
      rw [slBasisMap, comp_aeval_apply]
      have hgen : (fun k : Fin (n - 1) => toSym K n (centeredShiftedEsymm (K := K) n (k.val + 2))) =
          (fun k : Fin (n - 1) => centeredEsymm K n (k.val + 2)) :=
        funext fun k => toSym_centeredShiftedEsymm K n (k.val + 2)
      rw [hgen, comp_aeval_apply, ← hcenter]
      refine congr_arg (fun h => aeval h Q) (funext fun i => ?_)
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0, map_zero, hi0, zero_add, centeredEsymm_one_eq_zero K n hn]
      · rw [dif_neg hi0, aeval_X]
        have hsub : i.val - 1 + 2 = i.val + 1 := by omega
        rw [hsub]
    · rintro ⟨P, rfl⟩
      rw [isSlCenter_iff_toSym]
      have hsym_eval : toSym K n (slBasisMap n P) =
          aeval (fun k : Fin (n - 1) => centeredEsymm K n (k.val + 2)) P := by
        rw [slBasisMap, comp_aeval_apply]
        exact congr_arg (fun h => aeval h P)
          (funext fun k => toSym_centeredShiftedEsymm K n (k.val + 2))
      rw [hsym_eval]
      exact ⟨isSymmetric_aeval K _ (fun k => centeredEsymm_isSymmetric K n _) P,
        isTranslationInvariant_aeval K _ (fun k => centeredEsymm_isTranslationInvariant K n hn _) P⟩

end Part3

section Part4

variable (K : Type*) [Field K]

lemma sum_fin_val_mul_two (n : ℕ) :
    2 * ∑ i : Fin n, (i : K) = (n : K) * ((n : K) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, mul_add]
    rw [ih]
    push_cast
    ring

lemma barySpec_centeredShiftedEsymm [CharZero K] (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    barySpec n (centeredShiftedEsymm (K := K) (n + 1) k) =
      centeredShiftedEsymm (K := K) n k := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ybarX : MvPolynomial (Fin n) K := C ((n : K)⁻¹) * ∑ j : Fin n, (X j - C (j : K))
  have hsum_val : C ((n : K)⁻¹) * ∑ j : Fin n, (C (j : K) : MvPolynomial (Fin n) K) =
      C ((n : K) - (((n + 1 : ℕ) : K) / 2)) := by
    have h2 : (2 : K) ≠ 0 := by norm_num
    have hsum : ∑ j : Fin n, (j : K) = (n : K) * ((n : K) - 1) / 2 := by
      calc ∑ j : Fin n, (j : K)
          = (2 * ∑ j : Fin n, (j : K)) / 2 := by field_simp
        _ = (n : K) * ((n : K) - 1) / 2 := by rw [sum_fin_val_mul_two]
    rw [← map_sum, ← C_mul, hsum]
    congr 1
    push_cast
    field_simp
    ring
  have hy_last : barySpec n (X (Fin.last n) - C ((Fin.last n : Fin (n + 1)) : K)) = ybarX := by
    simp only [barySpec, map_sub, aeval_X, Fin.snoc_last, aeval_C, algebraMap_eq,
      Fin.val_last]
    dsimp [ybarX]
    simp only [Finset.sum_sub_distrib, mul_sub]
    rw [hsum_val]
    simp only [map_sub]
    ring
  have hy_cast : ∀ i : Fin n,
      barySpec n (X i.castSucc - C ((i.castSucc : Fin (n + 1)) : K)) = X i - C (i : K) := by
    intro i
    simp [barySpec]
  have hybar_bary : barySpec n (C (((n + 1 : ℕ) : K)⁻¹) *
      ∑ l : Fin (n + 1), (X l - C (l : K))) = ybarX := by
    rw [map_mul, algHom_C, map_sum, Fin.sum_univ_castSucc]
    simp_rw [hy_cast, hy_last]
    have hS : ∑ i : Fin n, (X i - C (i : K)) = C (n : K) * ybarX := by
      dsimp [ybarX]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hn0, C_1, one_mul]
    rw [hS]
    have hadd : C (n : K) * ybarX + ybarX = C ((n + 1 : ℕ) : K) * ybarX := by
      push_cast
      rw [map_add, map_one]
      ring
    rw [hadd, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hn1, C_1, one_mul]
  let z : Fin n → MvPolynomial (Fin n) K :=
    fun i => (X i - C (i : K)) - ybarX
  have hspec : barySpec n (centeredShiftedEsymm (K := K) (n + 1) k) =
      aeval (Fin.snoc z 0) (esymm (Fin (n + 1)) K k) := by
    rw [centeredShiftedEsymm, comp_aeval_apply]
    refine congr_arg (fun h => aeval h (esymm (Fin (n + 1)) K k)) (funext fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · rw [map_sub, hy_last, hybar_bary, sub_self, Fin.snoc_last]
    · intro i
      rw [map_sub, hy_cast i, hybar_bary, Fin.snoc_castSucc]
  rw [hspec]
  have hcomp : aeval (Fin.snoc z 0) (esymm (Fin (n + 1)) K k) =
      aeval z (constSpec n 0 (esymm (Fin (n + 1)) K k)) := by
    symm
    dsimp [constSpec]
    rw [comp_aeval_apply]
    refine congr_arg (fun h => aeval h (esymm (Fin (n + 1)) K k)) (funext fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp
  rw [hcomp]
  have hcs : constSpec n (0 : K) (esymm (Fin (n + 1)) K k) = esymm (Fin n) K k := by
    cases k with
    | zero => simp
    | succ k => rw [constSpec_esymm_succ, C_0, zero_mul, add_zero]
  rw [hcs]
  rfl

theorem part4 [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    (∀ f : MvPolynomial (Fin (n + 1)) K, isSlCenter f → isSlCenter (barySpec n f)) ∧
    (∀ g : MvPolynomial (Fin n) K, isSlCenter g →
      ∃ f : MvPolynomial (Fin (n + 1)) K, isSlCenter f ∧ barySpec n f = g) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ n →
      barySpec n (centeredShiftedEsymm (K := K) (n + 1) k) = centeredShiftedEsymm n k) ∧
    barySpec n (centeredShiftedEsymm (K := K) (n + 1) (n + 1)) = 0 := by
  have hcoh : ∀ k : ℕ, barySpec n (centeredShiftedEsymm (K := K) (n + 1) k) =
      centeredShiftedEsymm (K := K) n k := fun k => barySpec_centeredShiftedEsymm K n hn k
  have hlast : barySpec n (centeredShiftedEsymm (K := K) (n + 1) (n + 1)) = 0 := by
    rw [hcoh (n + 1), centeredShiftedEsymm, esymm_gt_card K n (n + 1) (Nat.lt_succ_self n), map_zero]
  refine ⟨?_, ?_, fun k _ _ => hcoh k, hlast⟩
  · intro f hf
    obtain ⟨P, rfl⟩ := ((part3 K (n + 1) (by omega)).2 f).mp hf
    let Q : MvPolynomial (Fin (n - 1)) K :=
      aeval (fun j : Fin n => if hj : j.val < n - 1 then X ⟨j.val, hj⟩ else 0) P
    have hQ : barySpec n (slBasisMap (n + 1) P) = slBasisMap n Q := by
      dsimp [slBasisMap, Q]
      rw [comp_aeval_apply, comp_aeval_apply]
      refine congr_arg (fun h => aeval h P) (funext fun j => ?_)
      change barySpec n (centeredShiftedEsymm (K := K) (n + 1) (j.val + 2)) =
        aeval (fun k : Fin (n - 1) => centeredShiftedEsymm (K := K) n (k.val + 2))
          (if hj : j.val < n - 1 then X ⟨j.val, hj⟩ else 0)
      by_cases hj : j.val < n - 1
      · rw [dif_pos hj, aeval_X, hcoh (j.val + 2)]
      · have hj_eq : j.val + 2 = n + 1 := by omega
        rw [dif_neg hj, map_zero, hj_eq, hlast]
    rw [hQ]
    exact ((part3 K n hn).2 (slBasisMap n Q)).mpr ⟨Q, rfl⟩
  · intro g hg
    obtain ⟨P, rfl⟩ := ((part3 K n hn).2 g).mp hg
    let P' : MvPolynomial (Fin n) K :=
      rename (fun j : Fin (n - 1) => ⟨j.val, by omega⟩) P
    refine ⟨slBasisMap (n + 1) P', ?_, ?_⟩
    · exact ((part3 K (n + 1) (by omega)).2 _).mpr ⟨P', rfl⟩
    · dsimp [slBasisMap, P']
      rw [comp_aeval_apply, aeval_rename]
      exact congr_arg (fun h => aeval h P) (funext fun j => hcoh (j.val + 2))

end Part4

end OMA.P_mo_260723

theorem OMA.solution : type_of% @OMA.S_mo_260723.main := by
  intro K _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_260723.part1 K
  · exact OMA.P_mo_260723.part2 K
  · exact OMA.P_mo_260723.part3 K
  · exact OMA.P_mo_260723.part4 K
