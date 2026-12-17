import OMAStatements.S_mo_370354
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

open OMA.S_mo_370354

namespace OMA.P_mo_370354

theorem tlen : (f4PosRoots.length = 24 ∧ e6PosRoots.length = 36 ∧
        e7PosRoots.length = 63 ∧ e8PosRoots.length = 120) := by decide +kernel

theorem tp1 : (∀ i j : Fin 4, dotVec (f4Omegas i) (fun t => 2 * f4Simple j t / dotVec (f4Simple j) (f4Simple j)) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 6, dotVec (e6Omegas i) (e6Simple j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 7, dotVec (e7Omegas i) (e7Simple j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 8, dotVec (e8Omegas i) (e8Simple j) = if i = j then 1 else 0) := by decide +kernel

theorem tf4 : (∀ i : Fin 4, dynkinIdxSU f4PosRoots f4Omegas 52 (fundWt i) = (![18, 882, 126, 6] : Fin 4 → ℚ) i) := by decide +kernel

theorem te6 : (∀ i : Fin 6, dynkinIdxSU e6PosRoots e6Omegas 78 (fundWt i) = (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℚ) i) := by decide +kernel

theorem te8 : (∀ i : Fin 8, dynkinIdxSU e8PosRoots e8Omegas 248 (fundWt i) =
        (![1500, 85500, 5292000, 8345660400, 141605100, 1778400, 14700, 60] : Fin 8 → ℚ) i) := by decide +kernel

theorem deriv_formula {r : ℕ} (d idx : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ)
    (h : isDynkinDerivation d idx I) (p : MvPolynomial (Fin r) ℤ) :
    I p = ∑ i, idx i * MvPolynomial.eval d (MvPolynomial.pderiv i p) := by
  obtain ⟨hadd, hmul, hX⟩ := h
  let F : MvPolynomial (Fin r) ℤ →+ ℤ := AddMonoidHom.mk' I hadd
  have h1 : I 1 = 0 := by
    have := hmul 1 1
    simp only [mul_one, map_one, one_mul] at this
    linarith
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : I (MvPolynomial.C a) = a * I 1 := by
      rw [MvPolynomial.C_eq_smul_one]
      have := F.map_zsmul a (1 : MvPolynomial (Fin r) ℤ)
      simpa [F, smul_eq_mul] using this
    rw [this, h1, mul_zero]
    simp
  | add p q hp hq =>
    rw [hadd, hp, hq, ← Finset.sum_add_distrib]
    simp [mul_add]
  | mul_X p j hp =>
    rw [hmul, hp, hX]
    simp [Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [apply_ite (MvPolynomial.eval d), map_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl (fun i _ => by ring)

theorem e6part (I : MvPolynomial (Fin 6) ℤ → ℤ)
    (h : isDynkinDerivation ![27, 78, 351, 2925, 351, 27] ![6, 24, 150, 1800, 150, 6] I)
    (p : MvPolynomial (Fin 6) ℤ) (hp : dualE6 p = p) : (12 : ℤ) ∣ I p := by
  rw [deriv_formula _ _ I h p]
  have hσ : Function.Injective (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) := by decide
  have hd : (![27, 78, 351, 2925, 351, 27] : Fin 6 → ℤ) ∘ (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6)
      = ![27, 78, 351, 2925, 351, 27] := by
    funext i; fin_cases i <;> rfl
  have hp' : MvPolynomial.rename (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) p = p := hp
  have key : ∀ x : Fin 6, MvPolynomial.eval ![27, 78, 351, 2925, 351, 27]
      (MvPolynomial.pderiv ((![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) x) p)
      = MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv x p) := by
    intro x
    have := MvPolynomial.pderiv_rename (R := ℤ) hσ x p
    rw [hp'] at this
    rw [this, MvPolynomial.eval_rename, hd]
  have k0 : MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 5 p)
      = MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 0 p) := key 0
  have k2 : MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 4 p)
      = MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 2 p) := key 2
  rw [Fin.sum_univ_six, k0, k2]
  refine ⟨MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 0 p)
    + 2 * MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 1 p)
    + 25 * MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 2 p)
    + 150 * MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 3 p), ?_⟩
  simp only [Matrix.cons_val]
  ring

def ρ7 : Fin 8 → ℚ := fun t => ((List.finRange 7).map fun i => e7Omegas i t).sum
def lam7 (n : Fin 7 → ℕ) : Fin 8 → ℚ :=
  fun t => ((List.finRange 7).map fun i => (n i : ℚ) * e7Omegas i t).sum

theorem unf (n : Fin 7 → ℕ) : dynkinIdxSU e7PosRoots e7Omegas 133 n =
    (e7PosRoots.map fun α => dotVec (fun t => lam7 n t + ρ7 t) α / dotVec ρ7 α).prod / 133 *
      dotVec (lam7 n) (fun t => lam7 n t + 2 * ρ7 t) := rfl

theorem lin (n : Fin 7 → ℕ) (α : Fin 8 → ℚ) : dotVec (fun t => lam7 n t + ρ7 t) α =
    dotVec ρ7 α + ∑ i, (n i : ℚ) * dotVec (e7Omegas i) α := by
  simp only [dotVec, lam7, ← Fin.sum_univ_def, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [add_comm]
  congr 1
  exact Finset.sum_comm

theorem quad (n : Fin 7 → ℕ) : dotVec (lam7 n) (fun t => lam7 n t + 2 * ρ7 t) =
    ∑ i, ∑ j, (n i : ℚ) * n j * dotVec (e7Omegas i) (e7Omegas j) +
      2 * ∑ i, (n i : ℚ) * dotVec (e7Omegas i) ρ7 := by
  simp only [dotVec, lam7, ← Fin.sum_univ_def, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun t _ => by ring))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun t _ => by ring))

theorem tF1 : ∀ α ∈ e7PosRoots, 0 < dotVec ρ7 α ∧ ∀ i : Fin 7, 0 ≤ dotVec (e7Omegas i) α := by
  decide +kernel
theorem tF2 : ∀ i j : Fin 7, 0 ≤ dotVec (e7Omegas i) (e7Omegas j) := by decide +kernel
theorem tF3 : ∀ i : Fin 7, 0 ≤ dotVec (e7Omegas i) ρ7 := by decide +kernel
theorem tI0 : dynkinIdxSU e7PosRoots e7Omegas 133 0 = 0 := by decide +kernel

theorem prod_mono {X : Type} (L : List X) (f g : X → ℚ) (h : ∀ a ∈ L, 1 ≤ f a ∧ f a ≤ g a) :
    1 ≤ (L.map f).prod ∧ (L.map f).prod ≤ (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    obtain ⟨ih1, ih2⟩ := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.prod_cons]
    refine ⟨one_le_mul_of_one_le_of_one_le ha.1 ih1, ?_⟩
    exact mul_le_mul ha.2 ih2 (by linarith) (by linarith)

theorem mono (n n' : Fin 7 → ℕ) (hn : ∀ i, n i ≤ n' i) :
    dynkinIdxSU e7PosRoots e7Omegas 133 n ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n' := by
  have hn' : ∀ i, (n i : ℚ) ≤ n' i := fun i => by exact_mod_cast hn i
  rw [unf, unf]
  have hW := prod_mono e7PosRoots (fun α => dotVec (fun t => lam7 n t + ρ7 t) α / dotVec ρ7 α)
    (fun α => dotVec (fun t => lam7 n' t + ρ7 t) α / dotVec ρ7 α) (by
      intro α hα
      obtain ⟨hp, hc⟩ := tF1 α hα
      simp only [lin]
      constructor
      · rw [le_div_iff₀ hp, one_mul]
        have : 0 ≤ ∑ i, (n i : ℚ) * dotVec (e7Omegas i) α :=
          Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hc i))
        linarith
      · gcongr with i
        exact hc i
        exact hn i)
  have hQ : 0 ≤ dotVec (lam7 n) (fun t => lam7 n t + 2 * ρ7 t) := by
    rw [quad]
    exact add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (tF2 i j))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (tF3 i)))
  have hQ' : dotVec (lam7 n) (fun t => lam7 n t + 2 * ρ7 t) ≤
      dotVec (lam7 n') (fun t => lam7 n' t + 2 * ρ7 t) := by
    rw [quad, quad]
    gcongr with i _ j _ i _
    · exact tF2 i j
    · exact hn i
    · exact hn j
    · exact tF3 i
    · exact hn i
  have hW0 : 0 ≤ (e7PosRoots.map fun α => dotVec (fun t => lam7 n' t + ρ7 t) α / dotVec ρ7 α).prod := by
    linarith [hW.1, hW.2]
  gcongr
  exact hW.2

theorem te7 : (∀ i : Fin 7, dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt i) = (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i) ∧
      dynkinIdxSU e7PosRoots e7Omegas 133 (fun j => if j = 6 then 2 else 0) = 660 := by decide +kernel

theorem fund_le (n : Fin 7 → ℕ) (i : Fin 7) (h : n i ≠ 0) : ∀ j, fundWt i j ≤ n j := by
  intro j
  unfold fundWt
  split_ifs with hj
  · subst hj; omega
  · omega

theorem I12 (n : Fin 7 → ℕ) (hn : n ≠ 0) : 12 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have h1 := mono _ _ (fund_le n i hi)
  rw [te7.1 i] at h1
  have : (12 : ℚ) ≤ (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i := by
    fin_cases i <;> norm_num
  linarith

theorem I36 (n : Fin 7 → ℕ) (hn : n ≠ 0) (hpar : (n 1 + n 4 + n 6) % 2 = 0) :
    36 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  by_cases h : ∃ i : Fin 7, i ≠ 6 ∧ n i ≠ 0
  · obtain ⟨i, hi6, hi⟩ := h
    have h1 := mono _ _ (fund_le n i hi)
    rw [te7.1 i] at h1
    have : (36 : ℚ) ≤ (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i := by
      fin_cases i <;> simp_all <;> norm_num
    linarith
  · push Not at h
    have h6 : n 6 ≠ 0 := by
      intro h6; apply hn; funext i
      by_cases hi : i = 6
      · subst hi; exact h6
      · exact h i hi
    have h1 : n 1 = 0 := h 1 (by decide)
    have h4 : n 4 = 0 := h 4 (by decide)
    have h2 := mono (fun j => if j = 6 then 2 else 0) n (by
      intro j; split_ifs with hj
      · subst hj; omega
      · omega)
    rw [te7.2] at h2
    linarith

theorem sumlem (L : List ℚ) (h : ∀ x ∈ L, x = 0 ∨ 12 ≤ x) : L.sum = 0 ∨ 12 ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons]
    rcases h a (by simp) with ha | ha <;>
    rcases ih (fun b hb => h b (by simp [hb])) with hb | hb
    · left; rw [ha, hb]; norm_num
    · right; linarith
    · right; linarith
    · right; linarith

theorem final (k : ℤ) (S : ℚ) (h : S = 0 ∨ 12 ≤ S) : ((6 : ℤ) : ℚ) ≠ (k : ℚ) * S := by
  intro he
  push_cast at he
  rcases h with h | h
  · rw [h] at he; norm_num at he
  · rcases le_or_gt k 0 with hk | hk
    · have : (k : ℚ) ≤ 0 := by exact_mod_cast hk
      nlinarith
    · have : (1 : ℚ) ≤ k := by exact_mod_cast hk
      nlinarith

theorem item (n : Fin 7 → ℕ) : dynkinIdxSU e7PosRoots e7Omegas 133 n = 0 ∨
    12 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  by_cases h : n = 0
  · left; subst h; exact tI0
  · right; exact I12 n h

theorem not6 : ¬ isClassicalE7 6 := by
  rintro (⟨k, L, hk⟩ | ⟨k, Lo, Ls, ho, hk⟩)
  · refine final k _ (sumlem _ ?_) hk
    intro x hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
    exact item n
  · refine final k _ ?_ hk
    have hA := sumlem (Lo.map fun n => dynkinIdxSU e7PosRoots e7Omegas 133 n / 2) (by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
      by_cases h : n = 0
      · left; subst h; rw [tI0]; norm_num
      · right; have := I36 n h (ho n hn); linarith)
    have hB := sumlem (Ls.map (dynkinIdxSU e7PosRoots e7Omegas 133)) (by
      intro x hx
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact item n)
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · left; rw [hA, hB]; norm_num
    · right; linarith
    · right; linarith
    · right; linarith

theorem v0 : dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt 0) = 36 := te7.1 0
theorem v6 : dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt 6) = 12 := te7.1 6

theorem cls (a b : ℕ) (k : ℤ) : isClassicalE7 (k * (12 * a + 18 * b)) := by
  refine Or.inr ⟨k, List.replicate b (fundWt 0), List.replicate a (fundWt 6), ?_, ?_⟩
  · intro n hn
    rw [List.eq_of_mem_replicate hn]
    decide
  · simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, v0, v6]
    push_cast
    ring

theorem part4 : ((isVirtuallyClassicalE7 6 ∧ ¬ isClassicalE7 6) ∧
      (∀ c : ℤ, (6 : ℤ) ∣ c → isVirtuallyClassicalE7 c) ∧
      (∀ m : ℤ, 2 ≤ |m| → isClassicalE7 (6 * m))) := by
  have h6 : isVirtuallyClassicalE7 6 := by
    have h18 := cls 0 1 1
    have h12 := cls 1 0 1
    have := (AddSubgroup.closure {x : ℤ | isClassicalE7 x}).sub_mem
      (AddSubgroup.subset_closure (k := {x : ℤ | isClassicalE7 x}) h18)
      (AddSubgroup.subset_closure (k := {x : ℤ | isClassicalE7 x}) h12)
    unfold isVirtuallyClassicalE7
    convert this using 1
    norm_num
  refine ⟨⟨h6, not6⟩, ?_, ?_⟩
  · rintro c ⟨j, rfl⟩
    have := AddSubgroup.zsmul_mem _ h6 j
    unfold isVirtuallyClassicalE7 at this ⊢
    convert this using 1
    simp [mul_comm]
  · intro m hm
    have hN : 2 ≤ m.natAbs := by
      have := Int.abs_eq_natAbs m
      omega
    obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, m.natAbs = 2 * a + 3 * b :=
      ⟨if m.natAbs % 2 = 0 then m.natAbs / 2 else (m.natAbs - 3) / 2,
       if m.natAbs % 2 = 0 then 0 else 1, by split_ifs <;> omega⟩
    rcases Int.natAbs_eq m with h | h
    · convert cls a b 1 using 1
      rw [h, hab]; push_cast; ring
    · convert cls a b (-1) using 1
      rw [h, hab]; push_cast; ring

end OMA.P_mo_370354

open OMA.P_mo_370354

theorem OMA.solution : type_of% @OMA.S_mo_370354.main := by
  refine ⟨⟨tlen, tp1.1, tp1.2.1, tp1.2.2.1, tp1.2.2.2, tf4, te6, te7.1, te7.2, te8⟩,
    ⟨?_, e6part⟩, ⟨I12, I36⟩, part4⟩
  intro r d idx I g h hg p
  rw [deriv_formula d idx I h p]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hg i) _
