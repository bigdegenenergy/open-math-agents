import OMAStatements.S_mo_168637
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open OMA.S_mo_168637

namespace OMA.P_mo_168637

lemma earBase_ne_rimZero {n : ℕ} (j : Ears n) : earBase j ≠ rimZero n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [earBase, rimZero] at hv
  omega

lemma earBase_injective {n : ℕ} : Function.Injective (@earBase n) := by
  intro j1 j2 h
  have hv := congrArg Fin.val h
  simp only [earBase] at hv
  have h1 := j1.2.isLt
  have h2 := j2.2.isLt
  cases hb1 : j1.1 <;> cases hb2 : j2.1 <;>
    simp only [hb1, hb2, Bool.false_eq_true, ite_true, ite_false] at hv
  · exact Prod.ext (hb1.trans hb2.symm) (Fin.ext (by omega))
  · omega
  · omega
  · exact Prod.ext (hb1.trans hb2.symm) (Fin.ext (by omega))

lemma earBase_mod_two {n : ℕ} (j : Ears n) : (earBase j).val % 2 = bit j.1 := by
  cases hb : j.1 <;> simp [earBase, bit, hb] <;> omega

lemma selected_earBase {n : ℕ} (b : Bool) (j : Ears n) :
    selected b (earBase j) = decide (j.1 = b) := by
  cases b <;> cases hb : j.1 <;> simp [selected, earBase_mod_two, bit, hb]

lemma selected_rimZero {n : ℕ} (b : Bool) : selected b (rimZero n) = !b := by
  cases b <;> simp [selected, rimZero, bit]

lemma extra_earBase {n : ℕ} (d : Ears n → Bool) (j : Ears n) :
    extra d (earBase j) = d j := by
  unfold extra
  cases hd : d j
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro j' hj'
    rw [earBase_injective hj', hd]
    decide
  · simp only [decide_eq_true_eq]
    exact ⟨j, rfl, hd⟩

lemma extra_rimZero {n : ℕ} (d : Ears n → Bool) : extra d (rimZero n) = false := by
  unfold extra
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  intro j hj
  exact absurd hj (earBase_ne_rimZero j)

lemma cycleNext_mod_two {n : ℕ} (i : Rim n) : (cycleNext i).val % 2 = 1 - i.val % 2 := by
  have hi := i.isLt
  unfold cycleNext CycleLength rimZero at *
  split_ifs with h
  · dsimp only
    omega
  · dsimp only
    omega

lemma bit_selected_add_next {n : ℕ} (b : Bool) (i : Rim n) :
    bit (selected b i) + bit (selected b (cycleNext i)) = 1 := by
  have h := cycleNext_mod_two i
  cases b <;> simp only [selected, bit, Bool.false_eq_true, ite_true, ite_false,
    decide_eq_true_eq] <;> split_ifs <;> omega

lemma bit_le_one (b : Bool) : bit b ≤ 1 := by
  cases b <;> decide

lemma bit_eq_zero_iff (b : Bool) : bit b = 0 ↔ b = false := by
  cases b <;> decide

lemma bit_eq_one_iff (b : Bool) : bit b = 1 ↔ b = true := by
  cases b <;> decide

-- Part 1: LatticeRealization n

def halfTurn (n : ℕ) (v : GeoVertex) : GeoVertex :=
  (2 * (n : ℤ) - v.1, -1 - v.2.1, v.2.2 + 2)

lemma halfTurn_involutive (n : ℕ) (v : GeoVertex) : halfTurn n (halfTurn n v) = v := by
  rcases v with ⟨x, y, d⟩
  fin_cases d <;> simp only [halfTurn, Prod.mk.injEq] <;> refine ⟨by omega, by omega, by decide⟩

lemma halfTurn_injective (n : ℕ) : Function.Injective (halfTurn n) := by
  intro a b h
  have := congrArg (halfTurn n) h
  rwa [halfTurn_involutive, halfTurn_involutive] at this

lemma geoAdj_symm {a b : GeoVertex} (h : GeoAdj a b) : GeoAdj b a :=
  h.symm

lemma geoStep_halfTurn (n : ℕ) {a b : GeoVertex} (h : GeoStep a b) :
    GeoAdj (halfTurn n a) (halfTurn n b) := by
  rcases a with ⟨ax, ay, ad⟩
  rcases b with ⟨bx, by_, bd⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left; left
    simp only [halfTurn] at *
    refine ⟨by omega, by omega, ?_⟩
    fin_cases ad <;> fin_cases bd <;> simp_all
  · right; right; left
    simp only [halfTurn] at *
    subst h3; subst h4
    exact ⟨by omega, by omega, by decide, by decide⟩
  · right; right; right
    simp only [halfTurn] at *
    subst h3; subst h4
    exact ⟨by omega, by omega, by decide, by decide⟩

lemma geoAdj_halfTurn (n : ℕ) {a b : GeoVertex} (h : GeoAdj a b) :
    GeoAdj (halfTurn n a) (halfTurn n b) := by
  rcases h with h | h
  · exact geoStep_halfTurn n h
  · exact geoAdj_symm (geoStep_halfTurn n h)

lemma geoHeight_halfTurn (n : ℕ) (v : GeoVertex) :
    geoHeight (halfTurn n v) = -4 - geoHeight v := by
  rcases v with ⟨x, y, d⟩
  fin_cases d <;> simp [geoHeight, halfTurn] <;> omega

def rimFirst (n : ℕ) (m : ℕ) : GeoVertex :=
  if m = 0 then (0, 0, 3)
  else if m = 8 * n + 2 then (2 * (n : ℤ), 0, 3)
  else
    let q : ℤ := (m / 8 : ℕ)
    match m % 8 with
    | 0 => (2 * q, 0, 1)
    | 1 => (2 * q, 0, 0)
    | 2 => (2 * q + 1, 0, 2)
    | 3 => (2 * q + 1, 0, 1)
    | 4 => (2 * q + 1, 1, 3)
    | 5 => (2 * q + 1, 1, 0)
    | 6 => (2 * q + 2, 1, 2)
    | _ => (2 * q + 2, 1, 3)

def rimFirstInv (n : ℕ) (v : GeoVertex) : ℕ :=
  if v.2.1 = 0 then
    if v.2.2 = 3 then (if v.1 = 0 then 0 else 8 * n + 2)
    else if v.2.2 = 1 then (if v.1 % 2 = 0 then 4 * v.1.toNat else 4 * (v.1 - 1).toNat + 3)
    else if v.2.2 = 0 then 4 * v.1.toNat + 1
    else 4 * (v.1 - 1).toNat + 2
  else
    if v.2.2 = 3 then (if v.1 % 2 = 1 then 4 * (v.1 - 1).toNat + 4 else 4 * (v.1 - 2).toNat + 7)
    else if v.2.2 = 0 then 4 * (v.1 - 1).toNat + 5
    else 4 * (v.1 - 2).toNat + 6

lemma rimFirstInv_rimFirst {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m < 8 * n + 3) :
    rimFirstInv n (rimFirst n m) = m := by
  unfold rimFirst
  split_ifs with h0 htop
  · simp [rimFirstInv, h0]
  · simp only [rimFirstInv, ite_true, ite_false]
    have hne : (2 * (n : ℤ)) ≠ 0 := by omega
    simp [hne, htop]
  · have hr : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
              m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;>
    · simp only [hr, rimFirstInv]
      split_ifs <;> omega

lemma rimFirst_inj {n : ℕ} (hn : 1 ≤ n) {m1 m2 : ℕ} (h1 : m1 < 8 * n + 3) (h2 : m2 < 8 * n + 3)
    (heq : rimFirst n m1 = rimFirst n m2) : m1 = m2 := by
  have := congrArg (rimFirstInv n) heq
  rwa [rimFirstInv_rimFirst hn h1, rimFirstInv_rimFirst hn h2] at this

lemma rimFirst_y_nonneg (n m : ℕ) : 0 ≤ (rimFirst n m).2.1 := by
  unfold rimFirst
  split_ifs
  · simp
  · simp
  · have hr : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
              m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> simp [hr]

lemma rimFirst_height (n m : ℕ) :
    -1 ≤ geoHeight (rimFirst n m) ∧ geoHeight (rimFirst n m) ≤ 4 := by
  unfold rimFirst
  split_ifs
  · simp [geoHeight]
  · simp [geoHeight]
  · have hr : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
              m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> simp [hr, geoHeight]

lemma rimFirst_adj_succ {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m + 1 < 8 * n + 3) :
    GeoAdj (rimFirst n m) (rimFirst n (m + 1)) := by
  by_cases h0 : m = 0
  · subst h0
    have h1 : (1 : ℕ) ≠ 8 * n + 2 := by omega
    have h0' : (0 : ℕ) ≠ 8 * n + 2 := by omega
    simp only [rimFirst, ite_true, ite_false, h1]
    left; left
    exact ⟨rfl, rfl, by decide⟩
  · by_cases htop : m + 1 = 8 * n + 2
    · have hm_eq : m = 8 * n + 1 := by omega
      subst hm_eq
      have hne1 : 8 * n + 1 ≠ 0 := by omega
      have hne2 : 8 * n + 1 ≠ 8 * n + 2 := by omega
      have hne3 : 8 * n + 1 + 1 ≠ 0 := by omega
      have hmod : (8 * n + 1) % 8 = 1 := by omega
      have hdiv : (8 * n + 1) / 8 = n := by omega
      simp only [rimFirst, hne1, hne2, hne3, htop, ite_false, ite_true, hmod, hdiv]
      right; left
      dsimp only
      exact ⟨rfl, rfl, by decide⟩
    · have hm_ne : m ≠ 8 * n + 2 := by omega
      have hm1_ne0 : m + 1 ≠ 0 := by omega
      have hr : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
                m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
      rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
      · have hmod1 : (m + 1) % 8 = 1 := by omega
        have hdiv1 : (m + 1) / 8 = m / 8 := by omega
        simp only [rimFirst, h0, hm_ne, hm1_ne0, htop, ite_false, hr, hmod1, hdiv1]
        right; left; dsimp only; exact ⟨rfl, rfl, by decide⟩
      · have hmod1 : (m + 1) % 8 = 2 := by omega
        have hdiv1 : (m + 1) / 8 = m / 8 := by omega
        simp only [rimFirst, h0, hm_ne, hm1_ne0, htop, ite_false, hr, hmod1, hdiv1]
        left; right; left; dsimp only; exact ⟨by omega, rfl, rfl, rfl⟩
      · have hmod1 : (m + 1) % 8 = 3 := by omega
        have hdiv1 : (m + 1) / 8 = m / 8 := by omega
        simp only [rimFirst, h0, hm_ne, hm1_ne0, htop, ite_false, hr, hmod1, hdiv1]
        right; left; dsimp only; exact ⟨rfl, rfl, by decide⟩
      · have hmod1 : (m + 1) % 8 = 4 := by omega
        have hdiv1 : (m + 1) / 8 = m / 8 := by omega
        simp only [rimFirst, h0, hm_ne, hm1_ne0, htop, ite_false, hr, hmod1, hdiv1]
        left; right; right; dsimp only; exact ⟨rfl, by omega, rfl, rfl⟩
      · have hmod1 : (m + 1) % 8 = 5 := by omega
        have hdiv1 : (m + 1) / 8 = m / 8 := by omega
        simp only [rimFirst, h0, hm_ne, hm1_ne0, htop, ite_false, hr, hmod1, hdiv1]
        left; left; dsimp only; exact ⟨rfl, rfl, by decide⟩
      · have hmod1 : (m + 1) % 8 = 6 := by omega
        have hdiv1 : (m + 1) / 8 = m / 8 := by omega
        simp only [rimFirst, h0, hm_ne, hm1_ne0, htop, ite_false, hr, hmod1, hdiv1]
        left; right; left; dsimp only; exact ⟨by omega, rfl, rfl, rfl⟩
      · have hmod1 : (m + 1) % 8 = 7 := by omega
        have hdiv1 : (m + 1) / 8 = m / 8 := by omega
        simp only [rimFirst, h0, hm_ne, hm1_ne0, htop, ite_false, hr, hmod1, hdiv1]
        left; left; dsimp only; exact ⟨rfl, rfl, by decide⟩
      · have hmod1 : (m + 1) % 8 = 0 := by omega
        have hdiv1 : (m + 1) / 8 = m / 8 + 1 := by omega
        simp only [rimFirst, h0, hm_ne, hm1_ne0, htop, ite_false, hr, hmod1, hdiv1]
        right; right; right
        dsimp only
        refine ⟨?_, by omega, rfl, rfl⟩
        push_cast
        omega

def rimPos (n : ℕ) (i : Rim n) : GeoVertex :=
  if i.val < 8 * n + 3 then rimFirst n i.val
  else halfTurn n (rimFirst n (i.val - (8 * n + 3)))

def earPos (n : ℕ) (j : Ears n) (b : Bool) : GeoVertex :=
  let base : GeoVertex := (2 * (j.2.val : ℤ) + 1, 1, if b then 1 else 2)
  if j.1 then halfTurn n base else base

lemma rimFirst_ne_earBaseVertex (n m k : ℕ) (b : Bool) :
    rimFirst n m ≠ (2 * (k : ℤ) + 1, 1, if b then 1 else 2) := by
  unfold rimFirst
  by_cases h0 : m = 0
  · simp [h0]
  · by_cases htop : m = 8 * n + 2
    · simp [h0, htop]
    · simp only [h0, htop, ite_false]
      have hr : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
                m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
      rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;>
      · simp only [hr]
        cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
          intro h <;> simp only [Prod.mk.injEq] at h <;> rcases h with ⟨h1, h2, h3⟩ <;> try omega
        all_goals exact absurd h3 (by decide)

lemma latticeRealization_of_ge_one {n : ℕ} (hn : 1 ≤ n) : LatticeRealization n := by
  refine ⟨rimPos n, earPos n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injective rimPos
    intro i1 i2 h
    unfold rimPos at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (rimFirst_inj hn h1 h2 h)
    · have hy1 := rimFirst_y_nonneg n i1.val
      have hy2 := rimFirst_y_nonneg n (i2.val - (8 * n + 3))
      have hy := congrArg (fun v : GeoVertex => v.2.1) h
      simp only [halfTurn] at hy
      omega
    · have hy1 := rimFirst_y_nonneg n (i1.val - (8 * n + 3))
      have hy2 := rimFirst_y_nonneg n i2.val
      have hy := congrArg (fun v : GeoVertex => v.2.1) h
      simp only [halfTurn] at hy
      omega
    · have h' := halfTurn_injective n h
      have hi1 : i1.val - (8 * n + 3) < 8 * n + 3 := by
        have := i1.isLt; unfold CycleLength at this; omega
      have hi2 : i2.val - (8 * n + 3) < 8 * n + 3 := by
        have := i2.isLt; unfold CycleLength at this; omega
      have heq := rimFirst_inj hn hi1 hi2 h'
      exact Fin.ext (by omega)
  · -- Injective earPos
    intro ⟨⟨s1, k1⟩, b1⟩ ⟨⟨s2, k2⟩, b2⟩ h
    dsimp only at h
    unfold earPos at h
    cases s1 <;> cases s2 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h
    · simp only [Prod.mk.injEq] at h
      have hk : k1 = k2 := Fin.ext (by omega)
      have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all
      subst hk; subst hb; rfl
    · have hy := congrArg (fun v : GeoVertex => v.2.1) h
      simp [halfTurn] at hy
    · have hy := congrArg (fun v : GeoVertex => v.2.1) h
      simp [halfTurn] at hy
    · have h' := halfTurn_injective n h
      simp only [Prod.mk.injEq] at h'
      have hk : k1 = k2 := Fin.ext (by omega)
      have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all
      subst hk; subst hb; rfl
  · -- Disjoint rimPos and earPos
    intro i j b h
    unfold rimPos earPos at h
    cases hj : j.1 <;> simp only [hj, Bool.false_eq_true, ite_true, ite_false] at h
    · by_cases hi : i.val < 8 * n + 3
      · simp only [hi, ite_true] at h
        exact rimFirst_ne_earBaseVertex n i.val j.2.val b h
      · simp only [hi, ite_false] at h
        have hy1 := rimFirst_y_nonneg n (i.val - (8 * n + 3))
        have hy := congrArg (fun v : GeoVertex => v.2.1) h
        simp [halfTurn] at hy; omega
    · by_cases hi : i.val < 8 * n + 3
      · simp only [hi, ite_true] at h
        have hy1 := rimFirst_y_nonneg n i.val
        have hy := congrArg (fun v : GeoVertex => v.2.1) h
        simp [halfTurn] at hy; omega
      · simp only [hi, ite_false] at h
        exact rimFirst_ne_earBaseVertex n (i.val - (8 * n + 3)) j.2.val b (halfTurn_injective n h)
  · -- Cycle adjacencies
    intro i
    have hi := i.isLt
    unfold CycleLength at hi
    by_cases h1 : i.val + 1 < 8 * n + 3
    · have hlt : i.val + 1 < CycleLength n := by unfold CycleLength; omega
      have hcn : (cycleNext i).val = i.val + 1 := by simp [cycleNext, hlt]
      have hi1 : i.val < 8 * n + 3 := by omega
      simp only [rimPos, hi1, hcn, h1, ite_true]
      exact rimFirst_adj_succ hn h1
    · by_cases h2 : i.val = 8 * n + 2
      · have hlt : i.val + 1 < CycleLength n := by unfold CycleLength; omega
        have hcn : (cycleNext i).val = 8 * n + 3 := by
          unfold cycleNext; rw [dif_pos hlt]; dsimp only; omega
        have hi1 : 8 * n + 2 < 8 * n + 3 := by omega
        have hi2 : ¬ (8 * n + 3 < 8 * n + 3) := by omega
        simp only [rimPos, h2, hi1, hcn, hi2, ite_true, ite_false, Nat.sub_self]
        have hne : 8 * n + 2 ≠ 0 := by omega
        simp only [rimFirst, hne, ite_false, ite_true, halfTurn]
        right; right; right
        dsimp only
        exact ⟨by omega, by omega, by decide, by decide⟩
      · by_cases h3 : i.val + 1 < CycleLength n
        · have hcn : (cycleNext i).val = i.val + 1 := by simp [cycleNext, h3]
          have hi1 : ¬ (i.val < 8 * n + 3) := by omega
          have hi2 : ¬ (i.val + 1 < 8 * n + 3) := by omega
          simp only [rimPos, hi1, hcn, hi2, ite_false]
          have hsub : i.val + 1 - (8 * n + 3) = (i.val - (8 * n + 3)) + 1 := by omega
          rw [hsub]
          apply geoAdj_halfTurn n
          apply rimFirst_adj_succ hn
          unfold CycleLength at h3
          omega
        · have heq : i.val = 16 * n + 5 := by unfold CycleLength at h3; omega
          have hcn : (cycleNext i).val = 0 := by simp [cycleNext, h3, rimZero]
          have hi1 : ¬ (i.val < 8 * n + 3) := by omega
          have hi2 : (0 : ℕ) < 8 * n + 3 := by omega
          have hsub : i.val - (8 * n + 3) = 8 * n + 2 := by omega
          simp only [rimPos, hi1, hcn, hi2, ite_false, ite_true, hsub]
          have hne : 8 * n + 2 ≠ 0 := by omega
          simp only [rimFirst, hne, ite_false, ite_true, halfTurn]
          left; right; right
          dsimp only
          exact ⟨by omega, by omega, by decide, by decide⟩
  · -- Ear adjacencies
    intro j
    have hk := j.2.isLt
    cases hj : j.1
    · have hb_val : (earBase j).val = 8 * j.2.val + 4 := by simp [earBase, hj]
      have hlt2 : (earBase j).val + 1 < CycleLength n := by unfold CycleLength; omega
      have hcn : (cycleNext (earBase j)).val = 8 * j.2.val + 5 := by
        unfold cycleNext
        rw [dif_pos hlt2]
        dsimp only
        omega
      have hlt1 : 8 * j.2.val + 4 < 8 * n + 3 := by omega
      have hlt3 : 8 * j.2.val + 5 < 8 * n + 3 := by omega
      have hne40 : 8 * j.2.val + 4 ≠ 0 := by omega
      have hne4t : 8 * j.2.val + 4 ≠ 8 * n + 2 := by omega
      have hne50 : 8 * j.2.val + 5 ≠ 0 := by omega
      have hne5t : 8 * j.2.val + 5 ≠ 8 * n + 2 := by omega
      have hm4 : (8 * j.2.val + 4) % 8 = 4 := by omega
      have hd4 : (8 * j.2.val + 4) / 8 = j.2.val := by omega
      have hm5 : (8 * j.2.val + 5) % 8 = 5 := by omega
      have hd5 : (8 * j.2.val + 5) / 8 = j.2.val := by omega
      simp only [rimPos, hb_val, hcn, hlt1, hlt3, ite_true, earPos, hj, Bool.false_eq_true, ite_false,
        rimFirst, hne40, hne4t, hne50, hne5t, hm4, hd4, hm5, hd5]
      refine ⟨?_, ?_, ?_⟩
      · right; left; dsimp only; exact ⟨rfl, rfl, by decide⟩
      · right; left; dsimp only; exact ⟨rfl, rfl, by decide⟩
      · right; left; dsimp only; exact ⟨rfl, rfl, by decide⟩
    · have hb_val : (earBase j).val = 8 * j.2.val + 4 + (8 * n + 3) := by simp [earBase, hj]
      have hlt2 : (earBase j).val + 1 < CycleLength n := by unfold CycleLength; omega
      have hcn : (cycleNext (earBase j)).val = 8 * j.2.val + 5 + (8 * n + 3) := by
        unfold cycleNext
        rw [dif_pos hlt2]
        dsimp only
        omega
      have hge1 : ¬ (8 * j.2.val + 4 + (8 * n + 3) < 8 * n + 3) := by omega
      have hge3 : ¬ (8 * j.2.val + 5 + (8 * n + 3) < 8 * n + 3) := by omega
      have hsub1 : 8 * j.2.val + 4 + (8 * n + 3) - (8 * n + 3) = 8 * j.2.val + 4 := by omega
      have hsub2 : 8 * j.2.val + 5 + (8 * n + 3) - (8 * n + 3) = 8 * j.2.val + 5 := by omega
      have hne40 : 8 * j.2.val + 4 ≠ 0 := by omega
      have hne4t : 8 * j.2.val + 4 ≠ 8 * n + 2 := by omega
      have hne50 : 8 * j.2.val + 5 ≠ 0 := by omega
      have hne5t : 8 * j.2.val + 5 ≠ 8 * n + 2 := by omega
      have hm4 : (8 * j.2.val + 4) % 8 = 4 := by omega
      have hd4 : (8 * j.2.val + 4) / 8 = j.2.val := by omega
      have hm5 : (8 * j.2.val + 5) % 8 = 5 := by omega
      have hd5 : (8 * j.2.val + 5) / 8 = j.2.val := by omega
      simp only [rimPos, hb_val, hcn, hge1, hge3, hsub1, hsub2, earPos, hj, Bool.false_eq_true,
        ite_false, ite_true, rimFirst, hne40, hne4t, hne50, hne5t, hm4, hd4, hm5, hd5]
      refine ⟨geoAdj_halfTurn n ?_, geoAdj_halfTurn n ?_, geoAdj_halfTurn n ?_⟩
      · right; left; dsimp only; exact ⟨rfl, rfl, by decide⟩
      · right; left; dsimp only; exact ⟨rfl, rfl, by decide⟩
      · right; left; dsimp only; exact ⟨rfl, rfl, by decide⟩
  · -- Rim heights
    intro i
    unfold rimPos
    split_ifs
    · have h := rimFirst_height n i.val
      omega
    · have h := rimFirst_height n (i.val - (8 * n + 3))
      rw [geoHeight_halfTurn]
      omega
  · -- Ear heights
    intro j
    unfold earPos
    cases hj : j.1 <;> simp [hj, halfTurn, geoHeight]

-- Parts 2 & 3: encode injectivity and characterization of Matching.Perfect

lemma encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro ⟨b1, x1⟩ ⟨b2, x2⟩ h
  have hbase := congrArg (fun m : Matching n => m.base (rimZero n)) h
  simp only [encode, extra_rimZero, selected_rimZero, Bool.not_false, Bool.and_true] at hbase
  have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all
  subst hb
  congr 1
  funext k
  have hdet := congrArg (fun m : Matching n => m.detour (b1, k)) h
  simp only [encode, decide_true, Bool.true_and] at hdet
  exact hdet

lemma coverage_encode {n : ℕ} (s : Bool × (Fin n → Bool)) (i : Rim n) :
    coverage (encode s) i = bit (selected s.1 i) := by
  unfold coverage encode
  dsimp only
  cases he : extra (fun j : Ears n => decide (j.1 = s.1) && s.2 j.2) i
  · simp [bit]
  · unfold extra at he
    rw [decide_eq_true_eq] at he
    rcases he with ⟨j, rfl, hdj⟩
    have hj1 : j.1 = s.1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdj
      exact hdj.1
    rw [selected_earBase, hj1]
    simp [bit]

lemma encode_perfect {n : ℕ} (s : Bool × (Fin n → Bool)) : (encode s).Perfect := by
  intro i
  rw [coverage_encode, coverage_encode]
  exact bit_selected_add_next s.1 i

lemma perfect_coverage_eq {n : ℕ} {m : Matching n} (hm : m.Perfect) :
    ∃ b : Bool, ∀ i : Rim n, coverage m i = bit (selected b i) := by
  let b : Bool := decide (coverage m (rimZero n) = 0)
  refine ⟨b, ?_⟩
  have h0 : coverage m (rimZero n) = bit (selected b (rimZero n)) := by
    have hle : coverage m (rimZero n) ≤ 1 := by
      have := hm (rimZero n); omega
    rw [selected_rimZero]
    dsimp only [b]
    cases hc : coverage m (rimZero n) with
    | zero => decide
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; decide
  have hstep : ∀ k (hk : k < CycleLength n),
      coverage m ⟨k, hk⟩ = bit (selected b ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact h0
    | succ k ih =>
      intro hk
      have hk' : k < CycleLength n := by omega
      have hnext : cycleNext ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
        simp [cycleNext, hk]
      have h1 := hm ⟨k, hk'⟩
      rw [hnext, ih hk'] at h1
      have h2 := bit_selected_add_next b ⟨k, hk'⟩
      rw [hnext] at h2
      omega
  intro ⟨k, hk⟩
  exact hstep k hk

lemma perfect_iff_encode {n : ℕ} (m : Matching n) :
    m.Perfect ↔ ∃ s, encode (n := n) s = m := by
  constructor
  · intro hm
    rcases perfect_coverage_eq hm with ⟨b, hcov⟩
    refine ⟨(b, fun k => m.detour (b, k)), ?_⟩
    have hdet : (fun j : Ears n => decide (j.1 = b) && m.detour (b, j.2)) = m.detour := by
      funext j
      cases hj : j.1 == b
      · have hne : j.1 ≠ b := by simpa using hj
        simp only [hne, decide_false, Bool.false_and]
        have hc := hcov (earBase j)
        rw [selected_earBase, show decide (j.1 = b) = false by simp [hne]] at hc
        simp only [coverage, bit, extra_earBase] at hc
        cases hdj : m.detour j
        · rfl
        · simp [hdj] at hc
      · have heq : j.1 = b := by simpa using hj
        rcases j with ⟨j1, j2⟩
        dsimp only at heq ⊢
        subst heq
        simp
    cases m with
    | mk mbase mdetour =>
      unfold encode
      dsimp only at hdet ⊢
      congr 1
      funext i
      rw [hdet]
      have hc := hcov i
      unfold coverage at hc
      cases hs : selected b i <;> cases he : extra mdetour i <;> cases hb : mbase i <;>
        simp [hs, he, hb, bit] at hc ⊢
  · rintro ⟨s, rfl⟩
    exact encode_perfect s

-- Part 4: rotate on encode

def flipBit {n : ℕ} (k : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x k (!(x k))

lemma flipBit_involutive {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    flipBit k (flipBit k x) = x := by
  funext i
  unfold flipBit
  by_cases h : i = k
  · subst h; simp
  · simp [h]

def flipBitEquiv {n : ℕ} (k : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flipBit k
  invFun := flipBit k
  left_inv := flipBit_involutive k
  right_inv := flipBit_involutive k

lemma rotate_none_encode {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    rotate none (encode (b, x)) =
      if x = fun _ => false then encode (!b, x) else encode (b, x) := by
  unfold rotate
  dsimp only
  by_cases hx : x = fun _ => false
  · subst hx
    have hall : ∀ j : Ears n, (encode (b, fun _ => false)).detour j = false := by
      intro j; simp [encode]
    rw [if_pos hall, if_pos rfl]
    unfold encode
    dsimp only
    congr 1
    · funext i
      have hex1 : extra (fun j : Ears n => decide (j.1 = b) && false) i = false := by
        unfold extra; simp
      have hex2 : extra (fun j : Ears n => decide (j.1 = !b) && false) i = false := by
        unfold extra; simp
      simp only [hex1, hex2, Bool.not_false, Bool.and_true]
      cases b <;> simp only [selected, bit] <;> by_cases h : i.val % 2 = 0 <;> simp [h] <;> omega
    · funext j; simp
  · have hnot : ¬ (∀ j : Ears n, (encode (b, x)).detour j = false) := by
      intro hall
      apply hx
      funext k
      have := hall (b, k)
      simpa [encode] using this
    rw [if_neg hnot, if_neg hx]

lemma rotate_some_encode {n : ℕ} (j : Ears n) (b : Bool) (x : Fin n → Bool) :
    rotate (some j) (encode (b, x)) =
      if j.1 = b then encode (b, flipBit j.2 x) else encode (b, x) := by
  unfold rotate
  dsimp only
  by_cases hjb : j.1 = b
  · rw [if_pos hjb]
    have hcond : ((encode (b, x)).base (earBase j) || (encode (b, x)).detour j) = true := by
      simp only [encode, selected_earBase, hjb, decide_true, Bool.true_and, extra_earBase]
      cases x j.2 <;> rfl
    rw [if_pos hcond]
    have hdet : Function.update (encode (b, x)).detour j (!(encode (b, x)).detour j) =
        (encode (b, flipBit j.2 x)).detour := by
      funext j'
      by_cases hj' : j' = j
      · subst hj'
        simp [encode, hjb, flipBit]
      · simp only [Function.update_of_ne hj', encode]
        by_cases hj1 : j'.1 = b
        · have hj2 : j'.2 ≠ j.2 := by
            intro h2
            apply hj'
            exact Prod.ext (hj1.trans hjb.symm) h2
          simp [hj1, flipBit, hj2]
        · simp [hj1]
    cases hmk : encode (b, flipBit j.2 x) with
    | mk b2 d2 =>
      have hd2 : d2 = (encode (b, flipBit j.2 x)).detour := by rw [hmk]
      rw [← hd2] at hdet
      congr 1
      · funext i
        by_cases hi : i = earBase j
        · subst hi
          have hb2 : b2 (earBase j) = (encode (b, flipBit j.2 x)).base (earBase j) := by rw [hmk]
          rw [hb2]
          simp [encode, selected_earBase, hjb, extra_earBase, flipBit]
        · have hb2 : b2 i = (encode (b, flipBit j.2 x)).base i := by rw [hmk]
          rw [Function.update_of_ne hi, hb2]
          simp only [encode]
          congr 2
          unfold extra
          congr 1
          apply propext
          constructor <;> rintro ⟨j', hj', hdj'⟩ <;> refine ⟨j', hj', ?_⟩
          · have hne : j' ≠ j := by rintro rfl; exact hi hj'.symm
            by_cases hj1 : j'.1 = b
            · have hj2 : j'.2 ≠ j.2 := by
                intro h2; exact hne (Prod.ext (hj1.trans hjb.symm) h2)
              simpa [hj1, flipBit, hj2] using hdj'
            · simp [hj1] at hdj'
          · have hne : j' ≠ j := by rintro rfl; exact hi hj'.symm
            by_cases hj1 : j'.1 = b
            · have hj2 : j'.2 ≠ j.2 := by
                intro h2; exact hne (Prod.ext (hj1.trans hjb.symm) h2)
              simpa [hj1, flipBit, hj2] using hdj'
            · simp [hj1] at hdj'
  · rw [if_neg hjb]
    have hcond : ((encode (b, x)).base (earBase j) || (encode (b, x)).detour j) = false := by
      simp [encode, selected_earBase, hjb]
    rw [if_neg (by simp [hcond])]

lemma rotate_perfect_and_involutive {n : ℕ} (f : Option (Ears n)) (m : Matching n)
    (hm : m.Perfect) : Matching.Perfect (rotate f m) ∧ rotate f (rotate f m) = m := by
  rw [perfect_iff_encode] at hm
  rcases hm with ⟨⟨b, x⟩, rfl⟩
  cases f with
  | none =>
    rw [rotate_none_encode]
    split_ifs with hx
    · refine ⟨encode_perfect (!b, x), ?_⟩
      rw [rotate_none_encode, if_pos hx, Bool.not_not]
    · refine ⟨encode_perfect (b, x), ?_⟩
      rw [rotate_none_encode, if_neg hx]
  | some j =>
    rw [rotate_some_encode]
    split_ifs with hjb
    · refine ⟨encode_perfect (b, flipBit j.2 x), ?_⟩
      rw [rotate_some_encode, if_pos hjb, flipBit_involutive]
    · refine ⟨encode_perfect (b, x), ?_⟩
      rw [rotate_some_encode, if_neg hjb]

-- Part 5: oddProbability bound

lemma oddProb_nonneg (n : ℕ) : ∀ t m, (0 : ℚ) ≤ oddProbability n t m
  | 0, m => by
    unfold oddProbability
    split_ifs <;> norm_num
  | t + 1, m => by
    unfold oddProbability
    apply div_nonneg
    · apply add_nonneg
      · exact Finset.sum_nonneg (fun j _ => oddProb_nonneg n t _)
      · exact oddProb_nonneg n t _
    · positivity

lemma oddProb_le_one (n : ℕ) : ∀ t m, oddProbability n t m ≤ (1 : ℚ)
  | 0, m => by
    unfold oddProbability
    split_ifs <;> norm_num
  | t + 1, m => by
    unfold oddProbability
    have hpos : (0 : ℚ) < 2 * (n : ℚ) + 1 := by positivity
    rw [div_le_one hpos]
    have hsum : (∑ j : Ears n, oddProbability n t (rotate (some j) m)) ≤ 2 * (n : ℚ) := by
      calc ∑ j : Ears n, oddProbability n t (rotate (some j) m)
          ≤ ∑ _j : Ears n, (1 : ℚ) := Finset.sum_le_sum (fun j _ => oddProb_le_one n t _)
        _ = (Fintype.card (Ears n) : ℚ) := by simp
        _ = 2 * (n : ℚ) := by simp [Ears]
    have hnone := oddProb_le_one n t (rotate none m)
    linarith

noncomputable def falseSum (n t : ℕ) : ℚ :=
  ∑ x : Fin n → Bool, oddProbability n t (encode (false, x))

lemma falseSum_zero (n : ℕ) : falseSum n 0 = 0 := by
  unfold falseSum
  apply Finset.sum_eq_zero
  intro x _
  unfold oddProbability
  rw [coverage_encode, selected_rimZero]
  simp [bit]

lemma falseSum_le (n : ℕ) : ∀ t, falseSum n t ≤ (t : ℚ) / (2 * (n : ℚ) + 1)
  | 0 => by
    rw [falseSum_zero]
    simp
  | t + 1 => by
    have hpos : (0 : ℚ) < 2 * (n : ℚ) + 1 := by positivity
    have hne : (2 * (n : ℚ) + 1) ≠ 0 := ne_of_gt hpos
    unfold falseSum
    simp only [oddProbability]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_comm]
    have hEars : (∑ j : Ears n, ∑ x : Fin n → Bool,
        oddProbability n t (rotate (some j) (encode (false, x)))) =
        2 * (n : ℚ) * falseSum n t := by
      have hinner : ∀ j : Ears n,
          (∑ x : Fin n → Bool, oddProbability n t (rotate (some j) (encode (false, x)))) =
          falseSum n t := by
        intro j
        by_cases hj : j.1 = false
        · simp only [rotate_some_encode, hj, ite_true]
          exact Equiv.sum_comp (flipBitEquiv j.2) (fun x => oddProbability n t (encode (false, x)))
        · simp only [rotate_some_encode, hj]
          rfl
      simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [Ears]
    have hNone : (∑ x : Fin n → Bool,
        oddProbability n t (rotate none (encode (false, x)))) ≤ falseSum n t + 1 := by
      let x0 : Fin n → Bool := fun _ => false
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
      have hrest : (∑ x ∈ Finset.univ.erase x0,
          oddProbability n t (rotate none (encode (false, x)))) =
          ∑ x ∈ Finset.univ.erase x0, oddProbability n t (encode (false, x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne' : x ≠ x0 := (Finset.mem_erase.mp hx).1
        rw [rotate_none_encode, if_neg hne']
      rw [hrest]
      have hfs : falseSum n t = oddProbability n t (encode (false, x0)) +
          ∑ x ∈ Finset.univ.erase x0, oddProbability n t (encode (false, x)) := by
        unfold falseSum
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ x0)).symm
      have h1 := oddProb_le_one n t (rotate none (encode (false, x0)))
      have h0 := oddProb_nonneg n t (encode (false, x0))
      linarith
    have hih := falseSum_le n t
    rw [hEars]
    have hstep : (2 * (n : ℚ) * falseSum n t +
        ∑ x : Fin n → Bool, oddProbability n t (rotate none (encode (false, x)))) /
        (2 * (n : ℚ) + 1) ≤ falseSum n t + 1 / (2 * (n : ℚ) + 1) := by
      rw [div_le_iff₀ hpos]
      have : (falseSum n t + 1 / (2 * (n : ℚ) + 1)) * (2 * (n : ℚ) + 1) =
          2 * (n : ℚ) * falseSum n t + falseSum n t + 1 := by
        field_simp [hne]
      linarith
    have hrhs : (t : ℚ) / (2 * (n : ℚ) + 1) + 1 / (2 * (n : ℚ) + 1) =
        ((t + 1 : ℕ) : ℚ) / (2 * (n : ℚ) + 1) := by
      push_cast; rw [add_div]
    linarith

lemma exists_small_oddProb {n : ℕ} (hn : 2 ≤ n) {t : ℕ} (ht : t ≤ 2 ^ (n - 2)) :
    ∃ m : Matching n, m.Perfect ∧ oddProbability n t m < 1 / 4 := by
  by_contra hall
  push Not at hall
  have hge : ∀ x : Fin n → Bool, (1 / 4 : ℚ) ≤ oddProbability n t (encode (false, x)) :=
    fun x => hall (encode (false, x)) (encode_perfect (false, x))
  have hsum : ((2 : ℚ) ^ n) * (1 / 4) ≤ falseSum n t := by
    calc ((2 : ℚ) ^ n) * (1 / 4)
        = (Fintype.card (Fin n → Bool) : ℚ) * (1 / 4) := by simp
      _ = ∑ _x : Fin n → Bool, (1 / 4 : ℚ) := by simp
      _ ≤ ∑ x : Fin n → Bool, oddProbability n t (encode (false, x)) :=
          Finset.sum_le_sum (fun x _ => hge x)
  have hle := falseSum_le n t
  have htq : (t : ℚ) ≤ (2 : ℚ) ^ (n - 2) := by exact_mod_cast ht
  have hpow : (2 : ℚ) ^ n = 4 * (2 : ℚ) ^ (n - 2) := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this]
    rw [pow_add]
    ring
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (n - 2) := by positivity
  have hden : (5 : ℚ) ≤ 2 * (n : ℚ) + 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hdiv : (t : ℚ) / (2 * (n : ℚ) + 1) < (2 : ℚ) ^ (n - 2) := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

end OMA.P_mo_168637

theorem OMA.solution : type_of% @OMA.S_mo_168637.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_168637.latticeRealization_of_ge_one (by omega)
  · exact OMA.P_mo_168637.encode_injective
  · exact OMA.P_mo_168637.perfect_iff_encode
  · exact OMA.P_mo_168637.rotate_perfect_and_involutive
  · intro t ht
    exact OMA.P_mo_168637.exists_small_oddProb hn ht
