import OMAStatements.S_mo_369835
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Ring.MinimalAxioms

open OMA.S_mo_369835

namespace OMA.P_mo_369835

universe u

lemma kupischLen_ge {n : ℕ} (c : ZMod n → Bool) (i : ZMod n) : n ≤ kupischLen c i := by
  unfold kupischLen
  cases c i <;> simp

lemma kupischLen_le {n : ℕ} (c : ZMod n → Bool) (i : ZMod n) : kupischLen c i ≤ n + 1 := by
  unfold kupischLen
  cases c i <;> simp

lemma semigroupMul_none_left {n : ℕ} {c : ZMod n → Bool} (x : NecklaceSemigroup c) :
    semigroupMul none x = none := by
  cases x <;> rfl

lemma semigroupMul_none_right {n : ℕ} {c : ZMod n → Bool} (x : NecklaceSemigroup c) :
    semigroupMul x none = none := by
  cases x <;> rfl

lemma semigroupMul_assoc {n : ℕ} (c : ZMod n → Bool)
    (x y z : NecklaceSemigroup c) :
    semigroupMul (semigroupMul x y) z = semigroupMul x (semigroupMul y z) := by
  rcases x with _ | ⟨i, d₁⟩
  · rfl
  rcases y with _ | ⟨j, d₂⟩
  · simp [semigroupMul]
  rcases z with _ | ⟨k, d₃⟩
  · simp [semigroupMul]
  dsimp only [semigroupMul]
  by_cases h₁₂ : j = i + (d₁.val : ZMod n) ∧ d₁.val + d₂.val < kupischLen c i
  · rw [dif_pos h₁₂]
    dsimp only [semigroupMul]
    by_cases h₁₂₃ : k = i + ((d₁.val + d₂.val : ℕ) : ZMod n) ∧
        (d₁.val + d₂.val) + d₃.val < kupischLen c i
    · rw [dif_pos h₁₂₃]
      have hge := kupischLen_ge c j
      have hle := kupischLen_le c i
      have h₂₃ : k = j + (d₂.val : ZMod n) ∧ d₂.val + d₃.val < kupischLen c j := by
        refine ⟨?_, ?_⟩
        · calc
            k = i + ((d₁.val + d₂.val : ℕ) : ZMod n) := h₁₂₃.1
            _ = (i + (d₁.val : ZMod n)) + (d₂.val : ZMod n) := by rw [Nat.cast_add, add_assoc]
            _ = j + (d₂.val : ZMod n) := congrArg (· + (d₂.val : ZMod n)) h₁₂.1.symm
        · by_cases hd₁ : d₁.val = 0
          · have hj : j = i := by rw [h₁₂.1, hd₁, Nat.cast_zero, add_zero]
            have hkj : kupischLen c j = kupischLen c i := congrArg (kupischLen c) hj
            have := h₁₂₃.2
            omega
          · have := h₁₂₃.2
            omega
      rw [dif_pos h₂₃]
      dsimp only [semigroupMul]
      have h₁_₂₃ : j = i + (d₁.val : ZMod n) ∧ d₁.val + (d₂.val + d₃.val) < kupischLen c i :=
        ⟨h₁₂.1, by simpa [Nat.add_assoc] using h₁₂₃.2⟩
      rw [dif_pos h₁_₂₃]
      congr 2
      exact Fin.ext (Nat.add_assoc _ _ _)
    · rw [dif_neg h₁₂₃]
      by_cases h₂₃ : k = j + (d₂.val : ZMod n) ∧ d₂.val + d₃.val < kupischLen c j
      · rw [dif_pos h₂₃]
        dsimp only [semigroupMul]
        have hnot : ¬ (j = i + (d₁.val : ZMod n) ∧ d₁.val + (d₂.val + d₃.val) < kupischLen c i) := by
          intro hbad
          apply h₁₂₃
          refine ⟨?_, ?_⟩
          · calc
              k = j + (d₂.val : ZMod n) := h₂₃.1
              _ = (i + (d₁.val : ZMod n)) + (d₂.val : ZMod n) :=
                congrArg (· + (d₂.val : ZMod n)) hbad.1
              _ = i + ((d₁.val + d₂.val : ℕ) : ZMod n) := by rw [Nat.cast_add, add_assoc]
          · have := hbad.2
            omega
        rw [dif_neg hnot]
      · rw [dif_neg h₂₃]
  · rw [dif_neg h₁₂]
    dsimp only [semigroupMul]
    by_cases h₂₃ : k = j + (d₂.val : ZMod n) ∧ d₂.val + d₃.val < kupischLen c j
    · rw [dif_pos h₂₃]
      dsimp only [semigroupMul]
      have hnot : ¬ (j = i + (d₁.val : ZMod n) ∧ d₁.val + (d₂.val + d₃.val) < kupischLen c i) := by
        intro hbad
        apply h₁₂
        refine ⟨hbad.1, ?_⟩
        have := hbad.2
        omega
      rw [dif_neg hnot]
    · rw [dif_neg h₂₃]

lemma card_necklaceSemigroup {n : ℕ} [NeZero n] (c : ZMod n → Bool) :
    Fintype.card (NecklaceSemigroup c) =
      1 + n * n + (Finset.univ.filter fun i : ZMod n => c i = true).card := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ i : ZMod n, kupischLen c i) =
      (∑ _i : ZMod n, n) + (∑ i : ZMod n, if c i = true then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold kupischLen
    cases c i <;> simp
  rw [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hfilt : (∑ i : ZMod n, if c i = true then 1 else 0) =
      (Finset.univ.filter fun i : ZMod n => c i = true).card := by
    rw [Finset.card_filter]
  rw [hfilt]
  omega

lemma algMul_zero_left {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (y : NecklaceAlg K c) : algMul (0 : NecklaceAlg K c) y = 0 := by
  ext p
  simp [algMul]

lemma algMul_zero_right {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (x : NecklaceAlg K c) : algMul x 0 = 0 := by
  ext p
  simp [algMul]

lemma algMul_add_left {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (x₁ x₂ y : NecklaceAlg K c) : algMul (x₁ + x₂) y = algMul x₁ y + algMul x₂ y := by
  ext p
  simp only [algMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

lemma algMul_add_right {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (x y₁ y₂ : NecklaceAlg K c) : algMul x (y₁ + y₂) = algMul x y₁ + algMul x y₂ := by
  ext p
  simp only [algMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

lemma algMul_smul_left {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (a : K) (x y : NecklaceAlg K c) : algMul (a • x) y = a • algMul x y := by
  ext p
  simp only [algMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

lemma algMul_smul_right {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (a : K) (x y : NecklaceAlg K c) : algMul x (a • y) = a • algMul x y := by
  ext p
  simp only [algMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

lemma algMul_sum_left {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    {ι : Type*} (s : Finset ι) (f : ι → NecklaceAlg K c) (y : NecklaceAlg K c) :
    algMul (∑ i ∈ s, f i) y = ∑ i ∈ s, algMul (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algMul_zero_left]
  | @insert a s ha ih => simp [Finset.sum_insert ha, algMul_add_left, ih]

lemma algMul_sum_right {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    {ι : Type*} (x : NecklaceAlg K c) (s : Finset ι) (f : ι → NecklaceAlg K c) :
    algMul x (∑ i ∈ s, f i) = ∑ i ∈ s, algMul x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algMul_zero_right]
  | @insert a s ha ih => simp [Finset.sum_insert ha, algMul_add_right, ih]

lemma algMul_assoc {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (x y z : NecklaceAlg K c) :
    algMul (algMul x y) z = algMul x (algMul y z) := by
  ext p
  dsimp only [algMul]
  have hite_sum : ∀ (P : Prop) [Decidable P] (f : NecklacePath c → K),
      (if P then ∑ a : NecklacePath c, f a else 0) = ∑ a : NecklacePath c, if P then f a else 0 := by
    intro P _ f
    split_ifs <;> simp
  have hL : (∑ q : NecklacePath c, ∑ r : NecklacePath c,
      if semigroupMul (some q) (some r) = some p then
        (∑ a : NecklacePath c, ∑ b : NecklacePath c,
          if semigroupMul (some a) (some b) = some q then x a * y b else 0) * z r
      else 0) =
      ∑ a : NecklacePath c, ∑ b : NecklacePath c, ∑ r : NecklacePath c,
        if semigroupMul (semigroupMul (some a) (some b)) (some r) = some p then
          x a * y b * z r
        else 0 := by
    simp_rw [Finset.sum_mul, ite_zero_mul, hite_sum]
    rw [Finset.sum_comm]
    calc
      (∑ r : NecklacePath c, ∑ q : NecklacePath c,
          ∑ a : NecklacePath c, ∑ b : NecklacePath c,
            if semigroupMul (some q) (some r) = some p then
              if semigroupMul (some a) (some b) = some q then x a * y b * z r else 0
            else 0)
        = ∑ r : NecklacePath c, ∑ a : NecklacePath c, ∑ b : NecklacePath c, ∑ q : NecklacePath c,
            if semigroupMul (some a) (some b) = some q then
              if semigroupMul (some q) (some r) = some p then x a * y b * z r else 0
            else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> rfl
      _ = ∑ r : NecklacePath c, ∑ a : NecklacePath c, ∑ b : NecklacePath c,
            if semigroupMul (semigroupMul (some a) (some b)) (some r) = some p then
              x a * y b * z r
            else 0 := by
          refine Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => ?_
          cases h : semigroupMul (some a) (some b) with
          | none => simp [semigroupMul_none_left]
          | some q₀ =>
            rw [Finset.sum_eq_single q₀]
            · simp
            · intro q _ hne
              simp [hne.symm]
            · intro hmem
              exact absurd (Finset.mem_univ q₀) hmem
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hR : (∑ a : NecklacePath c, ∑ q : NecklacePath c,
      if semigroupMul (some a) (some q) = some p then
        x a * (∑ b : NecklacePath c, ∑ r : NecklacePath c,
          if semigroupMul (some b) (some r) = some q then y b * z r else 0)
      else 0) =
      ∑ a : NecklacePath c, ∑ b : NecklacePath c, ∑ r : NecklacePath c,
        if semigroupMul (some a) (semigroupMul (some b) (some r)) = some p then
          x a * (y b * z r)
        else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.mul_sum, mul_ite_zero, hite_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases h : semigroupMul (some b) (some r) with
    | none => simp [semigroupMul_none_right]
    | some q₀ =>
      rw [Finset.sum_eq_single q₀]
      · simp [mul_assoc]
      · intro q _ hne
        simp [hne.symm]
      · intro hmem
        exact absurd (Finset.mem_univ q₀) hmem
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun r _ => ?_
  rw [semigroupMul_assoc, mul_assoc]

lemma algMul_basisElem {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (p q : NecklacePath c) :
    algMul (K := K) (basisElem p) (basisElem q) =
      match semigroupMul (some p) (some q) with
      | some r => basisElem r
      | none => 0 := by
  ext s
  dsimp only [algMul]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp only [basisElem, ↓reduceIte, mul_one]
      cases h : semigroupMul (some p) (some q) with
      | none => simp
      | some r =>
        by_cases hrs : s = r
        · simp [hrs, basisElem]
        · have hrs' : some r ≠ some s := fun h => hrs (Option.some.inj h).symm
          simp [hrs', hrs, basisElem]
    · intro r _ hr
      simp [basisElem, hr]
    · intro hp
      exact absurd (Finset.mem_univ q) hp
  · intro q' _ hq'
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [basisElem, hq']
  · intro hp
    exact absurd (Finset.mem_univ p) hp

lemma kupischLen_pos {n : ℕ} [NeZero n] (c : ZMod n → Bool) (i : ZMod n) :
    0 < kupischLen c i := by
  have := NeZero.pos n
  have := kupischLen_ge c i
  omega

lemma algMul_idem_left_apply {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (i : ZMod n) (x : NecklaceAlg K c) (p : NecklacePath c) :
    algMul (idem i) x p = if p.1 = i then x p else 0 := by
  have hidem : idem (K := K) (c := c) i = basisElem ⟨i, ⟨0, kupischLen_pos c i⟩⟩ := rfl
  dsimp only [algMul]
  rw [hidem]
  rw [Finset.sum_eq_single ⟨i, ⟨0, kupischLen_pos c i⟩⟩]
  · simp only [basisElem, ↓reduceIte, one_mul]
    rcases p with ⟨j, d⟩
    dsimp only
    by_cases hij : j = i
    · subst hij
      rw [Finset.sum_eq_single ⟨j, d⟩]
      · have hsome : semigroupMul (some ⟨j, ⟨0, kupischLen_pos c j⟩⟩) (some ⟨j, d⟩) =
            some ⟨j, d⟩ := by
          dsimp only [semigroupMul]
          rw [dif_pos ⟨by simp, by simpa using d.isLt⟩]
          congr 2
          exact Fin.ext (zero_add d.val)
        rw [hsome, if_pos rfl, if_pos rfl]
      · intro r _ hr
        rcases r with ⟨j', d'⟩
        by_cases hcond : j' = j + ((0 : ℕ) : ZMod n) ∧ 0 + d'.val < kupischLen c j
        · have hsome : semigroupMul (some ⟨j, ⟨0, kupischLen_pos c j⟩⟩) (some ⟨j', d'⟩) =
              some ⟨j, ⟨0 + d'.val, hcond.2⟩⟩ := by
            dsimp only [semigroupMul]
            exact dif_pos hcond
          rw [hsome]
          split_ifs with h₂
          · exfalso
            apply hr
            have hj' : j' = j := by simpa using hcond.1
            have hd' : d'.val = d.val := by
              have := congrArg (fun x : NecklacePath c => x.2.val) (Option.some.inj h₂)
              dsimp only at this
              omega
            subst hj'
            congr 1
            exact Fin.ext hd'
          · rfl
        · have hnone : semigroupMul (some ⟨j, ⟨0, kupischLen_pos c j⟩⟩) (some ⟨j', d'⟩) = none := by
            dsimp only [semigroupMul]
            exact dif_neg hcond
          rw [hnone]
          simp
      · intro hm
        exact absurd (Finset.mem_univ (⟨j, d⟩ : NecklacePath c)) hm
    · rw [if_neg hij]
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases r with ⟨j', d'⟩
      by_cases hcond : j' = i + ((0 : ℕ) : ZMod n) ∧ 0 + d'.val < kupischLen c i
      · have hsome : semigroupMul (some ⟨i, ⟨0, kupischLen_pos c i⟩⟩) (some ⟨j', d'⟩) =
            some ⟨i, ⟨0 + d'.val, hcond.2⟩⟩ := by
          dsimp only [semigroupMul]
          exact dif_pos hcond
        rw [hsome]
        split_ifs with h₂
        · exfalso
          apply hij
          have := congrArg (fun x : NecklacePath c => x.1) (Option.some.inj h₂)
          exact this.symm
        · rfl
      · have hnone : semigroupMul (some ⟨i, ⟨0, kupischLen_pos c i⟩⟩) (some ⟨j', d'⟩) = none := by
          dsimp only [semigroupMul]
          exact dif_neg hcond
        rw [hnone]
        simp
  · intro q _ hq
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [basisElem, hq]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

lemma algMul_idem_left_iff {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (i : ZMod n) (x : NecklaceAlg K c) :
    algMul (idem i) x = x ↔ ∀ p : NecklacePath c, p.1 ≠ i → x p = 0 := by
  constructor
  · intro h p hp
    have := congrFun h p
    rw [algMul_idem_left_apply, if_neg hp] at this
    exact this.symm
  · intro h
    ext p
    rw [algMul_idem_left_apply]
    split_ifs with hp
    · rfl
    · exact (h p hp).symm

lemma algMul_idem_idem {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (i j : ZMod n) :
    algMul (idem (K := K) (c := c) i) (idem j) = if i = j then idem i else 0 := by
  ext p
  rw [algMul_idem_left_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    split_ifs with hp
    · rfl
    · have hidem : idem (K := K) (c := c) i = basisElem ⟨i, ⟨0, kupischLen_pos c i⟩⟩ := rfl
      have hne : p ≠ ⟨i, ⟨0, kupischLen_pos c i⟩⟩ := fun h =>
        hp (congrArg (fun q : NecklacePath c => q.1) h)
      rw [hidem]
      simp [basisElem, hne]
  · rw [if_neg hij]
    split_ifs with hp
    · have hidem : idem (K := K) (c := c) j = basisElem ⟨j, ⟨0, kupischLen_pos c j⟩⟩ := rfl
      have hne : p ≠ ⟨j, ⟨0, kupischLen_pos c j⟩⟩ := fun h =>
        hij (hp ▸ congrArg (fun q : NecklacePath c => q.1) h)
      rw [hidem]
      simp [basisElem, hne]
    · rfl

lemma algMul_idem_right_apply {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (x : NecklaceAlg K c) (j : ZMod n) (p : NecklacePath c) :
    algMul x (idem j) p = if j = p.1 + (p.2.val : ZMod n) then x p else 0 := by
  have hidem : idem (K := K) (c := c) j = basisElem ⟨j, ⟨0, kupischLen_pos c j⟩⟩ := rfl
  dsimp only [algMul]
  rw [hidem]
  rcases p with ⟨i, d⟩
  dsimp only
  have hsum : ∀ q : NecklacePath c,
      (∑ r : NecklacePath c,
        if semigroupMul (some q) (some r) = some ⟨i, d⟩ then
          x q * basisElem ⟨j, ⟨0, kupischLen_pos c j⟩⟩ r
        else 0) =
      if semigroupMul (some q) (some ⟨j, ⟨0, kupischLen_pos c j⟩⟩) = some ⟨i, d⟩ then
        x q
      else 0 := by
    intro q
    rw [Finset.sum_eq_single ⟨j, ⟨0, kupischLen_pos c j⟩⟩]
    · simp [basisElem]
    · intro r _ hr
      simp [basisElem, hr]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  simp_rw [hsum]
  by_cases hj : j = i + (d.val : ZMod n)
  · rw [if_pos hj, Finset.sum_eq_single ⟨i, d⟩]
    · have hsome : semigroupMul (some ⟨i, d⟩) (some ⟨j, ⟨0, kupischLen_pos c j⟩⟩) =
          some ⟨i, d⟩ := by
        dsimp only [semigroupMul]
        rw [dif_pos ⟨hj, by simpa using d.isLt⟩]
        congr 2
      rw [hsome, if_pos rfl]
    · intro q _ hq
      rcases q with ⟨i', d'⟩
      by_cases hcond : j = i' + (d'.val : ZMod n) ∧ d'.val + 0 < kupischLen c i'
      · have hsome : semigroupMul (some ⟨i', d'⟩) (some ⟨j, ⟨0, kupischLen_pos c j⟩⟩) =
            some ⟨i', ⟨d'.val + 0, hcond.2⟩⟩ := by
          dsimp only [semigroupMul]
          exact dif_pos hcond
        rw [hsome]
        split_ifs with h₂
        · exfalso
          apply hq
          have hi' : i' = i := congrArg (fun x : NecklacePath c => x.1) (Option.some.inj h₂)
          have hd' : d'.val = d.val := by
            have := congrArg (fun x : NecklacePath c => x.2.val) (Option.some.inj h₂)
            dsimp only at this
            omega
          subst hi'
          congr 1
          exact Fin.ext hd'
        · rfl
      · have hnone : semigroupMul (some ⟨i', d'⟩) (some ⟨j, ⟨0, kupischLen_pos c j⟩⟩) = none := by
          dsimp only [semigroupMul]
          exact dif_neg hcond
        rw [hnone]
        simp
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun q _ => ?_
    rcases q with ⟨i', d'⟩
    by_cases hcond : j = i' + (d'.val : ZMod n) ∧ d'.val + 0 < kupischLen c i'
    · have hsome : semigroupMul (some ⟨i', d'⟩) (some ⟨j, ⟨0, kupischLen_pos c j⟩⟩) =
          some ⟨i', ⟨d'.val + 0, hcond.2⟩⟩ := by
          dsimp only [semigroupMul]
          exact dif_pos hcond
      rw [hsome]
      split_ifs with h₂
      · exfalso
        apply hj
        have hi' : i' = i := congrArg (fun x : NecklacePath c => x.1) (Option.some.inj h₂)
        have hd' : d'.val = d.val := by
          have := congrArg (fun x : NecklacePath c => x.2.val) (Option.some.inj h₂)
          dsimp only at this
          omega
        have hidx := hcond.1
        rw [hd'] at hidx
        rw [hi'] at hidx
        exact hidx
      · rfl
    · have hnone : semigroupMul (some ⟨i', d'⟩) (some ⟨j, ⟨0, kupischLen_pos c j⟩⟩) = none := by
        dsimp only [semigroupMul]
        exact dif_neg hcond
      rw [hnone]
      simp

lemma algMul_one_left {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (x : NecklaceAlg K c) :
    algMul (∑ i : ZMod n, idem i) x = x := by
  rw [algMul_sum_left]
  ext p
  simp [Finset.sum_apply, algMul_idem_left_apply]

lemma algMul_one_right {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    (x : NecklaceAlg K c) :
    algMul x (∑ j : ZMod n, idem j) = x := by
  rw [algMul_sum_right]
  ext p
  simp [Finset.sum_apply, algMul_idem_right_apply]

structure AlgWrap (K : Type u) {n : ℕ} (c : ZMod n → Bool) : Type u where
  toFun : NecklaceAlg K c

lemma AlgWrap.ext {K : Type u} {n : ℕ} {c : ZMod n → Bool} {x y : AlgWrap K c}
    (h : x.toFun = y.toFun) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

abbrev mkRingAlgWrap (K : Type u) [Field K] {n : ℕ} [NeZero n] (c : ZMod n → Bool) :
    Ring (AlgWrap K c) :=
  @Ring.ofMinimalAxioms (AlgWrap K c)
    ⟨fun x y => ⟨x.toFun + y.toFun⟩⟩
    ⟨fun x y => ⟨algMul x.toFun y.toFun⟩⟩
    ⟨fun x => ⟨-x.toFun⟩⟩
    ⟨⟨0⟩⟩
    ⟨⟨∑ i : ZMod n, idem i⟩⟩
    (fun a b c => AlgWrap.ext (add_assoc a.toFun b.toFun c.toFun))
    (fun a => AlgWrap.ext (zero_add a.toFun))
    (fun a => AlgWrap.ext (neg_add_cancel a.toFun))
    (fun a b c => AlgWrap.ext (algMul_assoc a.toFun b.toFun c.toFun))
    (fun a => AlgWrap.ext (algMul_one_left a.toFun))
    (fun a => AlgWrap.ext (algMul_one_right a.toFun))
    (fun a b c => AlgWrap.ext (algMul_add_right a.toFun b.toFun c.toFun))
    (fun a b c => AlgWrap.ext (algMul_add_left a.toFun b.toFun c.toFun))

abbrev mkAlgebraAlgWrap (K : Type u) [Field K] {n : ℕ} [NeZero n] (c : ZMod n → Bool) :
    let _ := mkRingAlgWrap K c
    Algebra K (AlgWrap K c) :=
  letI := mkRingAlgWrap K c
  { smul := fun r x => ⟨r • x.toFun⟩
    algebraMap :=
      { toFun := fun r => ⟨r • (∑ i : ZMod n, idem i)⟩
        map_one' := AlgWrap.ext (one_smul K _)
        map_mul' := fun r s => AlgWrap.ext (by
          change (r * s) • (∑ i : ZMod n, idem (K := K) (c := c) i) =
            algMul (r • ∑ i : ZMod n, idem i) (s • ∑ i : ZMod n, idem i)
          rw [algMul_smul_left, algMul_smul_right, algMul_one_left, smul_smul])
        map_zero' := AlgWrap.ext (zero_smul K _)
        map_add' := fun r s => AlgWrap.ext (add_smul r s _) }
    commutes' := fun r x => AlgWrap.ext (by
      change algMul (r • ∑ i : ZMod n, idem i) x.toFun =
        algMul x.toFun (r • ∑ i : ZMod n, idem i)
      rw [algMul_smul_left, algMul_smul_right, algMul_one_left, algMul_one_right])
    smul_def' := fun r x => AlgWrap.ext (by
      change r • x.toFun = algMul (r • ∑ i : ZMod n, idem i) x.toFun
      rw [algMul_smul_left, algMul_one_left]) }

lemma geom_sum_fin {K : Type u} [Field K] (w : K) :
    ∀ m : ℕ, (w - 1) * ∑ k : Fin m, w ^ k.val = w ^ m - 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

lemma root_sum_eq_ite {K : Type u} [Field K] [DecidableEq K] {n : ℕ} (u : K) (hu : u ^ n = 1) :
    ∑ k : Fin n, u ^ k.val = if u = 1 then (n : K) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hmul := geom_sum_fin u n
    rw [hu, sub_self] at hmul
    have hne : u - 1 ≠ 0 := sub_ne_zero.mpr h
    exact (mul_eq_zero.mp hmul).resolve_left hne

lemma sum_zmod_val_eq_fin {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ i : ZMod n, g i.val = ∑ k : Fin n, g k.val := by
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv (fun i : ZMod n => g i.val)]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

lemma pow_mul_inv_eq_one_iff {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (u : K) (hu : u ^ n = 1) (hprim : ∀ k : ℕ, 0 < k → k < n → u ^ k ≠ 1)
    {p q : ℕ} (hp : p < n) (hq : q < n) :
    u ^ p * (u⁻¹) ^ q = 1 ↔ p = q := by
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hu
    exact zero_ne_one hu
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : u ^ p * (u⁻¹) ^ q = (u ^ (q - p))⁻¹ := by
        have hq' : q = p + (q - p) := (Nat.add_sub_cancel' hlt.le).symm
        conv_lhs => rw [hq', pow_add, ← mul_assoc]
        have hcan : u ^ p * (u⁻¹) ^ p = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        rw [hcan, one_mul, inv_pow]
      rw [h1, inv_eq_one] at heq
      exact hprim (q - p) (by omega) (by omega) heq
    · have h1 : u ^ p * (u⁻¹) ^ q = u ^ (p - q) := by
        have hp' : p = (p - q) + q := (Nat.sub_add_cancel hgt.le).symm
        conv_lhs => rw [hp', pow_add, mul_assoc]
        have hcan : u ^ q * (u⁻¹) ^ q = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        rw [hcan, mul_one]
      rw [h1] at heq
      exact hprim (p - q) (by omega) (by omega) heq
  · intro heq
    subst heq
    rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]

lemma taft_part {K : Type u} [Field K] {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : ZMod n → Bool)
    (hc : ∀ i : ZMod n, c i = false)
    (u : K) (hu_pow : u ^ n = 1)
    (hu_prim : ∀ k : ℕ, 0 < k → k < n → u ^ k ≠ 1)
    (hn_ne : (n : K) ≠ 0) :
    letI := mkRingAlgWrap K c
    letI := mkAlgebraAlgWrap K c
    ∃ C X : AlgWrap K c,
      C ^ n = 1 ∧
      X ^ n = 0 ∧
      X * C = u • (C * X) ∧
      ∀ z : AlgWrap K c, ∃! coeff : Fin n → Fin n → K,
        z = ∑ a : Fin n, ∑ b : Fin n, coeff a b • (C ^ a.val * X ^ b.val) := by
  classical
  letI := mkRingAlgWrap K c
  letI := mkAlgebraAlgWrap K c
  have hkup : ∀ i : ZMod n, kupischLen c i = n := fun i => by
    unfold kupischLen
    rw [hc i]
    rfl
  let C : AlgWrap K c := ⟨∑ i : ZMod n, u ^ i.val • idem i⟩
  let X : AlgWrap K c := ⟨∑ i : ZMod n, basisElem ⟨i, ⟨1, by rw [hkup]; omega⟩⟩⟩
  have hzero_toFun : (0 : AlgWrap K c).toFun = 0 := rfl
  have hadd_toFun : ∀ a b : AlgWrap K c, (a + b).toFun = a.toFun + b.toFun := fun _ _ => rfl
  have hmul_toFun : ∀ a b : AlgWrap K c, (a * b).toFun = algMul a.toFun b.toFun := fun _ _ => rfl
  have hsmul_toFun : ∀ (r : K) (a : AlgWrap K c), (r • a).toFun = r • a.toFun := fun r a => by
    rw [Algebra.smul_def, hmul_toFun]
    have halg : (algebraMap K (AlgWrap K c) r).toFun = r • ∑ i : ZMod n, idem (K := K) (c := c) i :=
      rfl
    rw [halg, algMul_smul_left, algMul_one_left]
  have hCpow : ∀ a : ℕ, (C ^ a).toFun = ∑ i : ZMod n, (u ^ i.val) ^ a • idem i := by
    intro a
    induction a with
    | zero =>
      rw [pow_zero]
      change (∑ i : ZMod n, idem i) = ∑ i : ZMod n, (u ^ i.val) ^ 0 • idem i
      refine Finset.sum_congr rfl fun i _ => by simp
    | succ a ih =>
      rw [pow_succ, hmul_toFun, ih]
      dsimp only [C]
      rw [algMul_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [algMul_sum_right]
      rw [Finset.sum_eq_single i]
      · rw [algMul_smul_left, algMul_smul_right, algMul_idem_idem, if_pos rfl, smul_smul, pow_succ']
        ring_nf
      · intro j _ hji
        rw [algMul_smul_left, algMul_smul_right, algMul_idem_idem, if_neg hji.symm, smul_zero, smul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  have hXpow : ∀ b : ℕ, (hb : b < n) →
      (X ^ b).toFun = ∑ i : ZMod n, basisElem ⟨i, ⟨b, by rw [hkup]; exact hb⟩⟩ := by
    intro b hb
    induction b with
    | zero =>
      rw [pow_zero]
      rfl
    | succ b ih =>
      rw [pow_succ, hmul_toFun, ih (by omega)]
      dsimp only [X]
      rw [algMul_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [algMul_sum_right]
      rw [Finset.sum_eq_single (i + (b : ZMod n))]
      · rw [algMul_basisElem]
        have hmul : semigroupMul
            (some ⟨i, ⟨b, by rw [hkup]; exact Nat.lt_of_succ_lt hb⟩⟩)
            (some ⟨i + (b : ZMod n), ⟨1, by rw [hkup]; omega⟩⟩) =
            some ⟨i, ⟨b + 1, by rw [hkup]; exact hb⟩⟩ := by
          dsimp only [semigroupMul]
          rw [dif_pos ⟨rfl, by rw [hkup]; exact hb⟩]
        rw [hmul]
      · intro j _ hj
        rw [algMul_basisElem]
        have hmul : semigroupMul
            (some ⟨i, ⟨b, by rw [hkup]; exact Nat.lt_of_succ_lt hb⟩⟩)
            (some ⟨j, ⟨1, by rw [hkup]; omega⟩⟩) = none := by
          dsimp only [semigroupMul]
          rw [dif_neg]
          intro hcond
          exact hj hcond.1
        rw [hmul]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
  refine ⟨C, X, ?_, ?_, ?_, ?_⟩
  · apply AlgWrap.ext
    rw [hCpow n]
    change (∑ i : ZMod n, (u ^ i.val) ^ n • idem i) = ∑ i : ZMod n, idem i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm i.val n, pow_mul, hu_pow, one_pow, one_smul]
  · have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have hXn : X ^ n = X ^ ((n - 1) + 1) := congrArg (X ^ ·) hn1
    apply AlgWrap.ext
    rw [hXn, pow_succ, hmul_toFun, hXpow (n - 1) (by omega), hzero_toFun]
    dsimp only [X]
    rw [algMul_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [algMul_sum_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [algMul_basisElem]
    have hmul : semigroupMul
        (some ⟨i, ⟨n - 1, by rw [hkup]; omega⟩⟩)
        (some ⟨j, ⟨1, by rw [hkup]; omega⟩⟩) = none := by
      dsimp only [semigroupMul]
      rw [dif_neg]
      intro hcond
      have hlt := hcond.2
      rw [hkup] at hlt
      omega
    rw [hmul]
  · apply AlgWrap.ext
    have hXC : (X * C).toFun =
        ∑ i : ZMod n, u ^ (i + 1).val • basisElem ⟨i, ⟨1, by rw [hkup]; omega⟩⟩ := by
      rw [hmul_toFun]
      dsimp only [X, C]
      rw [algMul_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [algMul_sum_right]
      rw [Finset.sum_eq_single (i + 1)]
      · rw [algMul_smul_right]
        have hmul : algMul (K := K) (basisElem ⟨i, ⟨1, by rw [hkup]; omega⟩⟩) (idem (i + 1)) =
            basisElem ⟨i, ⟨1, by rw [hkup]; omega⟩⟩ := by
          dsimp only [idem]
          rw [algMul_basisElem]
          have hs : semigroupMul (some ⟨i, ⟨1, by rw [hkup]; omega⟩⟩)
              (some ⟨i + 1, ⟨0, by unfold kupischLen; split_ifs <;> have := NeZero.pos n <;> omega⟩⟩) =
              some ⟨i, ⟨1, by rw [hkup]; omega⟩⟩ := by
            dsimp only [semigroupMul]
            rw [dif_pos ⟨by simp, by rw [hkup]; omega⟩]
          rw [hs]
        rw [hmul]
      · intro j _ hj
        rw [algMul_smul_right]
        dsimp only [idem]
        rw [algMul_basisElem]
        have hs : semigroupMul (some ⟨i, ⟨1, by rw [hkup]; omega⟩⟩)
            (some ⟨j, ⟨0, by unfold kupischLen; split_ifs <;> have := NeZero.pos n <;> omega⟩⟩) = none := by
          dsimp only [semigroupMul]
          rw [dif_neg]
          intro hcond
          apply hj
          simpa using hcond.1
        rw [hs, smul_zero]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    have hCX : (C * X).toFun =
        ∑ i : ZMod n, u ^ i.val • basisElem ⟨i, ⟨1, by rw [hkup]; omega⟩⟩ := by
      rw [hmul_toFun]
      dsimp only [C, X]
      rw [algMul_sum_left]
      simp_rw [algMul_sum_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [algMul_smul_left]
        have hmul : algMul (K := K) (idem i) (basisElem ⟨i, ⟨1, by rw [hkup]; omega⟩⟩) =
            basisElem ⟨i, ⟨1, by rw [hkup]; omega⟩⟩ := by
          ext p
          rw [algMul_idem_left_apply]
          split_ifs with hp
          · rfl
          · have hne : p ≠ ⟨i, ⟨1, by rw [hkup]; omega⟩⟩ := fun heq =>
              hp (congrArg (fun q : NecklacePath c => q.1) heq)
            simp [basisElem, hne]
        rw [hmul]
      · intro j _ hj
        rw [algMul_smul_left]
        have hmul : algMul (K := K) (idem j) (basisElem ⟨i, ⟨1, by rw [hkup]; omega⟩⟩) = 0 := by
          ext p
          rw [algMul_idem_left_apply]
          split_ifs with hp
          · have hne : p ≠ ⟨i, ⟨1, by rw [hkup]; omega⟩⟩ := fun heq =>
              hj (hp ▸ congrArg (fun q : NecklacePath c => q.1) heq)
            simp [basisElem, hne]
          · rfl
        rw [hmul, smul_zero]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    have hsmul_sum : ∀ (r : K) (s : Finset (ZMod n)) (g : ZMod n → NecklaceAlg K c),
        r • ∑ i ∈ s, g i = ∑ i ∈ s, r • g i := by
      intro r s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add, ih]
    rw [hXC, hsmul_toFun, hCX, hsmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    by_cases hlt : i.val + 1 < n
    · have hval : (i + 1).val = i.val + 1 := by
        have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt hlt]
      rw [hval, pow_succ']
    · have heq : i.val + 1 = n := by
        have := ZMod.val_lt i
        omega
      have h0 : i + 1 = 0 := by
        have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, heq, ZMod.natCast_self]
      rw [h0, ZMod.val_zero, pow_zero, ← pow_succ', heq, hu_pow]
  · have hCXab : ∀ (a b : Fin n),
        (C ^ a.val * X ^ b.val).toFun =
          ∑ i : ZMod n, u ^ (i.val * a.val) • basisElem ⟨i, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩ := by
      intro a b
      rw [hmul_toFun, hCpow a.val, hXpow b.val b.isLt, algMul_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [algMul_sum_right]
      rw [Finset.sum_eq_single i]
      · rw [algMul_smul_left]
        have hmul : algMul (K := K) (idem i) (basisElem ⟨i, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩) =
            basisElem ⟨i, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩ := by
          ext p
          rw [algMul_idem_left_apply]
          split_ifs with hp
          · rfl
          · have hne : p ≠ ⟨i, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩ := fun heq =>
              hp (congrArg (fun q : NecklacePath c => q.1) heq)
            simp [basisElem, hne]
        rw [hmul, ← pow_mul]
      · intro j _ hj
        rw [algMul_smul_left]
        have hmul : algMul (K := K) (idem i) (basisElem ⟨j, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩) = 0 := by
          ext p
          rw [algMul_idem_left_apply]
          split_ifs with hp
          · have hne : p ≠ ⟨j, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩ := fun heq =>
              hj (hp ▸ congrArg (fun q : NecklacePath c => q.1) heq).symm
            simp [basisElem, hne]
          · rfl
        rw [hmul, smul_zero]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    have hsum_toFun : ∀ (s : Finset (Fin n)) (f : Fin n → AlgWrap K c),
        (∑ x ∈ s, f x).toFun = ∑ x ∈ s, (f x).toFun := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, hzero_toFun]
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd_toFun, ih]
    have heval : ∀ (coeff : Fin n → Fin n → K) (i : ZMod n) (b₀ : Fin n),
        (∑ a : Fin n, ∑ b : Fin n, coeff a b • (C ^ a.val * X ^ b.val)).toFun
            ⟨i, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩ =
          ∑ a : Fin n, coeff a b₀ * u ^ (i.val * a.val) := by
      intro coeff i b₀
      simp_rw [hsum_toFun, hsmul_toFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₀]
      · rw [hCXab a b₀]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp [basisElem]
        · intro j _ hj
          have hne : (⟨i, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩ : NecklacePath c) ≠
              ⟨j, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩ := fun heq =>
            hj (congrArg (fun q : NecklacePath c => q.1) heq).symm
          simp [basisElem, hne]
        · intro hm
          exact absurd (Finset.mem_univ _) hm
      · intro b _ hb
        rw [hCXab a b]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hzero : (∑ j : ZMod n, u ^ (j.val * a.val) *
            basisElem (K := K) (c := c) ⟨j, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩
              ⟨i, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : (⟨i, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩ : NecklacePath c) ≠
              ⟨j, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩ := by
            intro heq
            apply hb
            have := congrArg (fun x : NecklacePath c => x.2.val) heq
            exact Fin.ext this.symm
          simp [basisElem, hne]
        rw [hzero, mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hu_pow
      exact zero_ne_one hu_pow
    have horth_i : ∀ i j : ZMod n,
        ∑ a : Fin n, (u⁻¹) ^ (j.val * a.val) * u ^ (i.val * a.val) =
          if i = j then (n : K) else 0 := by
      intro i j
      have hterm : ∀ a : Fin n,
          (u⁻¹) ^ (j.val * a.val) * u ^ (i.val * a.val) =
            (u ^ i.val * (u⁻¹) ^ j.val) ^ a.val := by
        intro a
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
      simp_rw [hterm]
      have hw : (u ^ i.val * (u⁻¹) ^ j.val) ^ n = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm i.val n, pow_mul, hu_pow, one_pow, one_mul,
          ← pow_mul, mul_comm j.val n, pow_mul, inv_pow, hu_pow, inv_one, one_pow]
      rw [root_sum_eq_ite _ hw]
      have hiff : u ^ i.val * (u⁻¹) ^ j.val = 1 ↔ i = j := by
        rw [pow_mul_inv_eq_one_iff hn u hu_pow hu_prim (ZMod.val_lt i) (ZMod.val_lt j)]
        exact ⟨fun h => ZMod.val_injective n h, fun h => by rw [h]⟩
      by_cases hij : i = j
      · rw [if_pos (hiff.mpr hij), if_pos hij]
      · rw [if_neg (fun h => hij (hiff.mp h)), if_neg hij]
    have horth_a : ∀ a a' : Fin n,
        ∑ i : ZMod n, u ^ (i.val * a'.val) * (u⁻¹) ^ (i.val * a.val) =
          if a = a' then (n : K) else 0 := by
      intro a a'
      have hterm : ∀ k : ℕ,
          u ^ (k * a'.val) * (u⁻¹) ^ (k * a.val) =
            (u ^ a'.val * (u⁻¹) ^ a.val) ^ k := by
        intro k
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a'.val k, mul_comm a.val k]
      simp_rw [hterm]
      rw [sum_zmod_val_eq_fin (fun k => (u ^ a'.val * (u⁻¹) ^ a.val) ^ k)]
      have hw : (u ^ a'.val * (u⁻¹) ^ a.val) ^ n = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm a'.val n, pow_mul, hu_pow, one_pow, one_mul,
          ← pow_mul, mul_comm a.val n, pow_mul, inv_pow, hu_pow, inv_one, one_pow]
      rw [root_sum_eq_ite _ hw]
      have hiff : u ^ a'.val * (u⁻¹) ^ a.val = 1 ↔ a = a' := by
        rw [pow_mul_inv_eq_one_iff hn u hu_pow hu_prim a'.isLt a.isLt]
        exact ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
      by_cases haa : a = a'
      · rw [if_pos (hiff.mpr haa), if_pos haa]
      · rw [if_neg (fun h => haa (hiff.mp h)), if_neg haa]
    intro z
    let coeff₀ : Fin n → Fin n → K := fun a b =>
      (n : K)⁻¹ * ∑ j : ZMod n,
        z.toFun ⟨j, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩ * (u⁻¹) ^ (j.val * a.val)
    refine ⟨coeff₀, ?_, ?_⟩
    · apply AlgWrap.ext
      ext ⟨i, d⟩
      let b₀ : Fin n := ⟨d.val, by have := d.isLt; have := hkup i; omega⟩
      have hd_eq : (⟨i, d⟩ : NecklacePath c) = ⟨i, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩ := by
        rfl
      rw [hd_eq, heval coeff₀ i b₀]
      dsimp only [coeff₀]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      symm
      calc
        (∑ j : ZMod n, ∑ a : Fin n,
            (n : K)⁻¹ * (z.toFun ⟨j, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩ * (u⁻¹) ^ (j.val * a.val)) *
              u ^ (i.val * a.val))
          = ∑ j : ZMod n, (n : K)⁻¹ * z.toFun ⟨j, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩ *
              ∑ a : Fin n, (u⁻¹) ^ (j.val * a.val) * u ^ (i.val * a.val) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ j : ZMod n, (n : K)⁻¹ * z.toFun ⟨j, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩ *
              if i = j then (n : K) else 0 := by
            refine Finset.sum_congr rfl fun j _ => by rw [horth_i]
        _ = (n : K)⁻¹ * z.toFun ⟨i, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩ * (n : K) := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj
              simp [hj.symm]
            · intro hm
              exact absurd (Finset.mem_univ i) hm
        _ = z.toFun ⟨i, ⟨b₀.val, by rw [hkup]; exact b₀.isLt⟩⟩ := by
            rw [mul_assoc, mul_comm (z.toFun _) (n : K), ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
    · intro coeff hcoeff
      funext a b
      have hz : ∀ i : ZMod n, z.toFun ⟨i, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩ =
          (∑ a' : Fin n, ∑ b' : Fin n, coeff a' b' • (C ^ a'.val * X ^ b'.val)).toFun
            ⟨i, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩ :=
        fun i => congrArg (fun w : AlgWrap K c => w.toFun ⟨i, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩) hcoeff
      dsimp only [coeff₀]
      have hsum_i :
          ∑ i : ZMod n, z.toFun ⟨i, ⟨b.val, by rw [hkup]; exact b.isLt⟩⟩ * (u⁻¹) ^ (i.val * a.val) =
            ∑ i : ZMod n, (∑ a' : Fin n, coeff a' b * u ^ (i.val * a'.val)) * (u⁻¹) ^ (i.val * a.val) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hz i, heval coeff i b]
      rw [hsum_i]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      symm
      calc
        (n : K)⁻¹ * ∑ a' : Fin n, ∑ i : ZMod n, coeff a' b * u ^ (i.val * a'.val) * (u⁻¹) ^ (i.val * a.val)
          = (n : K)⁻¹ * ∑ a' : Fin n, coeff a' b *
              ∑ i : ZMod n, u ^ (i.val * a'.val) * (u⁻¹) ^ (i.val * a.val) := by
            congr 1
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (n : K)⁻¹ * ∑ a' : Fin n, coeff a' b * (if a = a' then (n : K) else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun a' _ => by rw [horth_a]
        _ = (n : K)⁻¹ * (coeff a b * (n : K)) := by
            congr 1
            rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ ha'
              simp [ha'.symm]
            · intro hm
              exact absurd (Finset.mem_univ a) hm
        _ = coeff a b := by
            rw [mul_comm (coeff a b) (n : K), ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

lemma isRightSubmodule_sub {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    {M : Set (NecklaceAlg K c)} (hM : IsRightSubmodule M) {x y : NecklaceAlg K c}
    (hx : x ∈ M) (hy : y ∈ M) : x - y ∈ M := by
  rw [sub_eq_add_neg, ← neg_one_smul K y]
  exact hM.2.1 x _ hx (hM.2.2.1 (-1) y hy)

lemma isRightSubmodule_sum {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}
    {M : Set (NecklaceAlg K c)} (hM : IsRightSubmodule M) {ι : Type*}
    (s : Finset ι) (f : ι → NecklaceAlg K c) (hf : ∀ x ∈ s, f x ∈ M) :
    ∑ x ∈ s, f x ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM.1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hM.2.1 _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma zmod_natCast_eq_zero_of_lt {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n)
    (h : (m : ZMod n) = 0) : m = 0 := by
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hm, ZMod.val_zero] at hval
  exact hval

lemma uniserial_part {K : Type u} [Field K] {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : ZMod n → Bool)
    (i : ZMod n) (M : Set (NecklaceAlg K c))
    (hM : IsRightSubmodule M)
    (hproj : ∀ x ∈ M, algMul (idem i) x = x) :
    ∃! r : Fin (kupischLen c i + 1), M = radicalPiece i r.val := by
  classical
  have hsupp : ∀ x ∈ M, ∀ p : NecklacePath c, p.1 ≠ i → x p = 0 := fun x hx =>
    (algMul_idem_left_iff i x).mp (hproj x hx)
  let S : Finset (Fin (kupischLen c i)) := Finset.univ.filter fun d => ∃ x ∈ M, x ⟨i, d⟩ ≠ 0
  have huniq : ∀ r₁ r₂ : Fin (kupischLen c i + 1),
      M = radicalPiece i r₁.val → M = radicalPiece i r₂.val → r₁ = r₂ := by
    intro r₁ r₂ h₁ h₂
    by_contra hne
    have hlt_or : r₁.val < r₂.val ∨ r₂.val < r₁.val :=
      lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt_or with hlt | hlt
    · have hr₁ : r₁.val < kupischLen c i := by omega
      let x : NecklaceAlg K c := basisElem ⟨i, ⟨r₁.val, hr₁⟩⟩
      have hx1 : x ∈ radicalPiece i r₁.val := by
        refine ⟨fun p hp => ?_, fun d hd => ?_⟩
        · have hne' : p ≠ ⟨i, ⟨r₁.val, hr₁⟩⟩ := fun heq => hp (congrArg (fun q : NecklacePath c => q.1) heq)
          simp [x, basisElem, hne']
        · have hne' : (⟨i, d⟩ : NecklacePath c) ≠ ⟨i, ⟨r₁.val, hr₁⟩⟩ := by
            intro heq
            have := congrArg (fun p : NecklacePath c => p.2.val) heq
            dsimp only at this
            omega
          simp [x, basisElem, hne']
      have hx2 : x ∈ radicalPiece i r₂.val := by
        rw [← h₂, h₁]
        exact hx1
      have hz := hx2.2 ⟨r₁.val, hr₁⟩ hlt
      simp [x, basisElem] at hz
    · have hr₂ : r₂.val < kupischLen c i := by omega
      let x : NecklaceAlg K c := basisElem ⟨i, ⟨r₂.val, hr₂⟩⟩
      have hx2 : x ∈ radicalPiece i r₂.val := by
        refine ⟨fun p hp => ?_, fun d hd => ?_⟩
        · have hne' : p ≠ ⟨i, ⟨r₂.val, hr₂⟩⟩ := fun heq => hp (congrArg (fun q : NecklacePath c => q.1) heq)
          simp [x, basisElem, hne']
        · have hne' : (⟨i, d⟩ : NecklacePath c) ≠ ⟨i, ⟨r₂.val, hr₂⟩⟩ := by
            intro heq
            have := congrArg (fun p : NecklacePath c => p.2.val) heq
            dsimp only at this
            omega
          simp [x, basisElem, hne']
      have hx1 : x ∈ radicalPiece i r₁.val := by
        rw [← h₁, h₂]
        exact hx2
      have hz := hx1.2 ⟨r₂.val, hr₂⟩ hlt
      simp [x, basisElem] at hz
  by_cases hS : S.Nonempty
  · let d₀ := S.min' hS
    have hd₀_mem : d₀ ∈ S := Finset.min'_mem S hS
    have hd₀_le : ∀ d ∈ S, d₀ ≤ d := fun d hd => Finset.min'_le S d hd
    have hd₀_ex : ∃ x ∈ M, x ⟨i, d₀⟩ ≠ 0 := (Finset.mem_filter.mp hd₀_mem).2
    rcases hd₀_ex with ⟨x₀, hx₀M, hx₀ne⟩
    have hM_sub : M ⊆ radicalPiece i d₀.val := by
      intro x hx
      refine ⟨hsupp x hx, fun d hd => ?_⟩
      by_contra hne
      have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ d, x, hx, hne⟩
      have hle := hd₀_le d hdS
      exact absurd hd (not_lt.mpr hle)
    have hbasis_d₀ : basisElem (K := K) ⟨i, d₀⟩ ∈ M := by
      by_cases hcase : 0 < d₀.val ∨ c i = false
      · let y := algMul x₀ (idem (i + (d₀.val : ZMod n)))
        have hyM : y ∈ M := hM.2.2.2 x₀ (idem _) hx₀M
        have hy_eq : y = x₀ ⟨i, d₀⟩ • basisElem ⟨i, d₀⟩ := by
          ext ⟨j, d⟩
          dsimp only [y]
          rw [algMul_idem_right_apply]
          simp only [Pi.smul_apply, smul_eq_mul, basisElem]
          by_cases hj : j = i
          · subst hj
            by_cases hdd : d = d₀
            · subst hdd
              simp
            · by_cases hlt : d.val < d₀.val
              · have hx0 : x₀ ⟨j, d⟩ = 0 := (hM_sub hx₀M).2 d hlt
                have hne' : (⟨j, d⟩ : NecklacePath c) ≠ ⟨j, d₀⟩ := by
                  intro heq
                  apply hdd
                  exact Fin.ext (congrArg (fun p : NecklacePath c => p.2.val) heq)
                rw [hx0, if_neg hne', mul_zero]
                split_ifs <;> rfl
              · have hgt : d₀.val < d.val := by
                  have : d.val ≠ d₀.val := fun h => hdd (Fin.ext h)
                  omega
                have hnot : ¬ (j + (d₀.val : ZMod n) = j + (d.val : ZMod n)) := by
                  intro heq
                  have hdval : (d.val : ZMod n) = (d₀.val : ZMod n) := (add_left_cancel heq).symm
                  have hzero : ((d.val - d₀.val : ℕ) : ZMod n) = 0 := by
                    rw [Nat.cast_sub hgt.le, hdval, sub_self]
                  have hle_kup := kupischLen_le c j
                  have hdiff : d.val - d₀.val < n := by
                    rcases hcase with hpos | hcfalse
                    · have := d.isLt
                      omega
                    · have hkupj : kupischLen c j = n := by
                        unfold kupischLen
                        rw [hcfalse]
                        rfl
                      have := d.isLt
                      omega
                  have := zmod_natCast_eq_zero_of_lt hdiff hzero
                  omega
                rw [if_neg hnot]
                have hne' : (⟨j, d⟩ : NecklacePath c) ≠ ⟨j, d₀⟩ := by
                  intro heq
                  apply hdd
                  exact Fin.ext (congrArg (fun p : NecklacePath c => p.2.val) heq)
                rw [if_neg hne', mul_zero]
          · have hx0 : x₀ ⟨j, d⟩ = 0 := hsupp x₀ hx₀M ⟨j, d⟩ hj
            rw [hx0]
            have hne' : (⟨j, d⟩ : NecklacePath c) ≠ ⟨i, d₀⟩ := by
              intro heq
              exact hj (congrArg (fun p : NecklacePath c => p.1) heq)
            rw [if_neg hne', mul_zero]
            split_ifs <;> rfl
        rw [hy_eq] at hyM
        have hsm := hM.2.2.1 (x₀ ⟨i, d₀⟩)⁻¹ _ hyM
        rw [smul_smul, inv_mul_cancel₀ hx₀ne, one_smul] at hsm
        exact hsm
      · have hd₀0 : d₀.val = 0 := by omega
        have hctrue : c i = true := by
          cases hci : c i
          · exfalso; exact hcase (Or.inr hci)
          · rfl
        have hkup_i : kupischLen c i = n + 1 := by
          unfold kupischLen
          rw [hctrue]
          rfl
        let d_n : Fin (kupischLen c i) := ⟨n, by rw [hkup_i]; omega⟩
        let d_0 : Fin (kupischLen c i) := ⟨0, by rw [hkup_i]; omega⟩
        have hd₀_eq : d₀ = d_0 := Fin.ext hd₀0
        rw [hd₀_eq]
        rw [hd₀_eq] at hx₀ne
        let y := algMul x₀ (idem i)
        have hyM : y ∈ M := hM.2.2.2 x₀ (idem i) hx₀M
        have hy_eq : y = x₀ ⟨i, d_0⟩ • basisElem ⟨i, d_0⟩ + x₀ ⟨i, d_n⟩ • basisElem ⟨i, d_n⟩ := by
          ext ⟨j, d⟩
          dsimp only [y]
          rw [algMul_idem_right_apply]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisElem]
          by_cases hj : j = i
          · subst hj
            by_cases h0 : d = d_0
            · subst h0
              have hne' : (⟨j, d_0⟩ : NecklacePath c) ≠ ⟨j, d_n⟩ := by
                intro heq
                have := congrArg (fun p : NecklacePath c => p.2.val) heq
                dsimp only [d_0, d_n] at this
                omega
              simp [d_0, hne']
            · by_cases hn' : d = d_n
              · subst hn'
                have hne' : (⟨j, d_n⟩ : NecklacePath c) ≠ ⟨j, d_0⟩ := by
                  intro heq
                  have := congrArg (fun p : NecklacePath c => p.2.val) heq
                  dsimp only [d_0, d_n] at this
                  omega
                have hcond : j = j + (d_n.val : ZMod n) := by
                  dsimp only [d_n]
                  rw [ZMod.natCast_self, add_zero]
                rw [if_pos hcond, if_neg hne', if_pos rfl, mul_zero, zero_add, mul_one]
              · have hnot : ¬ (j = j + (d.val : ZMod n)) := by
                  intro heq
                  have hz : (d.val : ZMod n) = 0 := by
                    simpa using (add_left_cancel (a := j) (by simpa using heq)).symm
                  have hdlt : d.val < n + 1 := by rw [← hkup_i]; exact d.isLt
                  have hne0 : d.val ≠ 0 := fun h => h0 (Fin.ext h)
                  have hnen : d.val ≠ n := fun h => hn' (Fin.ext h)
                  have hdlt' : d.val < n := by omega
                  exact hne0 (zmod_natCast_eq_zero_of_lt hdlt' hz)
                have hne0 : (⟨j, d⟩ : NecklacePath c) ≠ ⟨j, d_0⟩ := fun h => h0 (Fin.ext (congrArg (fun p : NecklacePath c => p.2.val) h))
                have hnen : (⟨j, d⟩ : NecklacePath c) ≠ ⟨j, d_n⟩ := fun h => hn' (Fin.ext (congrArg (fun p : NecklacePath c => p.2.val) h))
                rw [if_neg hnot, if_neg hne0, if_neg hnen, mul_zero, mul_zero, add_zero]
          · have hx0 : x₀ ⟨j, d⟩ = 0 := hsupp x₀ hx₀M ⟨j, d⟩ hj
            have hne0 : (⟨j, d⟩ : NecklacePath c) ≠ ⟨i, d_0⟩ := fun h => hj (congrArg (fun p : NecklacePath c => p.1) h)
            have hnen : (⟨j, d⟩ : NecklacePath c) ≠ ⟨i, d_n⟩ := fun h => hj (congrArg (fun p : NecklacePath c => p.1) h)
            rw [hx0, if_neg hne0, if_neg hnen, mul_zero, mul_zero, add_zero]
            split_ifs <;> rfl
        let z := algMul y (basisElem ⟨i, d_n⟩)
        have hzM : z ∈ M := hM.2.2.2 y (basisElem ⟨i, d_n⟩) hyM
        have hz_eq : z = x₀ ⟨i, d_0⟩ • basisElem ⟨i, d_n⟩ := by
          dsimp only [z]
          rw [hy_eq, algMul_add_left, algMul_smul_left, algMul_smul_left,
            algMul_basisElem, algMul_basisElem]
          have h1 : semigroupMul (some ⟨i, d_0⟩) (some ⟨i, d_n⟩) = some ⟨i, d_n⟩ := by
            dsimp only [semigroupMul, d_0, d_n]
            rw [dif_pos ⟨by simp, by rw [hkup_i]; omega⟩]
            congr 2
            exact Fin.ext (zero_add n)
          have h2 : semigroupMul (some ⟨i, d_n⟩) (some ⟨i, d_n⟩) = none := by
            dsimp only [semigroupMul, d_n]
            rw [dif_neg]
            intro hcond
            have := hcond.2
            rw [hkup_i] at this
            omega
          rw [h1, h2, smul_zero, add_zero]
        rw [hz_eq] at hzM
        have hdnM : basisElem (K := K) ⟨i, d_n⟩ ∈ M := by
          have := hM.2.2.1 (x₀ ⟨i, d_0⟩)⁻¹ _ hzM
          rw [smul_smul, inv_mul_cancel₀ hx₀ne, one_smul] at this
          exact this
        have hdiff := isRightSubmodule_sub hM hyM (hM.2.2.1 (x₀ ⟨i, d_n⟩) _ hdnM)
        rw [hy_eq, add_sub_cancel_right] at hdiff
        have h0M := hM.2.2.1 (x₀ ⟨i, d_0⟩)⁻¹ _ hdiff
        rw [smul_smul, inv_mul_cancel₀ hx₀ne, one_smul] at h0M
        exact h0M
    have hbasis_ge : ∀ d : Fin (kupischLen c i), d₀.val ≤ d.val →
        basisElem (K := K) ⟨i, d⟩ ∈ M := by
      intro d hd
      have hlt : d.val - d₀.val < kupischLen c (i + (d₀.val : ZMod n)) := by
        by_cases hd0 : d₀.val = 0
        · rw [hd0, Nat.sub_zero, Nat.cast_zero, add_zero]
          exact d.isLt
        · have hle := kupischLen_le c i
          have hge := kupischLen_ge c (i + (d₀.val : ZMod n))
          have := d.isLt
          omega
      have hmul : algMul (K := K) (basisElem ⟨i, d₀⟩)
          (basisElem ⟨i + (d₀.val : ZMod n), ⟨d.val - d₀.val, hlt⟩⟩) =
          basisElem ⟨i, d⟩ := by
        rw [algMul_basisElem]
        have hs : semigroupMul (some ⟨i, d₀⟩)
            (some ⟨i + (d₀.val : ZMod n), ⟨d.val - d₀.val, hlt⟩⟩) = some ⟨i, d⟩ := by
          dsimp only [semigroupMul]
          have hsum : d₀.val + (d.val - d₀.val) = d.val := Nat.add_sub_cancel' hd
          rw [dif_pos ⟨rfl, by rw [hsum]; exact d.isLt⟩]
          congr 2
          exact Fin.ext hsum
        rw [hs]
      rw [← hmul]
      exact hM.2.2.2 _ _ hbasis_d₀
    have hrad_sub : radicalPiece i d₀.val ⊆ M := by
      intro x hx
      have hx_eq : x = ∑ d ∈ Finset.univ.filter (fun d : Fin (kupischLen c i) => d₀.val ≤ d.val),
          x ⟨i, d⟩ • basisElem ⟨i, d⟩ := by
        ext ⟨j, e⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisElem]
        by_cases hj : j = i
        · subst hj
          by_cases he : d₀.val ≤ e.val
          · rw [Finset.sum_eq_single e]
            · simp
            · intro d _ hd
              have hne : (⟨j, e⟩ : NecklacePath c) ≠ ⟨j, d⟩ := fun h =>
                hd (Fin.ext (congrArg (fun p : NecklacePath c => p.2.val) h).symm)
              simp [hne]
            · intro hm
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩) hm
          · have hzero : x ⟨j, e⟩ = 0 := hx.2 e (by omega)
            rw [hzero]
            symm
            refine Finset.sum_eq_zero fun d hd => ?_
            have hdge : d₀.val ≤ d.val := (Finset.mem_filter.mp hd).2
            have hne : (⟨j, e⟩ : NecklacePath c) ≠ ⟨j, d⟩ := by
              intro h
              have := congrArg (fun p : NecklacePath c => p.2.val) h
              dsimp only at this
              omega
            rw [if_neg hne, mul_zero]
        · have hzero : x ⟨j, e⟩ = 0 := hx.1 ⟨j, e⟩ hj
          rw [hzero]
          symm
          refine Finset.sum_eq_zero fun d _ => ?_
          have hne : (⟨j, e⟩ : NecklacePath c) ≠ ⟨i, d⟩ := fun h =>
            hj (congrArg (fun p : NecklacePath c => p.1) h)
          rw [if_neg hne, mul_zero]
      rw [hx_eq]
      refine isRightSubmodule_sum hM _ _ fun d hd => ?_
      exact hM.2.2.1 _ _ (hbasis_ge d (Finset.mem_filter.mp hd).2)
    refine ⟨⟨d₀.val, by omega⟩, Set.Subset.antisymm hM_sub hrad_sub, ?_⟩
    intro r' hr'
    exact (huniq ⟨d₀.val, by omega⟩ r' (Set.Subset.antisymm hM_sub hrad_sub) hr').symm
  · have hM_zero : M = radicalPiece i (kupischLen c i) := by
      ext x
      constructor
      · intro hx
        refine ⟨hsupp x hx, fun d _ => ?_⟩
        by_contra hne
        exact hS ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, x, hx, hne⟩⟩
      · intro hx
        have hx0 : x = 0 := by
          ext ⟨j, d⟩
          by_cases hj : j = i
          · subst hj
            exact hx.2 d d.isLt
          · exact hx.1 ⟨j, d⟩ hj
        rw [hx0]
        exact hM.1
    refine ⟨⟨kupischLen c i, Nat.lt_succ_self _⟩, hM_zero, ?_⟩
    intro r' hr'
    exact (huniq ⟨kupischLen c i, Nat.lt_succ_self _⟩ r' hM_zero hr').symm

lemma frobenius_part {K : Type u} [Field K] {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : ZMod n → Bool) :
    (∃ f : NecklaceAlg K c →ₗ[K] K, IsFrobeniusFunctional f) ↔
      ((∀ i : ZMod n, c i = false) ∨ (∀ i : ZMod n, c i = true)) := by
  constructor
  · rintro ⟨f, hf1, _⟩
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨hnot_false, hnot_true⟩
    have ha : ∃ a : ZMod n, c a = true := by
      rcases hnot_false with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      cases hca : c a <;> simp_all
    have hb : ∃ b : ZMod n, c b = false := by
      rcases hnot_true with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      cases hcb : c b <;> simp_all
    rcases ha with ⟨a, ha_true⟩
    rcases hb with ⟨b, hb_false⟩
    have hex_k : ∃ k : ℕ, c (a + (k : ZMod n)) = false := by
      refine ⟨(b - a).val, ?_⟩
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
      exact hb_false
    classical
    let k₀ := Nat.find hex_k
    have hk₀_false : c (a + (k₀ : ZMod n)) = false := Nat.find_spec hex_k
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hkz : k₀ = 0 := by omega
      have hbad := hk₀_false
      rw [hkz, Nat.cast_zero, add_zero, ha_true] at hbad
      exact Bool.noConfusion hbad
    let i : ZMod n := a + ((k₀ - 1 : ℕ) : ZMod n)
    have hi_true : c i = true := by
      have hne := Nat.find_min hex_k (by omega : k₀ - 1 < k₀)
      cases hci : c i
      · exact absurd hci hne
      · rfl
    have hi1_false : c (i + 1) = false := by
      have h1 : ((k₀ - 1 : ℕ) : ZMod n) + 1 = (k₀ : ZMod n) := by
        have hk : (k₀ - 1 : ℕ) + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
        calc ((k₀ - 1 : ℕ) : ZMod n) + 1 = (((k₀ - 1 + 1 : ℕ) : ZMod n)) := by
              rw [Nat.cast_add, Nat.cast_one]
          _ = (k₀ : ZMod n) := by rw [hk]
      have hi1 : i + 1 = a + (k₀ : ZMod n) := by
        dsimp only [i]
        rw [add_assoc, h1]
      rw [hi1]
      exact hk₀_false
    have hkup_i : kupischLen c i = n + 1 := by
      unfold kupischLen
      rw [hi_true]
      rfl
    have hkup_i1 : kupischLen c (i + 1) = n := by
      unfold kupischLen
      rw [hi1_false]
      rfl
    let s₁ : NecklaceAlg K c := basisElem ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩
    let s₂ : NecklaceAlg K c := basisElem ⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩
    let d₀_i : Fin (kupischLen c i) := ⟨0, by rw [hkup_i]; omega⟩
    have hs₁_mul : ∀ y : NecklaceAlg K c, algMul s₁ y = y ⟨i, d₀_i⟩ • s₁ := by
      intro y
      ext ⟨k, d⟩
      dsimp only [algMul, s₁]
      rw [Finset.sum_eq_single ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩]
      · simp only [basisElem, ↓reduceIte, one_mul]
        by_cases hkd : (⟨k, d⟩ : NecklacePath c) = ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩
        · rw [hkd]
          simp only [Pi.smul_apply, smul_eq_mul, basisElem, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single ⟨i, d₀_i⟩]
          · have hsome : semigroupMul (some ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩) (some ⟨i, d₀_i⟩) =
                some ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩ := by
              dsimp only [semigroupMul, d₀_i]
              rw [dif_pos ⟨by simp, by rw [hkup_i]; omega⟩]
              rfl
            rw [hsome, if_pos rfl]
          · intro r _ hr
            rcases r with ⟨j, e⟩
            by_cases hcond : j = i + (n : ZMod n) ∧ n + e.val < kupischLen c i
            · have hsome : semigroupMul (some ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩) (some ⟨j, e⟩) =
                  some ⟨i, ⟨n + e.val, hcond.2⟩⟩ := by
                dsimp only [semigroupMul]
                exact dif_pos hcond
              rw [hsome]
              split_ifs with hres
              · exfalso
                apply hr
                have hj : j = i := by simpa using hcond.1
                have he0 : e.val = 0 := by
                  have := hcond.2
                  rw [hkup_i] at this
                  omega
                subst hj
                congr 1
                exact Fin.ext he0
              · rfl
            · have hnone : semigroupMul (some ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩) (some ⟨j, e⟩) = none := by
                dsimp only [semigroupMul]
                exact dif_neg hcond
              rw [hnone]
              simp
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        · simp only [Pi.smul_apply, smul_eq_mul, basisElem, if_neg hkd, mul_zero]
          refine Finset.sum_eq_zero fun r _ => ?_
          rcases r with ⟨j, e⟩
          by_cases hcond : j = i + (n : ZMod n) ∧ n + e.val < kupischLen c i
          · have hsome : semigroupMul (some ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩) (some ⟨j, e⟩) =
                some ⟨i, ⟨n + e.val, hcond.2⟩⟩ := by
              dsimp only [semigroupMul]
              exact dif_pos hcond
            rw [hsome]
            split_ifs with hres
            · exfalso
              apply hkd
              have he0 : e.val = 0 := by
                have := hcond.2
                rw [hkup_i] at this
                omega
              have hres' := Option.some.inj hres
              have hk : i = k := congrArg (fun p : NecklacePath c => p.1) hres'
              have hd : n + e.val = d.val := by
                have := congrArg (fun p : NecklacePath c => p.2.val) hres'
                simpa using this
              subst hk
              congr 1
              exact Fin.ext (by dsimp only; omega)
            · rfl
          · have hnone : semigroupMul (some ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩) (some ⟨j, e⟩) = none := by
              dsimp only [semigroupMul]
              exact dif_neg hcond
            rw [hnone]
            simp
      · intro q _ hq
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [basisElem, hq]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    have hs₂_mul : ∀ y : NecklaceAlg K c, algMul s₂ y = y ⟨i, d₀_i⟩ • s₂ := by
      intro y
      ext ⟨k, d⟩
      dsimp only [algMul, s₂]
      rw [Finset.sum_eq_single ⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩]
      · simp only [basisElem, ↓reduceIte, one_mul]
        have hi_eq : i + 1 + ((n - 1 : ℕ) : ZMod n) = i := by
          rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' (by omega : 1 ≤ n),
            ZMod.natCast_self, add_zero]
        by_cases hkd : (⟨k, d⟩ : NecklacePath c) = ⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩
        · rw [hkd]
          simp only [Pi.smul_apply, smul_eq_mul, basisElem, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single ⟨i, d₀_i⟩]
          · have hsome : semigroupMul (some ⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩) (some ⟨i, d₀_i⟩) =
                some ⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩ := by
              dsimp only [semigroupMul, d₀_i]
              rw [dif_pos ⟨hi_eq.symm, by rw [hkup_i1]; omega⟩]
              rfl
            rw [hsome, if_pos rfl]
          · intro r _ hr
            rcases r with ⟨j, e⟩
            by_cases hcond : j = i + 1 + ((n - 1 : ℕ) : ZMod n) ∧ n - 1 + e.val < kupischLen c (i + 1)
            · have hsome : semigroupMul (some ⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩) (some ⟨j, e⟩) =
                  some ⟨i + 1, ⟨n - 1 + e.val, hcond.2⟩⟩ := by
                dsimp only [semigroupMul]
                exact dif_pos hcond
              rw [hsome]
              split_ifs with hres
              · exfalso
                apply hr
                have hj : j = i := by
                  rw [hcond.1, hi_eq]
                have he0 : e.val = 0 := by
                  have := hcond.2
                  rw [hkup_i1] at this
                  omega
                subst hj
                congr 1
                exact Fin.ext he0
              · rfl
            · have hnone : semigroupMul (some ⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩) (some ⟨j, e⟩) = none := by
                dsimp only [semigroupMul]
                exact dif_neg hcond
              rw [hnone]
              simp
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        · simp only [Pi.smul_apply, smul_eq_mul, basisElem, if_neg hkd, mul_zero]
          refine Finset.sum_eq_zero fun r _ => ?_
          rcases r with ⟨j, e⟩
          by_cases hcond : j = i + 1 + ((n - 1 : ℕ) : ZMod n) ∧ n - 1 + e.val < kupischLen c (i + 1)
          · have hsome : semigroupMul (some ⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩) (some ⟨j, e⟩) =
                some ⟨i + 1, ⟨n - 1 + e.val, hcond.2⟩⟩ := by
              dsimp only [semigroupMul]
              exact dif_pos hcond
            rw [hsome]
            split_ifs with hres
            · exfalso
              apply hkd
              have he0 : e.val = 0 := by
                have := hcond.2
                rw [hkup_i1] at this
                omega
              have hres' := Option.some.inj hres
              have hk : i + 1 = k := congrArg (fun p : NecklacePath c => p.1) hres'
              have hd : (n - 1) + e.val = d.val := by
                have := congrArg (fun p : NecklacePath c => p.2.val) hres'
                simpa using this
              subst hk
              congr 1
              exact Fin.ext (by dsimp only; omega)
            · rfl
          · have hnone : semigroupMul (some ⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩) (some ⟨j, e⟩) = none := by
              dsimp only [semigroupMul]
              exact dif_neg hcond
            rw [hnone]
            simp
      · intro q _ hq
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [basisElem, hq]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    by_cases hfs1 : f s₁ = 0
    · have hs1_ne : s₁ ≠ 0 := by
        intro h0
        have := congrFun h0 ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩
        simp [s₁, basisElem] at this
      rcases hf1 s₁ hs1_ne with ⟨y, hy⟩
      rw [hs₁_mul, map_smul, smul_eq_mul, hfs1, mul_zero] at hy
      exact hy rfl
    · let x : NecklaceAlg K c := f s₂ • s₁ - f s₁ • s₂
      have hx_ne : x ≠ 0 := by
        intro h0
        have hev := congrFun h0 ⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩
        have h1ne0 : (1 : ZMod n) ≠ 0 := by
          intro h1
          have hval := congrArg ZMod.val h1
          rw [← Nat.cast_one] at hval
          rw [ZMod.val_natCast_of_lt (by omega : 1 < n), ZMod.val_zero] at hval
          omega
        have hine : i + 1 ≠ i := by
          intro h
          apply h1ne0
          simpa using add_left_cancel (a := i) (by simpa using h)
        have hne_p : (⟨i + 1, ⟨n - 1, by rw [hkup_i1]; omega⟩⟩ : NecklacePath c) ≠
            ⟨i, ⟨n, by rw [hkup_i]; omega⟩⟩ := fun h =>
          hine (congrArg (fun p : NecklacePath c => p.1) h)
        simp [x, s₁, s₂, basisElem, hne_p] at hev
        exact hfs1 hev
      rcases hf1 x hx_ne with ⟨y, hy⟩
      have hmul : algMul x y = f s₂ • algMul s₁ y - f s₁ • algMul s₂ y := by
        dsimp only [x]
        rw [sub_eq_add_neg, algMul_add_left, algMul_smul_left, ← neg_one_smul K (f s₁ • s₂),
          algMul_smul_left, algMul_smul_left, smul_smul, neg_one_mul, neg_smul, ← sub_eq_add_neg]
      rw [hmul, hs₁_mul, hs₂_mul, map_sub, map_smul, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hy
      apply hy
      ring
  · intro hc
    let L : ℕ := if ∀ i : ZMod n, c i = false then n else n + 1
    have hkup : ∀ i : ZMod n, kupischLen c i = L := by
      intro i
      unfold kupischLen
      rcases hc with hc0 | hc1
      · simp [L, hc0, hc0 i]
      · have hnot : ¬ ∀ j : ZMod n, c j = false := fun h => by
          have h0 := h 0
          rw [hc1 0] at h0
          exact Bool.noConfusion h0
        simp [L, hnot, hc1 i]
    have hL2 : 2 ≤ L := by
      dsimp only [L]
      split_ifs <;> omega
    let f : NecklaceAlg K c →ₗ[K] K :=
      { toFun := fun x => ∑ i : ZMod n, x ⟨i, ⟨L - 1, by rw [hkup]; omega⟩⟩
        map_add' := fun x y => by
          simp only [Pi.add_apply, Finset.sum_add_distrib]
        map_smul' := fun a x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
    refine ⟨f, ?_, ?_⟩
    · intro x hx
      have hex : ∃ p : NecklacePath c, x p ≠ 0 := by
        by_contra h0
        apply hx
        ext p
        by_contra hp
        exact h0 ⟨p, hp⟩
      rcases hex with ⟨⟨i, d⟩, hid⟩
      have hd_le : d.val ≤ L - 1 := by
        have := d.isLt
        have := hkup i
        omega
      let d' : ℕ := L - 1 - d.val
      have hd'_lt : d' < kupischLen c (i + (d.val : ZMod n)) := by
        rw [hkup]
        omega
      let y : NecklaceAlg K c := basisElem ⟨i + (d.val : ZMod n), ⟨d', hd'_lt⟩⟩
      refine ⟨y, ?_⟩
      have hxy : ∀ j : ZMod n,
          algMul x y ⟨j, ⟨L - 1, by rw [hkup]; omega⟩⟩ = if j = i then x ⟨i, d⟩ else 0 := by
        intro j
        dsimp only [algMul, y]
        have hinner : ∀ q : NecklacePath c,
            (∑ r : NecklacePath c,
              if semigroupMul (some q) (some r) = some ⟨j, ⟨L - 1, by rw [hkup]; omega⟩⟩ then
                x q * basisElem ⟨i + (d.val : ZMod n), ⟨d', hd'_lt⟩⟩ r
              else 0) =
            if semigroupMul (some q) (some ⟨i + (d.val : ZMod n), ⟨d', hd'_lt⟩⟩) =
                some ⟨j, ⟨L - 1, by rw [hkup]; omega⟩⟩ then
              x q
            else 0 := by
          intro q
          rw [Finset.sum_eq_single ⟨i + (d.val : ZMod n), ⟨d', hd'_lt⟩⟩]
          · simp [basisElem]
          · intro r _ hr
            simp [basisElem, hr]
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        simp_rw [hinner]
        by_cases hij : j = i
        · subst hij
          rw [if_pos rfl, Finset.sum_eq_single ⟨j, d⟩]
          · have hsum : d.val + d' = L - 1 := Nat.add_sub_cancel' hd_le
            have hcond : j + (d.val : ZMod n) = j + (d.val : ZMod n) ∧ d.val + d' < kupischLen c j :=
              ⟨rfl, by have := hkup j; omega⟩
            have heq : (⟨j, ⟨d.val + d', by have := hkup j; omega⟩⟩ : NecklacePath c) =
                ⟨j, ⟨L - 1, by have := hkup j; omega⟩⟩ := by
              congr 1
              exact Fin.ext hsum
            have hsome : semigroupMul (some ⟨j, d⟩) (some ⟨j + (d.val : ZMod n), ⟨d', hd'_lt⟩⟩) =
                some ⟨j, ⟨L - 1, by have := hkup j; omega⟩⟩ := by
              dsimp only [semigroupMul]
              rw [dif_pos hcond]
              exact congrArg some heq
            rw [hsome, if_pos rfl]
          · intro q _ hq
            rcases q with ⟨k, e⟩
            by_cases hcond : j + (d.val : ZMod n) = k + (e.val : ZMod n) ∧ e.val + d' < kupischLen c k
            · have hsome : semigroupMul (some ⟨k, e⟩) (some ⟨j + (d.val : ZMod n), ⟨d', hd'_lt⟩⟩) =
                  some ⟨k, ⟨e.val + d', hcond.2⟩⟩ := by
                dsimp only [semigroupMul]
                exact dif_pos hcond
              rw [hsome]
              split_ifs with hres
              · exfalso
                apply hq
                have hres' := Option.some.inj hres
                have hk : k = j := congrArg (fun p : NecklacePath c => p.1) hres'
                have he : e.val + d' = L - 1 := by
                  have := congrArg (fun p : NecklacePath c => p.2.val) hres'
                  simpa using this
                have hed : e.val = d.val := by omega
                subst hk
                congr 1
                exact Fin.ext hed
              · rfl
            · have hnone : semigroupMul (some ⟨k, e⟩) (some ⟨j + (d.val : ZMod n), ⟨d', hd'_lt⟩⟩) = none := by
                dsimp only [semigroupMul]
                exact dif_neg hcond
              rw [hnone]
              simp
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        · rw [if_neg hij]
          refine Finset.sum_eq_zero fun q _ => ?_
          rcases q with ⟨k, e⟩
          by_cases hcond : i + (d.val : ZMod n) = k + (e.val : ZMod n) ∧ e.val + d' < kupischLen c k
          · have hsome : semigroupMul (some ⟨k, e⟩) (some ⟨i + (d.val : ZMod n), ⟨d', hd'_lt⟩⟩) =
                some ⟨k, ⟨e.val + d', hcond.2⟩⟩ := by
              dsimp only [semigroupMul]
              exact dif_pos hcond
            rw [hsome]
            split_ifs with hres
            · exfalso
              apply hij
              have hres' := Option.some.inj hres
              have hk : k = j := congrArg (fun p : NecklacePath c => p.1) hres'
              have he : e.val + d' = L - 1 := by
                have := congrArg (fun p : NecklacePath c => p.2.val) hres'
                simpa using this
              have hed : e.val = d.val := by omega
              have hidx := hcond.1
              rw [hed, hk] at hidx
              exact (add_right_cancel hidx).symm
            · rfl
          · have hnone : semigroupMul (some ⟨k, e⟩) (some ⟨i + (d.val : ZMod n), ⟨d', hd'_lt⟩⟩) = none := by
              dsimp only [semigroupMul]
              exact dif_neg hcond
            rw [hnone]
            simp
      have hfy : f (algMul x y) = x ⟨i, d⟩ := by
        change (∑ j : ZMod n, algMul x y ⟨j, ⟨L - 1, by rw [hkup]; omega⟩⟩) = x ⟨i, d⟩
        simp_rw [hxy]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · intro hm
          exact absurd (Finset.mem_univ i) hm
      rw [hfy]
      exact hid
    · intro y hy
      have hex : ∃ p : NecklacePath c, y p ≠ 0 := by
        by_contra h0
        apply hy
        ext p
        by_contra hp
        exact h0 ⟨p, hp⟩
      rcases hex with ⟨⟨j, d⟩, hjd⟩
      have hd_le : d.val ≤ L - 1 := by
        have := d.isLt
        have := hkup j
        omega
      let d' : ℕ := L - 1 - d.val
      have hd'_lt : d' < kupischLen c (j - (d' : ZMod n)) := by
        rw [hkup]
        omega
      let x : NecklaceAlg K c := basisElem ⟨j - (d' : ZMod n), ⟨d', hd'_lt⟩⟩
      refine ⟨x, ?_⟩
      have hxy : ∀ k : ZMod n,
          algMul x y ⟨k, ⟨L - 1, by rw [hkup]; omega⟩⟩ =
            if k = j - (d' : ZMod n) then y ⟨j, d⟩ else 0 := by
        intro k
        dsimp only [algMul, x]
        rw [Finset.sum_eq_single ⟨j - (d' : ZMod n), ⟨d', hd'_lt⟩⟩]
        · simp only [basisElem, ↓reduceIte, one_mul]
          by_cases hkj : k = j - (d' : ZMod n)
          · subst hkj
            rw [if_pos rfl, Finset.sum_eq_single ⟨j, d⟩]
            · have hsum : d' + d.val = L - 1 := Nat.sub_add_cancel hd_le
              have hcond : j = j - (d' : ZMod n) + (d' : ZMod n) ∧
                  d' + d.val < kupischLen c (j - (d' : ZMod n)) :=
                ⟨by simp, by have := hkup (j - (d' : ZMod n)); omega⟩
              have heq : (⟨j - (d' : ZMod n), ⟨d' + d.val, by have := hkup (j - (d' : ZMod n)); omega⟩⟩ : NecklacePath c) =
                  ⟨j - (d' : ZMod n), ⟨L - 1, by have := hkup (j - (d' : ZMod n)); omega⟩⟩ := by
                congr 1
                exact Fin.ext hsum
              have hsome : semigroupMul (some ⟨j - (d' : ZMod n), ⟨d', hd'_lt⟩⟩) (some ⟨j, d⟩) =
                  some ⟨j - (d' : ZMod n), ⟨L - 1, by have := hkup (j - (d' : ZMod n)); omega⟩⟩ := by
                dsimp only [semigroupMul]
                rw [dif_pos hcond]
                exact congrArg some heq
              rw [hsome, if_pos rfl]
            · intro r _ hr
              rcases r with ⟨m, e⟩
              by_cases hcond : m = j - (d' : ZMod n) + (d' : ZMod n) ∧ d' + e.val < kupischLen c (j - (d' : ZMod n))
              · have hsome : semigroupMul (some ⟨j - (d' : ZMod n), ⟨d', hd'_lt⟩⟩) (some ⟨m, e⟩) =
                    some ⟨j - (d' : ZMod n), ⟨d' + e.val, hcond.2⟩⟩ := by
                  dsimp only [semigroupMul]
                  exact dif_pos hcond
                rw [hsome]
                split_ifs with hres
                · exfalso
                  apply hr
                  have hm : m = j := by
                    have := hcond.1
                    simpa [sub_add_cancel] using this
                  have hres' := Option.some.inj hres
                  have he : d' + e.val = L - 1 := by
                    have := congrArg (fun p : NecklacePath c => p.2.val) hres'
                    simpa using this
                  have hed : e.val = d.val := by omega
                  subst hm
                  congr 1
                  exact Fin.ext hed
                · rfl
              · have hnone : semigroupMul (some ⟨j - (d' : ZMod n), ⟨d', hd'_lt⟩⟩) (some ⟨m, e⟩) = none := by
                  dsimp only [semigroupMul]
                  exact dif_neg hcond
                rw [hnone]
                simp
            · intro hm
              exact absurd (Finset.mem_univ _) hm
          · rw [if_neg hkj]
            refine Finset.sum_eq_zero fun r _ => ?_
            rcases r with ⟨m, e⟩
            by_cases hcond : m = j - (d' : ZMod n) + (d' : ZMod n) ∧ d' + e.val < kupischLen c (j - (d' : ZMod n))
            · have hsome : semigroupMul (some ⟨j - (d' : ZMod n), ⟨d', hd'_lt⟩⟩) (some ⟨m, e⟩) =
                  some ⟨j - (d' : ZMod n), ⟨d' + e.val, hcond.2⟩⟩ := by
                dsimp only [semigroupMul]
                exact dif_pos hcond
              rw [hsome]
              split_ifs with hres
              · exfalso
                apply hkj
                exact (congrArg (fun p : NecklacePath c => p.1) (Option.some.inj hres)).symm
              · rfl
            · have hnone : semigroupMul (some ⟨j - (d' : ZMod n), ⟨d', hd'_lt⟩⟩) (some ⟨m, e⟩) = none := by
                dsimp only [semigroupMul]
                exact dif_neg hcond
              rw [hnone]
              simp
        · intro q _ hq
          refine Finset.sum_eq_zero fun r _ => ?_
          simp [basisElem, hq]
        · intro hm
          exact absurd (Finset.mem_univ _) hm
      have hfx : f (algMul x y) = y ⟨j, d⟩ := by
        change (∑ k : ZMod n, algMul x y ⟨k, ⟨L - 1, by rw [hkup]; omega⟩⟩) = y ⟨j, d⟩
        simp_rw [hxy]
        rw [Finset.sum_eq_single (j - (d' : ZMod n))]
        · simp
        · intro k _ hk
          simp [hk]
        · intro hm
          exact absurd (Finset.mem_univ _) hm
      rw [hfx]
      exact hjd

end OMA.P_mo_369835

theorem OMA.solution : type_of% @OMA.S_mo_369835.main := by
  intro K _ n _ hn c
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨OMA.P_mo_369835.semigroupMul_assoc c, ?_, OMA.P_mo_369835.card_necklaceSemigroup c⟩
    intro x
    exact ⟨OMA.P_mo_369835.semigroupMul_none_left x, OMA.P_mo_369835.semigroupMul_none_right x⟩
  · letI := OMA.P_mo_369835.mkRingAlgWrap K c
    letI := OMA.P_mo_369835.mkAlgebraAlgWrap K c
    let e : OMA.P_mo_369835.AlgWrap K c ≃ₗ[K] NecklaceAlg K c :=
      { toFun := OMA.P_mo_369835.AlgWrap.toFun
        invFun := OMA.P_mo_369835.AlgWrap.mk
        left_inv := fun ⟨_⟩ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => by
          rw [RingHom.id_apply, Algebra.smul_def]
          have hmul : ∀ a b : OMA.P_mo_369835.AlgWrap K c, (a * b).toFun = algMul a.toFun b.toFun :=
            fun _ _ => rfl
          have halg : ∀ s : K, (algebraMap K (OMA.P_mo_369835.AlgWrap K c) s).toFun =
              s • ∑ i : ZMod n, idem (K := K) (c := c) i := fun _ => rfl
          rw [hmul, halg, OMA.P_mo_369835.algMul_smul_left, OMA.P_mo_369835.algMul_one_left] }
    refine ⟨OMA.P_mo_369835.AlgWrap K c, inferInstance, inferInstance, e, ?_, rfl, ?_, ?_, ?_⟩
    · intro x y
      rfl
    · exact OMA.P_mo_369835.algMul_idem_idem
    · exact OMA.P_mo_369835.algMul_idem_left_iff
    · intro hc u hu_pow hu_prim hn_ne
      exact OMA.P_mo_369835.taft_part hn c hc u hu_pow hu_prim hn_ne
  · exact OMA.P_mo_369835.uniserial_part hn c
  · exact OMA.P_mo_369835.frobenius_part hn c
