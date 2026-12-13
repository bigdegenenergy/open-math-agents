import OMAStatements.S_mo_446642
import Mathlib

open OMA.S_mo_446642
open scoped BigOperators

namespace OMA.P_mo_446642

def gate (b : Bool) (x : ℤ) : ℤ :=
  if b then (if x < 0 then -1 else 0) else (if 0 ≤ x then 1 else 0)

def delta (x : ℤ) : ℤ := if x = 0 then 1 else 0

lemma gate_diff (b : Bool) (x : ℤ) : gate b x - gate b (x - 1) = delta x := by
  cases b <;> simp [gate, delta] <;> split_ifs <;> omega

def cone {ι : Type*} (l : List ι) (σ : ι → Bool) (v : ι → ℤ) : ℤ :=
  (l.map fun j => gate (σ j) (v j)).prod

def fits (b : Bool) (x : ℤ) : Prop := if b then x < 0 else 0 ≤ x

lemma cone_value {ι : Type*} (l : List ι) (σ : ι → Bool) (v : ι → ℤ) :
    letI := Classical.propDecidable
    cone l σ v =
      if ∀ j ∈ l, fits (σ j) (v j)
      then (-1 : ℤ) ^ l.countP σ else 0 := by
  classical
  induction l with
  | nil => simp [cone]
  | cons j l ih =>
    rw [show cone (j :: l) σ v = gate (σ j) (v j) * cone l σ v from rfl, ih]
    cases h : σ j
    · have hf : fits false (v j) ↔ 0 ≤ v j := Iff.rfl
      by_cases hx : 0 ≤ v j <;> by_cases ht : ∀ i ∈ l, fits (σ i) (v i) <;>
        simp [gate, h, List.countP_cons, List.forall_mem_cons, hf, hx, ht]
    · have hf : fits true (v j) ↔ v j < 0 := Iff.rfl
      by_cases hx : v j < 0 <;> by_cases ht : ∀ i ∈ l, fits (σ i) (v i) <;>
        simp [gate, h, List.countP_cons, List.forall_mem_cons, pow_succ, hf, hx, ht]

def diff {S : Type*} (T : S → S) (F : S → ℤ) : S → ℤ :=
  fun x => F x - F (T x)

lemma cancel {ι S : Type*} (T : ι → S → S) (v : S → ι → ℤ)
    (σ : ι → Bool) (self : ∀ j x, v (T j x) j = v x j - 1)
    (other : ∀ j k, k ≠ j → ∀ x, v (T j x) k = v x k)
    (l : List ι) (hl : l.Nodup) (W : S → ℤ)
    (hW : ∀ j ∈ l, ∀ x, W (T j x) = W x) :
    letI := Classical.propDecidable
    l.foldl (fun F j => diff (T j) F) (fun x => W x * cone l σ (v x)) =
      fun x => W x * (if ∀ j ∈ l, v x j = 0 then 1 else 0) := by
  classical
  induction l generalizing W with
  | nil => simp [cone]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    simp only [List.foldl_cons]
    have hc (x : S) : cone l σ (v (T j x)) = cone l σ (v x) := by
      unfold cone
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [other j k (fun e => hj (e ▸ hk))]
    have hs : diff (T j) (fun x => W x * cone (j :: l) σ (v x)) =
        fun x => (W x * delta (v x j)) * cone l σ (v x) := by
      funext x
      change W x * (gate (σ j) (v x j) * cone l σ (v x)) -
        W (T j x) * (gate (σ j) (v (T j x) j) * cone l σ (v (T j x))) = _
      rw [hW j (by simp), self, hc, ← gate_diff (σ j) (v x j)]
      ring
    rw [hs, ih hl _ (fun k hk x => by
      rw [hW k (by simp [hk]), other k j (fun e => hj (e ▸ hk))])]
    funext x
    by_cases h₁ : v x j = 0 <;> by_cases h₂ : ∀ k ∈ l, v x k = 0 <;>
      simp [delta, List.forall_mem_cons, h₁, h₂]

lemma sum_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a α : ι → ℤ) (j : ι) :
    (∑ k, a k * Function.update α j (α j - 1) k) = (∑ k, a k * α k) - a j := by
  have hsame : (∑ k ∈ Finset.univ.erase j, a k * Function.update α j (α j - 1) k) =
      ∑ k ∈ Finset.univ.erase j, a k * α k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  calc
    _ = (∑ k ∈ Finset.univ.erase j, a k * Function.update α j (α j - 1) k) +
        a j * Function.update α j (α j - 1) j :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
    _ = _ := by
      rw [hsame, Function.update_self, ← Finset.sum_erase_add _ (fun k => a k * α k) (Finset.mem_univ j)]
      ring

def xShift {s t : ℕ} (a : Fin s → ℕ) (i : Fin s)
    (x : ℤ × (Fin s → ℤ) × (Fin t → ℤ)) :=
  (x.1 - (a i : ℤ), Function.update x.2.1 i (x.2.1 i - 1), x.2.2)

def yShift {s t : ℕ} (b : Fin t → ℕ) (j : Fin t)
    (x : ℤ × (Fin s → ℤ) × (Fin t → ℤ)) :=
  (x.1 + (b j : ℤ), x.2.1, Function.update x.2.2 j (x.2.2 j - 1))

lemma fold_curry {ι S X Y : Type*} (T : ι → S × X × Y → S × X × Y)
    (l : List ι) (F : S × X × Y → ℤ) :
    l.foldl (fun (G : S → X → Y → ℤ) j n x y =>
      G n x y - G (T j (n, x, y)).1 (T j (n, x, y)).2.1 (T j (n, x, y)).2.2)
        (fun n x y => F (n, x, y)) =
      fun n x y => (l.foldl (fun G j => diff (T j) G) F) (n, x, y) := by
  induction l generalizing F with
  | nil => rfl
  | cons j l ih => exact ih (diff (T j) F)

lemma inv_two {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (p q : Bool) :
    mulDenom a b (fun n α β =>
      (if n = linForm a b α β - c then 1 else 0) *
      cone (List.finRange s) (fun _ => p) α * cone (List.finRange t) (fun _ => q) β) =
    monomialZ (-c) := by
  classical
  let S := ℤ × (Fin s → ℤ) × (Fin t → ℤ)
  let C : S → ℤ := fun x => if x.1 = linForm a b x.2.1 x.2.2 - c then 1 else 0
  let X : S → ℤ := fun x => cone (List.finRange s) (fun _ => p) x.2.1
  let Y : S → ℤ := fun x => cone (List.finRange t) (fun _ => q) x.2.2
  let D : S → ℤ := fun x => if ∀ i, x.2.1 i = 0 then 1 else 0
  have hx (i : Fin s) (x : S) : C (xShift a i x) = C x := by
    simp only [C, xShift, linForm, sum_shift]
    congr 1
    apply propext
    omega
  have hy (j : Fin t) (x : S) : C (yShift b j x) = C x := by
    simp only [C, yShift, linForm, sum_shift]
    congr 1
    apply propext
    omega
  have hX := cancel (xShift (t := t) a) (fun x => x.2.1) (fun _ => p)
    (fun j x => Function.update_self j _ _) (fun j k h x => Function.update_of_ne h _ _)
    (List.finRange s) (List.nodup_finRange s) (fun x => C x * Y x)
    (fun i _ x => by rw [hx]; rfl)
  have hY := cancel (yShift (s := s) b) (fun x => x.2.2) (fun _ => q)
    (fun j x => Function.update_self j _ _) (fun j k h x => Function.update_of_ne h _ _)
    (List.finRange t) (List.nodup_finRange t) (fun x => C x * D x)
    (fun j _ x => by rw [hy]; rfl)
  change mulDenom a b (fun n α β => C (n, α, β) * X (n, α, β) * Y (n, α, β)) = _
  have hstart : (fun n α β => C (n, α, β) * X (n, α, β) * Y (n, α, β)) =
      fun n α β => (C (n, α, β) * Y (n, α, β)) * X (n, α, β) := by
    funext n α β
    exact mul_right_comm ..
  rw [hstart]
  simp only [mulDenom]
  erw [fold_curry (xShift a) (List.finRange s) (fun x => C x * Y x * X x)]
  erw [hX]
  simp only [List.mem_finRange, forall_const]
  have hmid : (fun n α β => C (n, α, β) * Y (n, α, β) *
      (if ∀ i, α i = 0 then 1 else 0)) =
      fun n α β => (C (n, α, β) * D (n, α, β)) * Y (n, α, β) := by
    funext n α β
    exact mul_right_comm ..
  rw [hmid]
  erw [fold_curry (yShift b) (List.finRange t) (fun x => C x * D x * Y x)]
  erw [hY]
  funext n α β
  simp only [List.mem_finRange, forall_const, C, D, monomialZ]
  by_cases hα : ∀ i, α i = 0 <;> by_cases hβ : ∀ j, β j = 0
  all_goals simp [hα, hβ, linForm, *]

lemma cone_fin {n : ℕ} (v : Fin n → ℤ) (σ : Fin n → Bool) :
    cone (List.finRange n) σ v =
      if ∀ j, if σ j then v j < 0 else 0 ≤ v j
      then (-1 : ℤ) ^ (List.finRange n).countP σ else 0 := by
  classical
  simpa only [List.mem_finRange, forall_const, fits] using cone_value (List.finRange n) σ v

lemma cone_pos {n : ℕ} (v : Fin n → ℤ) :
    cone (List.finRange n) (fun _ => false) v = if ∀ j, 0 ≤ v j then 1 else 0 := by
  rw [cone_fin]
  simp [List.countP_eq_length_filter]

lemma cone_neg {n : ℕ} (v : Fin n → ℤ) :
    cone (List.finRange n) (fun _ => true) v =
      if ∀ j, v j < 0 then (-1 : ℤ) ^ n else 0 := by
  rw [cone_fin]
  simp [List.countP_eq_length_filter]

lemma inv_ann {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    mulDenom a b (seriesAnn a b c) = monomialZ (-c) := by
  refine (congrArg (mulDenom a b) ?_).trans (inv_two a b c false false)
  funext n α β
  simp only [seriesAnn, cone_pos]
  split_ifs <;> simp_all

lemma inv_zero {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    mulDenom a b (seriesZero a b c) = monomialZ (-c) := by
  refine (congrArg (mulDenom a b) ?_).trans (inv_two a b c false true)
  funext n α β
  simp only [seriesZero, cone_pos, cone_neg]
  split_ifs <;> simp_all

lemma inv_infty {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    mulDenom a b (seriesInfty a b c) = monomialZ (-c) := by
  refine (congrArg (mulDenom a b) ?_).trans (inv_two a b c true false)
  funext n α β
  simp only [seriesInfty, cone_pos, cone_neg]
  split_ifs <;> simp_all

def multiShift {k n : ℕ} (A : Fin k → Fin n → ℤ) (j : Fin n)
    (x : (Fin k → ℤ) × (Fin n → ℤ)) :=
  (fun r => x.1 r - A r j, Function.update x.2 j (x.2 j - 1))

lemma fold_curry_pair {ι X Y : Type*} (T : ι → X × Y → X × Y)
    (l : List ι) (F : X × Y → ℤ) :
    l.foldl (fun (G : X → Y → ℤ) j x y =>
      G x y - G (T j (x, y)).1 (T j (x, y)).2) (fun x y => F (x, y)) =
      fun x y => (l.foldl (fun G j => diff (T j) G) F) (x, y) := by
  induction l generalizing F with
  | nil => rfl
  | cons j l ih => exact ih (diff (T j) F)

lemma inv_multi {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ) (σ : Fin n → Bool) :
    mulDenomMulti A (seriesMulti A c σ) = monomialZMulti (fun r => -c r) := by
  classical
  let C : (Fin k → ℤ) × (Fin n → ℤ) → ℤ :=
    fun x => if ∀ r, x.1 r = linFormMulti A x.2 r - c r then 1 else 0
  have hC (j : Fin n) (x) : C (multiShift A j x) = C x := by
    simp only [C, multiShift, linFormMulti, sum_shift]
    congr 1
    apply propext
    apply forall_congr'
    intro r
    omega
  have hinit : seriesMulti A c σ =
      fun m α => C (m, α) * cone (List.finRange n) σ α := by
    funext m α
    simp only [C, seriesMulti, cone_fin]
    split_ifs <;> simp_all
  erw [hinit, mulDenomMulti,
    fold_curry_pair (multiShift A) (List.finRange n) (fun x => C x * cone (List.finRange n) σ x.2),
    cancel (multiShift A) Prod.snd σ
      (fun j x => Function.update_self j _ _) (fun j i h x => Function.update_of_ne h _ _)
      (List.finRange n) (List.nodup_finRange n) C (fun j _ x => hC j x)]
  funext m α
  simp only [List.mem_finRange, forall_const, C, monomialZMulti]
  by_cases h : ∀ j, α j = 0 <;> simp [h, linFormMulti]


def bounded {S : Type*} (deg : S → ℤ) (F : S → ℤ) : Prop :=
  ∃ N : ℤ, ∀ x, deg x < N → F x = 0

lemma bounded_diff {S : Type*} {deg : S → ℤ} {T : S → S} {d : ℤ}
    (hd : ∀ x, deg (T x) = deg x - d) {F : S → ℤ} (hF : bounded deg F) :
    bounded deg (diff T F) := by
  obtain ⟨N, hN⟩ := hF
  refine ⟨min N (N + d), fun x hx => ?_⟩
  have h₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have h₂ := lt_of_lt_of_le hx (min_le_right _ _)
  rw [diff, hN x h₁, hN (T x) (by rw [hd]; omega), sub_self]

lemma diff_inj {S : Type*} {deg : S → ℤ} {T : S → S} {d : ℤ}
    (hd : ∀ x, deg (T x) = deg x - d) (hT : Function.Surjective T) (hn : d ≠ 0)
    {F G : S → ℤ} (hF : bounded deg F) (hG : bounded deg G)
    (h : diff T F = diff T G) : F = G := by
  obtain ⟨N, hN⟩ := hF
  obtain ⟨M, hM⟩ := hG
  let B := min N M
  have below : ∀ x, deg x < B → F x = G x := fun x hx => by
    rw [hN x (lt_of_lt_of_le hx (min_le_left _ _)),
      hM x (lt_of_lt_of_le hx (min_le_right _ _))]
  have step (x : S) : F x = G x ↔ F (T x) = G (T x) := by
    have e := congrFun h x
    change F x - F (T x) = G x - G (T x) at e
    omega
  have aux (k : ℕ) : ∀ x, (deg x - B + 1).toNat = k → F x = G x := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx
      by_cases hb : deg x < B
      · exact below x hb
      by_cases hp : 0 < d
      · apply (step x).mpr
        apply ih _ _ _ rfl
        have e := hd x
        omega
      · obtain ⟨y, hy⟩ := hT x
        have e := hd y
        rw [hy] at e
        rw [← hy]
        apply (step y).mp
        apply ih _ _ _ rfl
        omega
  funext x
  exact aux _ x rfl

lemma fold_inj {ι S : Type*} {deg : S → ℤ} (T : ι → S → S) (d : ι → ℤ)
    (hd : ∀ j x, deg (T j x) = deg x - d j)
    (hT : ∀ j, Function.Surjective (T j)) (hn : ∀ j, d j ≠ 0)
    (l : List ι) {F G : S → ℤ} (hF : bounded deg F) (hG : bounded deg G)
    (h : l.foldl (fun F j => diff (T j) F) F = l.foldl (fun F j => diff (T j) F) G) :
    F = G := by
  induction l generalizing F G with
  | nil => exact h
  | cons j l ih =>
    exact diff_inj (hd j) (hT j) (hn j) hF hG
      (ih (bounded_diff (hd j) hF) (bounded_diff (hd j) hG) h)

lemma xSurj {s t : ℕ} (a : Fin s → ℕ) (i : Fin s) :
    Function.Surjective (xShift (t := t) a i) := by
  rintro ⟨n, α, β⟩
  refine ⟨(n + (a i : ℤ), Function.update α i (α i + 1), β), ?_⟩
  simp [xShift, Function.update_comm]

lemma ySurj {s t : ℕ} (b : Fin t → ℕ) (j : Fin t) :
    Function.Surjective (yShift (s := s) b j) := by
  rintro ⟨n, α, β⟩
  refine ⟨(n - (b j : ℤ), α, Function.update β j (β j + 1)), ?_⟩
  simp [yShift]

lemma bounded_fold {ι S : Type*} {deg : S → ℤ} (T : ι → S → S) (d : ι → ℤ)
    (hd : ∀ j x, deg (T j x) = deg x - d j) (l : List ι)
    {F : S → ℤ} (hF : bounded deg F) :
    bounded deg (l.foldl (fun F j => diff (T j) F) F) := by
  induction l generalizing F with
  | nil => exact hF
  | cons j l ih => exact ih (bounded_diff (hd j) hF)

lemma denom_curry {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (F : ℤ × (Fin s → ℤ) × (Fin t → ℤ) → ℤ) :
    mulDenom a b (fun n α β => F (n, α, β)) = fun n α β =>
      ((List.finRange t).foldl (fun G j => diff (yShift b j) G)
        ((List.finRange s).foldl (fun G i => diff (xShift a i) G) F)) (n, α, β) := by
  erw [mulDenom, fold_curry (xShift a) (List.finRange s) F,
    fold_curry (yShift b) (List.finRange t)
      ((List.finRange s).foldl (fun G i => diff (xShift a i) G) F)]

lemma denom_inj {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (e : ℤ) (he : e ≠ 0)
    (F G : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ)
    (hF : ∃ N : ℤ, ∀ n, e * n < N → ∀ α β, F n α β = 0)
    (hG : ∃ N : ℤ, ∀ n, e * n < N → ∀ α β, G n α β = 0)
    (h : mulDenom a b F = mulDenom a b G) : F = G := by
  let S := ℤ × (Fin s → ℤ) × (Fin t → ℤ)
  let deg : S → ℤ := fun x => e * x.1
  let f : S → ℤ := fun x => F x.1 x.2.1 x.2.2
  let g : S → ℤ := fun x => G x.1 x.2.1 x.2.2
  have hdf : bounded deg f := ⟨hF.choose, fun x hx => hF.choose_spec x.1 hx _ _⟩
  have hdg : bounded deg g := ⟨hG.choose, fun x hx => hG.choose_spec x.1 hx _ _⟩
  have hx (i : Fin s) (x : S) : deg (xShift a i x) = deg x - e * (a i : ℤ) := by
    simp [deg, xShift, mul_sub]
  have hy (j : Fin t) (x : S) : deg (yShift b j x) = deg x - (-(e * (b j : ℤ))) := by
    simp [deg, yShift, mul_add]
  change mulDenom a b (fun n α β => f (n, α, β)) =
    mulDenom a b (fun n α β => g (n, α, β)) at h
  simp only [denom_curry] at h
  have efg := fold_inj (xShift a) _ hx (xSurj a)
    (fun i => mul_ne_zero he (by exact_mod_cast (ha i).ne')) (List.finRange s) hdf hdg
    (fold_inj (yShift b) _ hy (ySurj b)
      (fun j => neg_ne_zero.mpr (mul_ne_zero he (by exact_mod_cast (hb j).ne')))
      (List.finRange t) (bounded_fold (xShift a) _ hx _ hdf) (bounded_fold (xShift a) _ hx _ hdg)
      (by funext ⟨n, α, β⟩; exact congrFun (congrFun (congrFun h n) α) β))
  funext n α β
  exact congrFun efg (n, α, β)

lemma lower_grade {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    {α : Fin s → ℤ} {β : Fin t → ℤ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, β j < 0) :
    (∑ j, (b j : ℤ)) ≤ linForm a b α β := by
  have h₁ : 0 ≤ ∑ i, (a i : ℤ) * α i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (hα i)
  have h₂ : (∑ j, (b j : ℤ) * β j) ≤ ∑ j, -(b j : ℤ) := by
    apply Finset.sum_le_sum
    intro j _
    simpa using mul_le_mul_of_nonneg_left (show β j ≤ -1 by have := hβ j; omega)
      (Int.natCast_nonneg (b j))
  rw [Finset.sum_neg_distrib] at h₂
  unfold linForm
  omega

lemma upper_grade {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    {α : Fin s → ℤ} {β : Fin t → ℤ} (hα : ∀ i, α i < 0) (hβ : ∀ j, 0 ≤ β j) :
    linForm a b α β ≤ -(∑ i, (a i : ℤ)) := by
  have h₁ : linForm b a β α = - linForm a b α β := by unfold linForm; ring
  have h₂ := lower_grade b a hβ hα
  omega

lemma zero_bound {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c n : ℤ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) (h : n < (∑ j, (b j : ℤ)) - c) :
    seriesZero a b c n α β = 0 := by
  unfold seriesZero
  split_ifs with hh <;> try rfl
  have := lower_grade a b hh.2.1 hh.2.2
  omega

lemma infty_bound {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c n : ℤ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) (h : -(∑ i, (a i : ℤ)) - c < n) :
    seriesInfty a b c n α β = 0 := by
  unfold seriesInfty
  split_ifs with hh <;> try rfl
  have := upper_grade a b hh.2.1 hh.2.2
  omega

lemma residue {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (hs : 0 < s) :
      (∀ α β, seriesAnn a b c 0 α β = hilbMc a b c α β) ∧
      (∀ α β, resZero (seriesZero a b c) α β = (-1 : ℤ) ^ t * hilbHt a b c α β) ∧
      (∀ α β, resInfty (seriesInfty a b c) α β = (-1 : ℤ) ^ (s - 1) * hilbHs a b c α β) := by
  have hz (z : ℤ) : 0 = z - c ↔ z = c := by omega
  have hp : -((-1 : ℤ) ^ s) = (-1 : ℤ) ^ (s - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    simp [pow_succ]
  refine ⟨fun α β => ?_, fun α β => ?_, fun α β => ?_⟩
  · simp [seriesAnn, hilbMc, hz]
  · simp only [resZero, seriesZero, hilbHt, hz]
    split_ifs <;> simp
  · simp only [resInfty, seriesInfty, hilbHs, hz]
    split_ifs <;> simp [hp]

end OMA.P_mo_446642

open OMA.P_mo_446642

theorem OMA.solution : type_of% @OMA.S_mo_446642.main := by
  refine ⟨fun a b c => ⟨inv_ann a b c, inv_zero a b c, inv_infty a b c⟩, ?_, ?_, ?_⟩
  · intro s t a b c ha hb
    refine ⟨zero_bound a b c, ?_, infty_bound a b c, ?_⟩
    · intro F hF h
      apply denom_inj a b ha hb 1 (by decide) F _ _ _ (h.trans (inv_zero a b c).symm)
      · simpa using hF
      · exact ⟨_, fun n hn α β => zero_bound a b c n α β (by simpa using hn)⟩
    · intro F hF h
      apply denom_inj a b ha hb (-1) (by decide) F _ _ _ (h.trans (inv_infty a b c).symm)
      · obtain ⟨N, hN⟩ := hF
        exact ⟨-N, fun n hn => hN n (by simpa using hn)⟩
      · refine ⟨- (-(∑ i, (a i : ℤ)) - c), fun n hn α β => infty_bound a b c n α β ?_⟩
        simp only [neg_one_mul] at hn
        omega
  · intro s t a b c hs
    obtain ⟨hA, hZ, hI⟩ := residue a b c hs
    have nz₁ : (-1 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by decide)
    have nz₂ : (-1 : ℤ) ^ (s - 1) ≠ 0 := pow_ne_zero _ (by decide)
    refine ⟨hA, hZ, hI, ?_, ?_, ?_⟩
    · intro h α β
      have h0 : resZero (seriesZero a b c) α β = 0 := zero_bound a b c 0 α β (by omega)
      exact ⟨h0, (mul_eq_zero.mp ((hZ α β).symm.trans h0)).resolve_left nz₁⟩
    · intro h α β
      have h0 : resInfty (seriesInfty a b c) α β = 0 := by
        rw [resInfty, infty_bound a b c 0 α β (by omega), neg_zero]
      exact ⟨h0, (mul_eq_zero.mp ((hI α β).symm.trans h0)).resolve_left nz₂⟩
    · simp only [hZ, hI, mul_eq_zero, nz₁, nz₂, false_or]
  · intro k n A c σ
    refine ⟨inv_multi A c σ, fun α => ?_⟩
    have hz (z d : ℤ) : 0 = z - d ↔ z = d := by omega
    simp only [seriesMulti, hilbConeMulti, hz]
    split_ifs <;> simp
