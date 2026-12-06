import OMAStatements.S_mo_293654

open OMA.S_mo_293654
open scoped BigOperators

namespace OMA.P_mo_293654

/-- A functional on lists is additive in each argument position. -/
def IsSlotAdditive {A : Type*} [Ring A] (h : List A → ℂ) : Prop :=
  (∀ pre x y suf, h (pre ++ (x + y) :: suf) = h (pre ++ x :: suf) + h (pre ++ y :: suf)) ∧
  (∀ pre x suf, h (pre ++ (-x) :: suf) = - h (pre ++ x :: suf))

lemma isSlotAdditive_neg_add {A : Type*} [Ring A] {h : List A → ℂ} (hh : IsSlotAdditive h)
    (pre : List A) (x y : A) (suf : List A) :
    h (pre ++ (-(x + y)) :: suf) = - h (pre ++ x :: suf) - h (pre ++ y :: suf) := by
  rw [hh.2, hh.1]
  ring

lemma eval_isSlotAdditive {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ}
    (φ : MultilinearMap ℂ (fun _ : Fin k => A) ℂ) :
    IsSlotAdditive (eval φ) := by
  constructor
  · intro pre x y suf
    unfold eval
    by_cases hlen : pre.length + 1 + suf.length = k
    · have h1 : (pre ++ (x + y) :: suf).length = k := by simp; omega
      have h2 : (pre ++ x :: suf).length = k := by simp; omega
      have h3 : (pre ++ y :: suf).length = k := by simp; omega
      rw [dif_pos h1, dif_pos h2, dif_pos h3]
      let idx : Fin k := ⟨pre.length, by omega⟩
      let v : Fin k → A := fun i => (pre ++ x :: suf)[i.val]'(by omega)
      have hv_xy : (fun i : Fin k => (pre ++ (x + y) :: suf)[i.val]'(by omega)) =
          Function.update v idx (x + y) := by
        ext i
        by_cases hi : i = idx
        · subst hi
          simp [idx]
        · have hne : i.val ≠ pre.length := fun h => hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          dsimp [v]
          by_cases hlt : i.val < pre.length
          · simp [List.getElem_append_left hlt]
          · have hge : pre.length ≤ i.val := by omega
            set m := i.val - pre.length - 1
            have hpos : i.val - pre.length = m + 1 := by omega
            simp only [List.getElem_append_right hge, hpos, List.getElem_cons_succ]
      have hv_x : (fun i : Fin k => (pre ++ x :: suf)[i.val]'(by omega)) =
          Function.update v idx x := by
        ext i
        by_cases hi : i = idx
        · subst hi
          simp [idx]
        · rw [Function.update_of_ne hi]
      have hv_y : (fun i : Fin k => (pre ++ y :: suf)[i.val]'(by omega)) =
          Function.update v idx y := by
        ext i
        by_cases hi : i = idx
        · subst hi
          simp [idx]
        · have hne : i.val ≠ pre.length := fun h => hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          dsimp [v]
          by_cases hlt : i.val < pre.length
          · simp [List.getElem_append_left hlt]
          · have hge : pre.length ≤ i.val := by omega
            set m := i.val - pre.length - 1
            have hpos : i.val - pre.length = m + 1 := by omega
            simp only [List.getElem_append_right hge, hpos, List.getElem_cons_succ]
      rw [hv_xy, hv_x, hv_y, φ.map_update_add]
    · have h1 : (pre ++ (x + y) :: suf).length ≠ k := by simp; omega
      have h2 : (pre ++ x :: suf).length ≠ k := by simp; omega
      have h3 : (pre ++ y :: suf).length ≠ k := by simp; omega
      rw [dif_neg h1, dif_neg h2, dif_neg h3, add_zero]
  · intro pre x suf
    unfold eval
    by_cases hlen : pre.length + 1 + suf.length = k
    · have h1 : (pre ++ (-x) :: suf).length = k := by simp; omega
      have h2 : (pre ++ x :: suf).length = k := by simp; omega
      rw [dif_pos h1, dif_pos h2]
      let idx : Fin k := ⟨pre.length, by omega⟩
      let v : Fin k → A := fun i => (pre ++ x :: suf)[i.val]'(by omega)
      have hv_neg : (fun i : Fin k => (pre ++ (-x) :: suf)[i.val]'(by omega)) =
          Function.update v idx (-x) := by
        ext i
        by_cases hi : i = idx
        · subst hi
          simp [idx]
        · have hne : i.val ≠ pre.length := fun h => hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          dsimp [v]
          by_cases hlt : i.val < pre.length
          · simp [List.getElem_append_left hlt]
          · have hge : pre.length ≤ i.val := by omega
            set m := i.val - pre.length - 1
            have hpos : i.val - pre.length = m + 1 := by omega
            simp only [List.getElem_append_right hge, hpos, List.getElem_cons_succ]
      have hv_x : (fun i : Fin k => (pre ++ x :: suf)[i.val]'(by omega)) =
          Function.update v idx x := by
        ext i
        by_cases hi : i = idx
        · subst hi
          simp [idx]
        · rw [Function.update_of_ne hi]
      rw [hv_neg, hv_x, φ.map_update_neg]
    · have h1 : (pre ++ (-x) :: suf).length ≠ k := by simp; omega
      have h2 : (pre ++ x :: suf).length ≠ k := by simp; omega
      rw [dif_neg h1, dif_neg h2, neg_zero]

lemma bPrimeAux_pre_add {A : Type*} [Ring A] {f : List A → ℂ} (hf : IsSlotAdditive f)
    (l : List A) :
    ∀ pre₁ x y pre₂,
      bPrimeAux f (pre₁ ++ (x + y) :: pre₂) l =
        bPrimeAux f (pre₁ ++ x :: pre₂) l + bPrimeAux f (pre₁ ++ y :: pre₂) l := by
  induction l with
  | nil => intros; simp [bPrimeAux]
  | cons a tail ih =>
    cases tail with
    | nil => intros; simp [bPrimeAux]
    | cons b rest =>
      intro pre₁ x y pre₂
      simp only [bPrimeAux, List.append_assoc, List.cons_append]
      rw [hf.1, ih]
      ring

lemma bPrimeAux_pre_neg {A : Type*} [Ring A] {f : List A → ℂ} (hf : IsSlotAdditive f)
    (l : List A) :
    ∀ pre₁ x pre₂,
      bPrimeAux f (pre₁ ++ (-x) :: pre₂) l = - bPrimeAux f (pre₁ ++ x :: pre₂) l := by
  induction l with
  | nil => intros; simp [bPrimeAux]
  | cons a tail ih =>
    cases tail with
    | nil => intros; simp [bPrimeAux]
    | cons b rest =>
      intro pre₁ x pre₂
      simp only [bPrimeAux, List.append_assoc, List.cons_append]
      rw [hf.2, ih]
      ring

lemma bPrimeAux_tail_add {A : Type*} [Ring A] {f : List A → ℂ} (hf : IsSlotAdditive f) :
    ∀ pre₁ pre x y suf,
      bPrimeAux f pre (pre₁ ++ (x + y) :: suf) =
        bPrimeAux f pre (pre₁ ++ x :: suf) + bPrimeAux f pre (pre₁ ++ y :: suf) := by
  intro pre₁
  induction pre₁ with
  | nil =>
    intro pre x y suf
    cases suf with
    | nil => simp [bPrimeAux]
    | cons b rest =>
      simp only [List.nil_append, bPrimeAux, add_mul]
      rw [hf.1]
      have hrec := bPrimeAux_pre_add hf (b :: rest) pre x y []
      rw [hrec]
      ring
  | cons a t ih =>
    intro pre x y suf
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, bPrimeAux, mul_add]
      rw [hf.1]
      have hrec := ih (pre ++ [a]) x y suf
      simp only [List.nil_append] at hrec
      rw [hrec]
      ring
    | cons b rest =>
      simp only [List.cons_append, bPrimeAux]
      have h1 : pre ++ (a * b) :: (rest ++ (x + y) :: suf) =
          (pre ++ (a * b) :: rest) ++ (x + y) :: suf := by simp
      have h2 : pre ++ (a * b) :: (rest ++ x :: suf) =
          (pre ++ (a * b) :: rest) ++ x :: suf := by simp
      have h3 : pre ++ (a * b) :: (rest ++ y :: suf) =
          (pre ++ (a * b) :: rest) ++ y :: suf := by simp
      rw [h1, h2, h3, hf.1]
      have hrec := ih (pre ++ [a]) x y suf
      simp only [List.cons_append] at hrec
      rw [hrec]
      ring

lemma bPrimeAux_tail_neg {A : Type*} [Ring A] {f : List A → ℂ} (hf : IsSlotAdditive f) :
    ∀ pre₁ pre x suf,
      bPrimeAux f pre (pre₁ ++ (-x) :: suf) = - bPrimeAux f pre (pre₁ ++ x :: suf) := by
  intro pre₁
  induction pre₁ with
  | nil =>
    intro pre x suf
    cases suf with
    | nil => simp [bPrimeAux]
    | cons b rest =>
      simp only [List.nil_append, bPrimeAux, neg_mul]
      rw [hf.2]
      have hrec := bPrimeAux_pre_neg hf (b :: rest) pre x []
      rw [hrec]
      ring
  | cons a t ih =>
    intro pre x suf
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, bPrimeAux, mul_neg]
      rw [hf.2]
      have hrec := ih (pre ++ [a]) x suf
      simp only [List.nil_append] at hrec
      rw [hrec]
      ring
    | cons b rest =>
      simp only [List.cons_append, bPrimeAux]
      have h1 : pre ++ (a * b) :: (rest ++ (-x) :: suf) =
          (pre ++ (a * b) :: rest) ++ (-x) :: suf := by simp
      have h2 : pre ++ (a * b) :: (rest ++ x :: suf) =
          (pre ++ (a * b) :: rest) ++ x :: suf := by simp
      rw [h1, h2, hf.2]
      have hrec := ih (pre ++ [a]) x suf
      simp only [List.cons_append] at hrec
      rw [hrec]
      ring

lemma bPrime_isSlotAdditive {A : Type*} [Ring A] {f : List A → ℂ} (hf : IsSlotAdditive f) :
    IsSlotAdditive (bPrime f) :=
  ⟨fun pre x y suf => bPrimeAux_tail_add hf pre [] x y suf,
   fun pre x suf => bPrimeAux_tail_neg hf pre [] x suf⟩

@[simp] lemma rotateRight_length {A : Type*} (l : List A) (i : ℕ) :
    (rotateRight l i).length = l.length := by
  simp [rotateRight]

@[simp] lemma rotateRight_zero {A : Type*} (l : List A) :
    rotateRight l 0 = l := by
  simp [rotateRight]

lemma rotateRight_rotateRight {A : Type*} (l : List A) (i j : ℕ) :
    rotateRight (rotateRight l i) j = rotateRight l (i + j) := by
  simp [rotateRight, List.rotate_rotate]

@[simp] lemma rotateRight_self_length {A : Type*} (l : List A) :
    rotateRight l l.length = l := by
  unfold rotateRight
  have h : l.length = l.reverse.length := by simp
  rw [h, List.rotate_length, List.reverse_reverse]

lemma rotateRight_append {A : Type*} (x y : List A) :
    rotateRight (x ++ y) y.length = y ++ x := by
  unfold rotateRight
  rw [List.reverse_append]
  have hlen : y.length = y.reverse.length := by simp
  rw [hlen, List.rotate_append_length_eq, List.reverse_append, List.reverse_reverse,
      List.reverse_reverse]

lemma rotateRight_one_cons_eq {A : Type*} (l : List A) (a : A) :
    rotateRight (l ++ [a]) 1 = a :: l := by
  simpa using rotateRight_append l [a]

lemma rotateRight_mod {A : Type*} (l : List A) (i : ℕ) :
    rotateRight l i = rotateRight l (i % l.length) := by
  unfold rotateRight
  rw [← List.rotate_mod, List.length_reverse]

lemma rotateRight_split {A : Type*} (l : List A) (i : ℕ) (hi : i ≤ l.length) :
    rotateRight l i = l.drop (l.length - i) ++ l.take (l.length - i) := by
  have hlen : (l.drop (l.length - i)).length = i := by simp; omega
  have h1 := rotateRight_append (l.take (l.length - i)) (l.drop (l.length - i))
  rwa [List.take_append_drop, hlen] at h1

lemma rotateRight_insert_eq {A : Type*} (pre : List A) (suf : List A) (i : ℕ) :
    ∃ p q : List A, ∀ x : A, rotateRight (pre ++ x :: suf) i = p ++ x :: q := by
  let L0 := pre.length + 1 + suf.length
  have hlen : ∀ x : A, (pre ++ x :: suf).length = L0 := by intro x; simp [L0]; omega
  let r := i % L0
  have hr : r ≤ L0 := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  by_cases hcmp : pre.length < L0 - r
  · refine ⟨(suf.drop (L0 - r - pre.length - 1)) ++ pre, suf.take (L0 - r - pre.length - 1), ?_⟩
    intro x
    rw [rotateRight_mod, hlen, rotateRight_split _ _ (by rw [hlen]; exact hr), hlen]
    have htake : (pre ++ x :: suf).take (L0 - r) =
        pre ++ x :: suf.take (L0 - r - pre.length - 1) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      cases h : L0 - r - pre.length with
      | zero => omega
      | succ m => simp [show m = L0 - r - pre.length - 1 by omega]
    have hdrop : (pre ++ x :: suf).drop (L0 - r) =
        suf.drop (L0 - r - pre.length - 1) := by
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
      cases h : L0 - r - pre.length with
      | zero => omega
      | succ m => simp [show m = L0 - r - pre.length - 1 by omega]
    rw [htake, hdrop, List.append_assoc]
  · refine ⟨pre.drop (L0 - r), suf ++ pre.take (L0 - r), ?_⟩
    intro x
    rw [rotateRight_mod, hlen, rotateRight_split _ _ (by rw [hlen]; exact hr), hlen]
    have hle : L0 - r ≤ pre.length := by omega
    have htake : (pre ++ x :: suf).take (L0 - r) = pre.take (L0 - r) := by
      rw [List.take_append_of_le_length hle]
    have hdrop : (pre ++ x :: suf).drop (L0 - r) = pre.drop (L0 - r) ++ x :: suf := by
      rw [List.drop_append_of_le_length hle]
    rw [htake, hdrop, List.append_assoc, List.cons_append]

lemma rotateRight_isSlotAdditive {A : Type*} [Ring A] {h : List A → ℂ} (hh : IsSlotAdditive h)
    (i : ℕ) :
    IsSlotAdditive (fun l => h (rotateRight l i)) := by
  constructor
  · intro pre x y suf
    dsimp only
    obtain ⟨p, q, hpq⟩ := rotateRight_insert_eq pre suf i
    rw [hpq (x + y), hpq x, hpq y, hh.1]
  · intro pre x suf
    dsimp only
    obtain ⟨p, q, hpq⟩ := rotateRight_insert_eq pre suf i
    rw [hpq (-x), hpq x, hh.2]

lemma weighted_isSlotAdditive {A : Type*} [Ring A] {g : List A → ℂ} (hg : IsSlotAdditive g) :
    IsSlotAdditive (weighted g) := by
  constructor
  · intro pre x y suf
    unfold weighted
    have hlen1 : (pre ++ (x + y) :: suf).length = pre.length + 1 + suf.length := by simp; omega
    have hlen2 : (pre ++ x :: suf).length = pre.length + 1 + suf.length := by simp; omega
    have hlen3 : (pre ++ y :: suf).length = pre.length + 1 + suf.length := by simp; omega
    rw [hlen1, hlen2, hlen3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (rotateRight_isSlotAdditive hg i).1 pre x y suf
    dsimp only at h
    rw [h, mul_add]
  · intro pre x suf
    unfold weighted
    have hlen1 : (pre ++ (-x) :: suf).length = pre.length + 1 + suf.length := by simp; omega
    have hlen2 : (pre ++ x :: suf).length = pre.length + 1 + suf.length := by simp; omega
    rw [hlen1, hlen2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (rotateRight_isSlotAdditive hg i).2 pre x suf
    dsimp only at h
    rw [h, mul_neg]

/-- Adjacent-pair product condition for telescoping `bPrimeAux`. -/
def AdjNegSum {A : Type*} [Ring A] : List A → Prop
  | a :: b :: tail => a * b = -(a + b) ∧ AdjNegSum (b :: tail)
  | _ => True

lemma bPrimeAux_telescope {A : Type*} [Ring A] {h : List A → ℂ} (hh : IsSlotAdditive h) :
    ∀ tail pre, tail ≠ [] → AdjNegSum tail →
      bPrimeAux h pre tail =
        - h (pre ++ tail.tail) + (-1 : ℂ) ^ (tail.length - 1) * h (pre ++ tail.dropLast) := by
  intro tail
  induction tail with
  | nil => intro _ hne; exact absurd rfl hne
  | cons a rest ih =>
    intro pre _ hadj
    cases rest with
    | nil =>
      simp [bPrimeAux]
    | cons b rest' =>
      rcases hadj with ⟨hab, hrest⟩
      simp only [bPrimeAux, hab]
      rw [isSlotAdditive_neg_add hh]
      rw [ih (pre ++ [a]) (List.cons_ne_nil _ _) hrest]
      simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest'),
        List.length_cons, Nat.add_sub_cancel]
      have h1 : pre ++ [a] ++ rest' = pre ++ a :: rest' := by simp
      have h2 : pre ++ [a] ++ (b :: rest').dropLast = pre ++ a :: (b :: rest').dropLast := by simp
      rw [h1, h2]
      have hpow : (-1 : ℂ) ^ (rest'.length + 1) = - (-1 : ℂ) ^ rest'.length := by
        rw [pow_succ]; ring
      rw [hpow]
      ring

lemma alternating_length {A : Type*} (x y : A) :
    ∀ m, (alternating x y m).length = m := by
  intro m
  induction m generalizing x y with
  | zero => simp [alternating]
  | succ m ih => simp [alternating, ih]

lemma alternating_adjNegSum {A : Type*} [Ring A] {v w : A}
    (hvw : v * w = -(v + w)) (hwv : w * v = -(w + v)) :
    ∀ m, AdjNegSum (alternating v w m) := by
  intro m
  induction m generalizing v w with
  | zero => simp [alternating, AdjNegSum]
  | succ m ih =>
    cases m with
    | zero => simp [alternating, AdjNegSum]
    | succ m' =>
      simp only [alternating, AdjNegSum]
      exact ⟨hvw, ih hwv hvw⟩

lemma getLastD_indep {A : Type*} {l : List A} (hl : l ≠ []) (d₁ d₂ : A) :
    l.getLastD d₁ = l.getLastD d₂ := by
  induction l generalizing d₁ d₂ with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp only [List.getLastD_cons]

lemma getLastD_cons_of_ne_nil {A : Type*} (a d : A) {l : List A} (hl : l ≠ []) :
    (a :: l).getLastD d = l.getLastD d := by
  rw [List.getLastD_cons]
  exact getLastD_indep hl a d

lemma getLastD_append_singleton {A : Type*} (l : List A) (a d : A) :
    (l ++ [a]).getLastD d = a := by
  induction l generalizing d with
  | nil => rfl
  | cons x t ih =>
    simp only [List.cons_append, List.getLastD_cons]
    exact ih x

lemma alternating_dropLast {A : Type*} (x y : A) :
    ∀ m, (alternating x y (m + 1)).dropLast = alternating x y m := by
  intro m
  induction m generalizing x y with
  | zero => simp [alternating]
  | succ m ih =>
    have hne : alternating y x (m + 1) ≠ [] := by simp [alternating]
    change (x :: alternating y x (m + 1)).dropLast = x :: alternating y x m
    rw [List.dropLast_cons_of_ne_nil hne, ih y x]

lemma alternating_getLastD_even {A : Type*} (x y d : A) :
    ∀ n, (alternating x y (2 * n + 2)).getLastD d = y := by
  intro n
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    have hne : alternating x y (2 * n + 2) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [alternating_length] at this
    change (x :: y :: alternating x y (2 * n + 2)).getLastD d = y
    rw [getLastD_cons_of_ne_nil _ _ (List.cons_ne_nil _ _), getLastD_cons_of_ne_nil _ _ hne]
    exact ih

lemma alternating_getLastD_odd {A : Type*} (x y d : A) :
    ∀ n, (alternating x y (2 * n + 1)).getLastD d = x := by
  intro n
  cases n with
  | zero => simp [alternating]
  | succ n =>
    have hne : alternating y x (2 * n + 2) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [alternating_length] at this
    change (x :: alternating y x (2 * n + 2)).getLastD d = x
    rw [getLastD_cons_of_ne_nil _ _ hne]
    exact alternating_getLastD_even y x d n

lemma alternating_append_last_even {A : Type*} (x y : A) (n : ℕ) :
    alternating x y (2 * n + 1) ++ [y] = alternating x y (2 * n + 2) := by
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    change x :: y :: (alternating x y (2 * n + 1) ++ [y]) =
      x :: y :: alternating x y (2 * n + 2)
    rw [ih]

lemma alternating_append_last_odd {A : Type*} (x y : A) (n : ℕ) :
    alternating x y (2 * n) ++ [x] = alternating x y (2 * n + 1) := by
  cases n with
  | zero => simp [alternating]
  | succ n =>
    change x :: (alternating y x (2 * n + 1) ++ [x]) =
      x :: alternating y x (2 * n + 2)
    rw [alternating_append_last_even y x n]

lemma rotateRight_alternating_even {A : Type*} (x y : A) (n : ℕ) (hn : 1 ≤ n) :
    rotateRight (alternating x y (2 * n)) 1 = alternating y x (2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [h1, ← alternating_append_last_even x y m, rotateRight_one_cons_eq]
  rfl

lemma rotateRight_alternating_odd {A : Type*} (x y : A) (n : ℕ) :
    rotateRight (alternating x y (2 * n + 1)) 1 = x :: alternating x y (2 * n) := by
  rw [← alternating_append_last_odd x y n, rotateRight_one_cons_eq]

/-- Merge elements at positions `r` and `r + 1`. -/
def mergeAt {A : Type*} [Ring A] (l : List A) (r : ℕ) : List A :=
  l.take r ++ (l.getD r 0 * l.getD (r + 1) 0) :: l.drop (r + 2)

/-- Merge the last and first elements of a list and place the product at the front. -/
def lastHead {A : Type*} [Ring A] : List A → List A
  | a :: d :: tail => ((d :: tail).getLastD 0 * a) :: (d :: tail).dropLast
  | _ => []

lemma bPrimeAux_eq_sum {A : Type*} [Ring A] (f : List A → ℂ) :
    ∀ tail pre,
      bPrimeAux f pre tail =
        ∑ j ∈ Finset.range (tail.length - 1),
          (-1 : ℂ) ^ j * f (mergeAt (pre ++ tail) (pre.length + j)) := by
  intro tail
  induction tail with
  | nil => intro pre; simp [bPrimeAux]
  | cons a rest ih =>
    intro pre
    cases rest with
    | nil => simp [bPrimeAux]
    | cons b rest' =>
      simp only [bPrimeAux, List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ']
      have h0 : mergeAt (pre ++ a :: b :: rest') (pre.length + 0) =
          pre ++ (a * b) :: rest' := by
        unfold mergeAt
        simp only [add_zero, List.take_left]
        have hg0 : (pre ++ a :: b :: rest').getD pre.length 0 = a := by
          simp [List.getD_eq_getElem?_getD]
        have hg1 : (pre ++ a :: b :: rest').getD (pre.length + 1) 0 = b := by
          simp [List.getD_eq_getElem?_getD]
        have hd : (pre ++ a :: b :: rest').drop (pre.length + 2) = rest' := by
          rw [List.drop_append]
          simp
        rw [hg0, hg1, hd]
      rw [h0, pow_zero, one_mul]
      rw [ih (pre ++ [a])]
      have hlen_pa : (pre ++ [a]).length = pre.length + 1 := by simp
      simp only [List.length_cons, Nat.add_sub_cancel, hlen_pa]
      have hsum : ∑ k ∈ Finset.range rest'.length,
          (-1 : ℂ) ^ (k + 1) * f (mergeAt (pre ++ a :: b :: rest') (pre.length + (k + 1))) =
          - ∑ k ∈ Finset.range rest'.length,
            (-1 : ℂ) ^ k * f (mergeAt ((pre ++ [a]) ++ b :: rest') (pre.length + 1 + k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have happ : (pre ++ [a]) ++ b :: rest' = pre ++ a :: b :: rest' := by simp
        have hidx : pre.length + (k + 1) = pre.length + 1 + k := by omega
        rw [happ, hidx, pow_succ]
        ring
      rw [hsum]
      ring

lemma bPrime_eq_sum {A : Type*} [Ring A] (f : List A → ℂ) (l : List A) :
    bPrime f l = ∑ r ∈ Finset.range (l.length - 1), (-1 : ℂ) ^ r * f (mergeAt l r) := by
  simpa [bPrime] using bPrimeAux_eq_sum f l []

lemma lastHead_rotateRight_eq_rotateRight_mergeAt {A : Type*} [Ring A]
    (l : List A) (r : ℕ) (hr : r + 1 < l.length) :
    lastHead (rotateRight l (l.length - 1 - r)) =
      rotateRight (mergeAt l r) (l.length - 1 - r) := by
  have h1 : l = l.take r ++ l.getD r 0 :: l.getD (r + 1) 0 :: l.drop (r + 2) := by
    have hsplit := (List.take_append_drop r l).symm
    have hd1 : l.drop r = l[r]'(by omega) :: l.drop (r + 1) := List.drop_eq_getElem_cons (by omega)
    have hd2 : l.drop (r + 1) = l[r + 1]'hr :: l.drop (r + 2) := List.drop_eq_getElem_cons hr
    have hg0 : l.getD r 0 = l[r]'(by omega) := by simp [List.getD_eq_getElem?_getD, Nat.lt_of_succ_lt hr]
    have hg1 : l.getD (r + 1) 0 = l[r + 1]'hr := by simp [List.getD_eq_getElem?_getD, hr]
    rw [hg0, hg1, ← hd2, ← hd1]
    exact hsplit
  set pre := l.take r
  set a := l.getD r 0
  set b := l.getD (r + 1) 0
  set suf := l.drop (r + 2)
  have hlen_l : l.length = pre.length + 2 + suf.length := by
    have := congrArg List.length h1
    simp at this
    omega
  have hpre_len : pre.length = r := by simp [pre]; omega
  have hi : l.length - 1 - r = (b :: suf).length := by simp [suf]; omega
  have hrot1 : rotateRight l (l.length - 1 - r) = (b :: suf) ++ (pre ++ [a]) := by
    rw [hi]
    conv_lhs => rw [h1]
    have hre : pre ++ a :: b :: suf = (pre ++ [a]) ++ (b :: suf) := by simp
    rw [hre]
    exact rotateRight_append (pre ++ [a]) (b :: suf)
  have hrot2 : rotateRight (mergeAt l r) (l.length - 1 - r) = (a * b) :: (suf ++ pre) := by
    have hlen_ab : ((a * b) :: suf).length = l.length - 1 - r := by simp [suf]; omega
    rw [← hlen_ab]
    unfold mergeAt
    simpa [pre, a, b, suf] using rotateRight_append pre ((a * b) :: suf)
  rw [hrot1, hrot2, List.cons_append, ← List.append_assoc]
  have hne : suf ++ pre ++ [a] ≠ [] := by simp
  cases htail : suf ++ pre ++ [a] with
  | nil => exact absurd htail hne
  | cons d t =>
    simp only [lastHead]
    have hlast : (d :: t).getLastD 0 = a := by
      rw [← htail]
      exact getLastD_append_singleton (suf ++ pre) a 0
    have hdrop : (d :: t).dropLast = suf ++ pre := by
      rw [← htail]
      simp [List.dropLast_append_of_ne_nil]
    rw [hlast, hdrop]

lemma cyclic_rotateRight {A : Type*} [Ring A] {k : ℕ} {f : List A → ℂ}
    (hcyc : IsCyclicCocycle k f) (l : List A) (hl : l.length = k) :
    ∀ i, f (rotateRight l i) = ((-1 : ℂ) ^ (k - 1)) ^ i * f l := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← rotateRight_rotateRight, hcyc.1 _ (by simp [hl]), ih, pow_succ]
    ring

lemma bPrime_eq_neg_lastHead {A : Type*} [Ring A] {n : ℕ} (hn : 1 ≤ n) {f : List A → ℂ}
    (hcyc : IsCyclicCocycle (2 * n) f) (l : List A) (hl : l.length = 2 * n + 1) :
    bPrime f l = - f (lastHead l) := by
  have hb := hcyc.2 l hl
  cases l with
  | nil => simp at hl
  | cons a rest =>
    cases rest with
    | nil => simp at hl; omega
    | cons d tail =>
      simp only [b, lastHead] at hb ⊢
      have hlen : (d :: tail).length = 2 * n := by simp at hl; omega
      rw [hlen, Even.neg_one_pow ⟨n, by omega⟩, one_mul] at hb
      linear_combination hb

lemma sum_bPrime_rotateRight_eq_zero {A : Type*} [Ring A] {n : ℕ} (hn : 1 ≤ n) {f : List A → ℂ}
    (hcyc : IsCyclicCocycle (2 * n) f) (l : List A) (hl : l.length = 2 * n + 1) :
    ∑ i ∈ Finset.range (2 * n + 1), bPrime f (rotateRight l i) = 0 := by
  have hstep : ∀ i ∈ Finset.range (2 * n + 1),
      bPrime f (rotateRight l i) = - f (lastHead (rotateRight l i)) := by
    intro i _
    exact bPrime_eq_neg_lastHead hn hcyc _ (by simp [hl])
  rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib, neg_eq_zero]
  rw [Finset.sum_range_succ']
  simp only [rotateRight_zero]
  have h1 : ∑ i ∈ Finset.range (2 * n), f (lastHead (rotateRight l (i + 1))) = bPrime f l := by
    rw [bPrime_eq_sum, hl, Nat.add_sub_cancel]
    have hbij : ∑ i ∈ Finset.range (2 * n), f (lastHead (rotateRight l (i + 1))) =
        ∑ r ∈ Finset.range (2 * n), f (lastHead (rotateRight l (2 * n - r))) := by
      refine Finset.sum_bij (fun i _ => 2 * n - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_range] at hi₁ hi₂
        omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨2 * n - 1 - r, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_range] at hi
        have heq : i + 1 = 2 * n - (2 * n - 1 - i) := by omega
        rw [heq]
    rw [hbij]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have hlen_sub : l.length - 1 - r = 2 * n - r := by omega
    rw [← hlen_sub, lastHead_rotateRight_eq_rotateRight_mergeAt l r (by omega)]
    have hm_len : (mergeAt l r).length = 2 * n := by
      unfold mergeAt
      simp [hl]
      omega
    rw [cyclic_rotateRight hcyc _ hm_len]
    have hodd : (-1 : ℂ) ^ (2 * n - 1) = -1 := by
      cases n with
      | zero => omega
      | succ m =>
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [this]
        exact Odd.neg_one_pow ⟨m, rfl⟩
    rw [hodd, hlen_sub]
    have hpow : (-1 : ℂ) ^ (2 * n - r) = (-1 : ℂ) ^ r := by
      have h2n : (-1 : ℂ) ^ (2 * n) = 1 := Even.neg_one_pow ⟨n, by omega⟩
      have hmul : (-1 : ℂ) ^ (2 * n - r) * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega), h2n]
      have hr2 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨r, by omega⟩]
      calc (-1 : ℂ) ^ (2 * n - r)
          = (-1 : ℂ) ^ (2 * n - r) * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) := by rw [hr2, mul_one]
        _ = ((-1 : ℂ) ^ (2 * n - r) * (-1 : ℂ) ^ r) * (-1 : ℂ) ^ r := by ring
        _ = (-1 : ℂ) ^ r := by rw [hmul, one_mul]
    rw [hpow]
  rw [h1]
  have hb := bPrime_eq_neg_lastHead hn hcyc l hl
  linear_combination hb

lemma weighted_rotateRight_sub {A : Type*} [Ring A] {n : ℕ} (hn : 1 ≤ n) {f : List A → ℂ}
    (hcyc : IsCyclicCocycle (2 * n) f) (l : List A) (hl : l.length = 2 * n + 1) :
    weighted (bPrime f) (rotateRight l 1) - weighted (bPrime f) l =
      (2 * (n : ℂ) + 1) * bPrime f l := by
  unfold weighted
  rw [rotateRight_length, hl]
  have hrot : ∀ i, rotateRight (rotateRight l 1) i = rotateRight l (i + 1) := by
    intro i
    rw [rotateRight_rotateRight, add_comm]
  simp_rw [hrot]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : rotateRight l (2 * n + 1) = l := by
    rw [← hl, rotateRight_self_length]
  rw [hlast, rotateRight_zero]
  have hzero := sum_bPrime_rotateRight_eq_zero hn hcyc l hl
  rw [Finset.sum_range_succ'] at hzero
  rw [rotateRight_zero] at hzero
  have hdiff :
      (∑ i ∈ Finset.range (2 * n), ((i : ℂ) + 1) * bPrime f (rotateRight l (i + 1))) -
      (∑ i ∈ Finset.range (2 * n), (((i + 1 : ℕ) : ℂ) + 1) * bPrime f (rotateRight l (i + 1))) =
      - ∑ i ∈ Finset.range (2 * n), bPrime f (rotateRight l (i + 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  push_cast at hdiff ⊢
  linear_combination hdiff - hzero

lemma eval_sq_alternating {A : Type*} [Ring A] {n : ℕ} (hn : 1 ≤ n)
    {f : List A → ℂ} (hf : IsSlotAdditive f) (hcyc : IsCyclicCocycle (2 * n) f)
    {v w : A} (hvw : v * w = -(v + w)) (hwv : w * v = -(w + v)) :
    f ((w * w) :: alternating v w (2 * n - 1)) = 2 * f (alternating v w (2 * n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlen : (w :: alternating w v (2 * (m + 1))).length = 2 * (m + 1) + 1 := by
    simp [alternating_length]
  have hb := hcyc.2 (w :: alternating w v (2 * (m + 1))) hlen
  have halt_eq : alternating w v (2 * (m + 1)) = w :: alternating v w (2 * m + 1) := rfl
  have hb' : bPrime f (w :: w :: alternating v w (2 * m + 1)) +
      (-1 : ℂ) ^ (w :: alternating v w (2 * m + 1)).length *
        f (((w :: alternating v w (2 * m + 1)).getLastD 0 * w) ::
          (w :: alternating v w (2 * m + 1)).dropLast) = 0 := by
    simpa [b, halt_eq] using hb
  have htail_len : (w :: alternating v w (2 * m + 1)).length = 2 * (m + 1) := by
    simp [alternating_length]; omega
  rw [htail_len, Even.neg_one_pow ⟨m + 1, by omega⟩, one_mul] at hb'
  have hlast : (w :: alternating v w (2 * m + 1)).getLastD 0 = v := by
    rw [← halt_eq]
    exact alternating_getLastD_even w v 0 m
  have hdrop : (w :: alternating v w (2 * m + 1)).dropLast = alternating w v (2 * m + 1) := by
    rw [← halt_eq]
    exact alternating_dropLast w v (2 * m + 1)
  rw [hlast, hdrop, hvw] at hb'
  have hbp : bPrime f (w :: w :: alternating v w (2 * m + 1)) =
      f ((w * w) :: alternating v w (2 * m + 1)) -
        bPrimeAux f [w] (w :: alternating v w (2 * m + 1)) := by
    simp [bPrime, bPrimeAux]
  rw [hbp] at hb'
  have htele := bPrimeAux_telescope hf (w :: alternating v w (2 * m + 1)) [w]
    (List.cons_ne_nil _ _) (by rw [← halt_eq]; exact alternating_adjNegSum hwv hvw (2 * (m + 1)))
  rw [htail_len] at htele
  have hodd : (-1 : ℂ) ^ (2 * (m + 1) - 1) = -1 := by
    have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [this]
    exact Odd.neg_one_pow ⟨m, rfl⟩
  rw [hodd, hdrop] at htele
  simp only [List.tail_cons, List.singleton_append] at htele
  rw [htele] at hb'
  have hsplit := isSlotAdditive_neg_add hf [] v w (alternating w v (2 * m + 1))
  simp only [List.nil_append] at hsplit
  rw [hsplit] at hb'
  have hcyc_alt : f (w :: alternating v w (2 * m + 1)) = - f (alternating v w (2 * (m + 1))) := by
    have hr := rotateRight_alternating_even v w (m + 1) (by omega)
    have h1 := hcyc.1 (alternating v w (2 * (m + 1))) (alternating_length v w (2 * (m + 1)))
    rw [hr, hodd] at h1
    simpa [halt_eq] using h1
  have hv_alt : v :: alternating w v (2 * m + 1) = alternating v w (2 * (m + 1)) := rfl
  rw [hv_alt, hcyc_alt] at hb'
  have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2m]
  linear_combination hb'

lemma periodicity_alternating {A : Type*} [Ring A] {n : ℕ} (hn : 1 ≤ n)
    {f : List A → ℂ} (hf : IsSlotAdditive f) (hcyc : IsCyclicCocycle (2 * n) f)
    {v w : A} (hvw : v * w = -(v + w)) (hwv : w * v = -(w + v)) :
    periodicity f (alternating v w (2 * (n + 1))) =
      2 * (2 * (n : ℂ) + 1) * f (alternating v w (2 * n)) := by
  set W := weighted (bPrime f)
  have hW : IsSlotAdditive W := weighted_isSlotAdditive (bPrime_isSlotAdditive hf)
  set L := alternating v w (2 * (n + 1))
  have hL_eq : L = v :: w :: alternating v w (2 * n) := rfl
  have hL_tail : L.tail = alternating w v (2 * n + 1) := rfl
  have hL_drop : L.dropLast = alternating v w (2 * n + 1) := alternating_dropLast v w (2 * n + 1)
  have hL_ne : L ≠ [] := by rw [hL_eq]; exact List.cons_ne_nil _ _
  have hbp : bPrime W L = - W (L.tail) - W (L.dropLast) := by
    have htele := bPrimeAux_telescope hW L [] hL_ne (alternating_adjNegSum hvw hwv (2 * (n + 1)))
    have hL_len : L.length = 2 * (n + 1) := alternating_length v w (2 * (n + 1))
    rw [hL_len] at htele
    simp only [List.nil_append] at htele
    have hodd : (-1 : ℂ) ^ (2 * (n + 1) - 1) = -1 := by
      have : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      rw [this]
      exact Odd.neg_one_pow ⟨n, rfl⟩
    rw [hodd] at htele
    have htele' : bPrime W L = - W L.tail + -1 * W L.dropLast := by
      simpa [bPrime] using htele
    linear_combination htele'
  have hbL : b W L = W (rotateRight L.tail 1) - W L.tail := by
    have hb_def : b W L = bPrime W L +
        (-1 : ℂ) ^ (w :: alternating v w (2 * n)).length *
          W (((w :: alternating v w (2 * n)).getLastD 0 * v) ::
            (w :: alternating v w (2 * n)).dropLast) := by
      conv_lhs => rw [hL_eq]
      rfl
    rw [hb_def, hbp]
    have hlen_t : (w :: alternating v w (2 * n)).length = 2 * n + 1 := by
      simp [alternating_length]
    rw [hlen_t, Odd.neg_one_pow ⟨n, rfl⟩]
    have hlast : (w :: alternating v w (2 * n)).getLastD 0 = w :=
      alternating_getLastD_odd w v 0 n
    have hdrop : (w :: alternating v w (2 * n)).dropLast = alternating w v (2 * n) :=
      alternating_dropLast w v (2 * n)
    rw [hlast, hdrop, hwv]
    have hsplit := isSlotAdditive_neg_add hW [] w v (alternating w v (2 * n))
    simp only [List.nil_append] at hsplit
    rw [hsplit]
    have hrot : w :: alternating w v (2 * n) = rotateRight L.tail 1 := by
      rw [hL_tail, rotateRight_alternating_odd]
    have hdrop2 : v :: alternating w v (2 * n) = L.dropLast := by
      rw [hL_drop]
      rfl
    rw [hrot, hdrop2]
    ring
  unfold periodicity
  change - b W L = 2 * (2 * (n : ℂ) + 1) * f (alternating v w (2 * n))
  rw [hbL]
  have hWdiff := weighted_rotateRight_sub hn hcyc L.tail (by rw [hL_tail, alternating_length])
  rw [hWdiff]
  have hbp_tail := bPrime_eq_neg_lastHead hn hcyc L.tail (by rw [hL_tail, alternating_length])
  rw [hbp_tail]
  have hlast_tail : lastHead L.tail = (w * w) :: alternating v w (2 * n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlt : L.tail = w :: v :: alternating w v (2 * m + 1) := rfl
    rw [hlt]
    simp only [lastHead]
    have hl1 : (v :: alternating w v (2 * m + 1)).getLastD 0 = w :=
      alternating_getLastD_even v w 0 m
    have hd1 : (v :: alternating w v (2 * m + 1)).dropLast = alternating v w (2 * m + 1) :=
      alternating_dropLast v w (2 * m + 1)
    rw [hl1, hd1]
    have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h2m]
  rw [hlast_tail, eval_sq_alternating hn hf hcyc hvw hwv]
  ring

lemma coefficient_succ (n : ℕ) :
    coefficient n = coefficient (n + 1) * (2 * (2 * (n : ℂ) + 1)) := by
  unfold coefficient
  rw [Finset.prod_range_succ]
  have hpow : (2 : ℂ) ^ (2 * (n + 1) + 1) = (2 : ℂ) ^ (2 * n + 1) * 4 := by
    have : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [this, pow_add]
    norm_num
  have hfactor : ((n : ℂ) + 1 / 2) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hprod : ∏ i ∈ Finset.range n, ((i : ℂ) + 1 / 2) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have h2pow : (2 : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow, div_div, div_div, div_mul_eq_mul_div, one_mul]
  rw [div_eq_div_iff (mul_ne_zero h2pow hprod)
        (mul_ne_zero (mul_ne_zero h2pow (by norm_num)) (mul_ne_zero hprod hfactor))]
  ring

end OMA.P_mo_293654

theorem OMA.solution : type_of% @OMA.S_mo_293654.main := by
  intro A _ _ n hn φ hcyc u
  unfold pairing
  set v : A := (↑(u⁻¹) : A) - 1
  set w : A := (↑u : A) - 1
  have hvw : v * w = -(v + w) := by
    dsimp [v, w]
    rw [sub_mul, mul_sub, mul_sub, Units.inv_mul]
    simp only [one_mul, mul_one]
    abel
  have hwv : w * v = -(w + v) := by
    dsimp [v, w]
    rw [sub_mul, mul_sub, mul_sub, Units.mul_inv]
    simp only [one_mul, mul_one]
    abel
  rw [OMA.P_mo_293654.periodicity_alternating hn (OMA.P_mo_293654.eval_isSlotAdditive φ)
        hcyc hvw hwv,
      OMA.P_mo_293654.coefficient_succ n]
  ring
