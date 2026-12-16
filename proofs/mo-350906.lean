import OMAStatements.S_mo_350906
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_350906

namespace OMA.P_mo_350906

/-! Basic sumRat and List.Perm lemmas -/

lemma sumRat_append (l₁ l₂ : List ℚ) : sumRat (l₁ ++ l₂) = sumRat l₁ + sumRat l₂ := by
  induction l₁ with
  | nil => simp [sumRat]
  | cons a l ih => simp [sumRat, ih]; ring

lemma sumRat_map_add {α : Type} (l : List α) (f g : α → ℚ) :
    sumRat (l.map (fun x => f x + g x)) = sumRat (l.map f) + sumRat (l.map g) := by
  induction l with
  | nil => simp [sumRat]
  | cons a l ih => simp [sumRat, ih]; ring

lemma sumRat_map_sub {α : Type} (l : List α) (f g : α → ℚ) :
    sumRat (l.map (fun x => f x - g x)) = sumRat (l.map f) - sumRat (l.map g) := by
  induction l with
  | nil => simp [sumRat]
  | cons a l ih => simp [sumRat, ih]; ring

lemma sumRat_map_const_mul {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    sumRat (l.map (fun x => c * f x)) = c * sumRat (l.map f) := by
  induction l with
  | nil => simp [sumRat]
  | cons a l ih => simp [sumRat, ih]; ring

lemma sumRat_map_mul_const {α : Type} (l : List α) (f : α → ℚ) (c : ℚ) :
    sumRat (l.map (fun x => f x * c)) = sumRat (l.map f) * c := by
  induction l with
  | nil => simp [sumRat]
  | cons a l ih => simp [sumRat, ih]; ring

lemma sumRat_map_zero {α : Type} (l : List α) :
    sumRat (l.map (fun _ : α => (0 : ℚ))) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [sumRat, ih]

lemma sumRat_map_flatten {α β : Type} (l : List α) (f : α → List β) (g : β → ℚ) :
    sumRat ((l.map f).flatten.map g) = sumRat (l.map (fun x => sumRat ((f x).map g))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.flatten_cons, List.map_append, sumRat_append, ih]
    rfl

lemma sumRat_perm {l₁ l₂ : List ℚ} (h : List.Perm l₁ l₂) : sumRat l₁ = sumRat l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumRat, ih]
  | swap x y l => simp [sumRat]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma sumRat_map_perm {α : Type} {l₁ l₂ : List α} (h : List.Perm l₁ l₂) (f : α → ℚ) :
    sumRat (l₁.map f) = sumRat (l₂.map f) :=
  sumRat_perm (h.map f)

lemma sumRat_replicate (n : Nat) (q : ℚ) :
    sumRat (List.replicate n q) = (n : ℚ) * q := by
  induction n with
  | zero => simp [sumRat]
  | succ n ih =>
    rw [List.replicate_succ, sumRat, ih]
    push_cast
    ring

lemma perm_map_congr {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, List.Perm (f x) (g x)) :
    List.Perm (l.map f).flatten (l.map g).flatten := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact List.Perm.append (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

lemma flatten_map_singleton {α : Type} (l : List α) :
    (l.map (fun x => [x])).flatten = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

lemma shuffle_nil_right (u : WordXY) : shuffle u [] = [u] := by
  cases u <;> simp [shuffle]

lemma stuffle_nil_right (u : WordY) : stuffle u [] = [u] := by
  cases u <;> simp [stuffle]

lemma flatten_map_nil {α β : Type} (l : List α) :
    (l.map (fun _ : α => ([] : List β))).flatten = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

lemma perm_flatten_map_append {α β : Type} (l : List α) (f g : α → List β) :
    List.Perm (l.map (fun x => f x ++ g x)).flatten ((l.map f).flatten ++ (l.map g).flatten) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [List.append_assoc, List.append_assoc (f x)]
    apply List.Perm.append_left (f x)
    refine List.Perm.trans (List.Perm.append_left (g x) ih) ?_
    rw [← List.append_assoc (xs.map f).flatten (g x) (xs.map g).flatten,
      ← List.append_assoc (g x) (xs.map f).flatten (xs.map g).flatten]
    exact List.Perm.append_right (xs.map g).flatten List.perm_append_comm

lemma perm_flatten_swap {α β γ : Type} (l₁ : List α) (l₂ : List β) (f : α → β → List γ) :
    List.Perm (l₁.map (fun x => (l₂.map (fun y => f x y)).flatten)).flatten
      (l₂.map (fun y => (l₁.map (fun x => f x y)).flatten)).flatten := by
  induction l₁ with
  | nil => simp [flatten_map_nil]
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons]
    refine List.Perm.trans (List.Perm.append_left _ ih) ?_
    exact (perm_flatten_map_append l₂ (f x) (fun y => (xs.map (fun x' => f x' y)).flatten)).symm

/-! Series and Tensor algebra lemmas -/

def smulSeries {α : Type} (c : ℚ) (f : Series α) : Series α :=
  fun w => c * f w

def smulTensor {α : Type} (c : ℚ) (F : Tensor α) : Tensor α :=
  fun uv => c * F uv

def subTensor {α : Type} (F G : Tensor α) : Tensor α :=
  fun uv => F uv - G uv

lemma addTensor_comm {α : Type} (F G : Tensor α) : addTensor F G = addTensor G F := by
  funext uv
  simp [addTensor, add_comm]

lemma mulSeries_one_left {α : Type} (f : Series α) : mulSeries oneSeries f = f := by
  funext w
  cases w with
  | nil => simp [mulSeries, splits, sumRat, oneSeries]
  | cons a as =>
    have hzero : sumRat (((splits as).map (fun p => (a :: p.1, p.2))).map
        (fun p => oneSeries p.1 * f p.2)) = 0 := by
      rw [List.map_map]
      have hmap : ((splits as).map ((fun p => oneSeries p.1 * f p.2) ∘ fun p => (a :: p.1, p.2))) =
          (splits as).map (fun _ => (0 : ℚ)) := by
        apply List.map_congr_left
        intro p _
        simp [oneSeries]
      rw [hmap, sumRat_map_zero]
    rw [mulSeries, splits]
    simp only [List.map_cons, sumRat, hzero, add_zero]
    simp [oneSeries]

lemma mulSeries_one_right {α : Type} (f : Series α) : mulSeries f oneSeries = f := by
  funext w
  induction w generalizing f with
  | nil => simp [mulSeries, splits, sumRat, oneSeries]
  | cons a as ih =>
    have htail := ih (fun u => f (a :: u))
    simp only [mulSeries, splits, List.map_cons, List.map_map, Function.comp_def, sumRat,
      oneSeries, mul_zero, zero_add] at htail ⊢
    exact htail

lemma mulSeries_zero_left {α : Type} (f : Series α) : mulSeries zeroSeries f = zeroSeries := by
  funext w
  simp [mulSeries, zeroSeries, sumRat_map_zero]

lemma mulSeries_zero_right {α : Type} (f : Series α) : mulSeries f zeroSeries = zeroSeries := by
  funext w
  simp [mulSeries, zeroSeries, sumRat_map_zero]

lemma mulSeries_add_left {α : Type} (f₁ f₂ g : Series α) :
    mulSeries (addSeries f₁ f₂) g = addSeries (mulSeries f₁ g) (mulSeries f₂ g) := by
  funext w
  simp only [mulSeries, addSeries, add_mul, sumRat_map_add]

lemma mulSeries_add_right {α : Type} (f g₁ g₂ : Series α) :
    mulSeries f (addSeries g₁ g₂) = addSeries (mulSeries f g₁) (mulSeries f g₂) := by
  funext w
  simp only [mulSeries, addSeries, mul_add, sumRat_map_add]

lemma mulSeries_sub_left {α : Type} (f₁ f₂ g : Series α) :
    mulSeries (subSeries f₁ f₂) g = subSeries (mulSeries f₁ g) (mulSeries f₂ g) := by
  funext w
  simp only [mulSeries, subSeries, sub_mul, sumRat_map_sub]

lemma mulSeries_sub_right {α : Type} (f g₁ g₂ : Series α) :
    mulSeries f (subSeries g₁ g₂) = subSeries (mulSeries f g₁) (mulSeries f g₂) := by
  funext w
  simp only [mulSeries, subSeries, mul_sub, sumRat_map_sub]

lemma mulSeries_smul_left {α : Type} (c : ℚ) (f g : Series α) :
    mulSeries (smulSeries c f) g = smulSeries c (mulSeries f g) := by
  funext w
  simp only [mulSeries, smulSeries, mul_assoc]
  exact sumRat_map_const_mul (splits w) c (fun p => f p.1 * g p.2)

lemma mulSeries_smul_right {α : Type} (f : Series α) (c : ℚ) (g : Series α) :
    mulSeries f (smulSeries c g) = smulSeries c (mulSeries f g) := by
  funext w
  simp only [mulSeries, smulSeries]
  have h : (splits w).map (fun p => f p.1 * (c * g p.2)) =
      (splits w).map (fun p => c * (f p.1 * g p.2)) := by
    apply List.map_congr_left
    intro p _
    ring
  rw [h, sumRat_map_const_mul]

lemma mulTensor_add_left {α : Type} (F₁ F₂ G : Tensor α) :
    mulTensor (addTensor F₁ F₂) G = addTensor (mulTensor F₁ G) (mulTensor F₂ G) := by
  funext uv
  simp only [mulTensor, addTensor, add_mul]
  have hinner : ∀ p : List α × List α,
      sumRat ((splits uv.2).map (fun q => F₁ (p.1, q.1) * G (p.2, q.2) + F₂ (p.1, q.1) * G (p.2, q.2))) =
      sumRat ((splits uv.2).map (fun q => F₁ (p.1, q.1) * G (p.2, q.2))) +
      sumRat ((splits uv.2).map (fun q => F₂ (p.1, q.1) * G (p.2, q.2))) :=
    fun p => sumRat_map_add _ _ _
  simp_rw [hinner, sumRat_map_add]

lemma mulTensor_add_right {α : Type} (F G₁ G₂ : Tensor α) :
    mulTensor F (addTensor G₁ G₂) = addTensor (mulTensor F G₁) (mulTensor F G₂) := by
  funext uv
  simp only [mulTensor, addTensor, mul_add]
  have hinner : ∀ p : List α × List α,
      sumRat ((splits uv.2).map (fun q => F (p.1, q.1) * G₁ (p.2, q.2) + F (p.1, q.1) * G₂ (p.2, q.2))) =
      sumRat ((splits uv.2).map (fun q => F (p.1, q.1) * G₁ (p.2, q.2))) +
      sumRat ((splits uv.2).map (fun q => F (p.1, q.1) * G₂ (p.2, q.2))) :=
    fun p => sumRat_map_add _ _ _
  simp_rw [hinner, sumRat_map_add]

lemma mulTensor_sub_left {α : Type} (F₁ F₂ G : Tensor α) :
    mulTensor (subTensor F₁ F₂) G = subTensor (mulTensor F₁ G) (mulTensor F₂ G) := by
  funext uv
  simp only [mulTensor, subTensor, sub_mul]
  have hinner : ∀ p : List α × List α,
      sumRat ((splits uv.2).map (fun q => F₁ (p.1, q.1) * G (p.2, q.2) - F₂ (p.1, q.1) * G (p.2, q.2))) =
      sumRat ((splits uv.2).map (fun q => F₁ (p.1, q.1) * G (p.2, q.2))) -
      sumRat ((splits uv.2).map (fun q => F₂ (p.1, q.1) * G (p.2, q.2))) :=
    fun p => sumRat_map_sub _ _ _
  simp_rw [hinner, sumRat_map_sub]

lemma mulTensor_sub_right {α : Type} (F G₁ G₂ : Tensor α) :
    mulTensor F (subTensor G₁ G₂) = subTensor (mulTensor F G₁) (mulTensor F G₂) := by
  funext uv
  simp only [mulTensor, subTensor, mul_sub]
  have hinner : ∀ p : List α × List α,
      sumRat ((splits uv.2).map (fun q => F (p.1, q.1) * G₁ (p.2, q.2) - F (p.1, q.1) * G₂ (p.2, q.2))) =
      sumRat ((splits uv.2).map (fun q => F (p.1, q.1) * G₁ (p.2, q.2))) -
      sumRat ((splits uv.2).map (fun q => F (p.1, q.1) * G₂ (p.2, q.2))) :=
    fun p => sumRat_map_sub _ _ _
  simp_rw [hinner, sumRat_map_sub]

lemma mulTensor_smul_left {α : Type} (c : ℚ) (F G : Tensor α) :
    mulTensor (smulTensor c F) G = smulTensor c (mulTensor F G) := by
  funext uv
  simp only [mulTensor, smulTensor, mul_assoc]
  have hinner : ∀ p : List α × List α,
      sumRat ((splits uv.2).map (fun q => c * (F (p.1, q.1) * G (p.2, q.2)))) =
      c * sumRat ((splits uv.2).map (fun q => F (p.1, q.1) * G (p.2, q.2))) :=
    fun p => sumRat_map_const_mul _ c _
  simp_rw [hinner, sumRat_map_const_mul]

lemma mulTensor_smul_right {α : Type} (F : Tensor α) (c : ℚ) (G : Tensor α) :
    mulTensor F (smulTensor c G) = smulTensor c (mulTensor F G) := by
  funext uv
  simp only [mulTensor, smulTensor]
  have hinner : ∀ p : List α × List α,
      sumRat ((splits uv.2).map (fun q => F (p.1, q.1) * (c * G (p.2, q.2)))) =
      c * sumRat ((splits uv.2).map (fun q => F (p.1, q.1) * G (p.2, q.2))) := by
    intro p
    have hmap : (splits uv.2).map (fun q => F (p.1, q.1) * (c * G (p.2, q.2))) =
        (splits uv.2).map (fun q => c * (F (p.1, q.1) * G (p.2, q.2))) := by
      apply List.map_congr_left
      intro q _
      ring
    rw [hmap, sumRat_map_const_mul]
  simp_rw [hinner, sumRat_map_const_mul]

lemma mulTensor_pureTensor {α : Type} (f₁ g₁ f₂ g₂ : Series α) :
    mulTensor (pureTensor f₁ g₁) (pureTensor f₂ g₂) =
      pureTensor (mulSeries f₁ f₂) (mulSeries g₁ g₂) := by
  funext uv
  simp only [mulTensor, pureTensor, mulSeries]
  have hinner : ∀ p : List α × List α,
      sumRat ((splits uv.2).map (fun q => (f₁ p.1 * g₁ q.1) * (f₂ p.2 * g₂ q.2))) =
      (f₁ p.1 * f₂ p.2) * sumRat ((splits uv.2).map (fun q => g₁ q.1 * g₂ q.2)) := by
    intro p
    have hmap : (splits uv.2).map (fun q => (f₁ p.1 * g₁ q.1) * (f₂ p.2 * g₂ q.2)) =
        (splits uv.2).map (fun q => (f₁ p.1 * f₂ p.2) * (g₁ q.1 * g₂ q.2)) := by
      apply List.map_congr_left
      intro q _
      ring
    rw [hmap, sumRat_map_const_mul]
  simp_rw [hinner, sumRat_map_mul_const]

lemma deltaShuffle_sub (f g : Series XY) :
    deltaShuffle (subSeries f g) = subTensor (deltaShuffle f) (deltaShuffle g) := by
  funext uv
  simp only [deltaShuffle, subTensor]
  exact sumRat_map_sub (shuffle uv.1 uv.2) f g

lemma deltaStuffle_add (f g : Series YIdx) :
    deltaStuffle (addSeries f g) = addTensor (deltaStuffle f) (deltaStuffle g) := by
  funext uv
  simp only [deltaStuffle, addTensor]
  exact sumRat_map_add (stuffle uv.1 uv.2) f g

lemma deltaStuffle_sub (f g : Series YIdx) :
    deltaStuffle (subSeries f g) = subTensor (deltaStuffle f) (deltaStuffle g) := by
  funext uv
  simp only [deltaStuffle, subTensor]
  exact sumRat_map_sub (stuffle uv.1 uv.2) f g

lemma deltaStuffle_smul (c : ℚ) (f : Series YIdx) :
    deltaStuffle (smulSeries c f) = smulTensor c (deltaStuffle f) := by
  funext uv
  simp only [deltaStuffle, smulTensor]
  exact sumRat_map_const_mul (stuffle uv.1 uv.2) c f

/-! Pairwise product list and splits permutation lemmas -/

def pairProd {α β : Type} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  (l₁.map (fun x => l₂.map (fun y => (x, y)))).flatten

def consFst {α : Type} (c : α) (r : List α × List α) : List α × List α :=
  (c :: r.1, r.2)

lemma sumRat_pairProd {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → ℚ) (g : β → ℚ) :
    sumRat ((pairProd l₁ l₂).map (fun p => f p.1 * g p.2)) =
      sumRat (l₁.map f) * sumRat (l₂.map g) := by
  simp only [pairProd, sumRat_map_flatten, List.map_map, Function.comp_def]
  have h : (l₁.map (fun x => sumRat (l₂.map (fun y => f x * g y)))) =
      l₁.map (fun x => f x * sumRat (l₂.map g)) := by
    apply List.map_congr_left
    intro x _
    exact sumRat_map_const_mul l₂ (f x) g
  rw [h, sumRat_map_mul_const]

lemma pairProd_map_cons_left {α : Type} (c : α) (l₁ l₂ : List (List α)) :
    pairProd (l₁.map (c :: ·)) l₂ = (pairProd l₁ l₂).map (consFst c) := by
  simp [pairProd, consFst, List.map_flatten, List.map_map, Function.comp_def]

lemma pairProd_append_left {α β : Type} (l₁ l₁' : List α) (l₂ : List β) :
    pairProd (l₁ ++ l₁') l₂ = pairProd l₁ l₂ ++ pairProd l₁' l₂ := by
  simp [pairProd, List.map_append, List.flatten_append]

lemma splits_map_cons_perm {α : Type} (c : α) (l : List (List α)) :
    List.Perm ((l.map (c :: ·)).map splits).flatten
      (l.map (fun w => ([], c :: w)) ++ ((l.map splits).flatten).map (consFst c)) := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, splits, List.flatten_cons, List.map_append, List.cons_append]
    refine List.Perm.cons ([], c :: w) ?_
    refine List.Perm.trans (List.Perm.append_left _ ih) ?_
    change List.Perm ((splits w).map (consFst c) ++ (ws.map (fun w => ([], c :: w)) ++
      ((ws.map splits).flatten).map (consFst c)))
      (ws.map (fun w => ([], c :: w)) ++ ((splits w).map (consFst c) ++
      ((ws.map splits).flatten).map (consFst c)))
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-! Part 1: deltaShuffle -/

lemma shuffle_length (u v : WordXY) : ∀ w ∈ shuffle u v, w.length = u.length + v.length := by
  match u, v with
  | [], v =>
    intro w hw
    simp only [shuffle, List.mem_singleton] at hw
    subst hw
    simp
  | a :: u', [] =>
    intro w hw
    simp only [shuffle, List.mem_singleton] at hw
    subst hw
    simp
  | a :: u', b :: v' =>
    intro w hw
    simp only [shuffle, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · have := shuffle_length u' (b :: v') w' hw'
      simp [this]; omega
    · have := shuffle_length (a :: u') v' w' hw'
      simp [this]; omega

lemma deltaShuffle_oneSeries :
    deltaShuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext uv
  rcases uv with ⟨u, v⟩
  cases u with
  | nil =>
    cases v with
    | nil => simp [deltaShuffle, shuffle, sumRat, oneSeries, pureTensor]
    | cons b v' => simp [deltaShuffle, shuffle, sumRat, oneSeries, pureTensor]
  | cons a u' =>
    cases v with
    | nil => simp [deltaShuffle, shuffle, sumRat, oneSeries, pureTensor]
    | cons b v' =>
      have hmap : (shuffle (a :: u') (b :: v')).map oneSeries =
          (shuffle (a :: u') (b :: v')).map (fun _ => (0 : ℚ)) := by
        apply List.map_congr_left
        intro w hw
        have hlen := shuffle_length (a :: u') (b :: v') w hw
        cases w with
        | nil => simp at hlen
        | cons _ _ => rfl
      simp [deltaShuffle, pureTensor, oneSeries, hmap, sumRat_map_zero]

lemma deltaShuffle_gen (x : XY) :
    deltaShuffle (genSeries x) =
      addTensor (pureTensor (genSeries x) oneSeries) (pureTensor oneSeries (genSeries x)) := by
  funext uv
  rcases uv with ⟨u, v⟩
  cases u with
  | nil =>
    simp [deltaShuffle, shuffle, sumRat, pureTensor, addTensor, genSeries, oneSeries]
  | cons a u' =>
    cases v with
    | nil =>
      simp [deltaShuffle, shuffle, sumRat, pureTensor, addTensor, genSeries, oneSeries]
    | cons b v' =>
      have hmap : (shuffle (a :: u') (b :: v')).map (genSeries x) =
          (shuffle (a :: u') (b :: v')).map (fun _ => (0 : ℚ)) := by
        apply List.map_congr_left
        intro w hw
        have hlen := shuffle_length (a :: u') (b :: v') w hw
        have hne : w ≠ [x] := by
          intro h
          rw [h] at hlen
          simp at hlen
          omega
        simp [genSeries, hne]
      simp [deltaShuffle, pureTensor, addTensor, oneSeries, hmap, sumRat_map_zero]

def shuffleSplits (u v : WordXY) : List (WordXY × WordXY) :=
  ((shuffle u v).map splits).flatten

def splitsShuffle (u v : WordXY) : List (WordXY × WordXY) :=
  ((splits u).map (fun p =>
    ((splits v).map (fun q => pairProd (shuffle p.1 q.1) (shuffle p.2 q.2))).flatten)).flatten

lemma perm_shuffleSplits (u v : WordXY) : List.Perm (shuffleSplits u v) (splitsShuffle u v) := by
  match u, v with
  | [], v =>
    have hsp : splits ([] : WordXY) = [([], [])] := rfl
    simp [shuffleSplits, splitsShuffle, shuffle, hsp, pairProd, flatten_map_singleton]
  | a :: u', [] =>
    have hsp : splits ([] : WordXY) = [([], [])] := rfl
    simp only [shuffleSplits, splitsShuffle, shuffle_nil_right, hsp, List.map_singleton,
      List.flatten_singleton]
    have hmap2 : (splits (a :: u')).map (fun p => pairProd [p.1] [p.2]) =
        (splits (a :: u')).map (fun p => [p]) := by
      apply List.map_congr_left
      intro p _
      simp [pairProd]
    rw [hmap2, flatten_map_singleton]
  | a :: u', b :: v' =>
    have ih1 := perm_shuffleSplits u' (b :: v')
    have ih2 := perm_shuffleSplits (a :: u') v'
    have hspu : splits (a :: u') = ([], a :: u') :: (splits u').map (consFst a) := rfl
    have hspv : splits (b :: v') = ([], b :: v') :: (splits v').map (consFst b) := rfl
    have hlhs : List.Perm (shuffleSplits (a :: u') (b :: v'))
        ((shuffle (a :: u') (b :: v')).map (fun w => ([], w)) ++
        ((shuffleSplits u' (b :: v')).map (consFst a) ++
          (shuffleSplits (a :: u') v').map (consFst b))) := by
      unfold shuffleSplits
      conv_lhs => rw [shuffle]
      rw [List.map_append, List.flatten_append]
      refine List.Perm.trans (List.Perm.append (splits_map_cons_perm a _) (splits_map_cons_perm b _)) ?_
      set H1 := (shuffle u' (b :: v')).map (fun w => ([], a :: w))
      set T1 := ((shuffle u' (b :: v')).map splits).flatten.map (consFst a)
      set H2 := (shuffle (a :: u') v').map (fun w => ([], b :: w))
      set T2 := ((shuffle (a :: u') v').map splits).flatten.map (consFst b)
      rw [← List.append_assoc (H1 ++ T1) H2 T2, List.append_assoc H1 T1 H2]
      refine List.Perm.trans (List.Perm.append_right T2 (List.Perm.append_left H1 List.perm_append_comm)) ?_
      simp only [H1, H2, T1, T2, shuffle, List.map_append, List.map_map, Function.comp_def,
        List.append_assoc]
      exact List.Perm.refl _
    have hrhs : List.Perm (splitsShuffle (a :: u') (b :: v'))
        ((shuffle (a :: u') (b :: v')).map (fun w => ([], w)) ++
        ((splitsShuffle u' (b :: v')).map (consFst a) ++
          (splitsShuffle (a :: u') v').map (consFst b))) := by
      conv_lhs =>
        unfold splitsShuffle
        rw [hspu]
        simp only [List.map_cons, List.flatten_cons, List.map_map, Function.comp_def, consFst]
      have hhead : ((splits (b :: v')).map (fun q => pairProd (shuffle [] q.1) (shuffle (a :: u') q.2))).flatten =
          (shuffle (a :: u') (b :: v')).map (fun w => ([], w)) ++
          ((splits v').map (fun q => (pairProd (shuffle [] q.1) (shuffle (a :: u') q.2)).map (consFst b))).flatten := by
        rw [hspv]
        simp only [List.map_cons, List.flatten_cons, List.map_map, Function.comp_def, consFst]
        congr 1
        · simp [shuffle, pairProd]
        · congr 1
          apply List.map_congr_left
          intro q _
          simp [shuffle, pairProd, consFst]
      rw [hhead, List.append_assoc]
      refine List.Perm.append_left _ ?_
      have htail : List.Perm ((splits u').map (fun p =>
          ((splits (b :: v')).map (fun q =>
            pairProd (shuffle (a :: p.1) q.1) (shuffle p.2 q.2))).flatten)).flatten
          ((splits u').map (fun p =>
            ((pairProd (shuffle p.1 []) (shuffle p.2 (b :: v'))).map (consFst a)) ++
            ((splits v').map (fun q =>
              (pairProd (shuffle p.1 (b :: q.1)) (shuffle p.2 q.2)).map (consFst a) ++
              (pairProd (shuffle (a :: p.1) q.1) (shuffle p.2 q.2)).map (consFst b))).flatten)).flatten := by
        apply perm_map_congr
        intro p _
        rw [hspv]
        simp only [List.map_cons, List.flatten_cons, List.map_map, Function.comp_def, consFst]
        apply List.Perm.append
        · simp [shuffle_nil_right, pairProd, consFst, Function.comp_def]
        · apply perm_map_congr
          intro q _
          exact List.Perm.of_eq (by
            rw [shuffle, pairProd_append_left, pairProd_map_cons_left, pairProd_map_cons_left])
      have hsplit : List.Perm ((splits u').map (fun p =>
          ((pairProd (shuffle p.1 []) (shuffle p.2 (b :: v'))).map (consFst a)) ++
          ((splits v').map (fun q =>
            (pairProd (shuffle p.1 (b :: q.1)) (shuffle p.2 q.2)).map (consFst a) ++
            (pairProd (shuffle (a :: p.1) q.1) (shuffle p.2 q.2)).map (consFst b))).flatten)).flatten
          (((splits u').map (fun p =>
            (pairProd (shuffle p.1 []) (shuffle p.2 (b :: v'))).map (consFst a) ++
            ((splits v').map (fun q =>
              (pairProd (shuffle p.1 (b :: q.1)) (shuffle p.2 q.2)).map (consFst a))).flatten)).flatten ++
          ((splits u').map (fun p =>
            ((splits v').map (fun q =>
              (pairProd (shuffle (a :: p.1) q.1) (shuffle p.2 q.2)).map (consFst b))).flatten)).flatten) := by
        refine List.Perm.trans ?_ (perm_flatten_map_append _ _ _)
        apply perm_map_congr
        intro p _
        rw [List.append_assoc]
        exact List.Perm.append_left _ (perm_flatten_map_append _ _ _)
      have hA : ((splits u').map (fun p =>
          (pairProd (shuffle p.1 []) (shuffle p.2 (b :: v'))).map (consFst a) ++
          ((splits v').map (fun q =>
            (pairProd (shuffle p.1 (b :: q.1)) (shuffle p.2 q.2)).map (consFst a))).flatten)).flatten =
          (splitsShuffle u' (b :: v')).map (consFst a) := by
        unfold splitsShuffle
        rw [List.map_flatten, List.map_map]
        congr 1
        apply List.map_congr_left
        intro p _
        rw [hspv]
        simp [consFst, Function.comp_def, List.map_flatten, List.map_map]
      have hB : List.Perm (((splits v').map (fun q =>
          (pairProd (shuffle [] q.1) (shuffle (a :: u') q.2)).map (consFst b))).flatten ++
          ((splits u').map (fun p =>
            ((splits v').map (fun q =>
              (pairProd (shuffle (a :: p.1) q.1) (shuffle p.2 q.2)).map (consFst b))).flatten)).flatten)
          ((splitsShuffle (a :: u') v').map (consFst b)) := by
        refine List.Perm.trans (List.Perm.append_left _ (perm_flatten_swap _ _ _)) ?_
        refine List.Perm.trans (perm_flatten_map_append _ _ _).symm ?_
        unfold splitsShuffle
        have heq : ((splits v').map (fun q =>
            (pairProd (shuffle [] q.1) (shuffle (a :: u') q.2)).map (consFst b) ++
            ((splits u').map (fun p =>
              (pairProd (shuffle (a :: p.1) q.1) (shuffle p.2 q.2)).map (consFst b))).flatten)).flatten =
            ((splits v').map (fun q =>
              ((splits (a :: u')).map (fun p =>
                (pairProd (shuffle p.1 q.1) (shuffle p.2 q.2)).map (consFst b))).flatten)).flatten := by
          congr 1
          apply List.map_congr_left
          intro q _
          rw [hspu]
          simp [consFst, Function.comp_def, List.map_flatten, List.map_map]
        rw [heq]
        refine List.Perm.trans (perm_flatten_swap _ _ _) ?_
        simp [Function.comp_def, List.map_flatten, List.map_map]
      refine List.Perm.trans (List.Perm.append_left _ (htail.trans hsplit)) ?_
      rw [hA]
      set Hb := ((splits v').map (fun q =>
        (pairProd (shuffle [] q.1) (shuffle (a :: u') q.2)).map (consFst b))).flatten
      set A := (splitsShuffle u' (b :: v')).map (consFst a)
      set B := ((splits u').map (fun p =>
        ((splits v').map (fun q =>
          (pairProd (shuffle (a :: p.1) q.1) (shuffle p.2 q.2)).map (consFst b))).flatten)).flatten
      have p1 : List.Perm (Hb ++ (A ++ B)) ((Hb ++ A) ++ B) := by
        rw [← List.append_assoc]
      have p2 : List.Perm ((Hb ++ A) ++ B) ((A ++ Hb) ++ B) :=
        List.Perm.append_right B List.perm_append_comm
      have p3 : List.Perm ((A ++ Hb) ++ B) (A ++ (Hb ++ B)) := by
        rw [List.append_assoc]
      exact p1.trans (p2.trans (p3.trans (List.Perm.append_left A hB)))
    exact hlhs.trans (List.Perm.append_left _ (List.Perm.append (ih1.map _) (ih2.map _))) |>.trans hrhs.symm
termination_by u.length + v.length

lemma deltaShuffle_mul (f g : Series XY) :
    deltaShuffle (mulSeries f g) = mulTensor (deltaShuffle f) (deltaShuffle g) := by
  funext uv
  rcases uv with ⟨u, v⟩
  have hlhs : deltaShuffle (mulSeries f g) (u, v) =
      sumRat ((shuffleSplits u v).map (fun p => f p.1 * g p.2)) := by
    simp only [deltaShuffle, shuffleSplits, sumRat_map_flatten]
    rfl
  have hrhs : mulTensor (deltaShuffle f) (deltaShuffle g) (u, v) =
      sumRat ((splitsShuffle u v).map (fun p => f p.1 * g p.2)) := by
    simp only [mulTensor, deltaShuffle, splitsShuffle, sumRat_map_flatten]
    congr 1
    apply List.map_congr_left
    intro p _
    congr 1
    apply List.map_congr_left
    intro q _
    exact (sumRat_pairProd (shuffle p.1 q.1) (shuffle p.2 q.2) f g).symm
  rw [hlhs, hrhs]
  exact sumRat_map_perm (perm_shuffleSplits u v) (fun p => f p.1 * g p.2)

/-! Part 2: deltaStuffle -/

lemma stuffle_length (u v : WordY) :
    ∀ w ∈ stuffle u v, u.length ≤ w.length ∧ v.length ≤ w.length := by
  match u, v with
  | [], v =>
    intro w hw
    simp only [stuffle, List.mem_singleton] at hw
    subst hw
    simp
  | a :: u', [] =>
    intro w hw
    simp only [stuffle, List.mem_singleton] at hw
    subst hw
    simp
  | a :: u', b :: v' =>
    intro w hw
    simp only [stuffle, List.mem_append, List.mem_map] at hw
    rcases hw with (⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩) | ⟨w', hw', rfl⟩
    · have h := stuffle_length u' (b :: v') w' hw'
      simp at h ⊢; omega
    · have h := stuffle_length (a :: u') v' w' hw'
      simp at h ⊢; omega
    · have h := stuffle_length u' v' w' hw'
      simp at h ⊢; omega

lemma stuffle_ne_nil (a b : YIdx) (u v : WordY) :
    ∀ w ∈ stuffle (a :: u) (b :: v), w ≠ [] := by
  intro w hw
  have h := stuffle_length (a :: u) (b :: v) w hw
  intro hnil
  subst hnil
  simp at h

lemma deltaStuffle_oneSeries :
    deltaStuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext uv
  rcases uv with ⟨u, v⟩
  cases u with
  | nil =>
    cases v with
    | nil => simp [deltaStuffle, stuffle, sumRat, oneSeries, pureTensor]
    | cons b v' => simp [deltaStuffle, stuffle, sumRat, oneSeries, pureTensor]
  | cons a u' =>
    cases v with
    | nil => simp [deltaStuffle, stuffle, sumRat, oneSeries, pureTensor]
    | cons b v' =>
      have hmap : (stuffle (a :: u') (b :: v')).map oneSeries =
          (stuffle (a :: u') (b :: v')).map (fun _ => (0 : ℚ)) := by
        apply List.map_congr_left
        intro w hw
        have hne := stuffle_ne_nil a b u' v' w hw
        cases w with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      simp [deltaStuffle, pureTensor, oneSeries, hmap, sumRat_map_zero]

lemma sumRat_range_eq_pair (m n a b : Nat) :
    sumRat ((List.range m).map (fun i => if i = a ∧ b = n - i then (1 : ℚ) else 0)) =
      if a < m ∧ b = n - a then 1 else 0 := by
  induction m with
  | zero => simp [sumRat]
  | succ m ih =>
    rw [List.range_succ, List.map_append, sumRat_append, ih]
    simp only [List.map_cons, List.map_nil, sumRat, add_zero]
    by_cases h1 : a < m
    · have hne : m ≠ a := by omega
      simp [h1, hne, show a < m + 1 by omega]
    · by_cases heq : m = a
      · subst heq
        simp [h1]
      · have h2 : ¬ (a < m + 1) := by omega
        simp [h1, heq, h2]

lemma deltaStuffle_gen (k : Nat) :
    deltaStuffle (genSeries (yGen k)) = stuffleGenRHS k := by
  funext uv
  rcases uv with ⟨u, v⟩
  cases u with
  | nil =>
    have hzero : sumRat ((List.range k).map (fun m =>
        pureTensor (genSeries (yGen m)) (genSeries (yGen (k - 1 - m))) ([], v))) = 0 := by
      have hmap : (List.range k).map (fun m =>
          pureTensor (genSeries (yGen m)) (genSeries (yGen (k - 1 - m))) ([], v)) =
          (List.range k).map (fun _ => (0 : ℚ)) := by
        apply List.map_congr_left
        intro m _
        simp [pureTensor, genSeries]
      rw [hmap, sumRat_map_zero]
    simp [deltaStuffle, stuffle, stuffleGenRHS, sumRat, pureTensor, genSeries, oneSeries, sumRat_map_zero]
  | cons a u' =>
    cases v with
    | nil =>
      have hzero : sumRat ((List.range k).map (fun m =>
          pureTensor (genSeries (yGen m)) (genSeries (yGen (k - 1 - m))) (a :: u', []))) = 0 := by
        have hmap : (List.range k).map (fun m =>
            pureTensor (genSeries (yGen m)) (genSeries (yGen (k - 1 - m))) (a :: u', [])) =
            (List.range k).map (fun _ => (0 : ℚ)) := by
          apply List.map_congr_left
          intro m _
          simp [pureTensor, genSeries]
        rw [hmap, sumRat_map_zero]
      simp [deltaStuffle, stuffle, stuffleGenRHS, sumRat, pureTensor, genSeries, oneSeries, sumRat_map_zero]
    | cons b v' =>
      cases u' with
      | nil =>
        cases v' with
        | nil =>
          simp only [deltaStuffle, stuffle, List.map_nil, List.map_cons, List.nil_append,
            List.cons_append, sumRat, add_zero, stuffleGenRHS, pureTensor, oneSeries, mul_zero,
            zero_mul, zero_add]
          have hlhs : genSeries (yGen k) [a, b] + (genSeries (yGen k) [b, a] + genSeries (yGen k) [YIdx.add a b]) =
              if a.pred + b.pred + 1 = k then (1 : ℚ) else 0 := by
            have h1 : genSeries (yGen k) [a, b] = 0 := by simp [genSeries]
            have h2 : genSeries (yGen k) [b, a] = 0 := by simp [genSeries]
            have h3 : genSeries (yGen k) [YIdx.add a b] = if a.pred + b.pred + 1 = k then 1 else 0 := by
              simp [genSeries, YIdx.add, yGen]
            rw [h1, h2, h3]
            ring
          rw [hlhs]
          cases k with
          | zero => simp [sumRat]
          | succ n =>
            have hterm : (List.range (n + 1)).map (fun m => genSeries (yGen m) [a] * genSeries (yGen (n + 1 - 1 - m)) [b]) =
                (List.range (n + 1)).map (fun m => if m = a.pred ∧ b.pred = n - m then (1 : ℚ) else 0) := by
              apply List.map_congr_left
              intro m _
              simp only [genSeries, yGen, List.cons.injEq, and_true, Nat.add_sub_cancel]
              rcases a with ⟨ap⟩
              rcases b with ⟨bp⟩
              simp only [YIdx.mk.injEq]
              by_cases h1 : ap = m <;> by_cases h2 : bp = n - m <;> simp [h1, h2] <;> omega
            rw [hterm, sumRat_range_eq_pair]
            rcases a with ⟨ap⟩
            rcases b with ⟨bp⟩
            by_cases h : ap + bp + 1 = n + 1
            · have hlt : ap < n + 1 ∧ bp = n - ap := by omega
              simp [h, hlt]
              omega
            · have hnlt : ¬ (ap < n + 1 ∧ bp = n - ap) := by omega
              simp [h, hnlt]
              omega
        | cons b' v'' =>
          have hmap : (stuffle [a] (b :: b' :: v'')).map (genSeries (yGen k)) =
              (stuffle [a] (b :: b' :: v'')).map (fun _ => (0 : ℚ)) := by
            apply List.map_congr_left
            intro w hw
            have hlen := stuffle_length [a] (b :: b' :: v'') w hw
            have hne : w ≠ [yGen k] := by
              intro h
              rw [h] at hlen
              simp at hlen
            simp [genSeries, hne]
          have hzero : sumRat ((List.range k).map (fun m =>
              pureTensor (genSeries (yGen m)) (genSeries (yGen (k - 1 - m))) ([a], b :: b' :: v''))) = 0 := by
            have hmap2 : (List.range k).map (fun m =>
                pureTensor (genSeries (yGen m)) (genSeries (yGen (k - 1 - m))) ([a], b :: b' :: v'')) =
                (List.range k).map (fun _ => (0 : ℚ)) := by
              apply List.map_congr_left
              intro m _
              simp [pureTensor, genSeries]
            rw [hmap2, sumRat_map_zero]
          rw [deltaStuffle, stuffleGenRHS]
          simp only [hzero, add_zero]
          simp [pureTensor, oneSeries, hmap, sumRat_map_zero]
      | cons a' u'' =>
        have hmap : (stuffle (a :: a' :: u'') (b :: v')).map (genSeries (yGen k)) =
            (stuffle (a :: a' :: u'') (b :: v')).map (fun _ => (0 : ℚ)) := by
          apply List.map_congr_left
          intro w hw
          have hlen := stuffle_length (a :: a' :: u'') (b :: v') w hw
          have hne : w ≠ [yGen k] := by
            intro h
            rw [h] at hlen
            simp at hlen
          simp [genSeries, hne]
        have hzero : sumRat ((List.range k).map (fun m =>
            pureTensor (genSeries (yGen m)) (genSeries (yGen (k - 1 - m))) (a :: a' :: u'', b :: v'))) = 0 := by
          have hmap2 : (List.range k).map (fun m =>
              pureTensor (genSeries (yGen m)) (genSeries (yGen (k - 1 - m))) (a :: a' :: u'', b :: v')) =
              (List.range k).map (fun _ => (0 : ℚ)) := by
            apply List.map_congr_left
            intro m _
            simp [pureTensor, genSeries]
          rw [hmap2, sumRat_map_zero]
        rw [deltaStuffle, stuffleGenRHS]
        simp only [hzero, add_zero]
        simp [pureTensor, oneSeries, hmap, sumRat_map_zero]

def stuffleSplits (u v : WordY) : List (WordY × WordY) :=
  ((stuffle u v).map splits).flatten

def splitsStuffle (u v : WordY) : List (WordY × WordY) :=
  ((splits u).map (fun p =>
    ((splits v).map (fun q => pairProd (stuffle p.1 q.1) (stuffle p.2 q.2))).flatten)).flatten

lemma perm_stuffleSplits (u v : WordY) : List.Perm (stuffleSplits u v) (splitsStuffle u v) := by
  match u, v with
  | [], v =>
    have hsp : splits ([] : WordY) = [([], [])] := rfl
    simp [stuffleSplits, splitsStuffle, stuffle, hsp, pairProd, flatten_map_singleton]
  | a :: u', [] =>
    have hsp : splits ([] : WordY) = [([], [])] := rfl
    simp only [stuffleSplits, splitsStuffle, stuffle_nil_right, hsp, List.map_singleton,
      List.flatten_singleton]
    have hmap2 : (splits (a :: u')).map (fun p => pairProd [p.1] [p.2]) =
        (splits (a :: u')).map (fun p => [p]) := by
      apply List.map_congr_left
      intro p _
      simp [pairProd]
    rw [hmap2, flatten_map_singleton]
  | a :: u', b :: v' =>
    have ih1 := perm_stuffleSplits u' (b :: v')
    have ih2 := perm_stuffleSplits (a :: u') v'
    have ih3 := perm_stuffleSplits u' v'
    have hspu : splits (a :: u') = ([], a :: u') :: (splits u').map (consFst a) := rfl
    have hspv : splits (b :: v') = ([], b :: v') :: (splits v').map (consFst b) := rfl
    have hlhs : List.Perm (stuffleSplits (a :: u') (b :: v'))
        ((stuffle (a :: u') (b :: v')).map (fun w => ([], w)) ++
        ((stuffleSplits u' (b :: v')).map (consFst a) ++
         ((stuffleSplits (a :: u') v').map (consFst b) ++
          (stuffleSplits u' v').map (consFst (YIdx.add a b))))) := by
      unfold stuffleSplits
      conv_lhs => rw [stuffle]
      rw [List.map_append, List.map_append, List.flatten_append, List.flatten_append]
      refine List.Perm.trans (List.Perm.append (List.Perm.append (splits_map_cons_perm a _)
        (splits_map_cons_perm b _)) (splits_map_cons_perm (YIdx.add a b) _)) ?_
      set H1 := (stuffle u' (b :: v')).map (fun w => ([], a :: w))
      set T1 := ((stuffle u' (b :: v')).map splits).flatten.map (consFst a)
      set H2 := (stuffle (a :: u') v').map (fun w => ([], b :: w))
      set T2 := ((stuffle (a :: u') v').map splits).flatten.map (consFst b)
      set H3 := (stuffle u' v').map (fun w => ([], YIdx.add a b :: w))
      set T3 := ((stuffle u' v').map splits).flatten.map (consFst (YIdx.add a b))
      have h1 : List.Perm (((H1 ++ T1) ++ (H2 ++ T2)) ++ (H3 ++ T3))
          ((H1 ++ H2) ++ (T1 ++ T2) ++ (H3 ++ T3)) := by
        rw [← List.append_assoc (H1 ++ T1) H2 T2, List.append_assoc H1 T1 H2]
        refine List.Perm.trans (List.Perm.append_right (H3 ++ T3)
          (List.Perm.append_right T2 (List.Perm.append_left H1 List.perm_append_comm))) ?_
        simp only [List.append_assoc]
        exact List.Perm.refl _
      have h2 : List.Perm ((H1 ++ H2) ++ (T1 ++ T2) ++ (H3 ++ T3))
          ((H1 ++ H2 ++ H3) ++ (T1 ++ (T2 ++ T3))) := by
        rw [List.append_assoc (H1 ++ H2) (T1 ++ T2) (H3 ++ T3),
          ← List.append_assoc (T1 ++ T2) H3 T3]
        refine List.Perm.trans (List.Perm.append_left (H1 ++ H2)
          (List.Perm.append_right T3 List.perm_append_comm)) ?_
        simp only [List.append_assoc]
        exact List.Perm.refl _
      refine (h1.trans h2).trans ?_
      simp only [H1, H2, H3, T1, T2, T3, stuffle, List.map_append, List.map_map, Function.comp_def,
        List.append_assoc]
      exact List.Perm.refl _
    have hrhs : List.Perm (splitsStuffle (a :: u') (b :: v'))
        ((stuffle (a :: u') (b :: v')).map (fun w => ([], w)) ++
        ((splitsStuffle u' (b :: v')).map (consFst a) ++
         ((splitsStuffle (a :: u') v').map (consFst b) ++
          (splitsStuffle u' v').map (consFst (YIdx.add a b))))) := by
      unfold splitsStuffle
      conv_lhs =>
        rw [hspu]
        simp only [List.map_cons, List.flatten_cons, List.map_map, Function.comp_def, consFst]
      have hhead : ((splits (b :: v')).map (fun q => pairProd (stuffle [] q.1) (stuffle (a :: u') q.2))).flatten =
          (stuffle (a :: u') (b :: v')).map (fun w => ([], w)) ++
          ((splits v').map (fun q => (pairProd (stuffle [] q.1) (stuffle (a :: u') q.2)).map (consFst b))).flatten := by
        rw [hspv]
        simp only [List.map_cons, List.flatten_cons, List.map_map, Function.comp_def, consFst]
        congr 1
        · simp [stuffle, pairProd]
        · congr 1
          apply List.map_congr_left
          intro q _
          simp [stuffle, pairProd, consFst]
      rw [hhead, List.append_assoc]
      refine List.Perm.append_left _ ?_
      have htail : List.Perm ((splits u').map (fun p =>
          ((splits (b :: v')).map (fun q =>
            pairProd (stuffle (a :: p.1) q.1) (stuffle p.2 q.2))).flatten)).flatten
          ((splits u').map (fun p =>
            ((pairProd (stuffle p.1 []) (stuffle p.2 (b :: v'))).map (consFst a)) ++
            ((splits v').map (fun q =>
              (pairProd (stuffle p.1 (b :: q.1)) (stuffle p.2 q.2)).map (consFst a) ++
              ((pairProd (stuffle (a :: p.1) q.1) (stuffle p.2 q.2)).map (consFst b) ++
               (pairProd (stuffle p.1 q.1) (stuffle p.2 q.2)).map (consFst (YIdx.add a b))))).flatten)).flatten := by
        apply perm_map_congr
        intro p _
        rw [hspv]
        simp only [List.map_cons, List.flatten_cons, List.map_map, Function.comp_def, consFst]
        apply List.Perm.append
        · simp [stuffle_nil_right, pairProd, consFst, Function.comp_def]
        · apply perm_map_congr
          intro q _
          exact List.Perm.of_eq (by
            rw [stuffle, pairProd_append_left, pairProd_append_left,
              pairProd_map_cons_left, pairProd_map_cons_left, pairProd_map_cons_left, List.append_assoc])
      have hsplit1 : List.Perm ((splits u').map (fun p =>
          ((pairProd (stuffle p.1 []) (stuffle p.2 (b :: v'))).map (consFst a)) ++
          ((splits v').map (fun q =>
            (pairProd (stuffle p.1 (b :: q.1)) (stuffle p.2 q.2)).map (consFst a) ++
            ((pairProd (stuffle (a :: p.1) q.1) (stuffle p.2 q.2)).map (consFst b) ++
             (pairProd (stuffle p.1 q.1) (stuffle p.2 q.2)).map (consFst (YIdx.add a b))))).flatten)).flatten
          (((splits u').map (fun p =>
            (pairProd (stuffle p.1 []) (stuffle p.2 (b :: v'))).map (consFst a) ++
            ((splits v').map (fun q =>
              (pairProd (stuffle p.1 (b :: q.1)) (stuffle p.2 q.2)).map (consFst a))).flatten)).flatten ++
          (((splits u').map (fun p =>
            ((splits v').map (fun q =>
              (pairProd (stuffle (a :: p.1) q.1) (stuffle p.2 q.2)).map (consFst b))).flatten)).flatten ++
           ((splits u').map (fun p =>
            ((splits v').map (fun q =>
              (pairProd (stuffle p.1 q.1) (stuffle p.2 q.2)).map (consFst (YIdx.add a b)))).flatten)).flatten)) := by
        refine List.Perm.trans ?_ (List.Perm.append_left _ (perm_flatten_map_append _ _ _))
        refine List.Perm.trans ?_ (perm_flatten_map_append _ _ _)
        apply perm_map_congr
        intro p _
        rw [List.append_assoc]
        refine List.Perm.append_left _ ?_
        refine List.Perm.trans (perm_flatten_map_append _ _ _) ?_
        exact List.Perm.append_left _ (perm_flatten_map_append _ _ _)
      have hA : ((splits u').map (fun p =>
          (pairProd (stuffle p.1 []) (stuffle p.2 (b :: v'))).map (consFst a) ++
          ((splits v').map (fun q =>
            (pairProd (stuffle p.1 (b :: q.1)) (stuffle p.2 q.2)).map (consFst a))).flatten)).flatten =
          (splitsStuffle u' (b :: v')).map (consFst a) := by
        unfold splitsStuffle
        rw [List.map_flatten, List.map_map]
        congr 1
        apply List.map_congr_left
        intro p _
        rw [hspv]
        simp [consFst, Function.comp_def, List.map_flatten, List.map_map]
      have hB : List.Perm (((splits v').map (fun q =>
          (pairProd (stuffle [] q.1) (stuffle (a :: u') q.2)).map (consFst b))).flatten ++
          ((splits u').map (fun p =>
            ((splits v').map (fun q =>
              (pairProd (stuffle (a :: p.1) q.1) (stuffle p.2 q.2)).map (consFst b))).flatten)).flatten)
          ((splitsStuffle (a :: u') v').map (consFst b)) := by
        refine List.Perm.trans (List.Perm.append_left _ (perm_flatten_swap _ _ _)) ?_
        refine List.Perm.trans (perm_flatten_map_append _ _ _).symm ?_
        unfold splitsStuffle
        have heq : ((splits v').map (fun q =>
            (pairProd (stuffle [] q.1) (stuffle (a :: u') q.2)).map (consFst b) ++
            ((splits u').map (fun p =>
              (pairProd (stuffle (a :: p.1) q.1) (stuffle p.2 q.2)).map (consFst b))).flatten)).flatten =
            ((splits v').map (fun q =>
              ((splits (a :: u')).map (fun p =>
                (pairProd (stuffle p.1 q.1) (stuffle p.2 q.2)).map (consFst b))).flatten)).flatten := by
          congr 1
          apply List.map_congr_left
          intro q _
          rw [hspu]
          simp [consFst, Function.comp_def, List.map_flatten, List.map_map]
        rw [heq]
        refine List.Perm.trans (perm_flatten_swap _ _ _) ?_
        simp [Function.comp_def, List.map_flatten, List.map_map]
      have hC : ((splits u').map (fun p =>
          ((splits v').map (fun q =>
            (pairProd (stuffle p.1 q.1) (stuffle p.2 q.2)).map (consFst (YIdx.add a b)))).flatten)).flatten =
          (splitsStuffle u' v').map (consFst (YIdx.add a b)) := by
        unfold splitsStuffle
        simp [Function.comp_def, List.map_flatten, List.map_map]
      refine List.Perm.trans (List.Perm.append_left _ (htail.trans hsplit1)) ?_
      rw [hA, hC]
      set Hb := ((splits v').map (fun q =>
        (pairProd (stuffle [] q.1) (stuffle (a :: u') q.2)).map (consFst b))).flatten
      set A := (splitsStuffle u' (b :: v')).map (consFst a)
      set B := ((splits u').map (fun p =>
        ((splits v').map (fun q =>
          (pairProd (stuffle (a :: p.1) q.1) (stuffle p.2 q.2)).map (consFst b))).flatten)).flatten
      set C := (splitsStuffle u' v').map (consFst (YIdx.add a b))
      have p1 : List.Perm (Hb ++ (A ++ (B ++ C))) ((Hb ++ A) ++ (B ++ C)) := by
        rw [← List.append_assoc]
      have p2 : List.Perm ((Hb ++ A) ++ (B ++ C)) ((A ++ Hb) ++ (B ++ C)) :=
        List.Perm.append_right _ List.perm_append_comm
      have p3 : List.Perm ((A ++ Hb) ++ (B ++ C)) (A ++ ((Hb ++ B) ++ C)) := by
        simp only [List.append_assoc]
        exact List.Perm.refl _
      have p4 : List.Perm (A ++ ((Hb ++ B) ++ C)) (A ++ ((splitsStuffle (a :: u') v').map (consFst b) ++ C)) :=
        List.Perm.append_left A (List.Perm.append_right C hB)
      exact p1.trans (p2.trans (p3.trans p4))
    exact hlhs.trans (List.Perm.append_left _
      (List.Perm.append (ih1.map _) (List.Perm.append (ih2.map _) (ih3.map _)))) |>.trans hrhs.symm
termination_by u.length + v.length

lemma deltaStuffle_mul (f g : Series YIdx) :
    deltaStuffle (mulSeries f g) = mulTensor (deltaStuffle f) (deltaStuffle g) := by
  funext uv
  rcases uv with ⟨u, v⟩
  have hlhs : deltaStuffle (mulSeries f g) (u, v) =
      sumRat ((stuffleSplits u v).map (fun p => f p.1 * g p.2)) := by
    simp only [deltaStuffle, stuffleSplits, sumRat_map_flatten]
    rfl
  have hrhs : mulTensor (deltaStuffle f) (deltaStuffle g) (u, v) =
      sumRat ((splitsStuffle u v).map (fun p => f p.1 * g p.2)) := by
    simp only [mulTensor, deltaStuffle, splitsStuffle, sumRat_map_flatten]
    congr 1
    apply List.map_congr_left
    intro p _
    congr 1
    apply List.map_congr_left
    intro q _
    exact (sumRat_pairProd (stuffle p.1 q.1) (stuffle p.2 q.2) f g).symm
  rw [hlhs, hrhs]
  exact sumRat_map_perm (perm_stuffleSplits u v) (fun p => f p.1 * g p.2)

/-! Part 3: piYtilde formula -/

lemma encodeGen_append_eq (n m : Nat) (r₁ r₂ : WordXY) :
    List.replicate n XY.x ++ [XY.y] ++ r₁ = List.replicate m XY.x ++ [XY.y] ++ r₂ →
      n = m ∧ r₁ = r₂ := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m' => simp [List.replicate_succ]
  | succ n' ih =>
    cases m with
    | zero => simp [List.replicate_succ]
    | succ m' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and]
      intro h
      have ⟨hn, hr⟩ := ih m' h
      exact ⟨congrArg Nat.succ hn, hr⟩

lemma encodeWord_inj (w₁ w₂ : WordY) (h : encodeWord w₁ = encodeWord w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons g₂ w₂' =>
      simp only [encodeWord, List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons,
        encodeGen] at h
      have hne : (List.replicate g₂.pred XY.x ++ [XY.y]) ++ encodeWord w₂' ≠ [] := by simp
      exact absurd h.symm hne
  | cons g₁ w₁' ih =>
    cases w₂ with
    | nil =>
      simp only [encodeWord, List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons,
        encodeGen] at h
      have hne : (List.replicate g₁.pred XY.x ++ [XY.y]) ++ encodeWord w₁' ≠ [] := by simp
      exact absurd h hne
    | cons g₂ w₂' =>
      simp only [encodeWord, List.map_cons, List.flatten_cons, encodeGen] at h
      have ⟨hpred, htail⟩ := encodeGen_append_eq g₁.pred g₂.pred _ _ h
      have hg : g₁ = g₂ := by
        rcases g₁ with ⟨p₁⟩
        rcases g₂ with ⟨p₂⟩
        congr 1
      subst hg
      congr 1
      exact ih w₂' htail

lemma encodeWord_empty_or_ends_y (v : WordY) :
    encodeWord v = [] ∨ ∃ p : WordXY, encodeWord v = p ++ [XY.y] := by
  induction v with
  | nil => left; rfl
  | cons g vs ih =>
    rcases ih with hnil | ⟨p, hp⟩
    · right
      refine ⟨List.replicate g.pred XY.x, ?_⟩
      change encodeGen g ++ encodeWord vs = List.replicate g.pred XY.x ++ [XY.y]
      rw [hnil, List.append_nil]
      rfl
    · right
      refine ⟨encodeGen g ++ p, ?_⟩
      change encodeGen g ++ encodeWord vs = (encodeGen g ++ p) ++ [XY.y]
      rw [hp, List.append_assoc]

lemma append_y_ne_append_x (p q : WordXY) : p ++ [XY.y] ≠ q ++ [XY.x] := by
  intro h
  have hrev := congrArg List.reverse h
  simp at hrev

lemma encodeWord_ne_append_replicate_x_succ (v w : WordY) (k : Nat) :
    encodeWord v ≠ encodeWord w ++ List.replicate (k + 1) XY.x := by
  have hrep : List.replicate (k + 1) XY.x = List.replicate k XY.x ++ [XY.x] := by
    clear v w
    induction k with
    | zero => rfl
    | succ k ih =>
      conv_lhs => rw [List.replicate_succ, ih]
      rw [List.replicate_succ, List.cons_append]
  rw [hrep, ← List.append_assoc]
  rcases encodeWord_empty_or_ends_y v with hnil | ⟨p, hp⟩
  · rw [hnil]
    simp
  · rw [hp]
    exact append_y_ne_append_x p (encodeWord w ++ List.replicate k XY.x)

lemma piYtilde_formula (w : WordY) (k : Nat) :
    piYtilde (fun u => if u = encodeWord w ++ List.replicate k XY.x then 1 else 0) =
      if k = 0 then (fun v => if v = w then 1 else 0) else zeroSeries := by
  cases k with
  | zero =>
    funext v
    simp only [piYtilde, List.replicate_zero, List.append_nil, ↓reduceIte]
    by_cases hv : v = w
    · subst hv; simp
    · have hne : encodeWord v ≠ encodeWord w := fun h => hv (encodeWord_inj v w h)
      simp [hv, hne]
  | succ k' =>
    funext v
    simp only [piYtilde, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zeroSeries]
    have hne := encodeWord_ne_append_replicate_x_succ v w k'
    simp [hne]

/-! Part 4: Dual series EDS map -/

lemma corrTerm_oneSeries : corrTerm oneSeries = zeroSeries := by
  funext w
  simp only [corrTerm, zeroSeries]
  split_ifs with h
  · simp only [isY1PowerGe2, Bool.and_eq_true, decide_eq_true_eq] at h
    have hlen : 1 ≤ w.length - 1 := by omega
    have hne : List.replicate (w.length - 1) XY.x ++ [XY.y] ≠ [] := by simp
    cases hrep : List.replicate (w.length - 1) XY.x ++ [XY.y] with
    | nil => exact absurd hrep hne
    | cons _ _ => simp [oneSeries]
  · rfl

lemma powDualSeries_zero_fst (g : Series YIdx) :
    ∀ k : Nat, 1 ≤ k →
      powDualSeries (zeroSeries, g) k =
        if k = 1 then (zeroSeries, g) else (zeroSeries, zeroSeries) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [powDualSeries, oneDualSeries, mulDualSeries, mulSeries_zero_left,
        mulSeries_one_right, ↓reduceIte]
      congr 1
      funext w
      simp [addSeries, zeroSeries]
    | succ k' =>
      have hk' : 1 ≤ k' + 1 := by omega
      have ihk := ih hk'
      have hne : k' + 1 + 1 ≠ 1 := by omega
      rw [powDualSeries, ihk]
      simp only [mulDualSeries, hne, ↓reduceIte]
      split_ifs <;>
        simp [mulSeries_zero_left, mulSeries_zero_right] <;>
        (try (congr 1; funext w; simp [addSeries, zeroSeries]))

lemma piYtilde_oneSeries : piYtilde oneSeries = oneSeries := by
  funext w
  cases w with
  | nil => rfl
  | cons a ws =>
    simp only [piYtilde, oneSeries]
    have hne : encodeWord (a :: ws) ≠ [] := by
      simp [encodeWord, encodeGen]
    cases h : encodeWord (a :: ws) with
    | nil => exact absurd h hne
    | cons _ _ => rfl

lemma gammaFactorDual_one (f : Series XY) :
    gammaFactorDual (oneSeries, f) = (oneSeries, corrTerm f) := by
  simp only [gammaFactorDual, corrTerm_oneSeries, expDualSeries]
  ext w
  · have hsum : ∀ n : Nat,
        sumRat ((List.range (n + 1)).map (fun k =>
          (powDualSeries (zeroSeries, corrTerm f) k).1 w / (factNat k : ℚ))) =
        oneSeries w := by
      intro n
      have hr : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
        rw [List.range_succ_eq_map]
      rw [hr, List.map_cons, sumRat]
      have htail : ((List.range n).map (· + 1)).map (fun k =>
          (powDualSeries (zeroSeries, corrTerm f) k).1 w / (factNat k : ℚ)) =
          ((List.range n).map (· + 1)).map (fun _ => (0 : ℚ)) := by
        apply List.map_congr_left
        intro k hk
        simp only [List.mem_map] at hk
        rcases hk with ⟨m, _, rfl⟩
        rw [powDualSeries_zero_fst (corrTerm f) (m + 1) (by omega)]
        split_ifs <;> simp [zeroSeries]
      rw [htail, sumRat_map_zero, add_zero]
      simp [powDualSeries, oneDualSeries, factNat]
    exact hsum w.length
  · cases w with
    | nil =>
      simp [powDualSeries, oneDualSeries, zeroSeries, corrTerm, isY1PowerGe2, sumRat, factNat]
    | cons a ws =>
      have hr : List.range ((a :: ws).length + 1) = 0 :: 1 :: (List.range ws.length).map (· + 2) := by
        simp only [List.length_cons]
        rw [List.range_succ_eq_map]
        congr 1
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      dsimp only
      rw [hr, List.map_cons, List.map_cons, sumRat, sumRat]
      have h0 : (powDualSeries (zeroSeries, corrTerm f) 0).2 (a :: ws) / (factNat 0 : ℚ) = 0 := by
        simp [powDualSeries, oneDualSeries, zeroSeries]
      have h1 : (powDualSeries (zeroSeries, corrTerm f) 1).2 (a :: ws) / (factNat 1 : ℚ) =
          corrTerm f (a :: ws) := by
        rw [powDualSeries_zero_fst (corrTerm f) 1 (le_refl 1)]
        simp [factNat]
      have htail : ((List.range ws.length).map (· + 2)).map (fun k =>
          (powDualSeries (zeroSeries, corrTerm f) k).2 (a :: ws) / (factNat k : ℚ)) =
          ((List.range ws.length).map (· + 2)).map (fun _ => (0 : ℚ)) := by
        apply List.map_congr_left
        intro k hk
        simp only [List.mem_map] at hk
        rcases hk with ⟨m, _, rfl⟩
        rw [powDualSeries_zero_fst (corrTerm f) (m + 2) (by omega)]
        have hne : m + 2 ≠ 1 := by omega
        simp [hne, zeroSeries]
      rw [h0, h1, htail, sumRat_map_zero]
      ring

lemma edsMapDual_one (f : Series XY) : edsMapDual (oneSeries, f) = (oneSeries, piY f) := by
  simp only [edsMapDual, gammaFactorDual_one, piYtilde_oneSeries, mulDualSeries,
    mulSeries_one_left, mulSeries_one_right, piY]

lemma isGroupLikeShuffleDual_iff (f : Series XY) :
    IsGroupLikeShuffleDual (oneSeries, f) ↔ IsPrimShuffle f := by
  simp only [IsGroupLikeShuffleDual, pureDualTensor, IsPrimShuffle, Prod.mk.injEq,
    deltaShuffle_oneSeries, true_and]
  rw [addTensor_comm (pureTensor oneSeries f) (pureTensor f oneSeries)]

lemma isGroupLikeStuffleDual_iff (f : Series XY) :
    IsGroupLikeStuffleDual (edsMapDual (oneSeries, f)) ↔ IsPrimStuffle (piY f) := by
  rw [edsMapDual_one f]
  simp only [IsGroupLikeStuffleDual, pureDualTensor, IsPrimStuffle, Prod.mk.injEq,
    deltaStuffle_oneSeries, true_and]
  rw [addTensor_comm (pureTensor oneSeries (piY f)) (pureTensor (piY f) oneSeries)]

/-! Part 5: Obstruction and comparison -/

lemma encodeWord_replicate_y1 (n : Nat) :
    encodeWord (List.replicate n y1) = List.replicate n XY.y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, encodeWord, List.map_cons, List.flatten_cons]
    change encodeGen y1 ++ encodeWord (List.replicate n y1) = XY.y :: List.replicate n XY.y
    rw [ih]
    rfl

lemma shuffle_singleton_y_replicate_y (m : Nat) :
    shuffle [XY.y] (List.replicate m XY.y) =
      List.replicate (m + 1) (List.replicate (m + 1) XY.y) := by
  induction m with
  | zero => simp [shuffle]
  | succ m ih =>
    rw [List.replicate_succ, shuffle, ih]
    simp only [shuffle, List.map_singleton, List.map_replicate, List.singleton_append]
    rfl

lemma piYtilde_primShuffle_y1_pow (f : Series XY) (hf : IsPrimShuffle f) (n : Nat) (hn : 2 ≤ n) :
    piYtilde f (List.replicate n y1) = 0 := by
  rw [piYtilde, encodeWord_replicate_y1]
  have hprim := congrFun hf ([XY.y], List.replicate (n - 1) XY.y)
  have h1 : oneSeries [XY.y] = 0 := rfl
  have h2 : oneSeries (List.replicate (n - 1) XY.y) = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
    rw [hm, List.replicate_succ]
    rfl
  simp only [addTensor, pureTensor, h1, h2, mul_zero, zero_mul, add_zero] at hprim
  rw [deltaShuffle, shuffle_singleton_y_replicate_y] at hprim
  have hrep : (List.replicate (n - 1 + 1) (List.replicate (n - 1 + 1) XY.y)).map f =
      List.replicate (n - 1 + 1) (f (List.replicate (n - 1 + 1) XY.y)) := List.map_replicate
  rw [hrep, sumRat_replicate, show n - 1 + 1 = n by omega] at hprim
  have hne : (n : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : n ≠ 0)
  exact (mul_eq_zero.mp hprim).resolve_left hne

lemma primStuffle_y1_y1 (g : Series YIdx) (hg : IsPrimStuffle g) :
    g [y1, y1] = -(1 / 2 : ℚ) * g [y2] := by
  have h := congrFun hg ([y1], [y1])
  have hy : YIdx.add y1 y1 = y2 := rfl
  have h1 : oneSeries [y1] = 0 := rfl
  simp only [deltaStuffle, stuffle, List.map_nil, List.map_cons, List.nil_append,
    List.cons_append, sumRat, add_zero, hy, addTensor, pureTensor, h1, mul_zero, zero_mul] at h
  linarith

lemma not_primStuffle_piYtilde (f : Series XY) (hf : IsPrimShuffle f) (hxy : f [XY.x, XY.y] ≠ 0) :
    ¬ IsPrimStuffle (piYtilde f) := by
  intro hg
  have h1 : piYtilde f [y1, y1] = 0 := by
    simpa using piYtilde_primShuffle_y1_pow f hf 2 (le_refl 2)
  have h2 : piYtilde f [y1, y1] = -(1 / 2 : ℚ) * piYtilde f [y2] :=
    primStuffle_y1_y1 (piYtilde f) hg
  have h3 : piYtilde f [y2] = f [XY.x, XY.y] := rfl
  rw [h1, h3] at h2
  apply hxy
  linarith

/-! Part 6: Explicit Lie elements f2 and f3 -/

lemma isPrimShuffle_sub (f g : Series XY) (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) :
    IsPrimShuffle (subSeries f g) := by
  unfold IsPrimShuffle at *
  rw [deltaShuffle_sub, hf, hg]
  funext uv
  simp [subTensor, addTensor, pureTensor, subSeries]
  ring

lemma isPrimShuffle_bracket (f g : Series XY) (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) :
    IsPrimShuffle (bracketSeries f g) := by
  unfold IsPrimShuffle at *
  rw [bracketSeries, deltaShuffle_sub, deltaShuffle_mul, deltaShuffle_mul, hf, hg]
  simp only [mulTensor_add_left, mulTensor_add_right, mulTensor_pureTensor,
    mulSeries_one_left, mulSeries_one_right]
  funext uv
  simp [subTensor, addTensor, pureTensor, subSeries]
  ring

lemma isPrimShuffle_f2 : IsPrimShuffle f2 :=
  isPrimShuffle_bracket lieX lieY (deltaShuffle_gen XY.x) (deltaShuffle_gen XY.y)

lemma isPrimShuffle_f3 : IsPrimShuffle f3 :=
  isPrimShuffle_sub (bracketSeries lieX f2) (bracketSeries lieY f2)
    (isPrimShuffle_bracket lieX f2 (deltaShuffle_gen XY.x) isPrimShuffle_f2)
    (isPrimShuffle_bracket lieY f2 (deltaShuffle_gen XY.y) isPrimShuffle_f2)

lemma mulSeries_word_nil {α : Type} (g : Series α) :
    mulSeries (fun v => if v = ([] : List α) then (1 : ℚ) else 0) g = g := by
  have h : (fun v => if v = ([] : List α) then (1 : ℚ) else 0) = oneSeries := by
    funext v; cases v <;> rfl
  rw [h, mulSeries_one_left]

lemma mulSeries_word_cons_nil {α : Type} [DecidableEq α] (a : α) (us : List α) (g : Series α) :
    mulSeries (fun v => if v = a :: us then (1 : ℚ) else 0) g [] = 0 := by
  simp [mulSeries, splits, sumRat]

lemma mulSeries_word_cons_cons {α : Type} [DecidableEq α]
    (a b : α) (us bs : List α) (g : Series α) :
    mulSeries (fun v => if v = a :: us then (1 : ℚ) else 0) g (b :: bs) =
      if b = a then mulSeries (fun v => if v = us then (1 : ℚ) else 0) g bs else 0 := by
  simp only [mulSeries, splits, List.map_cons, sumRat]
  have hnil : (if ([] : List α) = a :: us then (1 : ℚ) else 0) = 0 := by simp
  rw [hnil, zero_mul, zero_add]
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceIte, List.map_map, Function.comp_def, List.cons.injEq, true_and]
  · simp only [hba, ↓reduceIte, List.map_map, Function.comp_def]
    have hzero : (splits bs).map (fun x => (if b :: x.1 = a :: us then (1 : ℚ) else 0) * g x.2) =
        (splits bs).map (fun _ => (0 : ℚ)) := by
      apply List.map_congr_left
      intro p _
      simp [hba]
    rw [hzero, sumRat_map_zero]

lemma mulSeries_genSeries_left {α : Type} [DecidableEq α] (a : α) (g : Series α) (w : List α) :
    mulSeries (genSeries a) g w =
      match w with
      | [] => 0
      | b :: bs => if b = a then g bs else 0 := by
  have hgen : genSeries a = fun v => if v = [a] then (1 : ℚ) else 0 := rfl
  rw [hgen]
  cases w with
  | nil => exact mulSeries_word_cons_nil a [] g
  | cons b bs =>
    rw [mulSeries_word_cons_cons, mulSeries_word_nil]

lemma mulSeries_genSeries_pair {α : Type} [DecidableEq α] (a b : α) (w : List α) :
    mulSeries (genSeries a) (genSeries b) w = if w = [a, b] then 1 else 0 := by
  rw [mulSeries_genSeries_left]
  cases w with
  | nil => simp
  | cons c cs =>
    cases cs with
    | nil => simp [genSeries]
    | cons d ds =>
      cases ds with
      | nil =>
        simp only [genSeries, List.cons.injEq, and_true]
        by_cases hc : c = a <;> by_cases hd : d = b <;> simp [hc, hd]
      | cons e es => simp [genSeries]

lemma mulSeries_pair_genSeries {α : Type} [DecidableEq α] (a b c : α) (w : List α) :
    mulSeries (fun v => if v = [a, b] then (1 : ℚ) else 0) (genSeries c) w =
      if w = [a, b, c] then 1 else 0 := by
  cases w with
  | nil => exact mulSeries_word_cons_nil a [b] (genSeries c)
  | cons x xs =>
    rw [mulSeries_word_cons_cons]
    cases xs with
    | nil =>
      by_cases hx : x = a
      · simp [hx, mulSeries_word_cons_nil]
      · simp [hx]
    | cons y ys =>
      by_cases hx : x = a
      · subst hx
        simp only [↓reduceIte, mulSeries_word_cons_cons, mulSeries_word_nil]
        cases ys with
        | nil =>
          by_cases hy : y = b <;> simp [hy, genSeries]
        | cons z zs =>
          cases zs with
          | nil =>
            by_cases hy : y = b <;> by_cases hz : z = c <;> simp [hy, hz, genSeries]
          | cons u us =>
            by_cases hy : y = b <;> simp [hy, genSeries]
      · simp [hx]

@[simp] lemma xy_ne : XY.x ≠ XY.y := fun h => XY.noConfusion h
@[simp] lemma yx_ne : XY.y ≠ XY.x := fun h => XY.noConfusion h

lemma f2_formula (w : WordXY) :
    f2 w = (if w = [XY.x, XY.y] then 1 else 0) - (if w = [XY.y, XY.x] then 1 else 0) := by
  simp only [f2, bracketSeries, subSeries, lieX, lieY, mulSeries_genSeries_pair]

lemma f2_xy_ne_zero : f2 [XY.x, XY.y] ≠ 0 := by
  simp [f2_formula]

lemma f3_formula (w : WordXY) :
    f3 w =
      (if w = [XY.x, XY.x, XY.y] then 1 else 0) -
      2 * (if w = [XY.x, XY.y, XY.x] then 1 else 0) +
      (if w = [XY.y, XY.x, XY.x] then 1 else 0) +
      (if w = [XY.x, XY.y, XY.y] then 1 else 0) -
      2 * (if w = [XY.y, XY.x, XY.y] then 1 else 0) +
      (if w = [XY.y, XY.y, XY.x] then 1 else 0) := by
  have hf2 : f2 = subSeries (fun v => if v = [XY.x, XY.y] then 1 else 0)
      (fun v => if v = [XY.y, XY.x] then 1 else 0) := funext f2_formula
  have hxf2 : mulSeries lieX f2 w =
      (if w = [XY.x, XY.x, XY.y] then 1 else 0) - (if w = [XY.x, XY.y, XY.x] then 1 else 0) := by
    rw [hf2, mulSeries_sub_right, subSeries, lieX, mulSeries_genSeries_left, mulSeries_genSeries_left]
    cases w with
    | nil => simp
    | cons a as =>
      cases as with
      | nil => simp
      | cons b bs =>
        cases bs with
        | nil => simp
        | cons c cs =>
          cases cs with
          | nil =>
            cases a <;> cases b <;> cases c <;> simp
          | cons _ _ =>
            cases a <;> simp
  have hf2x : mulSeries f2 lieX w =
      (if w = [XY.x, XY.y, XY.x] then 1 else 0) - (if w = [XY.y, XY.x, XY.x] then 1 else 0) := by
    rw [hf2, mulSeries_sub_left, subSeries, lieX, mulSeries_pair_genSeries, mulSeries_pair_genSeries]
  have hyf2 : mulSeries lieY f2 w =
      (if w = [XY.y, XY.x, XY.y] then 1 else 0) - (if w = [XY.y, XY.y, XY.x] then 1 else 0) := by
    rw [hf2, mulSeries_sub_right, subSeries, lieY, mulSeries_genSeries_left, mulSeries_genSeries_left]
    cases w with
    | nil => simp
    | cons a as =>
      cases as with
      | nil => simp
      | cons b bs =>
        cases bs with
        | nil => simp
        | cons c cs =>
          cases cs with
          | nil =>
            cases a <;> cases b <;> cases c <;> simp
          | cons _ _ =>
            cases a <;> simp
  have hf2y : mulSeries f2 lieY w =
      (if w = [XY.x, XY.y, XY.y] then 1 else 0) - (if w = [XY.y, XY.x, XY.y] then 1 else 0) := by
    rw [hf2, mulSeries_sub_left, subSeries, lieY, mulSeries_pair_genSeries, mulSeries_pair_genSeries]
  simp only [f3, bracketSeries, subSeries, hxf2, hf2x, hyf2, hf2y]
  ring

lemma not_primStuffle_piYtilde_f3 : ¬ IsPrimStuffle (piYtilde f3) := by
  intro hg
  have h := congrFun hg ([y1], [y1, y1])
  have h1 : oneSeries [y1] = 0 := rfl
  have h2 : oneSeries [y1, y1] = 0 := rfl
  simp only [deltaStuffle, stuffle, List.map_nil, List.map_cons, List.nil_append,
    List.cons_append, sumRat, add_zero, addTensor, pureTensor, h1, h2, mul_zero, zero_mul] at h
  have hy111 : piYtilde f3 [y1, y1, y1] = 0 := by
    simp [piYtilde, f3_formula, encodeWord, encodeGen, y1]
  have hy21 : piYtilde f3 [YIdx.add y1 y1, y1] = 1 := by
    simp [piYtilde, f3_formula, encodeWord, encodeGen, YIdx.add, y1]
  have hy12 : piYtilde f3 [y1, YIdx.add y1 y1] = -2 := by
    simp [piYtilde, f3_formula, encodeWord, encodeGen, YIdx.add, y1]
  rw [hy111, hy21, hy12] at h
  norm_num at h

lemma piY_f2_formula :
    piY f2 = subSeries (genSeries y2) (smulSeries (1 / 2 : ℚ) (mulSeries (genSeries y1) (genSeries y1))) := by
  funext w
  simp only [piY, addSeries, subSeries, smulSeries, mulSeries_genSeries_pair]
  by_cases hw2 : w = [y2]
  · subst hw2
    simp only [piYtilde, corrTerm, isY1PowerGe2, List.length_singleton, Nat.not_ofNat_le_one,
      decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero, genSeries]
    simp [f2_formula, encodeWord, encodeGen, y2]
  · by_cases hw11 : w = [y1, y1]
    · subst hw11
      have hf2yy : piYtilde f2 [y1, y1] = 0 := by
        simp [piYtilde, encodeWord, encodeGen, y1, f2_formula]
      have hcorr : corrTerm f2 [y1, y1] = -(1 / 2 : ℚ) := by
        simp only [corrTerm, isY1PowerGe2, y1, List.length_cons, List.length_nil, le_refl,
          decide_true, List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, Nat.add_sub_cancel]
        simp [f2_formula]
        norm_num
      rw [hf2yy, hcorr]
      simp [genSeries, hw2]
    · have htilde : piYtilde f2 w = 0 := by
        simp only [piYtilde, f2_formula]
        have hne1 : encodeWord w ≠ [XY.x, XY.y] := by
          intro h
          exact hw2 (encodeWord_inj w [y2] h)
        have hne2 : encodeWord w ≠ [XY.y, XY.x] := by
          intro h
          have h' : encodeWord w = encodeWord [y1] ++ List.replicate 1 XY.x := h
          exact encodeWord_ne_append_replicate_x_succ w [y1] 0 h'
        simp [hne1, hne2]
      have hcorr : corrTerm f2 w = 0 := by
        simp only [corrTerm]
        split_ifs with h
        · simp only [isY1PowerGe2, Bool.and_eq_true, decide_eq_true_eq] at h
          have hlen3 : 3 ≤ w.length := by
            rcases h with ⟨hlen, hall⟩
            by_contra hlt
            have hlen2 : w.length = 2 := by omega
            cases w with
            | nil => simp at hlen2
            | cons a as =>
              cases as with
              | nil => simp at hlen2
              | cons b bs =>
                cases bs with
                | nil =>
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                    decide_eq_true_eq] at hall
                  rcases hall with ⟨rfl, rfl⟩
                  exact hw11 rfl
                | cons _ _ => simp at hlen2
          have hlenw : (List.replicate (w.length - 1) XY.x ++ [XY.y]).length = w.length := by
            simp; omega
          have hne1 : List.replicate (w.length - 1) XY.x ++ [XY.y] ≠ [XY.x, XY.y] := by
            intro heq
            have := congrArg List.length heq
            rw [hlenw] at this
            simp at this
            omega
          have hne2 : List.replicate (w.length - 1) XY.x ++ [XY.y] ≠ [XY.y, XY.x] := by
            intro heq
            have := congrArg List.length heq
            rw [hlenw] at this
            simp at this
            omega
          rw [f2_formula]
          simp [hne1, hne2]
        · rfl
      rw [htilde, hcorr]
      simp [genSeries, hw2, hw11]

lemma deltaStuffle_y1 :
    deltaStuffle (genSeries y1) =
      addTensor (pureTensor (genSeries y1) oneSeries) (pureTensor oneSeries (genSeries y1)) := by
  change deltaStuffle (genSeries (yGen 0)) = _
  rw [deltaStuffle_gen 0]
  funext uv
  simp [stuffleGenRHS, sumRat, y1, yGen, addTensor]

lemma deltaStuffle_y2 :
    deltaStuffle (genSeries y2) =
      addTensor (addTensor (pureTensor (genSeries y2) oneSeries) (pureTensor oneSeries (genSeries y2)))
        (pureTensor (genSeries y1) (genSeries y1)) := by
  change deltaStuffle (genSeries (yGen 1)) = _
  rw [deltaStuffle_gen 1]
  funext uv
  simp [stuffleGenRHS, List.range_succ, sumRat, y1, y2, yGen, addTensor]

lemma deltaStuffle_y3 :
    deltaStuffle (genSeries (yGen 2)) =
      addTensor (addTensor (pureTensor (genSeries (yGen 2)) oneSeries)
        (pureTensor oneSeries (genSeries (yGen 2))))
        (addTensor (pureTensor (genSeries y1) (genSeries y2))
          (pureTensor (genSeries y2) (genSeries y1))) := by
  rw [deltaStuffle_gen 2]
  funext uv
  simp [stuffleGenRHS, List.range_succ, sumRat, y1, y2, yGen, addTensor]

lemma isPrimStuffle_piY_f2 : IsPrimStuffle (piY f2) := by
  unfold IsPrimStuffle
  rw [piY_f2_formula, deltaStuffle_sub, deltaStuffle_smul, deltaStuffle_mul,
    deltaStuffle_y1, deltaStuffle_y2]
  simp only [mulTensor_add_left, mulTensor_add_right, mulTensor_pureTensor,
    mulSeries_one_left, mulSeries_one_right]
  funext uv
  simp [subTensor, smulTensor, addTensor, pureTensor, subSeries, smulSeries]
  ring

lemma piY_f3_formula :
    piY f3 =
      addSeries
        (addSeries (genSeries (yGen 2))
          (subSeries (mulSeries (genSeries y2) (genSeries y1))
            (smulSeries 2 (mulSeries (genSeries y1) (genSeries y2)))))
        (smulSeries (1 / 3 : ℚ)
          (mulSeries (genSeries y1) (mulSeries (genSeries y1) (genSeries y1)))) := by
  funext w
  have hpair11 : mulSeries (genSeries y1) (genSeries y1) =
      fun v => if v = [y1, y1] then (1 : ℚ) else 0 :=
    funext (mulSeries_genSeries_pair y1 y1)
  have hcube : mulSeries (genSeries y1) (mulSeries (genSeries y1) (genSeries y1)) w =
      if w = [y1, y1, y1] then 1 else 0 := by
    rw [hpair11, mulSeries_genSeries_left]
    cases w with
    | nil => simp
    | cons a as =>
      cases as with
      | nil => simp
      | cons b bs =>
        cases bs with
        | nil => simp
        | cons c cs =>
          cases cs with
          | nil =>
            by_cases ha : a = y1 <;> by_cases hb : b = y1 <;> by_cases hc : c = y1 <;>
              simp [ha, hb, hc]
          | cons _ _ =>
            by_cases ha : a = y1 <;> simp [ha]
  simp only [piY, addSeries, subSeries, smulSeries, hcube, mulSeries_genSeries_pair]
  have htilde : piYtilde f3 w =
      (if w = [yGen 2] then 1 else 0) +
      (if w = [y2, y1] then 1 else 0) -
      2 * (if w = [y1, y2] then 1 else 0) := by
    simp only [piYtilde, f3_formula]
    have e1 : encodeWord w = [XY.x, XY.x, XY.y] ↔ w = [yGen 2] :=
      ⟨fun h => encodeWord_inj w [yGen 2] h, fun h => by subst h; rfl⟩
    have e2 : encodeWord w = [XY.x, XY.y, XY.x] ↔ False :=
      ⟨fun h => encodeWord_ne_append_replicate_x_succ w [y2] 0 h, False.elim⟩
    have e3 : encodeWord w = [XY.y, XY.x, XY.x] ↔ False :=
      ⟨fun h => encodeWord_ne_append_replicate_x_succ w [y1] 1 h, False.elim⟩
    have e4 : encodeWord w = [XY.x, XY.y, XY.y] ↔ w = [y2, y1] :=
      ⟨fun h => encodeWord_inj w [y2, y1] h, fun h => by subst h; rfl⟩
    have e5 : encodeWord w = [XY.y, XY.x, XY.y] ↔ w = [y1, y2] :=
      ⟨fun h => encodeWord_inj w [y1, y2] h, fun h => by subst h; rfl⟩
    have e6 : encodeWord w = [XY.y, XY.y, XY.x] ↔ False :=
      ⟨fun h => encodeWord_ne_append_replicate_x_succ w [y1, y1] 0 h, False.elim⟩
    simp only [e1, e2, e3, e4, e5, e6]
    norm_num
  have hcorr : corrTerm f3 w = if w = [y1, y1, y1] then (1 / 3 : ℚ) else 0 := by
    by_cases hw3 : w = [y1, y1, y1]
    · subst hw3
      simp only [corrTerm, isY1PowerGe2, y1, List.length_cons, List.length_nil,
        show 2 ≤ 3 by omega, decide_true, List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte,
        Nat.add_sub_cancel, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append]
      simp [f3_formula]
    · simp only [hw3, ↓reduceIte, corrTerm]
      split_ifs with h
      · simp only [isY1PowerGe2, Bool.and_eq_true, decide_eq_true_eq] at h
        have hlen_ne3 : w.length ≠ 3 := by
          intro hlen3
          rcases h with ⟨_, hall⟩
          cases w with
          | nil => simp at hlen3
          | cons a as =>
            cases as with
            | nil => simp at hlen3
            | cons b bs =>
              cases bs with
              | nil => simp at hlen3
              | cons c cs =>
                cases cs with
                | nil =>
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                    decide_eq_true_eq] at hall
                  rcases hall with ⟨rfl, rfl, rfl⟩
                  exact hw3 rfl
                | cons _ _ => simp at hlen3
        have hlenw : (List.replicate (w.length - 1) XY.x ++ [XY.y]).length = w.length := by
          simp; omega
        have hne_len3 : ∀ u : WordXY, u.length = 3 →
            List.replicate (w.length - 1) XY.x ++ [XY.y] ≠ u := by
          intro u hu heq
          have := congrArg List.length heq
          rw [hlenw, hu] at this
          exact hlen_ne3 this
        simp [f3_formula, hne_len3 [XY.x, XY.x, XY.y] rfl, hne_len3 [XY.x, XY.y, XY.x] rfl,
          hne_len3 [XY.y, XY.x, XY.x] rfl, hne_len3 [XY.x, XY.y, XY.y] rfl,
          hne_len3 [XY.y, XY.x, XY.y] rfl, hne_len3 [XY.y, XY.y, XY.x] rfl]
      · rfl
  rw [htilde, hcorr]
  simp [genSeries]
  ring

lemma isPrimStuffle_piY_f3 : IsPrimStuffle (piY f3) := by
  unfold IsPrimStuffle
  rw [piY_f3_formula, deltaStuffle_add, deltaStuffle_add, deltaStuffle_sub,
    deltaStuffle_smul, deltaStuffle_smul, deltaStuffle_mul, deltaStuffle_mul,
    deltaStuffle_mul, deltaStuffle_mul, deltaStuffle_y1, deltaStuffle_y2, deltaStuffle_y3]
  simp only [mulTensor_add_left, mulTensor_add_right, mulTensor_pureTensor,
    mulSeries_one_left, mulSeries_one_right]
  funext uv
  simp [subTensor, smulTensor, addTensor, pureTensor, addSeries, subSeries, smulSeries]
  ring

end OMA.P_mo_350906

theorem OMA.solution : type_of% @OMA.S_mo_350906.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨OMA.P_mo_350906.deltaShuffle_oneSeries,
      OMA.P_mo_350906.deltaShuffle_gen XY.x,
      OMA.P_mo_350906.deltaShuffle_gen XY.y,
      OMA.P_mo_350906.deltaShuffle_mul⟩
  · refine ⟨OMA.P_mo_350906.deltaStuffle_oneSeries,
      OMA.P_mo_350906.deltaStuffle_gen,
      OMA.P_mo_350906.deltaStuffle_mul⟩
  · exact OMA.P_mo_350906.piYtilde_formula
  · intro f
    exact ⟨OMA.P_mo_350906.isGroupLikeShuffleDual_iff f,
      OMA.P_mo_350906.edsMapDual_one f,
      OMA.P_mo_350906.isGroupLikeStuffleDual_iff f⟩
  · refine ⟨OMA.P_mo_350906.piYtilde_primShuffle_y1_pow,
      OMA.P_mo_350906.primStuffle_y1_y1,
      OMA.P_mo_350906.not_primStuffle_piYtilde⟩
  · refine ⟨⟨OMA.P_mo_350906.isPrimShuffle_f2,
        OMA.P_mo_350906.not_primStuffle_piYtilde f2 OMA.P_mo_350906.isPrimShuffle_f2
          OMA.P_mo_350906.f2_xy_ne_zero,
        OMA.P_mo_350906.isPrimStuffle_piY_f2⟩,
      ⟨OMA.P_mo_350906.isPrimShuffle_f3,
        OMA.P_mo_350906.not_primStuffle_piYtilde_f3,
        OMA.P_mo_350906.isPrimStuffle_piY_f3⟩⟩
