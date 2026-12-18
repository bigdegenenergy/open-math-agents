import OMAStatements.S_mo_445034
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open OMA.S_mo_445034
open scoped BigOperators

namespace OMA.P_mo_445034

def points : Fin 15 → Pt3 :=
  ![⟨0, 0, 0⟩, ⟨-100, -2, -5⟩, ⟨-150, -27, -88⟩, ⟨-213, -105, -94⟩,
    ⟨-184, -188, -47⟩, ⟨-96, -183, 0⟩, ⟨-48, -96, -5⟩, ⟨-44, -40, -88⟩,
    ⟨-80, 53, -94⟩, ⟨-167, 70, -47⟩, ⟨-206, -9, 0⟩, ⟨-155, -94, -5⟩,
    ⟨-108, -125, -88⟩, ⟨-10, -141, -94⟩, ⟨48, -74, -47⟩]

theorem nextPrev : ∀ i : Fin 15, cycNext (cycPrev i) = i := by decide +kernel
theorem prevNext : ∀ i : Fin 15, cycPrev (cycNext i) = i := by decide +kernel
theorem neighbors : ∀ i : Fin 15, cycNext i ≠ i ∧ cycPrev i ≠ i ∧ cycNext i ≠ cycPrev i := by
  decide +kernel

theorem dist_symm (p q : Pt3) : distSq p q = distSq q p := by
  have commute (a b : Int) : (a - b).natAbs = (b - a).natAbs := by
    calc
      (a - b).natAbs = (-(a - b)).natAbs := (Int.natAbs_neg _).symm
      _ = (b - a).natAbs := by rw [neg_sub]
  unfold distSq
  rw [commute p.x q.x, commute p.y q.y, commute p.z q.z]

theorem near : ∀ i : Fin 15,
    distSq (points i) (points (cycNext i)) ≤ 10089 ∧
    distSq (points i) (points (cycPrev i)) ≤ 10089 := by decide +kernel

theorem far : ∀ i j : Fin 15, j ≠ i → j ≠ cycNext i → j ≠ cycPrev i →
    10089 < distSq (points i) (points j) := by decide +kernel

theorem incident (W : OrderedWeight) (i a b : Fin 15) (ha : a ≠ i) (hb : b ≠ i)
    (hab : a ≠ b) :
    let v := fun j => W.w (distSq (points i) (points j))
    W.le (W.add (v (cycNext i)) (v (cycPrev i))) (W.add (v a) (v b)) ∧
    (a ≠ cycNext i → a ≠ cycPrev i →
      W.lt (W.add (v (cycNext i)) (v (cycPrev i))) (W.add (v a) (v b))) := by
  dsimp only
  let v := fun j => W.w (distSq (points i) (points j))
  have strict (x y : Fin 15) (hx : x ≠ i) (hn : x ≠ cycNext i) (hp : x ≠ cycPrev i)
      (hy : y = cycNext i ∨ y = cycPrev i) : W.lt (v y) (v x) := by
    apply W.w_strictMono
    apply Nat.lt_of_le_of_lt _ (far i x hx hn hp)
    rcases hy with rfl | rfl
    exacts [(near i).1, (near i).2]
  have weak (x y : Fin 15) (hx : x ≠ i) (hy : y = cycNext i ∨ y = cycPrev i)
      (hm : x = y ∨ (x ≠ cycNext i ∧ x ≠ cycPrev i)) : W.le (v y) (v x) := by
    rcases hm with rfl | ⟨hn, hp⟩
    exacts [W.le_refl _, W.le_of_lt _ _ (strict x y hx hn hp hy)]
  have hd := (neighbors i).2.2
  change W.le (W.add (v (cycNext i)) (v (cycPrev i))) (W.add (v a) (v b)) ∧ _
  by_cases hm : a = cycNext i ∨ b = cycPrev i
  · have h₁ := weak a (cycNext i) ha (Or.inl rfl) (by grind)
    have h₂ := weak b (cycPrev i) hb (Or.inr rfl) (by grind)
    refine ⟨W.add_le_add _ _ _ _ h₁ h₂, fun hn hp => ?_⟩
    exact W.lt_of_lt_of_le _ _ _ (W.add_lt_add_right _ _ _ (strict a _ ha hn hp (Or.inl rfl)))
      (W.add_le_add _ _ _ _ (W.le_refl _) h₂)
  · have h₁ := weak a (cycPrev i) ha (Or.inr rfl) (by grind)
    have h₂ := weak b (cycNext i) hb (Or.inl rfl) (by grind)
    rw [W.add_comm (v (cycNext i)) (v (cycPrev i))]
    refine ⟨W.add_le_add _ _ _ _ h₁ h₂, fun hn hp => ?_⟩
    exact W.lt_of_lt_of_le _ _ _ (W.add_lt_add_right _ _ _ (strict a _ ha hn hp (Or.inr rfl)))
      (W.add_le_add _ _ _ _ (W.le_refl _) h₂)

def weightMonoid (W : OrderedWeight) : AddCommMonoid W.α where
  add := W.add
  zero := W.zero
  add_assoc := W.add_assoc
  add_comm := W.add_comm
  zero_add := W.zero_add
  add_zero a := (W.add_comm a W.zero).trans (W.zero_add a)
  nsmul := @nsmulRec W.α ⟨W.zero⟩ ⟨W.add⟩

theorem prefix_eq (W : OrderedWeight) {n : Nat} (f : Fin n → W.α) (k : Nat) (h : k ≤ n) :
    letI := weightMonoid W
    sumFinAux W k n h f = ∑ j : Fin k, f ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩ := by
  letI := weightMonoid W
  induction k with
  | zero => rw [sumFinAux, Fin.sum_univ_zero]; rfl
  | succ k ih =>
    rw [sumFinAux, Fin.sum_univ_castSucc, ih (Nat.le_of_succ_le h)]
    rfl

theorem prefix_compare (W : OrderedWeight) {n : Nat} (f g : Fin n → W.α)
    (hf : ∀ i, W.le (f i) (g i)) (k : Nat) (h : k ≤ n) :
    W.le (sumFinAux W k n h f) (sumFinAux W k n h g) ∧
    ((∃ i : Fin n, i.val < k ∧ W.lt (f i) (g i)) →
      W.lt (sumFinAux W k n h f) (sumFinAux W k n h g)) := by
  induction k with
  | zero => exact ⟨W.le_refl _, by rintro ⟨i, hi, _⟩; omega⟩
  | succ k ih =>
    rw [sumFinAux, sumFinAux]
    obtain ⟨hle, hlt⟩ := ih (Nat.le_of_succ_le h)
    refine ⟨W.add_le_add _ _ _ _ hle (hf ⟨k, h⟩), ?_⟩
    rintro ⟨i, hi, hfg⟩
    by_cases hik : i.val < k
    · exact W.lt_of_lt_of_le _ _ _ (W.add_lt_add_right _ _ _ (hlt ⟨i, hik, hfg⟩))
        (W.add_le_add _ _ _ _ (W.le_refl _) (hf ⟨k, h⟩))
    · have he : i = ⟨k, h⟩ := Fin.ext (by change i.val = k; omega)
      exact W.lt_of_le_of_lt _ _ _ (W.add_le_add _ _ _ _ hle (W.le_refl _))
        (W.add_lt_add_left _ _ _ (he ▸ hfg))

def prevEquiv : Fin 15 ≃ Fin 15 :=
  ⟨cycPrev, cycNext, nextPrev, prevNext⟩

theorem pair_sum (W : OrderedWeight) (e : Fin 15 ≃ Fin 15) (f : Fin 15 → W.α) :
    sumFinAux W 15 15 (Nat.le_refl _) (fun k => W.add (f (e k)) (f (cycPrev (e k)))) =
    W.add (sumFinAux W 15 15 (Nat.le_refl _) f) (sumFinAux W 15 15 (Nat.le_refl _) f) := by
  letI := weightMonoid W
  simp only [prefix_eq]
  change (∑ k, (f (e k) + f (prevEquiv (e k)))) = (∑ k, f k) + ∑ k, f k
  rw [Finset.sum_add_distrib, e.sum_comp f,
    e.sum_comp (fun j => f (prevEquiv j)), prevEquiv.sum_comp f]

theorem shortest : IsUniqueShortestTour points := by
  intro W π
  let e : Fin 15 ≃ Fin 15 := ⟨π.toFun, π.invFun, π.left_inv, π.right_inv⟩
  let f := fun k => W.w (distSq (points k) (points (cycNext k)))
  let g := fun k => W.w (distSq (points (e k)) (points (e (cycNext k))))
  let F := fun k => W.add (f (e k)) (f (cycPrev (e k)))
  let G := fun k => W.add (g k) (g (cycPrev k))
  have localCmp (k : Fin 15) : W.le (F k) (G k) ∧
      (e (cycNext k) ≠ cycNext (e k) → e (cycNext k) ≠ cycPrev (e k) → W.lt (F k) (G k)) := by
    obtain ⟨hn, hp, hnp⟩ := neighbors k
    simpa only [F, G, f, g, nextPrev, dist_symm (points (cycPrev (e k))) (points (e k)),
      dist_symm (points (e (cycPrev k))) (points (e k))] using
      incident W (e k) (e (cycNext k)) (e (cycPrev k))
        (fun h => hn (e.injective h)) (fun h => hp (e.injective h)) (fun h => hnp (e.injective h))
  obtain ⟨hle, hlt⟩ := prefix_compare W F G (fun k => (localCmp k).1) 15 (Nat.le_refl _)
  have hF := pair_sum W e f
  have hG := pair_sum W (Equiv.refl (Fin 15)) g
  change sumFinAux W 15 15 _ F = _ at hF
  change sumFinAux W 15 15 _ G = _ at hG
  refine ⟨W.le_of_double_le _ _ (hF ▸ hG ▸ hle), fun h => ?_⟩
  unfold isCanonicalCycle at h
  push_neg at h
  obtain ⟨k, hn, hp⟩ := h
  exact W.lt_of_double_lt _ _ (hF ▸ hG ▸ hlt ⟨k, k.isLt, (localCmp k).2 hn hp⟩)

def decOnSeg (a b c : Pt3) : Decidable (onSegXY a b c) := by
  unfold onSegXY
  infer_instance

def decClosed (a b c d : Pt3) : Decidable (closedSegIntersectXY a b c d) := by
  letI := decOnSeg
  unfold closedSegIntersectXY
  infer_instance

def decOver (a b c d : Pt3) : Decidable (transverseOverXY a b c d) := by
  unfold transverseOverXY
  infer_instance

def decNonAdj (i j : Fin 15) : Decidable (nonAdjEdge i j) := by
  unfold nonAdjEdge
  infer_instance

set_option maxHeartbeats 5000000 in
theorem trefoil : Realizes3ArcTrefoil points := by
  letI := decOnSeg
  letI := decClosed
  letI := decOver
  letI := decNonAdj
  refine ⟨?_, 0, 5, 10, 2, 7, 12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsRegularPolyDiagram
    decide
  all_goals try decide
  refine ⟨id, ?_, 0, 1, by decide⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide

end OMA.P_mo_445034

open OMA.P_mo_445034

set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_mo_445034.main := by
  refine ⟨⟨points, shortest, trefoil⟩, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [HasNontrivialFox3Coloring]
    rintro o ⟨c, _, a, b, h⟩
    exact h (congrArg c (Subsingleton.elim a b))
  · intro o0 o1
    rintro ⟨c, hc, a, b, hab⟩
    have he := hc ⟨o0, 0, 1⟩ (by simp)
    have two : ∀ (o : Fin 2) (x y : Fin 3),
        (2 * (if o = 0 then x else y).val) % 3 = (x.val + y.val) % 3 → x = y := by
      decide +kernel
    have rep : ∀ i : Fin 2, c i = if i = 0 then c 0 else c 1 := by
      intro i
      fin_cases i <;> rfl
    have eq := two o0 (c 0) (c 1) (by simpa only [← rep o0] using he)
    apply hab
    rw [rep a, rep b, eq, ite_self, ite_self]
