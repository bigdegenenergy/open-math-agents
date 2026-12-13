import OMAStatements.S_mo_352072
import Mathlib

open OMA.S_mo_352072

namespace OMA.P_mo_352072

variable {k : Type*} [CommRing k] {n : ℕ} {A : Fin n → Fin n → k}

lemma ev_append (f : Word n → k) (x y : FreeComb k n) :
    evalComb f (x ++ y) = evalComb f x + evalComb f y := by
  induction x with
  | nil => simp [evalComb]
  | cons p xs ih => rcases p with ⟨c,w⟩; simp [evalComb, ih, add_assoc]

lemma ev_scale (f : Word n → k) (c : k) (x : FreeComb k n) :
    evalComb f (scaleComb c x) = c * evalComb f x := by
  induction x with
  | nil => simp [evalComb, scaleComb]
  | cons p xs ih =>
    rcases p with ⟨b,w⟩
    simpa [evalComb, scaleComb, mul_add, mul_assoc] using congrArg (b * f w * c + ·) ih

lemma ev_cons (f : Word n → k) (i : Fin n) (x : FreeComb k n) :
    evalComb f (consComb i x) = evalComb (fun w => f (i :: w)) x := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨b,w⟩
    exact congrArg (b * f (i :: w) + ·) ih

lemma ev_zero (f : Word n → k) (x : FreeComb k n)
    (h : ∀ p ∈ x, f p.2 = 0) : evalComb f x = 0 := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨b,w⟩
    simp [evalComb, h (b,w) (by simp), ih (fun q hq => h q (by simp [hq]))]

lemma lower_len (j : Fin n) : ∀ (w : Word n) (p : k × Word n),
    p ∈ lowerWord A j w → p.2.length + 1 = w.length
  | [], p, h => by simp [lowerWord] at h
  | [i], p, h => by simp [lowerWord] at h
  | [i,m], p, h => by
    simp only [lowerWord, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp_all
  | i :: m :: l :: u, p, h => by
    simp only [lowerWord, List.mem_append, consComb] at h
    rcases h with h | h
    · split at h <;> simp_all
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      have := lower_len j (m :: l :: u) q hq
      simp only [List.length_cons] at *
      omega

lemma graded : ∀ (u w : Word n), u.length ≠ w.length → shapWord A u w = 0
  | [], w, h => by simp [shapWord]
  | [i], w, h => by
    cases w with
    | nil => simp [shapWord]
    | cons j ws => cases ws <;> simp_all [shapWord]
  | i :: m :: u, w, h => by
    rw [shapWord]
    apply ev_zero
    intro p hp
    apply graded (m :: u) p.2
    have := lower_len (A := A) i w p hp
    simp only [List.length_cons] at *
    omega

lemma adj (i m : Fin n) (u : Word n) (x : FreeComb k n) :
    shapComb A (i :: m :: u) x = shapComb A (m :: u) (lower A i x) := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨b,w⟩
    simpa [shapComb, evalComb, lower, ev_append, ev_scale, shapWord] using
      congrArg (b * evalComb (shapWord A (m :: u)) (lowerWord A i w) + ·) ih

lemma radical_iff (x : FreeComb k n) (hx : ∀ p ∈ x, 2 ≤ p.2.length) :
    InRadical A x ↔ ∀ j, InRadical A (lower A j x) := by
  constructor
  · intro h j v
    cases v with
    | nil => exact ev_zero _ _ (fun p _ => by simp [shapWord])
    | cons m u => rw [← adj]; exact h _
  · intro h v
    cases v with
    | nil => exact ev_zero _ _ (fun p _ => by simp [shapWord])
    | cons i tail =>
      cases tail with
      | nil => exact ev_zero _ _ (fun p hp => graded _ _ (by simp; have := hx p hp; omega))
      | cons m u => rw [adj]; exact h i _

lemma gram {d : ℕ} (ws : Fin d → Word n) (c : Fin d → k) (v : Word n) :
    shapComb A v (finComb c ws) = finSum (fun r => c r * shapWord A v (ws r)) := by
  unfold shapComb finComb finSum
  generalize List.finRange d = xs
  induction xs with
  | nil => rfl
  | cons r xs ih => simpa [evalComb] using congrArg (c r * shapWord A v (ws r) + ·) ih

lemma rep_lower (i j : Fin n) (r : ℕ) (f : Word n → k)
    (h : r = 0 ∨ f (List.replicate (r + 1) i) = 0) :
    evalComb f (lowerWord A j (List.replicate (r + 2) i)) = 0 := by
  induction r generalizing f with
  | zero =>
    by_cases e : j = i <;> simp [List.replicate_succ, lowerWord, e, evalComb, neg_mul]
  | succ r ih =>
    have hf := h.resolve_left (Nat.succ_ne_zero r)
    rw [List.replicate_succ, show List.replicate (r + 2) i = i :: i :: List.replicate r i by
      rw [List.replicate_succ, List.replicate_succ]]
    rw [lowerWord, ev_append, ev_cons] <;> try simp
    have he : f (i :: i :: List.replicate r i) = 0 := by simpa [List.replicate_succ] using hf
    have hi := ih (fun w => f (i :: w)) (Or.inr (by simpa [List.replicate_succ] using hf))
    simp only [List.replicate_succ] at hi
    rw [hi]
    split <;> simp [evalComb, he]

lemma rep_rad (i : Fin n) (r : ℕ) : InRadical A [(1, List.replicate (r + 2) i)] := by
  induction r with
  | zero =>
    intro v
    cases v with
    | nil => simp [shapComb, evalComb, shapWord]
    | cons j tail =>
      cases tail with
      | nil => simp [shapComb, evalComb, shapWord, List.replicate_succ]
      | cons m u =>
        simpa [shapComb, evalComb, shapWord] using rep_lower (A := A) i j 0 (shapWord A (m :: u)) (Or.inl rfl)
  | succ r ih =>
    intro v
    cases v with
    | nil => simp [shapComb, evalComb, shapWord]
    | cons j tail =>
      cases tail with
      | nil => simp [shapComb, evalComb, shapWord, List.replicate_succ]
      | cons m u =>
        simpa [shapComb, evalComb, shapWord] using
          rep_lower (A := A) i j (r + 1) (shapWord A (m :: u))
            (Or.inr (by simpa [shapComb, evalComb] using ih (m :: u)))

lemma power_succ (r : ℕ) (i j : Fin n) : serrePower (r+1) i j = i :: serrePower r i j := by
  simp [serrePower, List.replicate_succ]

lemma pair_power (i j : Fin n) (r : ℕ) :
    rootPair A i (serrePower r i j) = (r : k) * A i i + A i j := by
  induction r with
  | zero => simp [serrePower, rootPair]
  | succ r ih => rw [power_succ, rootPair, ih, Nat.cast_succ]; ring

lemma lower_self (i j : Fin n) (m : ℕ) (hne : i ≠ j) (hd : A i i = 2)
    (ho : A i j = -(m : k)) (r : ℕ) (f : Word n → k) :
    evalComb f (lowerWord A i (serrePower (r+1) i j)) =
      ((r+1 : k) * ((m : k) - (r : k))) * f (serrePower r i j) := by
  induction r generalizing f with
  | zero => simp [serrePower, List.replicate_succ, lowerWord, hne, ho, evalComb]
  | succ r ih =>
    rw [power_succ (r+1), power_succ r]
    cases r with
    | zero =>
      simp [serrePower, List.replicate_succ, lowerWord, rootPair, consComb, hne, ho, hd, evalComb]
      <;> ring
    | succ r =>
      rw [power_succ r, lowerWord, ev_append, ev_cons] <;> try simp
      simp only [if_true, evalComb, add_zero]
      rw [← power_succ r, ← power_succ (r+1), pair_power, hd, ho, ih]
      simp only [power_succ, Nat.cast_succ]
      ring

lemma lower_other (i j p : Fin n) (hp : p ≠ i) (r : ℕ) :
    lowerWord A p (serrePower (r+1) i j) =
      if p = j then [(A j i, List.replicate (r+1) i)] else [] := by
  induction r with
  | zero => simp [serrePower, List.replicate_succ, lowerWord, hp]
  | succ r ih =>
    rw [power_succ (r+1), power_succ r]
    cases r with
    | zero =>
      simp [serrePower, List.replicate_succ, lowerWord, consComb, hp]
      split <;> rfl
    | succ r =>
      rw [power_succ r, lowerWord, ← power_succ r, ← power_succ (r+1), ih] <;> try simp
      simp only [hp, if_false, List.nil_append]
      split <;> simp [consComb, List.replicate_succ]

lemma serre_rad (i j : Fin n) (m : ℕ) (hne : i ≠ j) (hd : A i i = 2)
    (ho : A i j = -(m : k)) (hs : A j i = A i j) :
    InRadical A [(1, serrePower (m+1) i j)] := by
  apply (radical_iff _ _).mpr
  · intro p v
    simp only [shapComb, lower, List.append_nil, ev_scale, one_mul]
    by_cases hp : p = i
    · subst p
      rw [lower_self i j m hne hd ho]
      simp
    · rw [lower_other i j p hp]
      split
      · cases m with
        | zero => simp [evalComb, hs, ho]
        | succ m => simpa [shapComb, evalComb] using
            congrArg (A j i * ·) (rep_rad (A := A) i m v)
      · rfl
  · simp [serrePower, List.length_replicate]

lemma jacobi_example :
    InRadical (cartan2 (-3)) [(1, [0,1,0,1]), (-1, [1,0,0,1])] := by
  intro v
  by_cases h : v.length = 4
  · have build (l : ℕ) (w : Word 2) (hw : w.length = l) :
        ∃ f : Fin l → Fin 2, List.ofFn f = w := by
      subst l
      exact ⟨w.get, List.ofFn_get w⟩
    obtain ⟨f, rfl⟩ := build 4 v h
    have hall : ∀ f : Fin 4 → Fin 2,
        shapComb (cartan2 (-3)) (List.ofFn f) [(1, [0,1,0,1]), (-1, [1,0,0,1])] = 0 := by
      decide +kernel
    exact hall f
  · have h₀ := graded (A := cartan2 (-3)) v [0,1,0,1] h
    have h₁ := graded (A := cartan2 (-3)) v [1,0,0,1] h
    simp [shapComb, evalComb, h₀, h₁]

end OMA.P_mo_352072

open OMA.P_mo_352072

theorem OMA.solution : type_of% @OMA.S_mo_352072.main := by
  refine ⟨fun k _ n A => ⟨graded, adj, radical_iff⟩, ?_, ?_, ?_⟩
  · intro k _ n d A ws h c hc
    apply h c
    intro s
    rw [← gram]
    exact hc (ws s)
  · intro k _ n A
    refine ⟨rep_rad, fun hs i j m hne hd ho => ⟨fun r u => lower_self i j m hne hd ho r (shapWord A u), serre_rad i j m hne hd ho (hs j i)⟩⟩
  · refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, jacobi_example, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, ?_⟩
    · exact serre_rad 0 1 1 (by decide) (by decide) (by decide) (by decide)
    · exact serre_rad 0 1 2 (by decide) (by decide) (by decide) (by decide)
    · intro c hc
      have h₀ := hc [0,0,1,0,1]
      have h₁ := hc [1,0,0,0,1]
      change c 0 * shapWord (cartan2 (-3)) [0,0,1,0,1] [0,0,1,0,1] +
        (c 1 * shapWord (cartan2 (-3)) [0,0,1,0,1] [1,0,0,0,1] + 0) = 0 at h₀
      change c 0 * shapWord (cartan2 (-3)) [1,0,0,0,1] [0,0,1,0,1] +
        (c 1 * shapWord (cartan2 (-3)) [1,0,0,0,1] [1,0,0,0,1] + 0) = 0 at h₁
      norm_num [show shapWord (cartan2 (-3)) [0,0,1,0,1] [0,0,1,0,1] = 288 by decide +kernel,
        show shapWord (cartan2 (-3)) [0,0,1,0,1] [1,0,0,0,1] = 144 by decide +kernel,
        show shapWord (cartan2 (-3)) [1,0,0,0,1] [0,0,1,0,1] = 144 by decide +kernel,
        show shapWord (cartan2 (-3)) [1,0,0,0,1] [1,0,0,0,1] = 252 by decide +kernel] at h₀ h₁
      omega
