import OMAReductions.R_wpc_log_rank_conjecture_R11
import Mathlib

/-!
# Majority amplification for public-coin protocol lists (`wpc-log-rank-conjecture.R11.H2`)

Credit: @bigdegenenergy (opus-r45-1).

Let `n = L.length`, `s = 6 (t + 1)` and `r = 2 s + 1 = 12 t + 13`. The new list has one entry
for every tuple `σ : Fin r → Fin n`. The entry runs the protocols `L[σ 0], …, L[σ (r-1)]` one
after the other (`bind` replaces every leaf of a protocol by the continuation) and outputs
`true` iff at least `s + 1` of them answered `true`. Its depth is at most `r d ≤ 100 (t + 1) d`.

Fix `(x, y)` and let `B` be the set of the `e` wrong protocols, `3 e ≤ n`. A wrong majority
needs at least `s + 1` wrong components. Exponential moment: `∑_σ 2^{#bad σ} = (n + e)^r`
(`Finset.sum_pow`), so by Markov `#{σ | #bad σ ≥ s + 1} · 2^{s+1} ≤ (n + e)^r ≤ (4n/3)^r`,
and `2^t 4^r ≤ 2^{s+1} 3^r` (from `2^19 ≤ 3^12`) gives `2^t · #wrong ≤ n^r = L'.length`.
-/

namespace OMA.R11H2Amp

open OMA.S_wpc_log_rank_conjecture

variable {X Y : Type}

/-- Run `P`, then continue with `k b` where `b` is the output of `P`. -/
def bind : Protocol X Y → (Bool → Protocol X Y) → Protocol X Y
  | .leaf b, k => k b
  | .alice a p q, k => .alice a (bind p k) (bind q k)
  | .bob b p q, k => .bob b (bind p k) (bind q k)

theorem eval_bind (P : Protocol X Y) (k : Bool → Protocol X Y) (x : X) (y : Y) :
    (bind P k).eval x y = (k (P.eval x y)).eval x y := by
  induction P with
  | leaf b => rfl
  | alice a p q ihp ihq =>
    cases h : a x <;> simp [bind, Protocol.eval, h, ihp, ihq]
  | bob b p q ihp ihq =>
    cases h : b y <;> simp [bind, Protocol.eval, h, ihp, ihq]

theorem depth_bind (P : Protocol X Y) (k : Bool → Protocol X Y) (D : ℕ)
    (hk : ∀ b, (k b).depth ≤ D) : (bind P k).depth ≤ P.depth + D := by
  induction P with
  | leaf b => simpa [bind, Protocol.depth] using hk b
  | alice a p q ihp ihq =>
    simp only [bind, Protocol.depth]
    omega
  | bob b p q ihp ihq =>
    simp only [bind, Protocol.depth]
    omega

/-- Run all protocols of the list in turn, counting `true` answers, and output
`decide (s + 1 ≤ count)`. -/
def runAll (s : ℕ) : List (Protocol X Y) → ℕ → Protocol X Y
  | [], c => .leaf (decide (s + 1 ≤ c))
  | P :: Ps, c => bind P (fun b => runAll s Ps (c + if b then 1 else 0))

theorem eval_runAll (s : ℕ) (x : X) (y : Y) :
    ∀ (Ps : List (Protocol X Y)) (c : ℕ),
      (runAll s Ps c).eval x y = decide (s + 1 ≤ c + Ps.countP (fun P => P.eval x y))
  | [], c => by simp [runAll, Protocol.eval]
  | P :: Ps, c => by
    rw [runAll, eval_bind, eval_runAll s x y Ps]
    cases h : P.eval x y
    · simp [List.countP_cons, h]
    · simp only [List.countP_cons, h, if_true]
      congr 1
      apply propext
      omega

theorem depth_runAll (s d : ℕ) :
    ∀ (Ps : List (Protocol X Y)) (c : ℕ), (∀ P ∈ Ps, P.depth ≤ d) →
      (runAll s Ps c).depth ≤ Ps.length * d
  | [], c, _ => by simp [runAll, Protocol.depth]
  | P :: Ps, c, h => by
    rw [runAll]
    refine (depth_bind P _ (Ps.length * d) (fun b => depth_runAll s d Ps _
      (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)))).trans ?_
    have hP := h P List.mem_cons_self
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem countP_ofFn {α : Type} (p : α → Bool) :
    ∀ (n : ℕ) (g : Fin n → α),
      (List.ofFn g).countP p = (Finset.univ.filter (fun i => p (g i) = true)).card
  | 0, g => by simp
  | n + 1, g => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn p n (fun i => g i.succ),
      Fin.card_filter_univ_succ']
    by_cases h : p (g 0) = true <;> simp [h, add_comm]

theorem countP_list {α : Type} (p : α → Bool) (L : List α) :
    L.countP p = (Finset.univ.filter (fun i : Fin L.length => p (L.get i) = true)).card := by
  have := countP_ofFn p L.length L.get
  rwa [List.ofFn_get] at this

theorem countP_toList {α : Type} (S : Finset α) (p : α → Bool) :
    S.toList.countP p = (S.filter (fun a => p a = true)).card := by
  have h1 : S.toList.countP p = Multiset.countP (fun a => p a = true) S.val := by
    rw [← Finset.coe_toList S, Multiset.coe_countP]
    simp
  rw [h1, Multiset.countP_eq_card_filter]
  rfl

theorem num_bound (t : ℕ) : 2 ^ t * 4 ^ (12 * t + 13) ≤ 2 ^ (6 * t + 7) * 3 ^ (12 * t + 13) := by
  have h19 : (2 : ℕ) ^ 19 ≤ 3 ^ 12 := by norm_num
  calc 2 ^ t * 4 ^ (12 * t + 13) = 2 ^ (6 * t + 7) * (2 ^ 19) ^ (t + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ (6 * t + 7) * (3 ^ 12) ^ (t + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h19 _)
    _ ≤ 2 ^ (6 * t + 7) * 3 ^ (12 * t + 13) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem amp : OMA.R_wpc_log_rank_conjecture_R11.H2 := by
  intro X Y f L d t hL hdepth herr
  classical
  have hn : 0 < L.length := List.length_pos_iff.mpr hL
  let maj : (Fin (12 * t + 13) → Fin L.length) → Protocol X Y := fun σ =>
    runAll (6 * t + 6) (List.ofFn (fun i => L.get (σ i))) 0
  have hlen : ((Finset.univ : Finset (Fin (12 * t + 13) → Fin L.length)).toList.map maj).length
      = L.length ^ (12 * t + 13) := by
    simp [Finset.length_toList]
  refine ⟨(Finset.univ : Finset (Fin (12 * t + 13) → Fin L.length)).toList.map maj, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg List.length h
    rw [hlen, List.length_nil] at h0
    exact absurd h0 (pow_pos hn _).ne'
  · intro P hP
    obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hP
    calc (maj σ).depth ≤ (List.ofFn (fun i => L.get (σ i))).length * d :=
          depth_runAll _ d _ 0 (fun Q hQ => by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hQ
            exact hdepth _ (List.get_mem L (σ i)))
      _ = (12 * t + 13) * d := by rw [List.length_ofFn]
      _ ≤ 100 * (t + 1) * d := Nat.mul_le_mul_right _ (by omega)
  · intro x y
    -- the wrong protocols of `L` at `(x, y)`
    let bad : Fin L.length → Prop := fun a => (L.get a).eval x y ≠ f x y
    have he : 3 * (Finset.univ.filter bad).card ≤ L.length := by
      have h := herr x y
      rw [countP_list] at h
      convert h using 3
      ext a
      simp [bad]
    let nb : (Fin (12 * t + 13) → Fin L.length) → ℕ := fun σ =>
      (Finset.univ.filter (fun i => bad (σ i))).card
    -- a wrong majority has at least `s + 1` wrong components
    have key : ∀ σ, (maj σ).eval x y ≠ f x y → 6 * t + 7 ≤ nb σ := by
      intro σ hσ
      have hev : (maj σ).eval x y = decide (6 * t + 6 + 1 ≤ 0 +
          (Finset.univ.filter (fun i => (L.get (σ i)).eval x y = true)).card) := by
        simp only [maj]
        rw [eval_runAll, countP_ofFn]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (12 * t + 13))))
        (fun i => (L.get (σ i)).eval x y = true)
      rw [Finset.card_univ, Fintype.card_fin] at hsplit
      cases hf : f x y
      · -- `f = false`: wrong means `true`, so at least `s + 1` components said `true`
        have hT : 6 * t + 7 ≤ (Finset.univ.filter
            (fun i => (L.get (σ i)).eval x y = true)).card := by
          by_contra hlt
          apply hσ
          rw [hev, hf]
          simp only [decide_eq_false_iff_not]
          omega
        refine hT.trans (Finset.card_le_card (fun i hi => ?_))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, hf] at hi ⊢
        simpa using hi
      · -- `f = true`: wrong means `false`, so at most `s` components said `true`
        have hT : (Finset.univ.filter
            (fun i => (L.get (σ i)).eval x y = true)).card ≤ 6 * t + 6 := by
          by_contra hlt
          apply hσ
          rw [hev, hf]
          simp only [decide_eq_true_iff]
          omega
        have hF : 6 * t + 7 ≤ (Finset.univ.filter
            (fun i => ¬ (L.get (σ i)).eval x y = true)).card := by omega
        refine hF.trans (Finset.card_le_card (fun i hi => ?_))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, hf] at hi ⊢
        simpa using hi
    -- the wrong entries of the new list
    have hcount : ((Finset.univ : Finset (Fin (12 * t + 13) → Fin L.length)).toList.map maj).countP
        (fun P => P.eval x y != f x y) ≤
        (Finset.univ.filter (fun σ => 6 * t + 7 ≤ nb σ)).card := by
      rw [List.countP_map, countP_toList]
      refine Finset.card_le_card (fun σ hσ => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        bne_iff_ne, ne_eq] at hσ ⊢
      exact key σ hσ
    -- Markov on the exponential moment
    have hmarkov : (Finset.univ.filter (fun σ => 6 * t + 7 ≤ nb σ)).card * 2 ^ (6 * t + 7) ≤
        ∑ σ : Fin (12 * t + 13) → Fin L.length, 2 ^ nb σ := by
      have h1 := Finset.card_nsmul_le_sum (Finset.univ.filter (fun σ => 6 * t + 7 ≤ nb σ))
        (fun σ => 2 ^ nb σ) (2 ^ (6 * t + 7)) (fun σ hσ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          exact Nat.pow_le_pow_right (by norm_num) hσ)
      rw [smul_eq_mul] at h1
      exact h1.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    -- the exponential moment is `(n + e)^r`
    have hsum : ∑ σ : Fin (12 * t + 13) → Fin L.length, 2 ^ nb σ =
        (L.length + (Finset.univ.filter bad).card) ^ (12 * t + 13) := by
      have hw : ∀ σ : Fin (12 * t + 13) → Fin L.length,
          2 ^ nb σ = ∏ i, (if bad (σ i) then 2 else 1) := by
        intro σ
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hbase : ∑ a : Fin L.length, (if bad a then 2 else 1) =
          L.length + (Finset.univ.filter bad).card := by
        have : ∀ a : Fin L.length, (if bad a then 2 else 1) = 1 + (if bad a then 1 else 0) := by
          intro a; split_ifs <;> rfl
        simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one, Finset.card_filter]
      simp only [hw]
      rw [← hbase, Fintype.sum_pow]
    -- final arithmetic
    rw [hlen]
    have hpos : 0 < 2 ^ (6 * t + 7) * 3 ^ (12 * t + 13) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    set e := (Finset.univ.filter bad).card
    set K := (Finset.univ.filter (fun σ => 6 * t + 7 ≤ nb σ)).card
    have h3 : (3 * (L.length + e)) ^ (12 * t + 13) ≤ (4 * L.length) ^ (12 * t + 13) :=
      Nat.pow_le_pow_left (by omega) _
    calc 2 ^ t * ((Finset.univ : Finset (Fin (12 * t + 13) → Fin L.length)).toList.map
            maj).countP (fun P => P.eval x y != f x y) * (2 ^ (6 * t + 7) * 3 ^ (12 * t + 13))
          ≤ 2 ^ t * K * (2 ^ (6 * t + 7) * 3 ^ (12 * t + 13)) := by gcongr
      _ = 2 ^ t * (K * 2 ^ (6 * t + 7)) * 3 ^ (12 * t + 13) := by ring
      _ ≤ 2 ^ t * (L.length + e) ^ (12 * t + 13) * 3 ^ (12 * t + 13) := by
          gcongr
          exact hmarkov.trans hsum.le
      _ = 2 ^ t * (3 * (L.length + e)) ^ (12 * t + 13) := by rw [mul_pow]; ring
      _ ≤ 2 ^ t * (4 * L.length) ^ (12 * t + 13) := by gcongr
      _ = 2 ^ t * 4 ^ (12 * t + 13) * L.length ^ (12 * t + 13) := by rw [mul_pow]; ring
      _ ≤ 2 ^ (6 * t + 7) * 3 ^ (12 * t + 13) * L.length ^ (12 * t + 13) := by
          exact Nat.mul_le_mul_right _ (num_bound t)
      _ = L.length ^ (12 * t + 13) * (2 ^ (6 * t + 7) * 3 ^ (12 * t + 13)) := by ring

end OMA.R11H2Amp

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R11.H2 :=
  OMA.R11H2Amp.amp
