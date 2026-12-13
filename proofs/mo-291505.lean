import OMAStatements.S_mo_291505
import Mathlib.Tactic.SplitIfs

open OMA.S_mo_291505

namespace OMA.P_mo_291505

universe u

section RingLemmas
variable (A : CommRingObj.{u})

lemma add_zero (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

lemma add_right_neg (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

lemma add_neg_cancel_left (a b : A.Carrier) : A.add (A.neg a) (A.add a b) = b := by
  rw [← A.add_assoc, A.add_left_neg, A.zero_add]

lemma add_left_cancel {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [add_neg_cancel_left, add_neg_cancel_left] at h1
  exact h1

lemma neg_unique {a b : A.Carrier} (h : A.add a b = A.zero) : b = A.neg a := by
  apply add_left_cancel A (a := a)
  rw [h, add_right_neg]

lemma neg_zero : A.neg A.zero = A.zero := by
  symm
  exact neg_unique A (A.zero_add A.zero)

lemma neg_neg (a : A.Carrier) : A.neg (A.neg a) = a := by
  symm
  exact neg_unique A (A.add_left_neg a)

lemma neg_add (a b : A.Carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply neg_unique A
  rw [A.add_comm (A.neg a) (A.neg b), A.add_assoc, ← A.add_assoc b (A.neg b) (A.neg a),
    add_right_neg, A.zero_add, add_right_neg]

lemma mul_one (a : A.Carrier) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

lemma right_distrib (a b c : A.Carrier) : A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

lemma mul_zero (a : A.Carrier) : A.mul a A.zero = A.zero := by
  apply add_left_cancel A (a := A.mul a A.zero)
  rw [← A.left_distrib, A.zero_add, add_zero]

lemma zero_mul (a : A.Carrier) : A.mul A.zero a = A.zero := by
  rw [A.mul_comm, mul_zero]

lemma mul_neg (a b : A.Carrier) : A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply neg_unique A
  rw [← A.left_distrib, add_right_neg, mul_zero]

lemma neg_mul (a b : A.Carrier) : A.mul (A.neg a) b = A.neg (A.mul a b) := by
  rw [A.mul_comm, mul_neg, A.mul_comm]

lemma add_left_comm (a b c : A.Carrier) : A.add a (A.add b c) = A.add b (A.add a c) := by
  rw [← A.add_assoc, A.add_comm a b, A.add_assoc]

lemma cancel_5_pairs {d1 d2 d3 c1 c3 cd cs ba ab b2 bd bs : A.Carrier}
    (h1 : A.add d1 c1 = A.zero)
    (h2 : A.add d2 b2 = A.zero)
    (h3 : A.add d3 c3 = A.zero)
    (hd : A.add cd bd = A.zero)
    (hs : A.add cs bs = A.zero) :
    A.add
      (A.add (A.add d1 (A.add d2 d3))
        (A.add c1 (A.add c3 (A.add (A.add ba cd) (A.add ab cs)))))
      (A.add b2 (A.add bd bs)) =
    A.add ab ba := by
  rw [A.add_assoc d1 (A.add d2 d3)]
  rw [add_left_comm A (A.add d2 d3) c1]
  rw [← A.add_assoc d1 c1, h1, A.zero_add]
  rw [A.add_assoc d2 d3]
  rw [add_left_comm A d3 c3]
  rw [← A.add_assoc c3 d3, A.add_comm c3 d3, h3, A.zero_add]
  rw [A.add_assoc d2 _]
  rw [A.add_comm (A.add (A.add ba cd) (A.add ab cs))]
  rw [A.add_assoc b2 (A.add bd bs)]
  rw [← A.add_assoc d2 b2, h2, A.zero_add, A.add_comm (A.add bd bs)]
  rw [A.add_assoc (A.add ba cd) (A.add ab cs) (A.add bd bs)]
  rw [add_left_comm A (A.add ab cs) bd]
  rw [← A.add_assoc (A.add ba cd) bd, A.add_assoc ba cd bd, hd, add_zero]
  rw [A.add_assoc ab cs bs, hs, add_zero, A.add_comm ba ab]

end RingLemmas

section AltSignLemmas
variable (A : CommRingObj.{u})

lemma altSign_eq_of_mod_eq {m n : Nat} (h : m % 2 = n % 2) (x : A.Carrier) :
    altSign A m x = altSign A n x := by
  simp [altSign, h]

lemma altSign_add (m n : Nat) (x : A.Carrier) :
    altSign A (m + n) x = altSign A m (altSign A n x) := by
  unfold altSign
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 = 1 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 = 1 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn, neg_neg]

lemma altSign_succ (m : Nat) (x : A.Carrier) :
    altSign A (m + 1) x = A.neg (altSign A m x) := by
  rw [Nat.add_comm, altSign_add]
  simp [altSign]

lemma altSign_neg (m : Nat) (x : A.Carrier) :
    altSign A m (A.neg x) = A.neg (altSign A m x) := by
  unfold altSign
  split <;> rfl

lemma altSign_add_distrib (m : Nat) (x y : A.Carrier) :
    altSign A m (A.add x y) = A.add (altSign A m x) (altSign A m y) := by
  unfold altSign
  split
  · rfl
  · exact neg_add A x y

lemma altSign_zero (m : Nat) : altSign A m A.zero = A.zero := by
  unfold altSign
  split
  · rfl
  · exact neg_zero A

lemma altSign_mul_left (m : Nat) (x y : A.Carrier) :
    altSign A m (A.mul x y) = A.mul (altSign A m x) y := by
  unfold altSign
  split
  · rfl
  · exact (neg_mul A x y).symm

lemma altSign_mul_right (m : Nat) (x y : A.Carrier) :
    altSign A m (A.mul x y) = A.mul x (altSign A m y) := by
  unfold altSign
  split
  · rfl
  · exact (mul_neg A x y).symm

lemma altSign_cancel (m n : Nat) (h : (m + n) % 2 = 1) (x : A.Carrier) :
    A.add (altSign A m x) (altSign A n x) = A.zero := by
  have hn : altSign A n x = A.neg (altSign A m x) := by
    rw [← altSign_succ]
    apply altSign_eq_of_mod_eq
    omega
  rw [hn, add_right_neg]

end AltSignLemmas

section FinSumLemmas
variable (A : CommRingObj.{u})

lemma finSum_congr {f g : Nat → A.Carrier} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    finSum A f n = finSum A g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

lemma finSum_zero (n : Nat) : finSum A (fun _ => A.zero) n = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, add_zero]

lemma finSum_zero_of_all_zero {f : Nat → A.Carrier} {n : Nat}
    (h : ∀ k, k < n → f k = A.zero) : finSum A f n = A.zero := by
  rw [finSum_congr A h, finSum_zero]

lemma finSum_add (f g : Nat → A.Carrier) (n : Nat) :
    finSum A (fun k => A.add (f k) (g k)) n = A.add (finSum A f n) (finSum A g n) := by
  induction n with
  | zero => simp [finSum, add_zero]
  | succ n ih =>
    simp only [finSum, ih]
    rw [A.add_assoc, add_left_comm A (finSum A g n) (f n), ← A.add_assoc]

lemma finSum_add_eq_zero {f g : Nat → A.Carrier} {n : Nat}
    (h : ∀ k, k < n → A.add (f k) (g k) = A.zero) :
    A.add (finSum A f n) (finSum A g n) = A.zero := by
  rw [← finSum_add]
  exact finSum_zero_of_all_zero A h

lemma finSum_neg (f : Nat → A.Carrier) (n : Nat) :
    finSum A (fun k => A.neg (f k)) n = A.neg (finSum A f n) := by
  induction n with
  | zero => simp [finSum, neg_zero]
  | succ n ih => simp only [finSum, ih, neg_add]

lemma finSum_altSign (m : Nat) (f : Nat → A.Carrier) (n : Nat) :
    finSum A (fun k => altSign A m (f k)) n = altSign A m (finSum A f n) := by
  induction n with
  | zero => simp [finSum, altSign_zero]
  | succ n ih => simp only [finSum, ih, altSign_add_distrib]

lemma finSum_mul_left (a : A.Carrier) (f : Nat → A.Carrier) (n : Nat) :
    A.mul a (finSum A f n) = finSum A (fun k => A.mul a (f k)) n := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ n ih => simp only [finSum, A.left_distrib, ih]

lemma finSum_mul_right (f : Nat → A.Carrier) (b : A.Carrier) (n : Nat) :
    A.mul (finSum A f n) b = finSum A (fun k => A.mul (f k) b) n := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ n ih => simp only [finSum, right_distrib, ih]

lemma finSum_split (f : Nat → A.Carrier) (a b : Nat) :
    finSum A f (a + b) = A.add (finSum A f a) (finSum A (fun k => f (a + k)) b) := by
  induction b with
  | zero => simp [finSum, add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [finSum, ih, A.add_assoc]

lemma finSum_split_at (f : Nat → A.Carrier) {m n : Nat} (h : m ≤ n) :
    finSum A f n = A.add (finSum A f m) (finSum A (fun k => f (m + k)) (n - m)) := by
  have hn : finSum A f n = finSum A f (m + (n - m)) := congrArg (finSum A f) (by omega)
  rw [hn]
  exact finSum_split A f m (n - m)

lemma finSum_succ_first (f : Nat → A.Carrier) (n : Nat) :
    finSum A f (n + 1) = A.add (f 0) (finSum A (fun k => f (k + 1)) n) := by
  have h : n + 1 = 1 + n := by omega
  rw [h, finSum_split]
  simp only [finSum, A.zero_add]
  congr 1
  apply finSum_congr
  intro k _
  rw [Nat.add_comm 1 k]

lemma finSum_comm (f : Nat → Nat → A.Carrier) (m n : Nat) :
    finSum A (fun i => finSum A (fun j => f i j) n) m =
      finSum A (fun j => finSum A (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero A n
  | succ m ih =>
    simp only [finSum, ih, ← finSum_add]

lemma finSum_triangle (f : Nat → Nat → A.Carrier) (n : Nat) :
    finSum A (fun k => finSum A (fun j => f k j) n) (n + 1) =
      finSum A (fun b => finSum A (fun a => A.add (f b a) (f a (b - 1))) b) (n + 1) := by
  induction n with
  | zero => simp [finSum, add_zero]
  | succ n ih =>
    have lhs_split :
        finSum A (fun k => finSum A (fun j => f k j) (n + 1)) (n + 2) =
          A.add
            (finSum A (fun k => finSum A (fun j => f k j) n) (n + 1))
            (finSum A (fun a => A.add (f (n + 1) a) (f a n)) (n + 1)) := by
      have h1 :
          finSum A (fun k => finSum A (fun j => f k j) (n + 1)) (n + 2) =
            A.add
              (finSum A (fun k => finSum A (fun j => f k j) (n + 1)) (n + 1))
              (finSum A (fun j => f (n + 1) j) (n + 1)) := rfl
      have h2 :
          (fun k => finSum A (fun j => f k j) (n + 1)) =
            (fun k => A.add (finSum A (fun j => f k j) n) (f k n)) := rfl
      rw [h1, h2, finSum_add, A.add_assoc]
      congr 1
      rw [A.add_comm (finSum A (fun k => f k n) (n + 1))]
      exact (finSum_add A (fun a => f (n + 1) a) (fun a => f a n) (n + 1)).symm
    rw [lhs_split, ih]
    simp only [finSum, Nat.add_sub_cancel]

end FinSumLemmas

section PullLemmas

def pull {I : Type u} (F : CoverPresheaf I) {m n : Nat} (σ : Fin (n + 1) → I)
    (α : CechCochain F m) (θ : Fin (m + 1) → Fin (n + 1)) :
    (F.sec (coverSupp σ)).Carrier :=
  reindexRes F σ θ (α (fun r => σ (θ r)))

lemma pull_id {I : Type u} (F : CoverPresheaf I) {n : Nat} (σ : Fin (n + 1) → I)
    (α : CechCochain F n) :
    pull F σ α (fun r => r) = α σ := by
  unfold pull reindexRes
  exact F.res_id (α σ)

lemma reindexRes_pull {I : Type u} (F : CoverPresheaf I) {m n k : Nat}
    (σ : Fin (k + 1) → I) (θ₁ : Fin (n + 1) → Fin (k + 1))
    (α : CechCochain F m) (θ₂ : Fin (m + 1) → Fin (n + 1)) :
    reindexRes F σ θ₁ (pull F (fun r => σ (θ₁ r)) α θ₂) =
      pull F σ α (fun r => θ₁ (θ₂ r)) := by
  unfold pull reindexRes
  exact F.res_comp _ _ _

lemma reindexRes_self {I : Type u} (F : CoverPresheaf I) {m n : Nat}
    (σ : Fin (n + 1) → I) (θ : Fin (m + 1) → Fin (n + 1)) (γ : CechCochain F m) :
    reindexRes F σ θ (γ (fun k => σ (θ k))) = pull F σ γ θ := rfl

lemma pull_congr {I : Type u} (F : CoverPresheaf I) {m n : Nat}
    (σ : Fin (n + 1) → I) (α : CechCochain F m) {θ₁ θ₂ : Fin (m + 1) → Fin (n + 1)}
    (h : ∀ r, (θ₁ r).val = (θ₂ r).val) :
    pull F σ α θ₁ = pull F σ α θ₂ := by
  have heq : θ₁ = θ₂ := funext (fun r => Fin.ext (h r))
  subst heq
  rfl

lemma res_finSum {I : Type u} (F : CoverPresheaf I) {S T : I → Prop}
    (h : ∀ i, S i → T i) (f : Nat → (F.sec S).Carrier) (n : Nat) :
    F.res h (finSum (F.sec S) f n) = finSum (F.sec T) (fun k => F.res h (f k)) n := by
  induction n with
  | zero => exact F.res_zero h
  | succ n ih => simp only [finSum, F.res_add, ih]

lemma res_altSign {I : Type u} (F : CoverPresheaf I) {S T : I → Prop}
    (h : ∀ i, S i → T i) (m : Nat) (x : (F.sec S).Carrier) :
    F.res h (altSign (F.sec S) m x) = altSign (F.sec T) m (F.res h x) := by
  unfold altSign
  split
  · rfl
  · exact F.res_neg h x

lemma pull_cechOne {I : Type u} (F : CoverPresheaf I) {n : Nat}
    (σ : Fin (n + 1) → I) (θ : Fin 1 → Fin (n + 1)) :
    pull F σ (cechOne F) θ = (F.sec (coverSupp σ)).one :=
  F.res_one _

lemma pull_cechCup {I : Type u} (F : CoverPresheaf I) {p q n : Nat}
    (σ : Fin (n + 1) → I) (α : CechCochain F p) (β : CechCochain F q)
    (θ : Fin (p + q + 1) → Fin (n + 1)) :
    pull F σ (cechCup F p q α β) θ =
      (F.sec (coverSupp σ)).mul
        (pull F σ α (fun r => θ (frontIdx p q r)))
        (pull F σ β (fun r => θ (backIdx p q r))) := by
  unfold pull cechCup reindexRes
  rw [F.res_mul, F.res_comp, F.res_comp]

lemma pull_cechDiff {I : Type u} (F : CoverPresheaf I) {p n : Nat}
    (σ : Fin (n + 1) → I) (α : CechCochain F p)
    (θ : Fin (p + 2) → Fin (n + 1)) :
    pull F σ (cechDiff F p α) θ =
      finSum (F.sec (coverSupp σ)) (fun k =>
        if hk : k < p + 2 then
          altSign (F.sec (coverSupp σ)) k
            (pull F σ α (fun r => θ (faceIdx ⟨k, hk⟩ r)))
        else (F.sec (coverSupp σ)).zero) (p + 2) := by
  unfold pull cechDiff reindexRes
  rw [res_finSum]
  apply finSum_congr
  intro k hk
  simp only [dif_pos hk, res_altSign, reindexRes, F.res_comp]

lemma pull_cechCup1 {I : Type u} (F : CoverPresheaf I) {p q n : Nat}
    (σ : Fin (n + 1) → I) (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1))
    (θ : Fin (p + q + 2) → Fin (n + 1)) :
    pull F σ (cechCup1 F p q α β) θ =
      finSum (F.sec (coverSupp σ)) (fun s =>
        if hs : s < p + 1 then
          altSign (F.sec (coverSupp σ)) ((p + 1 - s) * (q + 2))
            ((F.sec (coverSupp σ)).mul
              (pull F σ α (fun r => θ (cup1OuterIdx p q s r)))
              (pull F σ β (fun r => θ (cup1InnerIdx p q s hs r))))
        else (F.sec (coverSupp σ)).zero) (p + 1) := by
  unfold pull cechCup1 reindexRes
  rw [res_finSum]
  apply finSum_congr
  intro s hs
  simp only [dif_pos hs, res_altSign, F.res_mul, reindexRes, F.res_comp]

lemma faceIdx_val {p : Nat} (k : Fin (p + 2)) (r : Fin (p + 1)) :
    (faceIdx k r).val = if r.val < k.val then r.val else r.val + 1 := by
  unfold faceIdx
  split <;> rfl

end PullLemmas

section Part1

lemma part1_diff_sq {I : Type u} (F : CoverPresheaf I) (p : Nat)
    (α : CechCochain F p) (σ : Fin (p + 3) → I) :
    cechDiff F (p + 1) (cechDiff F p α) σ = (F.sec (coverSupp σ)).zero := by
  let A := F.sec (coverSupp σ)
  rw [← pull_id F σ (cechDiff F (p + 1) (cechDiff F p α)), pull_cechDiff]
  have step1 :
      finSum A (fun k =>
        if hk : k < p + 3 then
          altSign A k (pull F σ (cechDiff F p α) (fun r => faceIdx ⟨k, hk⟩ r))
        else A.zero) (p + 3) =
      finSum A (fun k =>
        finSum A (fun j =>
          if hk : k < p + 3 then
            if hj : j < p + 2 then
              altSign A (k + j)
                (pull F σ α (fun r => faceIdx ⟨k, hk⟩ (faceIdx ⟨j, hj⟩ r)))
            else A.zero
          else A.zero) (p + 2)) (p + 3) := by
    apply finSum_congr
    intro k hk
    simp only [dif_pos hk, pull_cechDiff]
    rw [← finSum_altSign]
    apply finSum_congr
    intro j hj
    simp only [dif_pos hj]
    rw [altSign_add]
  rw [step1, finSum_triangle]
  apply finSum_zero_of_all_zero
  intro b hb
  apply finSum_zero_of_all_zero
  intro a ha
  have ha1 : a < p + 2 := by omega
  have ha2 : a < p + 3 := by omega
  have hb1 : b - 1 < p + 2 := by omega
  simp only [dif_pos hb, dif_pos ha1, dif_pos ha2, dif_pos hb1]
  have hpull :
      pull F σ α (fun r => faceIdx ⟨b, hb⟩ (faceIdx ⟨a, ha1⟩ r)) =
        pull F σ α (fun r => faceIdx ⟨a, ha2⟩ (faceIdx ⟨b - 1, hb1⟩ r)) := by
    apply pull_congr
    intro r
    rw [faceIdx_val, faceIdx_val, faceIdx_val, faceIdx_val]
    dsimp only
    by_cases h1 : r.val < a
    · simp only [if_pos h1, if_pos (by omega : r.val < b), if_pos (by omega : r.val < b - 1)]
    · by_cases h2 : r.val + 1 < b
      · simp only [if_neg h1, if_pos h2, if_pos (by omega : r.val < b - 1)]
      · simp only [if_neg h1, if_neg h2, if_neg (by omega : ¬(r.val < b - 1)), if_neg (by omega : ¬(r.val + 1 < a))]
  rw [hpull]
  exact altSign_cancel A (b + a) (a + (b - 1)) (by omega) _

lemma part1_cup_assoc {I : Type u} (F : CoverPresheaf I) (p q r : Nat)
    (α : CechCochain F p) (β : CechCochain F q) (γ : CechCochain F r)
    (σ : Fin (p + q + r + 1) → I) :
    cechCup F (p + q) r (cechCup F p q α β) γ σ =
      reindexRes F σ (castIdx (Nat.add_assoc p q r).symm)
        (cechCup F p (q + r) α (cechCup F q r β γ)
          (fun k => σ (castIdx (Nat.add_assoc p q r).symm k))) := by
  let A := F.sec (coverSupp σ)
  rw [← pull_id F σ (cechCup F (p + q) r (cechCup F p q α β) γ)]
  rw [← pull_id F (fun k => σ (castIdx (Nat.add_assoc p q r).symm k)) (cechCup F p (q + r) α (cechCup F q r β γ))]
  rw [reindexRes_pull, pull_cechCup, pull_cechCup, pull_cechCup, pull_cechCup, A.mul_assoc]
  have hα :
      pull F σ α (fun k => frontIdx (p + q) r (frontIdx p q k)) =
        pull F σ α (fun k => castIdx (Nat.add_assoc p q r).symm (frontIdx p (q + r) k)) := by
    apply pull_congr; intro k; simp [frontIdx, castIdx]
  have hβ :
      pull F σ β (fun k => frontIdx (p + q) r (backIdx p q k)) =
        pull F σ β (fun k => castIdx (Nat.add_assoc p q r).symm (backIdx p (q + r) (frontIdx q r k))) := by
    apply pull_congr; intro k; simp [frontIdx, backIdx, castIdx]
  have hγ :
      pull F σ γ (fun k => backIdx (p + q) r k) =
        pull F σ γ (fun k => castIdx (Nat.add_assoc p q r).symm (backIdx p (q + r) (backIdx q r k))) := by
    apply pull_congr; intro k; simp [backIdx, castIdx, Nat.add_assoc]
  rw [hα, hβ, hγ]

lemma part1_one_cup {I : Type u} (F : CoverPresheaf I) (p : Nat)
    (α : CechCochain F p) (σ : Fin (0 + p + 1) → I) :
    cechCup F 0 p (cechOne F) α σ =
      reindexRes F σ (castIdx (Nat.zero_add p).symm)
        (α (fun k => σ (castIdx (Nat.zero_add p).symm k))) := by
  let A := F.sec (coverSupp σ)
  rw [← pull_id F σ (cechCup F 0 p (cechOne F) α)]
  have hrhs :
      reindexRes F σ (castIdx (Nat.zero_add p).symm)
        (α (fun k => σ (castIdx (Nat.zero_add p).symm k))) =
      pull F σ α (fun k => castIdx (Nat.zero_add p).symm k) := rfl
  rw [hrhs, pull_cechCup, pull_cechOne, A.one_mul]
  apply pull_congr
  intro k
  simp [backIdx, castIdx]

lemma part1_cup_one {I : Type u} (F : CoverPresheaf I) (p : Nat)
    (α : CechCochain F p) (σ : Fin (p + 0 + 1) → I) :
    cechCup F p 0 α (cechOne F) σ = α σ := by
  let A := F.sec (coverSupp σ)
  rw [← pull_id F σ (cechCup F p 0 α (cechOne F)), pull_cechCup, pull_cechOne, mul_one]
  have h1 : pull F σ α (fun r => frontIdx p 0 r) = pull F σ α (fun r => r) := by
    apply pull_congr; intro r; simp [frontIdx]
  rw [h1, pull_id]

lemma part1_leibniz {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F p) (β : CechCochain F q) (σ : Fin (p + q + 2) → I) :
    cechDiff F (p + q) (cechCup F p q α β) σ =
      (F.sec (coverSupp σ)).add
        (reindexRes F σ (castIdx (by omega : p + 1 + q = p + q + 1))
          (cechCup F (p + 1) q (cechDiff F p α) β
            (fun k => σ (castIdx (by omega : p + 1 + q = p + q + 1) k))))
        (altSign (F.sec (coverSupp σ)) p
          (cechCup F p (q + 1) α (cechDiff F q β) σ)) := by
  let A := F.sec (coverSupp σ)
  let hcast : Fin (p + 1 + q + 1) → Fin (p + q + 2) :=
    castIdx (by omega : p + 1 + q = p + q + 1)
  rw [← pull_id F σ (cechDiff F (p + q) (cechCup F p q α β))]
  rw [← pull_id F (fun k => σ (hcast k)) (cechCup F (p + 1) q (cechDiff F p α) β)]
  rw [← pull_id F σ (cechCup F p (q + 1) α (cechDiff F q β))]
  rw [reindexRes_pull, pull_cechDiff, pull_cechCup, pull_cechDiff, pull_cechCup, pull_cechDiff]
  have hlhs :
      finSum A (fun k =>
        if hk : k < p + q + 2 then
          altSign A k (pull F σ (cechCup F p q α β) (fun r => faceIdx ⟨k, hk⟩ r))
        else A.zero) (p + q + 2) =
      A.add
        (finSum A (fun k =>
          if hk : k < p + q + 2 then
            altSign A k
              (A.mul
                (pull F σ α (fun r => faceIdx ⟨k, hk⟩ (frontIdx p q r)))
                (pull F σ β (fun r => faceIdx ⟨k, hk⟩ (backIdx p q r))))
          else A.zero) (p + 1))
        (finSum A (fun k =>
          if hk : p + 1 + k < p + q + 2 then
            altSign A (p + 1 + k)
              (A.mul
                (pull F σ α (fun r => faceIdx ⟨p + 1 + k, hk⟩ (frontIdx p q r)))
                (pull F σ β (fun r => faceIdx ⟨p + 1 + k, hk⟩ (backIdx p q r))))
          else A.zero) (q + 1)) := by
    rw [finSum_split_at A _ (m := p + 1) (by omega)]
    have hsub : p + q + 2 - (p + 1) = q + 1 := by omega
    rw [hsub]
    congr 1
    · apply finSum_congr
      intro k hk
      have hk' : k < p + q + 2 := by omega
      simp only [dif_pos hk', pull_cechCup]
      rfl
    · apply finSum_congr
      intro k hk
      have hk' : p + 1 + k < p + q + 2 := by omega
      simp only [dif_pos hk', pull_cechCup]
      rfl
  have hrhs1 :
      A.mul
        (finSum A (fun k =>
          if hk : k < p + 2 then
            altSign A k (pull F σ α (fun r => hcast (frontIdx (p + 1) q (faceIdx ⟨k, hk⟩ r))))
          else A.zero) (p + 2))
        (pull F σ β (fun r => hcast (backIdx (p + 1) q r))) =
      A.add
        (finSum A (fun k =>
          if hk : k < p + 2 then
            altSign A k
              (A.mul
                (pull F σ α (fun r => hcast (frontIdx (p + 1) q (faceIdx ⟨k, hk⟩ r))))
                (pull F σ β (fun r => hcast (backIdx (p + 1) q r))))
          else A.zero) (p + 1))
        (altSign A (p + 1)
          (A.mul
            (pull F σ α (fun r => hcast (frontIdx (p + 1) q (faceIdx ⟨p + 1, by omega⟩ r))))
            (pull F σ β (fun r => hcast (backIdx (p + 1) q r))))) := by
    rw [finSum_mul_right]
    have hlast : ∀ (g : Nat → A.Carrier),
        finSum A g (p + 2) = A.add (finSum A g (p + 1)) (g (p + 1)) := fun _ => rfl
    rw [hlast]
    rw [dif_pos (by omega : p + 1 < p + 2), ← altSign_mul_left]
    congr 1
    apply finSum_congr
    intro k hk
    have hk' : k < p + 2 := by omega
    simp only [dif_pos hk']
    rw [← altSign_mul_left]
  have hrhs2 :
      altSign A p
        (A.mul
          (pull F σ α (fun r => frontIdx p (q + 1) r))
          (finSum A (fun j =>
            if hj : j < q + 2 then
              altSign A j (pull F σ β (fun r => backIdx p (q + 1) (faceIdx ⟨j, hj⟩ r)))
            else A.zero) (q + 2))) =
      A.add
        (altSign A p
          (A.mul
            (pull F σ α (fun r => frontIdx p (q + 1) r))
            (pull F σ β (fun r => backIdx p (q + 1) (faceIdx ⟨0, by omega⟩ r)))))
        (finSum A (fun k =>
          if hk : k + 1 < q + 2 then
            altSign A (p + (k + 1))
              (A.mul
                (pull F σ α (fun r => frontIdx p (q + 1) r))
                (pull F σ β (fun r => backIdx p (q + 1) (faceIdx ⟨k + 1, hk⟩ r))))
          else A.zero) (q + 1)) := by
    rw [finSum_mul_left, ← finSum_altSign, finSum_succ_first]
    have hhead :
        altSign A p
          (A.mul
            (pull F σ α (fun r => frontIdx p (q + 1) r))
            (if hj : 0 < q + 2 then
              altSign A 0 (pull F σ β (fun r => backIdx p (q + 1) (faceIdx ⟨0, hj⟩ r)))
            else A.zero)) =
        altSign A p
          (A.mul
            (pull F σ α (fun r => frontIdx p (q + 1) r))
            (pull F σ β (fun r => backIdx p (q + 1) (faceIdx ⟨0, by omega⟩ r)))) := by
      simp only [dif_pos (by omega : 0 < q + 2)]
      rw [← altSign_mul_right, ← altSign_add, Nat.add_zero]
    have htail :
        finSum A (fun k =>
          altSign A p
            (A.mul
              (pull F σ α (fun r => frontIdx p (q + 1) r))
              (if hj : k + 1 < q + 2 then
                altSign A (k + 1) (pull F σ β (fun r => backIdx p (q + 1) (faceIdx ⟨k + 1, hj⟩ r)))
              else A.zero))) (q + 1) =
        finSum A (fun k =>
          if hk : k + 1 < q + 2 then
            altSign A (p + (k + 1))
              (A.mul
                (pull F σ α (fun r => frontIdx p (q + 1) r))
                (pull F σ β (fun r => backIdx p (q + 1) (faceIdx ⟨k + 1, hk⟩ r))))
          else A.zero) (q + 1) := by
      apply finSum_congr
      intro k hk
      have hk' : k + 1 < q + 2 := by omega
      simp only [dif_pos hk']
      rw [← altSign_mul_right, ← altSign_add]
    rw [hhead, htail]
  rw [hlhs, hrhs1, hrhs2]
  have hL1 :
      finSum A (fun k =>
        if hk : k < p + q + 2 then
          altSign A k
            (A.mul
              (pull F σ α (fun r => faceIdx ⟨k, hk⟩ (frontIdx p q r)))
              (pull F σ β (fun r => faceIdx ⟨k, hk⟩ (backIdx p q r))))
        else A.zero) (p + 1) =
      finSum A (fun k =>
        if hk : k < p + 2 then
          altSign A k
            (A.mul
              (pull F σ α (fun r => hcast (frontIdx (p + 1) q (faceIdx ⟨k, hk⟩ r))))
              (pull F σ β (fun r => hcast (backIdx (p + 1) q r))))
        else A.zero) (p + 1) := by
    apply finSum_congr
    intro k hk
    have hk1 : k < p + q + 2 := by omega
    have hk2 : k < p + 2 := by omega
    simp only [dif_pos hk1, dif_pos hk2]
    congr 1
    congr 1
    · apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, frontIdx, hcast, castIdx]
      (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
    · apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, backIdx, hcast, castIdx]
      (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
  have hL2 :
      finSum A (fun k =>
        if hk : p + 1 + k < p + q + 2 then
          altSign A (p + 1 + k)
            (A.mul
              (pull F σ α (fun r => faceIdx ⟨p + 1 + k, hk⟩ (frontIdx p q r)))
              (pull F σ β (fun r => faceIdx ⟨p + 1 + k, hk⟩ (backIdx p q r))))
        else A.zero) (q + 1) =
      finSum A (fun k =>
        if hk : k + 1 < q + 2 then
          altSign A (p + (k + 1))
            (A.mul
              (pull F σ α (fun r => frontIdx p (q + 1) r))
              (pull F σ β (fun r => backIdx p (q + 1) (faceIdx ⟨k + 1, hk⟩ r))))
        else A.zero) (q + 1) := by
    apply finSum_congr
    intro k hk
    have hk1 : p + 1 + k < p + q + 2 := by omega
    have hk2 : k + 1 < q + 2 := by omega
    simp only [dif_pos hk1, dif_pos hk2]
    rw [show p + (k + 1) = p + 1 + k by omega]
    congr 1
    congr 1
    · apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, frontIdx]
      (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
    · apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, backIdx]
      (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
  have hmid :
      A.add
        (altSign A (p + 1)
          (A.mul
            (pull F σ α (fun r => hcast (frontIdx (p + 1) q (faceIdx ⟨p + 1, by omega⟩ r))))
            (pull F σ β (fun r => hcast (backIdx (p + 1) q r)))))
        (altSign A p
          (A.mul
            (pull F σ α (fun r => frontIdx p (q + 1) r))
            (pull F σ β (fun r => backIdx p (q + 1) (faceIdx ⟨0, by omega⟩ r))))) =
      A.zero := by
    have ha :
        pull F σ α (fun r => hcast (frontIdx (p + 1) q (faceIdx ⟨p + 1, by omega⟩ r))) =
          pull F σ α (fun r => frontIdx p (q + 1) r) := by
      apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, frontIdx, hcast, castIdx]
      (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
    have hb :
        pull F σ β (fun r => hcast (backIdx (p + 1) q r)) =
          pull F σ β (fun r => backIdx p (q + 1) (faceIdx ⟨0, by omega⟩ r)) := by
      apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, backIdx, hcast, castIdx]
      (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
    rw [ha, hb]
    exact altSign_cancel A (p + 1) p (by omega) _
  rw [hL1, hL2]
  have houter : ∀ x y : A.Carrier, (F.sec (coverSupp σ)).add x y = A.add x y := fun _ _ => rfl
  rw [houter, A.add_assoc _ (altSign A (p + 1) _), ← A.add_assoc (altSign A (p + 1) _),
    hmid, A.zero_add]

end Part1

section Part2

lemma part2_noncomm (R : CommRingObj.{u}) (hR : R.one ≠ R.zero) :
    ∃ (α β : CechCochain (constPresheaf (ULift.{u} Bool) R) 1)
      (σ : Fin 3 → ULift.{u} Bool),
      cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 α β σ ≠
        R.neg (cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 β α σ) := by
  let α : CechCochain (constPresheaf (ULift.{u} Bool) R) 1 :=
    fun f => match (f 0).down, (f 1).down with
      | false, true => R.one
      | _, _ => R.zero
  let β : CechCochain (constPresheaf (ULift.{u} Bool) R) 1 :=
    fun f => match (f 0).down, (f 1).down with
      | true, false => R.one
      | _, _ => R.zero
  let σ : Fin 3 → ULift.{u} Bool :=
    fun k => match k.val with
      | 0 => ULift.up false
      | 1 => ULift.up true
      | _ => ULift.up false
  refine ⟨α, β, σ, ?_⟩
  have h1 : cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 α β σ = R.one := by
    dsimp [cechCup, constPresheaf, reindexRes, frontIdx, backIdx, α, β, σ]
    exact mul_one R R.one
  have h2 : cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 β α σ = R.zero := by
    dsimp [cechCup, constPresheaf, reindexRes, frontIdx, backIdx, α, β, σ]
    exact mul_zero R R.zero
  rw [h1, h2, neg_zero R]
  exact hR

end Part2

section Part3

def p3_hc1 (p q : Nat) : Fin ((p + 1) + q + 2) → Fin (p + q + 3) :=
  castIdx (by omega : (p + 1) + q + 1 = p + q + 2)

def p3_D1 {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  finSum A (fun s =>
    finSum A (fun k =>
      if hs : s < p + 1 then
        if hk : k < p + q + 3 then
          altSign A ((p + 1 - s) * (q + 2) + k)
            (A.mul
              (pull F σ α (fun r => faceIdx ⟨k, hk⟩ (cup1OuterIdx p q s r)))
              (pull F σ β (fun r => faceIdx ⟨k, hk⟩ (cup1InnerIdx p q s hs r))))
        else A.zero
      else A.zero) (s + 1)) (p + 1)

def p3_D2 {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  finSum A (fun s =>
    finSum A (fun j =>
      if hs : s < p + 1 then
        if hk : s + 1 + j < p + q + 3 then
          altSign A ((p + 1 - s) * (q + 2) + (s + 1 + j))
            (A.mul
              (pull F σ α (fun r => faceIdx ⟨s + 1 + j, hk⟩ (cup1OuterIdx p q s r)))
              (pull F σ β (fun r => faceIdx ⟨s + 1 + j, hk⟩ (cup1InnerIdx p q s hs r))))
        else A.zero
      else A.zero) (q + 1)) (p + 1)

def p3_D3 {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  finSum A (fun s =>
    finSum A (fun j =>
      if hs : s < p + 1 then
        if hk : s + q + 2 + j < p + q + 3 then
          altSign A ((p + 1 - s) * (q + 2) + (s + q + 2 + j))
            (A.mul
              (pull F σ α (fun r => faceIdx ⟨s + q + 2 + j, hk⟩ (cup1OuterIdx p q s r)))
              (pull F σ β (fun r => faceIdx ⟨s + q + 2 + j, hk⟩ (cup1InnerIdx p q s hs r))))
        else A.zero
      else A.zero) (p + 1 - s)) (p + 1)

def p3_Clow {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  finSum A (fun s =>
    finSum A (fun k =>
      if hs : s + 1 < p + 2 then
        if hk : k < p + 3 then
          altSign A ((p + 2 - (s + 1)) * (q + 2) + k + 1)
            (A.mul
              (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q (s + 1) (faceIdx ⟨k, hk⟩ r))))
              (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q (s + 1) hs r))))
        else A.zero
      else A.zero) (s + 1)) (p + 1)

def p3_Chigh {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  finSum A (fun s =>
    finSum A (fun j =>
      if hs : s < p + 2 then
        if hk : s + 2 + j < p + 3 then
          altSign A ((p + 2 - s) * (q + 2) + (s + 2 + j) + 1)
            (A.mul
              (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s (faceIdx ⟨s + 2 + j, hk⟩ r))))
              (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s hs r))))
        else A.zero
      else A.zero) (p + 1 - s)) (p + 1)

def p3_ba {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  altSign A ((p + 2 - 0) * (q + 2) + 0 + 1)
    (A.mul
      (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q 0 (faceIdx ⟨0, by omega⟩ r))))
      (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q 0 (by omega) r))))

def p3_Cdiag {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  finSum A (fun s =>
    if hs : s + 1 < p + 2 then
      if hk : s + 1 < p + 3 then
        altSign A ((p + 2 - (s + 1)) * (q + 2) + (s + 1) + 1)
          (A.mul
            (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q (s + 1) (faceIdx ⟨s + 1, hk⟩ r))))
            (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q (s + 1) hs r))))
      else A.zero
    else A.zero) (p + 1)

def p3_ab {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  altSign A ((p + 2 - (p + 1)) * (q + 2) + (p + 2) + 1)
    (A.mul
      (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q (p + 1) (faceIdx ⟨p + 2, by omega⟩ r))))
      (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q (p + 1) (by omega) r))))

def p3_Csup {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  finSum A (fun s =>
    if hs : s < p + 2 then
      if hk : s + 1 < p + 3 then
        altSign A ((p + 2 - s) * (q + 2) + (s + 1) + 1)
          (A.mul
            (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s (faceIdx ⟨s + 1, hk⟩ r))))
            (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s hs r))))
      else A.zero
    else A.zero) (p + 1)

def p3_Bmid {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  finSum A (fun s =>
    finSum A (fun j =>
      if hs : s < p + 1 then
        if hj : 1 + j < q + 3 then
          altSign A (p + 1 + (p + 1 - s) * (q + 3) + (1 + j) + 1)
            (A.mul
              (pull F σ α (fun r => cup1OuterIdx p (q + 1) s r))
              (pull F σ β (fun r => cup1InnerIdx p (q + 1) s hs (faceIdx ⟨1 + j, hj⟩ r))))
        else A.zero
      else A.zero) (q + 1)) (p + 1)

def p3_B0 {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  finSum A (fun s =>
    if hs : s < p + 1 then
      if hj : 0 < q + 3 then
        altSign A (p + 1 + (p + 1 - s) * (q + 3) + 0 + 1)
          (A.mul
            (pull F σ α (fun r => cup1OuterIdx p (q + 1) s r))
            (pull F σ β (fun r => cup1InnerIdx p (q + 1) s hs (faceIdx ⟨0, hj⟩ r))))
      else A.zero
    else A.zero) (p + 1)

def p3_Blast {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).Carrier :=
  let A := F.sec (coverSupp σ)
  finSum A (fun s =>
    if hs : s < p + 1 then
      if hj : q + 2 < q + 3 then
        altSign A (p + 1 + (p + 1 - s) * (q + 3) + (q + 2) + 1)
          (A.mul
            (pull F σ α (fun r => cup1OuterIdx p (q + 1) s r))
            (pull F σ β (fun r => cup1InnerIdx p (q + 1) s hs (faceIdx ⟨q + 2, hj⟩ r))))
      else A.zero
    else A.zero) (p + 1)

lemma part3_d_u1_eq {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    let A := F.sec (coverSupp σ)
    cechDiff F (p + q + 1) (cechCup1 F p q α β) σ =
      A.add (p3_D1 F p q α β σ) (A.add (p3_D2 F p q α β σ) (p3_D3 F p q α β σ)) := by
  intro A
  have hd_u1_raw :
      cechDiff F (p + q + 1) (cechCup1 F p q α β) σ =
        finSum A (fun s =>
          finSum A (fun k =>
            if hs : s < p + 1 then
              if hk : k < p + q + 3 then
                altSign A ((p + 1 - s) * (q + 2) + k)
                  (A.mul
                    (pull F σ α (fun r => faceIdx ⟨k, hk⟩ (cup1OuterIdx p q s r)))
                    (pull F σ β (fun r => faceIdx ⟨k, hk⟩ (cup1InnerIdx p q s hs r))))
              else A.zero
            else A.zero) (p + q + 3)) (p + 1) := by
    rw [← pull_id F σ (cechDiff F (p + q + 1) (cechCup1 F p q α β)), pull_cechDiff]
    rw [show (fun k =>
        if hk : k < p + q + 3 then
          altSign A k (pull F σ (cechCup1 F p q α β) (fun r => faceIdx ⟨k, hk⟩ r))
        else A.zero) =
      (fun k =>
        finSum A (fun s =>
          if hs : s < p + 1 then
            if hk : k < p + q + 3 then
              altSign A ((p + 1 - s) * (q + 2) + k)
                (A.mul
                  (pull F σ α (fun r => faceIdx ⟨k, hk⟩ (cup1OuterIdx p q s r)))
                  (pull F σ β (fun r => faceIdx ⟨k, hk⟩ (cup1InnerIdx p q s hs r))))
            else A.zero
          else A.zero) (p + 1)) from by
      funext k
      by_cases hk : k < p + q + 3
      · simp only [dif_pos hk, pull_cechCup1]
        rw [← finSum_altSign]
        apply finSum_congr
        intro s hs
        simp only [dif_pos hs]
        rw [← altSign_add, Nat.add_comm k]
      · simp only [dif_neg hk]
        symm
        apply finSum_zero_of_all_zero
        intro s hs
        simp [hs]]
    exact finSum_comm A _ (p + q + 3) (p + 1)
  unfold p3_D1 p3_D2 p3_D3
  rw [hd_u1_raw, ← finSum_add, ← finSum_add]
  apply finSum_congr
  intro s hs
  have hsplit1 := finSum_split_at A (fun k =>
    if hs' : s < p + 1 then
      if hk : k < p + q + 3 then
        altSign A ((p + 1 - s) * (q + 2) + k)
          (A.mul
            (pull F σ α (fun r => faceIdx ⟨k, hk⟩ (cup1OuterIdx p q s r)))
            (pull F σ β (fun r => faceIdx ⟨k, hk⟩ (cup1InnerIdx p q s hs' r))))
      else A.zero
    else A.zero) (m := s + 1) (n := p + q + 3) (by omega)
  have hsplit2 := finSum_split_at A (fun j =>
    if hs' : s < p + 1 then
      if hk : s + 1 + j < p + q + 3 then
        altSign A ((p + 1 - s) * (q + 2) + (s + 1 + j))
          (A.mul
            (pull F σ α (fun r => faceIdx ⟨s + 1 + j, hk⟩ (cup1OuterIdx p q s r)))
            (pull F σ β (fun r => faceIdx ⟨s + 1 + j, hk⟩ (cup1InnerIdx p q s hs' r))))
      else A.zero
    else A.zero) (m := q + 1) (n := p + q + 3 - (s + 1)) (by omega)
  rw [hsplit1, hsplit2, show p + q + 3 - (s + 1) - (q + 1) = p + 1 - s by omega]
  congr 1
  congr 1
  apply finSum_congr
  intro j hj
  rw [show s + 1 + (q + 1 + j) = s + q + 2 + j by omega]

lemma part3_da_u1_eq {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    let A := F.sec (coverSupp σ)
    let da_u1 := reindexRes F σ (p3_hc1 p q)
      (cechCup1 F (p + 1) q (cechDiff F (p + 1) α) β (fun k => σ (p3_hc1 p q k)))
    A.neg da_u1 =
      A.add (p3_Clow F p q α β σ)
        (A.add (p3_Chigh F p q α β σ)
          (A.add (A.add (p3_ba F p q α β σ) (p3_Cdiag F p q α β σ))
            (A.add (p3_ab F p q α β σ) (p3_Csup F p q α β σ)))) := by
  intro A da_u1
  have hda_u1_raw :
      A.neg da_u1 =
        finSum A (fun s' =>
          finSum A (fun k' =>
            if hs' : s' < p + 2 then
              if hk' : k' < p + 3 then
                altSign A ((p + 2 - s') * (q + 2) + k' + 1)
                  (A.mul
                    (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s' (faceIdx ⟨k', hk'⟩ r))))
                    (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s' hs' r))))
              else A.zero
            else A.zero) (p + 3)) (p + 2) := by
    have hda : da_u1 = pull F σ (cechCup1 F (p + 1) q (cechDiff F (p + 1) α) β) (p3_hc1 p q) :=
      reindexRes_self F σ (p3_hc1 p q) _
    rw [hda, pull_cechCup1, ← finSum_neg]
    apply finSum_congr
    intro s' hs'
    simp only [dif_pos hs', pull_cechDiff]
    rw [finSum_mul_right, ← finSum_altSign, ← finSum_neg]
    apply finSum_congr
    intro k' hk'
    simp only [dif_pos hk']
    rw [← altSign_mul_left, ← altSign_add, ← altSign_succ]
  rw [hda_u1_raw]
  have hsplit_inner : ∀ s' < p + 2,
      finSum A (fun k' =>
        if hs' : s' < p + 2 then
          if hk' : k' < p + 3 then
            altSign A ((p + 2 - s') * (q + 2) + k' + 1)
              (A.mul
                (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s' (faceIdx ⟨k', hk'⟩ r))))
                (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s' hs' r))))
          else A.zero
        else A.zero) (p + 3) =
      A.add
        (finSum A (fun k' =>
          if hs' : s' < p + 2 then
            if hk' : k' < p + 3 then
              altSign A ((p + 2 - s') * (q + 2) + k' + 1)
                (A.mul
                  (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s' (faceIdx ⟨k', hk'⟩ r))))
                  (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s' hs' r))))
            else A.zero
          else A.zero) s')
        (A.add
          (finSum A (fun j =>
            if hs' : s' < p + 2 then
              if hk' : s' + 2 + j < p + 3 then
                altSign A ((p + 2 - s') * (q + 2) + (s' + 2 + j) + 1)
                  (A.mul
                    (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s' (faceIdx ⟨s' + 2 + j, hk'⟩ r))))
                    (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s' hs' r))))
              else A.zero
            else A.zero) (p + 1 - s'))
          (A.add
            (if hs' : s' < p + 2 then
              if hk' : s' < p + 3 then
                altSign A ((p + 2 - s') * (q + 2) + s' + 1)
                  (A.mul
                    (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s' (faceIdx ⟨s', hk'⟩ r))))
                    (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s' hs' r))))
              else A.zero
            else A.zero)
            (if hs' : s' < p + 2 then
              if hk' : s' + 1 < p + 3 then
                altSign A ((p + 2 - s') * (q + 2) + (s' + 1) + 1)
                  (A.mul
                    (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s' (faceIdx ⟨s' + 1, hk'⟩ r))))
                    (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s' hs' r))))
              else A.zero
            else A.zero))) := by
    intro s' hs'
    have hs1 := finSum_split_at A (fun k' =>
      if hs'' : s' < p + 2 then
        if hk' : k' < p + 3 then
          altSign A ((p + 2 - s') * (q + 2) + k' + 1)
            (A.mul
              (pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s' (faceIdx ⟨k', hk'⟩ r))))
              (pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s' hs'' r))))
        else A.zero
      else A.zero) (m := s') (n := p + 3) (by omega)
    rw [hs1]
    congr 1
    have hrem : p + 3 - s' = 2 + (p + 1 - s') := by omega
    rw [hrem, finSum_split]
    simp only [finSum, A.zero_add, Nat.add_zero]
    rw [A.add_comm]
    congr 1
    apply finSum_congr
    intro j hj
    have hk_a : s' + (2 + j) < p + 3 := by omega
    have hk_b : s' + 2 + j < p + 3 := by omega
    simp only [dif_pos hs', dif_pos hk_a, dif_pos hk_b]
    have hfin : (⟨s' + (2 + j), hk_a⟩ : Fin (p + 3)) = ⟨s' + 2 + j, hk_b⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin, show s' + (2 + j) = s' + 2 + j by omega]
  rw [finSum_congr A hsplit_inner, finSum_add, finSum_add, finSum_add]
  unfold p3_Clow p3_Chigh p3_ba p3_Cdiag p3_ab p3_Csup
  congr 1
  · rw [finSum_succ_first]
    simp only [finSum, A.zero_add]
    rfl
  · congr 1
    · simp only [finSum, Nat.sub_self, add_zero]
      rfl
    · congr 1
      · rw [finSum_succ_first]
        simp only [dif_pos (by omega : 0 < p + 2), dif_pos (by omega : 0 < p + 3)]
        rfl
      · simp only [finSum]
        rw [dif_pos (by omega : p + 1 < p + 2), dif_pos (by omega : p + 1 + 1 < p + 3)]
        rw [A.add_comm]

lemma part3_a_u1_db_eq {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (σ : Fin (p + q + 3) → I) :
    let A := F.sec (coverSupp σ)
    let a_u1_db := cechCup1 F p (q + 1) α (cechDiff F (q + 1) β) σ
    A.neg (altSign A (p + 1) a_u1_db) =
      A.add (p3_Bmid F p q α β σ) (A.add (p3_B0 F p q α β σ) (p3_Blast F p q α β σ)) := by
  intro A a_u1_db
  have ha_u1_db_raw :
      A.neg (altSign A (p + 1) a_u1_db) =
        finSum A (fun s =>
          finSum A (fun j =>
            if hs : s < p + 1 then
              if hj : j < q + 3 then
                altSign A (p + 1 + (p + 1 - s) * (q + 3) + j + 1)
                  (A.mul
                    (pull F σ α (fun r => cup1OuterIdx p (q + 1) s r))
                    (pull F σ β (fun r => cup1InnerIdx p (q + 1) s hs (faceIdx ⟨j, hj⟩ r))))
              else A.zero
            else A.zero) (q + 3)) (p + 1) := by
    dsimp only [a_u1_db]
    rw [← pull_id F σ (cechCup1 F p (q + 1) α (cechDiff F (q + 1) β)), pull_cechCup1, ← finSum_altSign, ← finSum_neg]
    apply finSum_congr
    intro s hs
    simp only [dif_pos hs, pull_cechDiff]
    rw [finSum_mul_left, ← finSum_altSign, ← finSum_altSign, ← finSum_neg]
    apply finSum_congr
    intro j hj
    simp only [dif_pos hj]
    rw [← altSign_mul_right, ← altSign_add, ← altSign_add, ← altSign_succ]
  unfold p3_Bmid p3_B0 p3_Blast
  rw [ha_u1_db_raw, ← finSum_add, ← finSum_add]
  apply finSum_congr
  intro s hs
  rw [finSum_succ_first]
  have hlast : ∀ (g : Nat → A.Carrier),
      finSum A g (q + 2) = A.add (finSum A g (q + 1)) (g (q + 1)) := fun _ => rfl
  rw [hlast, add_left_comm A]
  congr 1
  apply finSum_congr
  intro k hk
  have hk1 : k + 1 < q + 3 := by omega
  have hk2 : 1 + k < q + 3 := by omega
  simp only [dif_pos hs, dif_pos hk1, dif_pos hk2]
  have hfin : (⟨k + 1, hk1⟩ : Fin (q + 3)) = ⟨1 + k, hk2⟩ := Fin.ext (Nat.add_comm k 1)
  rw [hfin, show p + 1 + (p + 1 - s) * (q + 3) + (k + 1) + 1 =
    p + 1 + (p + 1 - s) * (q + 3) + (1 + k) + 1 by omega]

lemma part3_h1 {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1))
    (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).add (p3_D1 F p q α β σ) (p3_Clow F p q α β σ) = (F.sec (coverSupp σ)).zero := by
  let A := F.sec (coverSupp σ)
  unfold p3_D1 p3_Clow
  apply finSum_add_eq_zero
  intro s hs
  apply finSum_add_eq_zero
  intro k hk
  have hk1 : k < p + q + 3 := by omega
  have hs1 : s + 1 < p + 2 := by omega
  have hk2 : k < p + 3 := by omega
  simp only [dif_pos hs, dif_pos hk1, dif_pos hs1, dif_pos hk2]
  have ha_eq :
      pull F σ α (fun r => faceIdx ⟨k, hk1⟩ (cup1OuterIdx p q s r)) =
        pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q (s + 1) (faceIdx ⟨k, hk2⟩ r))) := by
    apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1OuterIdx, p3_hc1, castIdx]
    (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
  have hb_eq :
      pull F σ β (fun r => faceIdx ⟨k, hk1⟩ (cup1InnerIdx p q s hs r)) =
        pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q (s + 1) hs1 r)) := by
    apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1InnerIdx, p3_hc1, castIdx]
    (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
  rw [ha_eq, hb_eq]
  apply altSign_cancel
  rw [show p + 2 - (s + 1) = p + 1 - s by omega]
  omega

lemma part3_h2 {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1))
    (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).add (p3_D2 F p q α β σ) (p3_Bmid F p q α β σ) = (F.sec (coverSupp σ)).zero := by
  let A := F.sec (coverSupp σ)
  unfold p3_D2 p3_Bmid
  apply finSum_add_eq_zero
  intro s hs
  apply finSum_add_eq_zero
  intro j hj
  have hk1 : s + 1 + j < p + q + 3 := by omega
  have hj1 : 1 + j < q + 3 := by omega
  simp only [dif_pos hs, dif_pos hk1, dif_pos hj1]
  have ha_eq :
      pull F σ α (fun r => faceIdx ⟨s + 1 + j, hk1⟩ (cup1OuterIdx p q s r)) =
        pull F σ α (fun r => cup1OuterIdx p (q + 1) s r) := by
    apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1OuterIdx]
    (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
  have hb_eq :
      pull F σ β (fun r => faceIdx ⟨s + 1 + j, hk1⟩ (cup1InnerIdx p q s hs r)) =
        pull F σ β (fun r => cup1InnerIdx p (q + 1) s hs (faceIdx ⟨1 + j, hj1⟩ r)) := by
    apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1InnerIdx]
    (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
  rw [ha_eq, hb_eq]
  apply altSign_cancel
  rw [show (p + 1 - s) * (q + 3) = (p + 1 - s) * (q + 2) + (p + 1 - s) by
    simp only [Nat.mul_add]; omega]
  omega

lemma part3_h3 {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1))
    (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).add (p3_D3 F p q α β σ) (p3_Chigh F p q α β σ) = (F.sec (coverSupp σ)).zero := by
  let A := F.sec (coverSupp σ)
  unfold p3_D3 p3_Chigh
  apply finSum_add_eq_zero
  intro s hs
  apply finSum_add_eq_zero
  intro j hj
  have hk1 : s + q + 2 + j < p + q + 3 := by omega
  have hs1 : s < p + 2 := by omega
  have hk2 : s + 2 + j < p + 3 := by omega
  simp only [dif_pos hs, dif_pos hk1, dif_pos hs1, dif_pos hk2]
  have ha_eq :
      pull F σ α (fun r => faceIdx ⟨s + q + 2 + j, hk1⟩ (cup1OuterIdx p q s r)) =
        pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s (faceIdx ⟨s + 2 + j, hk2⟩ r))) := by
    apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1OuterIdx, p3_hc1, castIdx]
    (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
  have hb_eq :
      pull F σ β (fun r => faceIdx ⟨s + q + 2 + j, hk1⟩ (cup1InnerIdx p q s hs r)) =
        pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s hs1 r)) := by
    apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1InnerIdx, p3_hc1, castIdx]
    (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
  rw [ha_eq, hb_eq]
  apply altSign_cancel
  rw [show p + 2 - s = (p + 1 - s) + 1 by omega]
  simp only [Nat.add_mul]
  omega

lemma part3_hd {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1))
    (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).add (p3_Cdiag F p q α β σ) (p3_B0 F p q α β σ) = (F.sec (coverSupp σ)).zero := by
  let A := F.sec (coverSupp σ)
  unfold p3_Cdiag p3_B0
  apply finSum_add_eq_zero
  intro s hs
  have hs1 : s + 1 < p + 2 := by omega
  have hk1 : s + 1 < p + 3 := by omega
  have hj0 : 0 < q + 3 := by omega
  simp only [dif_pos hs, dif_pos hs1, dif_pos hk1, dif_pos hj0]
  have ha_eq :
      pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q (s + 1) (faceIdx ⟨s + 1, hk1⟩ r))) =
        pull F σ α (fun r => cup1OuterIdx p (q + 1) s r) := by
    apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1OuterIdx, p3_hc1, castIdx]
    (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
  have hb_eq :
      pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q (s + 1) hs1 r)) =
        pull F σ β (fun r => cup1InnerIdx p (q + 1) s hs (faceIdx ⟨0, hj0⟩ r)) := by
    apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1InnerIdx, p3_hc1, castIdx]
    (try simp at *) <;> omega
  rw [ha_eq, hb_eq]
  apply altSign_cancel
  rw [show p + 2 - (s + 1) = p + 1 - s by omega]
  rw [show (p + 1 - s) * (q + 3) = (p + 1 - s) * (q + 2) + (p + 1 - s) by
    simp only [Nat.mul_add]; omega]
  omega

lemma part3_hs {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1))
    (σ : Fin (p + q + 3) → I) :
    (F.sec (coverSupp σ)).add (p3_Csup F p q α β σ) (p3_Blast F p q α β σ) = (F.sec (coverSupp σ)).zero := by
  let A := F.sec (coverSupp σ)
  unfold p3_Csup p3_Blast
  apply finSum_add_eq_zero
  intro s hs
  have hs1 : s < p + 2 := by omega
  have hk1 : s + 1 < p + 3 := by omega
  have hj2 : q + 2 < q + 3 := by omega
  simp only [dif_pos hs, dif_pos hs1, dif_pos hk1, dif_pos hj2]
  have ha_eq :
      pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q s (faceIdx ⟨s + 1, hk1⟩ r))) =
        pull F σ α (fun r => cup1OuterIdx p (q + 1) s r) := by
    apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1OuterIdx, p3_hc1, castIdx]
    (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
  have hb_eq :
      pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q s hs1 r)) =
        pull F σ β (fun r => cup1InnerIdx p (q + 1) s hs (faceIdx ⟨q + 2, hj2⟩ r)) := by
    apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1InnerIdx, p3_hc1, castIdx]
    (try simp at *)
  rw [ha_eq, hb_eq]
  apply altSign_cancel
  rw [show p + 2 - s = (p + 1 - s) + 1 by omega]
  rw [show (p + 1 - s) * (q + 3) = (p + 1 - s) * (q + 2) + (p + 1 - s) by
    simp only [Nat.mul_add]; omega]
  simp only [Nat.add_mul]
  omega

lemma part3_cup1 {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1))
    (σ : Fin (p + q + 3) → I) :
    let A := F.sec (coverSupp σ)
    let d_u1 := cechDiff F (p + q + 1) (cechCup1 F p q α β) σ
    let da_u1 := reindexRes F σ (castIdx (by omega : (p + 1) + q + 1 = p + q + 2))
      (cechCup1 F (p + 1) q (cechDiff F (p + 1) α) β
        (fun k => σ (castIdx (by omega : (p + 1) + q + 1 = p + q + 2) k)))
    let a_u1_db := cechCup1 F p (q + 1) α (cechDiff F (q + 1) β) σ
    let ab := reindexRes F σ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2))
      (cechCup F (p + 1) (q + 1) α β
        (fun k => σ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) k)))
    let ba := reindexRes F σ (castIdx (by omega : (q + 1) + (p + 1) = p + q + 2))
      (cechCup F (q + 1) (p + 1) β α
        (fun k => σ (castIdx (by omega : (q + 1) + (p + 1) = p + q + 2) k)))
    A.add (A.add d_u1 (A.neg da_u1)) (A.neg (altSign A (p + 1) a_u1_db)) =
      altSign A (p + q + 1) (A.add ab (A.neg (altSign A ((p + 1) * (q + 1)) ba))) := by
  intro A d_u1 da_u1 a_u1_db ab ba
  let hc_ab : Fin ((p + 1) + (q + 1) + 1) → Fin (p + q + 3) :=
    castIdx (by omega : (p + 1) + (q + 1) = p + q + 2)
  let hc_ba : Fin ((q + 1) + (p + 1) + 1) → Fin (p + q + 3) :=
    castIdx (by omega : (q + 1) + (p + 1) = p + q + 2)
  have hd_u1 : d_u1 = A.add (p3_D1 F p q α β σ) (A.add (p3_D2 F p q α β σ) (p3_D3 F p q α β σ)) :=
    part3_d_u1_eq F p q α β σ
  have hda_u1 :
      A.neg da_u1 =
        A.add (p3_Clow F p q α β σ)
          (A.add (p3_Chigh F p q α β σ)
            (A.add (A.add (p3_ba F p q α β σ) (p3_Cdiag F p q α β σ))
              (A.add (p3_ab F p q α β σ) (p3_Csup F p q α β σ)))) :=
    part3_da_u1_eq F p q α β σ
  have ha_u1_db :
      A.neg (altSign A (p + 1) a_u1_db) =
        A.add (p3_Bmid F p q α β σ) (A.add (p3_B0 F p q α β σ) (p3_Blast F p q α β σ)) :=
    part3_a_u1_db_eq F p q α β σ
  rw [hd_u1, hda_u1, ha_u1_db]
  rw [cancel_5_pairs A
    (part3_h1 F p q α β σ)
    (part3_h2 F p q α β σ)
    (part3_h3 F p q α β σ)
    (part3_hd F p q α β σ)
    (part3_hs F p q α β σ)]
  have hab_val :
      ab = A.mul
        (pull F σ α (fun r => hc_ab (frontIdx (p + 1) (q + 1) r)))
        (pull F σ β (fun r => hc_ab (backIdx (p + 1) (q + 1) r))) := by
    have h : ab = pull F σ (cechCup F (p + 1) (q + 1) α β) hc_ab := reindexRes_self F σ hc_ab _
    rw [h, pull_cechCup]
  have hba_val :
      ba = A.mul
        (pull F σ β (fun r => hc_ba (frontIdx (q + 1) (p + 1) r)))
        (pull F σ α (fun r => hc_ba (backIdx (q + 1) (p + 1) r))) := by
    have h : ba = pull F σ (cechCup F (q + 1) (p + 1) β α) hc_ba := reindexRes_self F σ hc_ba _
    rw [h, pull_cechCup]
  have hab_eq :
      p3_ab F p q α β σ = altSign A (p + q + 1) ab := by
    rw [hab_val]
    dsimp only [p3_ab]
    have ha_eq :
        pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q (p + 1) (faceIdx ⟨p + 2, by omega⟩ r))) =
          pull F σ α (fun r => hc_ab (frontIdx (p + 1) (q + 1) r)) := by
      apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1OuterIdx, frontIdx, p3_hc1, hc_ab, castIdx]
      (try simp at *) <;> (try split_ifs) <;> (try simp at *) <;> omega
    have hb_eq :
        pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q (p + 1) (by omega) r)) =
          pull F σ β (fun r => hc_ab (backIdx (p + 1) (q + 1) r)) := by
      apply pull_congr; intro r; dsimp only [cup1InnerIdx, backIdx, p3_hc1, hc_ab, castIdx]
    rw [ha_eq, hb_eq]
    apply altSign_eq_of_mod_eq
    rw [show p + 2 - (p + 1) = 1 by omega]
    omega
  have hba_eq :
      p3_ba F p q α β σ = altSign A (p + q + 1) (A.neg (altSign A ((p + 1) * (q + 1)) ba)) := by
    rw [hba_val, A.mul_comm]
    dsimp only [p3_ba]
    have ha_eq :
        pull F σ α (fun r => p3_hc1 p q (cup1OuterIdx (p + 1) q 0 (faceIdx ⟨0, by omega⟩ r))) =
          pull F σ α (fun r => hc_ba (backIdx (q + 1) (p + 1) r)) := by
      apply pull_congr; intro r; have hr := r.isLt; dsimp only [faceIdx, cup1OuterIdx, backIdx, p3_hc1, hc_ba, castIdx]
      (try simp at *) <;> omega
    have hb_eq :
        pull F σ β (fun r => p3_hc1 p q (cup1InnerIdx (p + 1) q 0 (by omega) r)) =
          pull F σ β (fun r => hc_ba (frontIdx (q + 1) (p + 1) r)) := by
      apply pull_congr; intro r; dsimp only [cup1InnerIdx, frontIdx, p3_hc1, hc_ba, castIdx]; omega
    rw [ha_eq, hb_eq, ← altSign_succ, ← altSign_add]
    apply altSign_eq_of_mod_eq
    rw [show (p + 2 - 0) * (q + 2) = (p + 1) * (q + 1) + p + q + 3 by
      simp only [Nat.sub_zero, Nat.add_mul, Nat.mul_add]; omega]
    omega
  rw [hab_eq, hba_eq, ← altSign_add_distrib]

end Part3

section Part4

lemma part4_hpart1 {I : Type u} (F : CoverPresheaf I) (p q r : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (γ : CechCochain F (r + 1))
    (σ : Fin (p + q + r + 3) → I) :
    let A := F.sec (coverSupp σ)
    let hc_l : Fin ((p + q + 1) + r + 2) → Fin (p + q + r + 3) :=
      castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
    let hc_in : Fin ((p + 1) + (q + 1) + 1) → Fin (p + q + 3) :=
      castIdx (by omega : (p + 1) + (q + 1) = p + q + 2)
    let hc_r1 : Fin ((p + 1) + (q + r + 1) + 1) → Fin (p + q + r + 3) :=
      castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
    finSum A (fun k =>
      if hs : p + 1 + k < p + q + 2 then
        altSign A ((p + q + 2 - (p + 1 + k)) * (r + 2))
          (A.mul
            (A.mul
              (pull F σ α (fun t => hc_l (cup1OuterIdx (p + q + 1) r (p + 1 + k) (hc_in (frontIdx (p + 1) (q + 1) t)))))
              (pull F σ β (fun t => hc_l (cup1OuterIdx (p + q + 1) r (p + 1 + k) (hc_in (backIdx (p + 1) (q + 1) t))))))
            (pull F σ γ (fun t => hc_l (cup1InnerIdx (p + q + 1) r (p + 1 + k) hs t))))
      else A.zero) (q + 1) =
    finSum A (fun s' =>
      if hs' : s' < q + 1 then
        altSign A ((q + 1 - s') * (r + 2))
          (A.mul
            (pull F σ α (fun t => hc_r1 (frontIdx (p + 1) (q + r + 1) t)))
            (A.mul
              (pull F σ β (fun t => hc_r1 (backIdx (p + 1) (q + r + 1) (cup1OuterIdx q r s' t))))
              (pull F σ γ (fun t => hc_r1 (backIdx (p + 1) (q + r + 1) (cup1InnerIdx q r s' hs' t))))))
      else A.zero) (q + 1) := by
  intro A hc_l hc_in hc_r1
  apply finSum_congr
  intro s' hs'
  have hs1 : p + 1 + s' < p + q + 2 := by omega
  simp only [dif_pos hs1, dif_pos hs']
  have ha_eq :
      pull F σ α (fun t => hc_l (cup1OuterIdx (p + q + 1) r (p + 1 + s') (hc_in (frontIdx (p + 1) (q + 1) t)))) =
        pull F σ α (fun t => hc_r1 (frontIdx (p + 1) (q + r + 1) t)) := by
    apply pull_congr; intro t; dsimp only [cup1OuterIdx, frontIdx, hc_l, hc_in, hc_r1, castIdx]
    rw [dif_pos (by omega)]
  have hb_eq :
      pull F σ β (fun t => hc_l (cup1OuterIdx (p + q + 1) r (p + 1 + s') (hc_in (backIdx (p + 1) (q + 1) t)))) =
        pull F σ β (fun t => hc_r1 (backIdx (p + 1) (q + r + 1) (cup1OuterIdx q r s' t))) := by
    apply pull_congr; intro t; dsimp only [cup1OuterIdx, backIdx, hc_l, hc_in, hc_r1, castIdx]
    by_cases h : t.val ≤ s'
    · rw [dif_pos (by omega), dif_pos h]
    · rw [dif_neg (by omega), dif_neg h]; dsimp only; omega
  have hc_eq :
      pull F σ γ (fun t => hc_l (cup1InnerIdx (p + q + 1) r (p + 1 + s') hs1 t)) =
        pull F σ γ (fun t => hc_r1 (backIdx (p + 1) (q + r + 1) (cup1InnerIdx q r s' hs' t))) := by
    apply pull_congr; intro t; dsimp only [cup1InnerIdx, backIdx, hc_l, hc_r1, castIdx]; omega
  rw [ha_eq, hb_eq, hc_eq, A.mul_assoc]
  congr 1
  rw [show p + q + 2 - (p + 1 + s') = q + 1 - s' by omega]

lemma part4_hpart2 {I : Type u} (F : CoverPresheaf I) (p q r : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (γ : CechCochain F (r + 1))
    (σ : Fin (p + q + r + 3) → I) :
    let A := F.sec (coverSupp σ)
    let hc_l : Fin ((p + q + 1) + r + 2) → Fin (p + q + r + 3) :=
      castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
    let hc_in : Fin ((p + 1) + (q + 1) + 1) → Fin (p + q + 3) :=
      castIdx (by omega : (p + 1) + (q + 1) = p + q + 2)
    let hc_r2 : Fin ((p + r + 1) + (q + 1) + 1) → Fin (p + q + r + 3) :=
      castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
    finSum A (fun s =>
      if hs : s < p + q + 2 then
        altSign A ((p + q + 2 - s) * (r + 2))
          (A.mul
            (A.mul
              (pull F σ α (fun t => hc_l (cup1OuterIdx (p + q + 1) r s (hc_in (frontIdx (p + 1) (q + 1) t)))))
              (pull F σ β (fun t => hc_l (cup1OuterIdx (p + q + 1) r s (hc_in (backIdx (p + 1) (q + 1) t))))))
            (pull F σ γ (fun t => hc_l (cup1InnerIdx (p + q + 1) r s hs t))))
      else A.zero) (p + 1) =
    finSum A (fun s =>
      if hs : s < p + 1 then
        altSign A ((q + 1) * (r + 2) + (p + 1 - s) * (r + 2))
          (A.mul
            (A.mul
              (pull F σ α (fun t => hc_r2 (frontIdx (p + r + 1) (q + 1) (cup1OuterIdx p r s t))))
              (pull F σ γ (fun t => hc_r2 (frontIdx (p + r + 1) (q + 1) (cup1InnerIdx p r s hs t)))))
            (pull F σ β (fun t => hc_r2 (backIdx (p + r + 1) (q + 1) t))))
      else A.zero) (p + 1) := by
  intro A hc_l hc_in hc_r2
  apply finSum_congr
  intro s hs
  have hs1 : s < p + q + 2 := by omega
  simp only [dif_pos hs1, dif_pos hs]
  have ha_eq :
      pull F σ α (fun t => hc_l (cup1OuterIdx (p + q + 1) r s (hc_in (frontIdx (p + 1) (q + 1) t)))) =
        pull F σ α (fun t => hc_r2 (frontIdx (p + r + 1) (q + 1) (cup1OuterIdx p r s t))) := by
    apply pull_congr; intro t; dsimp only [cup1OuterIdx, frontIdx, hc_l, hc_in, hc_r2, castIdx]
    by_cases h : t.val ≤ s
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h]
  have hb_eq :
      pull F σ β (fun t => hc_l (cup1OuterIdx (p + q + 1) r s (hc_in (backIdx (p + 1) (q + 1) t)))) =
        pull F σ β (fun t => hc_r2 (backIdx (p + r + 1) (q + 1) t)) := by
    apply pull_congr; intro t; dsimp only [cup1OuterIdx, backIdx, hc_l, hc_in, hc_r2, castIdx]
    rw [dif_neg (by omega)]; dsimp only; omega
  have hc_eq :
      pull F σ γ (fun t => hc_l (cup1InnerIdx (p + q + 1) r s hs1 t)) =
        pull F σ γ (fun t => hc_r2 (frontIdx (p + r + 1) (q + 1) (cup1InnerIdx p r s hs t))) := by
    apply pull_congr; intro t; dsimp only [cup1InnerIdx, frontIdx, hc_l, hc_r2, castIdx]
  rw [ha_eq, hb_eq, hc_eq]
  have hmul :
      A.mul
        (A.mul
          (pull F σ α (fun t => hc_r2 (frontIdx (p + r + 1) (q + 1) (cup1OuterIdx p r s t))))
          (pull F σ β (fun t => hc_r2 (backIdx (p + r + 1) (q + 1) t))))
        (pull F σ γ (fun t => hc_r2 (frontIdx (p + r + 1) (q + 1) (cup1InnerIdx p r s hs t)))) =
      A.mul
        (A.mul
          (pull F σ α (fun t => hc_r2 (frontIdx (p + r + 1) (q + 1) (cup1OuterIdx p r s t))))
          (pull F σ γ (fun t => hc_r2 (frontIdx (p + r + 1) (q + 1) (cup1InnerIdx p r s hs t)))))
        (pull F σ β (fun t => hc_r2 (backIdx (p + r + 1) (q + 1) t))) := by
    rw [A.mul_assoc, A.mul_comm (pull F σ β _), ← A.mul_assoc]
  rw [hmul]
  apply altSign_eq_of_mod_eq
  rw [show p + q + 2 - s = (q + 1) + (p + 1 - s) by omega, Nat.add_mul]

lemma part4_hirsch {I : Type u} (F : CoverPresheaf I) (p q r : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (γ : CechCochain F (r + 1))
    (σ : Fin (p + q + r + 3) → I) :
    let A := F.sec (coverSupp σ)
    let lhs := reindexRes F σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2))
      (cechCup1 F (p + q + 1) r
        (fun τ => reindexRes F τ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2))
          (cechCup F (p + 1) (q + 1) α β
            (fun k => τ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) k))))
        γ
        (fun k => σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2) k)))
    let rhs1 := reindexRes F σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2))
      (cechCup F (p + 1) (q + r + 1) α (cechCup1 F q r β γ)
        (fun k => σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2) k)))
    let rhs2 := reindexRes F σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2))
      (cechCup F (p + r + 1) (q + 1) (cechCup1 F p r α γ) β
        (fun k => σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2) k)))
    lhs = A.add rhs1 (altSign A ((q + 1) * (r + 2)) rhs2) := by
  intro A lhs rhs1 rhs2
  let hc_l : Fin ((p + q + 1) + r + 2) → Fin (p + q + r + 3) :=
    castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
  let hc_in : Fin ((p + 1) + (q + 1) + 1) → Fin (p + q + 3) :=
    castIdx (by omega : (p + 1) + (q + 1) = p + q + 2)
  let hc_r1 : Fin ((p + 1) + (q + r + 1) + 1) → Fin (p + q + r + 3) :=
    castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
  let hc_r2 : Fin ((p + r + 1) + (q + 1) + 1) → Fin (p + q + r + 3) :=
    castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
  have hlhs :
      lhs =
        finSum A (fun s =>
          if hs : s < p + q + 2 then
            altSign A ((p + q + 2 - s) * (r + 2))
              (A.mul
                (A.mul
                  (pull F σ α (fun t => hc_l (cup1OuterIdx (p + q + 1) r s (hc_in (frontIdx (p + 1) (q + 1) t)))))
                  (pull F σ β (fun t => hc_l (cup1OuterIdx (p + q + 1) r s (hc_in (backIdx (p + 1) (q + 1) t))))))
                (pull F σ γ (fun t => hc_l (cup1InnerIdx (p + q + 1) r s hs t))))
          else A.zero) (p + q + 2) := by
    have h0 : lhs = pull F σ
        (cechCup1 F (p + q + 1) r
          (fun τ => pull F τ (cechCup F (p + 1) (q + 1) α β) hc_in) γ) hc_l :=
      reindexRes_self F σ hc_l _
    rw [h0, pull_cechCup1]
    apply finSum_congr
    intro s hs
    simp only [dif_pos hs]
    congr 1
    congr 1
    have h1 := reindexRes_pull F σ (fun t => hc_l (cup1OuterIdx (p + q + 1) r s t))
      (cechCup F (p + 1) (q + 1) α β) hc_in
    change pull F σ (fun τ => pull F τ (cechCup F (p + 1) (q + 1) α β) hc_in) _ = _
    unfold pull at h1 ⊢
    rw [h1]
    exact pull_cechCup F σ α β (fun t => hc_l (cup1OuterIdx (p + q + 1) r s (hc_in t)))
  have hrhs1 :
      rhs1 =
        finSum A (fun s' =>
          if hs' : s' < q + 1 then
            altSign A ((q + 1 - s') * (r + 2))
              (A.mul
                (pull F σ α (fun t => hc_r1 (frontIdx (p + 1) (q + r + 1) t)))
                (A.mul
                  (pull F σ β (fun t => hc_r1 (backIdx (p + 1) (q + r + 1) (cup1OuterIdx q r s' t))))
                  (pull F σ γ (fun t => hc_r1 (backIdx (p + 1) (q + r + 1) (cup1InnerIdx q r s' hs' t))))))
          else A.zero) (q + 1) := by
    have h0 : rhs1 = pull F σ (cechCup F (p + 1) (q + r + 1) α (cechCup1 F q r β γ)) hc_r1 :=
      reindexRes_self F σ hc_r1 _
    rw [h0, pull_cechCup, pull_cechCup1, finSum_mul_left]
    apply finSum_congr
    intro s' hs'
    simp only [dif_pos hs']
    rw [← altSign_mul_right]
  have hrhs2 :
      altSign A ((q + 1) * (r + 2)) rhs2 =
        finSum A (fun s =>
          if hs : s < p + 1 then
            altSign A ((q + 1) * (r + 2) + (p + 1 - s) * (r + 2))
              (A.mul
                (A.mul
                  (pull F σ α (fun t => hc_r2 (frontIdx (p + r + 1) (q + 1) (cup1OuterIdx p r s t))))
                  (pull F σ γ (fun t => hc_r2 (frontIdx (p + r + 1) (q + 1) (cup1InnerIdx p r s hs t)))))
                (pull F σ β (fun t => hc_r2 (backIdx (p + r + 1) (q + 1) t))))
          else A.zero) (p + 1) := by
    have h0 : rhs2 = pull F σ (cechCup F (p + r + 1) (q + 1) (cechCup1 F p r α γ) β) hc_r2 :=
      reindexRes_self F σ hc_r2 _
    rw [h0, pull_cechCup, pull_cechCup1, finSum_mul_right, ← finSum_altSign]
    apply finSum_congr
    intro s hs
    simp only [dif_pos hs]
    rw [← altSign_mul_left, ← altSign_add]
  rw [hlhs, hrhs1, hrhs2]
  rw [finSum_split_at A _ (m := p + 1) (n := p + q + 2) (by omega)]
  rw [show p + q + 2 - (p + 1) = q + 1 by omega]
  rw [part4_hpart1 F p q r α β γ σ, part4_hpart2 F p q r α β γ σ]
  exact A.add_comm _ _

end Part4

end OMA.P_mo_291505

theorem OMA.solution : type_of% @OMA.S_mo_291505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I F
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_291505.part1_diff_sq F
    · exact OMA.P_mo_291505.part1_cup_assoc F
    · exact OMA.P_mo_291505.part1_one_cup F
    · exact OMA.P_mo_291505.part1_cup_one F
    · exact OMA.P_mo_291505.part1_leibniz F
  · exact OMA.P_mo_291505.part2_noncomm
  · intro I F; exact OMA.P_mo_291505.part3_cup1 F
  · intro I F; exact OMA.P_mo_291505.part4_hirsch F
