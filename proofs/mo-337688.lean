import OMAStatements.S_mo_337688
import Mathlib.Tactic

open OMA.S_mo_337688

namespace OMA.P_mo_337688

theorem ins_same (ρ : Env) (k c : Nat) (x : Obj k) :
    envInsert ρ k c x k = shiftObj (ρ k) c x := by
  unfold envInsert; simp

theorem ins_ne {j k : Nat} (h : j ≠ k) (ρ : Env) (c : Nat) (x : Obj k) :
    envInsert ρ k c x j = ρ j := by
  unfold envInsert; simp [h]

theorem sh0 {k : Nat} (f : Nat → Obj k) (x : Obj k) : shiftObj f 0 x 0 = x := by
  simp [shiftObj]

theorem shS {k : Nat} (f : Nat → Obj k) (x : Obj k) (n : Nat) :
    shiftObj f 0 x (n + 1) = f n := by
  simp [shiftObj]

theorem liftIdx_succ (c n : Nat) : liftIdx (c + 1) (n + 1) = liftIdx c n + 1 := by
  unfold liftIdx; split_ifs <;> omega

theorem substIdx_succ (c v n : Nat) : substIdx (c + 1) (v + 1) (n + 1) = substIdx c v n + 1 := by
  unfold substIdx; split_ifs <;> omega

theorem liftTerm_eval (c : Nat) (f g : Nat → Nat) (h : ∀ n, f (liftIdx c n) = g n) :
    ∀ t, evalTerm f (liftTerm c t) = evalTerm g t
  | .zero => rfl
  | .var n => by
      have := h n
      unfold liftIdx at this
      by_cases hn : n < c
      · simpa [liftTerm, evalTerm, hn] using this
      · simpa [liftTerm, evalTerm, hn] using this
  | .succ t => by simp [liftTerm, evalTerm, liftTerm_eval c f g h t]
  | .add t₁ t₂ => by
      simp [liftTerm, evalTerm, liftTerm_eval c f g h t₁, liftTerm_eval c f g h t₂]
  | .mul t₁ t₂ => by
      simp [liftTerm, evalTerm, liftTerm_eval c f g h t₁, liftTerm_eval c f g h t₂]

theorem substTerm_eval (c : Nat) (u : Term) (f g : Nat → Nat)
    (h : ∀ n, evalTerm f (substTerm c u (.var n)) = g n) :
    ∀ t, evalTerm f (substTerm c u t) = evalTerm g t
  | .zero => rfl
  | .var n => h n
  | .succ t => by simp [substTerm, evalTerm, substTerm_eval c u f g h t]
  | .add t₁ t₂ => by
      simp [substTerm, evalTerm, substTerm_eval c u f g h t₁, substTerm_eval c u f g h t₂]
  | .mul t₁ t₂ => by
      simp [substTerm, evalTerm, substTerm_eval c u f g h t₁, substTerm_eval c u f g h t₂]

theorem step0 (c : Nat) (u : Term) (A B : Env) (x : Obj 0)
    (h : ∀ n, evalTerm (A 0) (substTerm c u (.var n)) = B 0 n) :
    ∀ n, evalTerm (envInsert A 0 0 x 0) (substTerm (c + 1) (liftTerm 0 u) (.var n))
      = envInsert B 0 0 x 0 n := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    rcases Nat.lt_trichotomy n c with h1 | h1 | h1
    · have e : substTerm c u (.var n) = .var n := by
        simp only [substTerm]; split_ifs <;> first | rfl | (exfalso; omega)
      have e' : substTerm (c + 1) (liftTerm 0 u) (.var (n + 1)) = .var (n + 1) := by
        simp only [substTerm]; split_ifs <;> first | rfl | (exfalso; omega)
      refine (congrArg (evalTerm (envInsert A 0 0 x 0)) e').trans ?_
      exact (congrArg (evalTerm (A 0)) e).symm.trans (h n)
    · subst h1
      have e : substTerm n u (.var n) = u := by
        simp only [substTerm]; split_ifs <;> first | rfl | (exfalso; omega)
      have e' : substTerm (n + 1) (liftTerm 0 u) (.var (n + 1)) = liftTerm 0 u := by
        simp only [substTerm]; split_ifs <;> first | rfl | (exfalso; omega)
      refine (congrArg (evalTerm (envInsert A 0 0 x 0)) e').trans ?_
      refine (liftTerm_eval 0 (envInsert A 0 0 x 0) (A 0) (fun m => rfl) u).trans ?_
      exact (congrArg (evalTerm (A 0)) e).symm.trans (h n)
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have e : substTerm c u (.var (n' + 1)) = .var n' := by
        simp only [substTerm]; split_ifs <;> first | rfl | (exfalso; omega)
      have e' : substTerm (c + 1) (liftTerm 0 u) (.var (n' + 1 + 1)) = .var (n' + 1) := by
        simp only [substTerm]; split_ifs <;> first | rfl | (exfalso; omega)
      refine (congrArg (evalTerm (envInsert A 0 0 x 0)) e').trans ?_
      exact (congrArg (evalTerm (A 0)) e).symm.trans (h (n' + 1))

theorem lift_sat {i : Nat} : ∀ (φ : Form i) (k c : Nat) (A B : Env),
    (∀ n, A k (liftIdx c n) = B k n) → (∀ j, j ≠ k → A j = B j) →
    (SatNeg A (liftForm k c φ) ↔ SatNeg B φ)
  | .bot, k, c, A, B, hk, hj => by simp [liftForm, SatNeg]
  | .eq0 t₁ t₂, k, c, A, B, hk, hj => by
      by_cases h0 : k = 0
      · subst h0
        simp only [liftForm, if_pos rfl, SatNeg, ↓reduceIte]
        rw [liftTerm_eval c (A 0) (B 0) hk, liftTerm_eval c (A 0) (B 0) hk]
      · have e : A 0 = B 0 := hj 0 (Ne.symm h0)
        simp only [liftForm, if_neg h0, SatNeg, e]
  | .mem0 t h X, k, c, A, B, hk, hj => by
      by_cases h0 : k = 0
      · subst h0
        have e1 : A 1 = B 1 := hj 1 (by decide)
        have hne : ¬ ((0:Nat) = 1) := by decide
        simp only [liftForm, if_pos rfl, if_neg hne, SatNeg, ↓reduceIte]
        rw [liftTerm_eval c (A 0) (B 0) hk, e1]
      · by_cases h1 : k = 1
        · subst h1
          have e0 : A 0 = B 0 := hj 0 (by decide)
          have hne : ¬ ((1:Nat) = 0) := by decide
          simp only [liftForm, if_pos rfl, if_neg hne, SatNeg, ↓reduceIte]
          rw [hk X, e0]
        · have e0 : A 0 = B 0 := hj 0 (Ne.symm h0)
          have e1 : A 1 = B 1 := hj 1 (Ne.symm h1)
          simp only [liftForm, SatNeg, if_neg h0, if_neg h1, e0, e1]
  | .memHi m h x X, k, c, A, B, hk, hj => by
      by_cases h1 : k = m + 1
      · subst h1
        have e2 : A (m + 2) = B (m + 2) := hj (m + 2) (by omega)
        have hne : ¬ (m + 1 = m + 2) := by omega
        simp only [liftForm, if_pos rfl, if_neg hne, SatNeg, ↓reduceIte]
        rw [hk x, e2]
      · by_cases h2 : k = m + 2
        · subst h2
          have e1 : A (m + 1) = B (m + 1) := hj (m + 1) (by omega)
          have hne : ¬ (m + 2 = m + 1) := by omega
          simp only [liftForm, if_pos rfl, if_neg hne, SatNeg, ↓reduceIte]
          rw [hk X, e1]
        · have e1 : A (m + 1) = B (m + 1) := hj (m + 1) (Ne.symm h1)
          have e2 : A (m + 2) = B (m + 2) := hj (m + 2) (Ne.symm h2)
          simp only [liftForm, SatNeg, if_neg h1, if_neg h2, e1, e2]
  | .imp φ ψ, k, c, A, B, hk, hj => by
      simp only [liftForm, SatNeg]
      rw [lift_sat φ k c A B hk hj, lift_sat ψ k c A B hk hj]
  | .all m hm φ, k, c, A, B, hk, hj => by
      by_cases hkm : k = m
      · simp only [liftForm, if_pos hkm, SatNeg]
        subst hkm
        apply forall_congr'
        intro x
        apply lift_sat φ _ (c + 1)
        · intro n
          simp only [ins_same]
          cases n with
          | zero => simp [liftIdx, shiftObj]
          | succ n => rw [liftIdx_succ, shS, shS, hk n]
        · intro j hjk
          rw [ins_ne hjk, ins_ne hjk, hj j hjk]
      · simp only [liftForm, if_neg hkm, SatNeg]
        apply forall_congr'
        intro x
        apply lift_sat φ _ c
        · intro n
          rw [ins_ne hkm, ins_ne hkm, hk n]
        · intro j hjk
          by_cases hjm : j = m
          · subst hjm
            rw [ins_same, ins_same, hj _ hjk]
          · rw [ins_ne hjm, ins_ne hjm, hj j hjk]

theorem substHi_sat {i : Nat} : ∀ (φ : Form i) (k c v : Nat) (A B : Env), k ≠ 0 →
    (∀ n, A k (substIdx c v n) = B k n) → (∀ j, j ≠ k → A j = B j) →
    (SatNeg A (substFormHi k c v φ) ↔ SatNeg B φ)
  | .bot, k, c, v, A, B, hk0, hk, hj => by simp [substFormHi, SatNeg]
  | .eq0 t₁ t₂, k, c, v, A, B, hk0, hk, hj => by
      have e : A 0 = B 0 := hj 0 (Ne.symm hk0)
      simp only [substFormHi, SatNeg, e]
  | .mem0 t h X, k, c, v, A, B, hk0, hk, hj => by
      have e0 : A 0 = B 0 := hj 0 (Ne.symm hk0)
      by_cases h1 : k = 1
      · subst h1
        simp only [substFormHi, if_pos rfl, SatNeg, ↓reduceIte]
        rw [hk X, e0]
      · have e1 : A 1 = B 1 := hj 1 (Ne.symm h1)
        simp only [substFormHi, SatNeg, if_neg h1, e0, e1]
  | .memHi m h x X, k, c, v, A, B, hk0, hk, hj => by
      by_cases h1 : k = m + 1
      · subst h1
        have e2 : A (m + 2) = B (m + 2) := hj (m + 2) (by omega)
        have hne : ¬ (m + 1 = m + 2) := by omega
        simp only [substFormHi, if_pos rfl, if_neg hne, SatNeg, ↓reduceIte]
        rw [hk x, e2]
      · by_cases h2 : k = m + 2
        · subst h2
          have e1 : A (m + 1) = B (m + 1) := hj (m + 1) (by omega)
          have hne : ¬ (m + 2 = m + 1) := by omega
          simp only [substFormHi, if_pos rfl, if_neg hne, SatNeg, ↓reduceIte]
          rw [hk X, e1]
        · have e1 : A (m + 1) = B (m + 1) := hj (m + 1) (Ne.symm h1)
          have e2 : A (m + 2) = B (m + 2) := hj (m + 2) (Ne.symm h2)
          simp only [substFormHi, SatNeg, if_neg h1, if_neg h2, e1, e2]
  | .imp φ ψ, k, c, v, A, B, hk0, hk, hj => by
      simp only [substFormHi, SatNeg]
      rw [substHi_sat φ k c v A B hk0 hk hj, substHi_sat ψ k c v A B hk0 hk hj]
  | .all m hm φ, k, c, v, A, B, hk0, hk, hj => by
      by_cases hkm : k = m
      · simp only [substFormHi, if_pos hkm, SatNeg]
        subst hkm
        apply forall_congr'
        intro x
        apply substHi_sat φ _ (c + 1) (v + 1) _ _ hk0
        · intro n
          simp only [ins_same]
          cases n with
          | zero => simp [substIdx, shiftObj]
          | succ n => rw [substIdx_succ, shS, shS, hk n]
        · intro j hjk
          rw [ins_ne hjk, ins_ne hjk, hj j hjk]
      · simp only [substFormHi, if_neg hkm, SatNeg]
        apply forall_congr'
        intro x
        apply substHi_sat φ _ c v _ _ hk0
        · intro n
          rw [ins_ne hkm, ins_ne hkm, hk n]
        · intro j hjk
          by_cases hjm : j = m
          · subst hjm
            rw [ins_same, ins_same, hj _ hjk]
          · rw [ins_ne hjm, ins_ne hjm, hj j hjk]

theorem subst0_sat {i : Nat} : ∀ (φ : Form i) (c : Nat) (u : Term) (A B : Env),
    (∀ n, evalTerm (A 0) (substTerm c u (.var n)) = B 0 n) → (∀ j, j ≠ 0 → A j = B j) →
    (SatNeg A (substForm0 c u φ) ↔ SatNeg B φ)
  | .bot, c, u, A, B, hk, hj => by simp [substForm0, SatNeg]
  | .eq0 t₁ t₂, c, u, A, B, hk, hj => by
      simp only [substForm0, SatNeg]
      rw [substTerm_eval c u (A 0) (B 0) hk, substTerm_eval c u (A 0) (B 0) hk]
  | .mem0 t h X, c, u, A, B, hk, hj => by
      have e1 : A 1 = B 1 := hj 1 (by decide)
      simp only [substForm0, SatNeg]
      rw [substTerm_eval c u (A 0) (B 0) hk, e1]
  | .memHi m h x X, c, u, A, B, hk, hj => by
      have e1 : A (m + 1) = B (m + 1) := hj (m + 1) (by omega)
      have e2 : A (m + 2) = B (m + 2) := hj (m + 2) (by omega)
      simp only [substForm0, SatNeg, e1, e2]
  | .imp φ ψ, c, u, A, B, hk, hj => by
      simp only [substForm0, SatNeg]
      rw [subst0_sat φ c u A B hk hj, subst0_sat ψ c u A B hk hj]
  | .all m hm φ, c, u, A, B, hk, hj => by
      by_cases hm0 : m = 0
      · simp only [substForm0, if_pos hm0, SatNeg]
        subst hm0
        apply forall_congr'
        intro x
        apply subst0_sat φ (c + 1) (liftTerm 0 u)
        · intro n
          exact step0 c u A B x hk n
        · intro j hj0
          rw [ins_ne hj0, ins_ne hj0, hj j hj0]
      · simp only [substForm0, if_neg hm0, SatNeg]
        apply forall_congr'
        intro x
        apply subst0_sat φ c u
        · intro n
          rw [ins_ne (Ne.symm hm0), ins_ne (Ne.symm hm0)]
          exact hk n
        · intro j hj0
          by_cases hjm : j = m
          · subst hjm
            rw [ins_same, ins_same, hj _ hj0]
          · rw [ins_ne hjm, ins_ne hjm, hj j hj0]

theorem sat_iff {i : Nat} (ρ : Env) (a b : Form i) :
    SatNeg ρ (fIff a b) ↔ (SatNeg ρ a ↔ SatNeg ρ b) := by
  simp only [fIff, fAnd, fNot, SatNeg]
  tauto

theorem sat_ex {i : Nat} (ρ : Env) (k : Nat) (hk : k ≤ i) (φ : Form i) :
    SatNeg ρ (fEx k hk φ) ↔ ∃ x, SatNeg (envInsert ρ k 0 x) φ := by
  simp only [fEx, fNot, SatNeg]
  constructor
  · intro h
    by_contra hc
    exact h (fun x hx => hc ⟨x, hx⟩)
  · rintro ⟨x, hx⟩ H
    exact H x hx

theorem sound {i : Nat} {φ : Form i} (π : Proof i φ) : ∀ ρ : Env, SatNeg ρ φ := by
  induction π with
  | axK φ ψ => intro ρ; simp only [SatNeg]; intro a _; exact a
  | axS φ ψ χ => intro ρ; simp only [SatNeg]; intro a b c; exact a c (b c)
  | axDNE φ =>
      intro ρ; simp only [SatNeg, fNot]; intro a
      by_contra hc
      exact a hc
  | axAllDist k hk φ ψ => intro ρ; simp only [SatNeg]; intro a b x; exact a x (b x)
  | axAllVac k hk φ =>
      intro ρ; simp only [SatNeg]; intro a x
      have H := lift_sat φ k 0 (envInsert ρ k 0 x) ρ
        (by intro n; simp only [ins_same]; simp [liftIdx, shiftObj])
        (fun j hj => ins_ne hj _ _ _)
      exact H.2 a
  | axAllInst0 φ t =>
      intro ρ; simp only [SatNeg]; intro a
      have H := subst0_sat φ 0 t ρ (envInsert ρ 0 0 (evalTerm (ρ 0) t))
        (by intro n; cases n <;> rfl)
        (fun j hj => (ins_ne hj _ _ _).symm)
      exact H.2 (a _)
  | axAllInstHi k hk φ v =>
      intro ρ; simp only [SatNeg]; intro a
      have H := substHi_sat φ (k + 1) 0 v ρ (envInsert ρ (k + 1) 0 (ρ (k + 1) v)) (by omega)
        (by intro n; simp only [ins_same]; cases n <;> simp [substIdx, shiftObj])
        (fun j hj => (ins_ne hj _ _ _).symm)
      exact H.2 (a _)
  | axEqRefl t => intro ρ; simp only [SatNeg]
  | axEqSymm t₁ t₂ => intro ρ; simp only [SatNeg]; intro h; exact h.symm
  | axEqTrans t₁ t₂ t₃ => intro ρ; simp only [SatNeg]; intro h1 h2; exact h1.trans h2
  | axEqCongSucc t₁ t₂ => intro ρ; simp only [SatNeg, evalTerm]; intro h; rw [h]
  | axEqCongAdd t₁ t₂ u₁ u₂ => intro ρ; simp only [SatNeg, evalTerm]; intro h1 h2; rw [h1, h2]
  | axEqCongMul t₁ t₂ u₁ u₂ => intro ρ; simp only [SatNeg, evalTerm]; intro h1 h2; rw [h1, h2]
  | axEqCongMem0 t₁ t₂ h X => intro ρ; simp only [SatNeg]; intro h1 h2; rw [← h1]; exact h2
  | axZeroNeSucc t => intro ρ; simp only [SatNeg, evalTerm]; intro h; omega
  | axSuccInj t₁ t₂ => intro ρ; simp only [SatNeg, evalTerm]; intro h; omega
  | axAddZero t => intro ρ; simp only [SatNeg, evalTerm]; omega
  | axAddSucc t₁ t₂ => intro ρ; simp only [SatNeg, evalTerm]; omega
  | axMulZero t => intro ρ; simp only [SatNeg, evalTerm]; exact Nat.mul_zero _
  | axMulSucc t₁ t₂ => intro ρ; simp only [SatNeg, evalTerm]; exact Nat.mul_succ _ _
  | axInd φ =>
      intro ρ; simp only [SatNeg]
      intro h0 hs
      have key : ∀ n : Nat, SatNeg (envInsert ρ 0 0 n) φ := by
        intro n
        induction n with
        | zero =>
          have H := subst0_sat φ 0 .zero ρ (envInsert ρ 0 0 (0 : Nat))
            (by intro m; cases m <;> rfl)
            (fun j hj => (ins_ne hj _ _ _).symm)
          exact H.1 h0
        | succ n ih =>
          have h1 := hs n ih
          have H1 := subst0_sat (liftForm 0 1 φ) 0 (.succ (.var 0)) (envInsert ρ 0 0 n)
            (envInsert (envInsert ρ 0 0 n) 0 0 (n + 1))
            (by intro m; cases m <;> rfl)
            (fun j hj => (ins_ne hj _ _ _).symm)
          have H2 := lift_sat φ 0 1 (envInsert (envInsert ρ 0 0 n) 0 0 (n + 1))
            (envInsert ρ 0 0 (n + 1))
            (by intro m; cases m <;> rfl)
            (fun j hj => (ins_ne hj _ _ _).trans ((ins_ne hj _ _ _).trans (ins_ne hj _ _ _).symm))
          exact H2.1 (H1.1 h1)
      intro x
      exact key x
  | axComp0 h φ =>
      intro ρ
      let X : Obj 1 := fun n => SatNeg (envInsert ρ 0 0 n) φ
      have k1 : ∀ y : Obj 0, SatNeg (envInsert (envInsert ρ 1 0 X) 0 0 y)
          (Form.mem0 (.var 0) h 0) ↔ SatNeg (envInsert ρ 0 0 y) φ := by
        intro y
        simp only [SatNeg, evalTerm, ins_ne (show (1:Nat) ≠ 0 by decide), ins_same, sh0]
        exact not_not
      have k2 : ∀ y : Obj 0, SatNeg (envInsert (envInsert ρ 1 0 X) 0 0 y) (liftForm 1 0 φ)
          ↔ SatNeg (envInsert ρ 0 0 y) φ := by
        intro y
        apply lift_sat
        · intro n
          simp only [ins_ne (show (1:Nat) ≠ 0 by decide), ins_same]
          simp [liftIdx, shiftObj]
        · intro j hj
          by_cases hj0 : j = 0
          · subst hj0
            simp only [ins_same, ins_ne (show (0:Nat) ≠ 1 by decide)]
          · simp only [ins_ne hj0, ins_ne hj]
      rw [sat_ex]
      refine ⟨X, ?_⟩
      intro y
      rw [sat_iff, k1 y, k2 y]
  | axCompHi k h φ =>
      intro ρ
      let X : Obj (k + 2) := fun (y : Obj (k + 1)) => SatNeg (envInsert ρ (k + 1) 0 y) φ
      have k1 : ∀ y : Obj (k + 1), SatNeg (envInsert (envInsert ρ (k + 2) 0 X) (k + 1) 0 y)
          (Form.memHi k h 0 0) ↔ SatNeg (envInsert ρ (k + 1) 0 y) φ := by
        intro y
        simp only [SatNeg, ins_ne (show k + 2 ≠ k + 1 by omega), ins_same, sh0]
        exact not_not
      have k2 : ∀ y : Obj (k + 1), SatNeg (envInsert (envInsert ρ (k + 2) 0 X) (k + 1) 0 y)
          (liftForm (k + 2) 0 φ) ↔ SatNeg (envInsert ρ (k + 1) 0 y) φ := by
        intro y
        apply lift_sat
        · intro n
          simp only [ins_ne (show k + 2 ≠ k + 1 by omega), ins_same]
          simp [liftIdx, shiftObj]
        · intro j hj
          by_cases hj1 : j = k + 1
          · subst hj1
            simp only [ins_same, ins_ne (show k + 1 ≠ k + 2 by omega)]
          · simp only [ins_ne hj1, ins_ne hj]
      rw [sat_ex]
      refine ⟨X, ?_⟩
      intro y
      rw [sat_iff, k1 y, k2 y]
  | mp _ _ ih1 ih2 => intro ρ; exact ih1 ρ (ih2 ρ)
  | gen k hk _ ih => intro ρ x; exact ih _

def dObj : (k : Nat) → Obj k
  | 0 => (0 : Nat)
  | _ + 1 => fun _ => True

end OMA.P_mo_337688

theorem OMA.solution : type_of% @OMA.S_mo_337688.main := by
  have S : ∀ (i : Nat) (φ : Form i) (_ : Proof i φ) (ρ : Env), SatNeg ρ φ :=
    fun i φ π ρ => OMA.P_mo_337688.sound π ρ
  have F : ∀ (i : Nat) (_ : Proof i .bot), False := by
    intro i π
    have h := S i _ π (fun k _ => OMA.P_mo_337688.dObj k)
    simp only [SatNeg] at h
  have C : ∀ (i x : Nat), Con i x := fun i x π _ => F i π
  refine ⟨S, C, F, ⟨C 1, F 1⟩, ?_, ?_⟩
  · rintro i ⟨f, hf⟩
    obtain ⟨a, ha⟩ := hf (fun a => ¬ f a a)
    have h2 := congrFun ha a
    exact iff_not_self (Iff.of_eq h2)
  · intro α T h
    obtain ⟨d, hd⟩ := h (fun d => ¬ T d)
    exact iff_not_self hd
