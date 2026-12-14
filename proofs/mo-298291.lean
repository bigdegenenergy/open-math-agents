import OMAStatements.S_mo_298291
import Mathlib.Data.Nat.Find

open OMA.S_mo_298291

namespace OMA.P_mo_298291

abbrev Hilbert (c : Bool) (p : IFormula) : Prop :=
  if c then CProv p else IProv p

def Der (c : Bool) : List IFormula → IFormula → Prop
  | [], p => Hilbert c p
  | a :: Γ, p => Der c Γ (.imp a p)

variable {c : Bool} {Γ : List IFormula} {p q r : IFormula}

theorem intuition (h : IProv p) : Hilbert c p := by
  cases c
  exact h
  exact CProv.ofIProv h

theorem hilbertApp (f : Hilbert c (.imp p q)) (x : Hilbert c p) : Hilbert c q := by
  cases c
  exact IProv.mp f x
  exact CProv.mp f x

theorem closed (h : Hilbert c p) : Der c Γ p := by
  induction Γ generalizing p with
  | nil => exact h
  | cons a Γ ih => exact ih (hilbertApp (intuition (IProv.axK p a)) h)

theorem app (f : Der c Γ (.imp p q)) (x : Der c Γ p) : Der c Γ q := by
  induction Γ generalizing p q with
  | nil => exact hilbertApp f x
  | cons a Γ ih => exact ih (ih (closed (intuition (IProv.axS a p q))) f) x

theorem wk (h : Der c Γ p) : Der c (q :: Γ) p :=
  app (Γ := Γ) (closed (intuition (IProv.axK p q))) h

theorem v : Der c (p :: Γ) p :=
  closed (Γ := Γ) (intuition (IProv.mp (IProv.mp (IProv.axS p (.imp p p) p)
    (IProv.axK p (.imp p p))) (IProv.axK p p)))

theorem lam (h : Der c (p :: Γ) q) : Der c Γ (.imp p q) := h
theorem pair (x : Der c Γ p) (y : Der c Γ q) : Der c Γ (.and p q) :=
  app (app (closed (intuition (IProv.axAndI p q))) x) y
theorem fst (x : Der c Γ (.and p q)) : Der c Γ p :=
  app (closed (intuition (IProv.axAndEL p q))) x
theorem snd (x : Der c Γ (.and p q)) : Der c Γ q :=
  app (closed (intuition (IProv.axAndER p q))) x
theorem ol (x : Der c Γ p) : Der c Γ (.or p q) :=
  app (closed (intuition (IProv.axOrIL p q))) x
theorem orr (x : Der c Γ q) : Der c Γ (.or p q) :=
  app (closed (intuition (IProv.axOrIR p q))) x
theorem oe (f : Der c Γ (.imp p r)) (g : Der c Γ (.imp q r))
    (x : Der c Γ (.or p q)) : Der c Γ r :=
  app (app (app (closed (intuition (IProv.axOrE p q r))) f) g) x
theorem dne (x : Der true Γ (ineg (ineg p))) : Der true Γ p :=
  app (closed (CProv.axDNE p)) x

theorem double (x : Der c Γ p) : Der c Γ (ineg (ineg p)) :=
  lam (app v (wk x))

theorem stableNeg : IProv (.imp (ineg (ineg (ineg p))) (ineg p)) :=
  lam (lam (app (wk v) (double v)) : Der false [ineg (ineg (ineg p))] (ineg p))

theorem stability (a : IFormula) : IProv (.imp (ineg (ineg (dnTrans a))) (dnTrans a)) := by
  induction a with
  | atom => exact stableNeg
  | bot => exact lam (app v (lam v) : Der false [_] .bot)
  | imp a b _ hb =>
    exact lam (lam (app (closed hb) (lam (app (wk (wk v))
      (lam (app (wk v) (app v (wk (wk v)))))))) :
        Der false [_] (.imp (dnTrans a) (dnTrans b)))
  | and a b ha hb =>
    exact lam (pair
      (app (closed ha) (lam (app (wk v) (lam (app (wk v) (fst v))))))
      (app (closed hb) (lam (app (wk v) (lam (app (wk v) (snd v)))))) :
        Der false [_] (.and (dnTrans a) (dnTrans b)))
  | or => exact stableNeg

theorem translatedOrL (x : Der c Γ p) : Der c Γ (ineg (.and (ineg p) (ineg q))) :=
  lam (app (fst v) (wk x))
theorem translatedOrR (x : Der c Γ q) : Der c Γ (ineg (.and (ineg p) (ineg q))) :=
  lam (app (snd v) (wk x))

theorem translateI (h : IProv p) : IProv (dnTrans p) := by
  induction h with
  | axK => exact IProv.axK _ _
  | axS => exact IProv.axS _ _ _
  | axEFQ => exact IProv.axEFQ _
  | axAndI => exact IProv.axAndI _ _
  | axAndEL => exact IProv.axAndEL _ _
  | axAndER => exact IProv.axAndER _ _
  | axOrIL a b => exact (lam (translatedOrL v) : Der false [] (dnTrans (.imp a (.or a b))))
  | axOrIR a b => exact (lam (translatedOrR v) : Der false [] (dnTrans (.imp b (.or a b))))
  | axOrE a b d =>
    change Der false [] (dnTrans (.imp (.imp a d) (.imp (.imp b d) (.imp (.or a b) d))))
    refine lam (lam (lam (app (closed (stability d)) (lam ?_))))
    exact app (wk v) (pair
      (lam (app (wk v) (app (wk (wk (wk (wk v)))) v)))
      (lam (app (wk v) (app (wk (wk (wk v))) v))))
  | mp _ _ hf hx => exact IProv.mp hf hx

theorem translateC (h : CProv p) : IProv (dnTrans p) := by
  induction h with
  | ofIProv h => exact translateI h
  | axDNE a => exact stability a
  | mp _ _ hf hx => exact IProv.mp hf hx

theorem equiv (a : IFormula) : CProv (.imp a (dnTrans a)) ∧ CProv (.imp (dnTrans a) a) := by
  induction a with
  | atom a => exact ⟨(lam (double v) : Der true [] _), (lam (dne v) : Der true [] _)⟩
  | bot => exact ⟨(lam v : Der true [] _), (lam v : Der true [] _)⟩
  | imp a b ihA ihB =>
    exact ⟨(lam (lam (app (closed ihB.1) (app (wk v) (app (closed ihA.2) v)))) :
        Der true [] _),
      (lam (lam (app (closed ihB.2) (app (wk v) (app (closed ihA.1) v)))) :
        Der true [] _)⟩
  | and a b ihA ihB =>
    exact ⟨(lam (pair (app (closed ihA.1) (fst v)) (app (closed ihB.1) (snd v))) :
        Der true [] _),
      (lam (pair (app (closed ihA.2) (fst v)) (app (closed ihB.2) (snd v))) :
        Der true [] _)⟩
  | or a b ihA ihB =>
    exact ⟨(lam (oe (lam (translatedOrL (app (closed ihA.1) v)))
        (lam (translatedOrR (app (closed ihB.1) v))) v) : Der true [] _),
      (lam (dne (lam (app (wk v) (pair
        (lam (app (wk v) (ol (app (closed ihA.2) v))))
        (lam (app (wk v) (orr (app (closed ihB.2) v)))))))) : Der true [] _)⟩

theorem excluded (a : IFormula) : IProv (ineg (ineg (.or a (ineg a)))) :=
  (lam (app v (orr (lam (app (wk v) (ol v))))) : Der false [] _)

theorem unique (M : ITTM) (init : Nat → Bool) (α : WOrd) (x y : Config)
    (hx : RunsTo M init α x) (hy : RunsTo M init α y) : x = y := by
  induction α generalizing x y with
  | zero => cases hx; cases hy; rfl
  | succ α ih =>
    cases hx with
    | succ hx =>
      cases hy with
      | succ hy => rw [ih _ _ hx hy]
  | lim f ih =>
    cases hx with
    | @lim _ xs _ hx sx px tx =>
      cases hy with
      | @lim _ ys _ hy sy py ty =>
        have h : xs = ys := funext fun n => ih n _ _ (hx n) (hy n)
        subst ys
        cases x
        cases y
        simp only [Config.mk.injEq] at *
        refine ⟨sx.trans sy.symm, px.trans py.symm, funext fun j => ?_⟩
        exact Bool.eq_iff_iff.mpr ((tx j).trans (ty j).symm)

def scanner : ITTM :=
  ⟨fun s b => if s = 4 then (4, true, .left)
    else if s = 3 ∧ b = true then (4, b, .stay) else (3, b, .right)⟩

theorem writeSame (t : Nat → Bool) (n : Nat) :
    (fun j => if j = n then t n else t j) = t := by
  funext j
  split <;> simp_all

def finite (t : Nat → Bool) : Nat → Config
  | 0 => ⟨0, 0, t⟩
  | n + 1 => step scanner (finite t n)

theorem finiteRuns (t : Nat → Bool) (n : Nat) :
    RunsTo scanner t (finOrd n) (finite t n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .succ ih

theorem scanAt (t : Nat → Bool) (n : Nat)
    (h : ∀ j, 0 < j → j < n + 1 → t j = false) :
    finite t (n + 1) = ⟨3, n + 1, t⟩ := by
  induction n with
  | zero => simp [finite, step, scanner, writeSame]
  | succ n ih =>
    have hprev := ih (fun j hj hj' => h j hj (by omega))
    have hj := h (n + 1) (by omega) (by omega)
    change step scanner (finite t (n + 1)) = _
    simp [hprev, step, scanner, hj]
    funext j
    by_cases e : j = n + 1 <;> simp_all

theorem preserve (x : Config) (j : Nat) (h : x.tape j = true) :
    (step scanner x).tape j = true := by
  rcases x with ⟨s, n, t⟩
  change t j = true at h
  by_cases h₁ : s = 1
  · simp [step, h₁, h]
  by_cases h₄ : s = 4
  · by_cases e : j = n <;> simp [step, scanner, h₁, h₄, e, h]
  by_cases h₃ : s = 3 ∧ t n = true <;>
    by_cases e : j = n <;> simp_all [step, scanner]

theorem stayLit (t : Nat → Bool) (n j m : Nat) (h : (finite t n).tape j = true) :
    (finite t (n + m)).tape j = true := by
  induction m with
  | zero => exact h
  | succ m ih => exact preserve _ j ih

theorem rewind (t : Nat → Bool) (n m : Nat) (h : (finite t n).state = 4) :
    (finite t (n + m)).state = 4 ∧ (finite t (n + m)).head = (finite t n).head - m := by
  induction m with
  | zero => exact ⟨h, by simp⟩
  | succ m ih =>
    have hn : (finite t (n + m)).state ≠ 1 := by rw [ih.1]; decide
    simp [finite, step, hn, scanner, ih.1, ih.2, Nat.sub_sub]

theorem found (t : Nat → Bool) (h : ∃ k, t (k + 1) = true) :
    ∃ n, (finite t n).tape 0 = true := by
  classical
  have hit : ∃ j, 0 < j ∧ t j = true := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k + 1, by omega, hk⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hit = n + 1 :=
    ⟨Nat.find hit - 1, by have hp := (Nat.find_spec hit).1; omega⟩
  have hs : finite t (n + 1) = ⟨3, n + 1, t⟩ := scanAt t n (by
    intro j hj hj'
    cases e : t j
    · rfl
    · have hle := Nat.find_min' hit (show 0 < j ∧ t j = true from ⟨hj, e⟩)
      omega)
  have ht : t (n + 1) = true := hn ▸ (Nat.find_spec hit).2
  have hc : finite t (n + 2) = ⟨4, n + 1, t⟩ := by
    change step scanner (finite t (n + 1)) = _
    simp [hs, step, scanner, ht]
    funext j
    by_cases e : j = n + 1 <;> simp_all
  have hr := rewind t (n + 2) (n + 1) (by rw [hc])
  have hp : (finite t (n + 2 + (n + 1))).head = 0 := by simp [hr.2, hc]
  have hne : (finite t (n + 2 + (n + 1))).state ≠ 1 := by rw [hr.1]; decide
  refine ⟨n + 2 + (n + 1) + 1, ?_⟩
  change (step scanner (finite t (n + 2 + (n + 1)))).tape 0 = true
  simp [step, scanner, hne, hr.1, hp]

theorem limitExists (t : Nat → Bool) :
    ∃ cfg, RunsTo scanner t omegaOrd cfg ∧
      ((cfg.tape 0 = true) ↔ ∀ k, ∃ n, k ≤ n ∧ (finite t n).tape 0 = true) := by
  classical
  let cfg : Config := ⟨2, 0, fun j =>
    if ∀ k, ∃ n, k ≤ n ∧ (finite t n).tape j = true then true else false⟩
  have h (j : Nat) :
      cfg.tape j = true ↔ ∀ k, ∃ n, k ≤ n ∧ (finite t n).tape j = true := by
    simp [cfg]
  exact ⟨cfg, .lim (finiteRuns t) rfl rfl h, h 0⟩

theorem scannerSpec :
    (∀ t : Nat → Bool, t 0 = false → (∀ k : Nat, t (k + 1) = false) →
      ∃ cfg : Config, RunsTo scanner t omegaOrd cfg ∧ cfg.tape 0 = false) ∧
    (∀ t : Nat → Bool, t 0 = false → (∃ k : Nat, t (k + 1) = true) →
      ∃ cfg : Config, RunsTo scanner t omegaOrd cfg ∧ cfg.tape 0 = true) := by
  constructor
  · intro t hz h
    obtain ⟨cfg, hr, hl⟩ := limitExists t
    refine ⟨cfg, hr, ?_⟩
    cases e : cfg.tape 0 with
    | false => rfl
    | true =>
      obtain ⟨n, _, hn⟩ := hl.mp e 0
      cases n with
      | zero => simp [finite, hz] at hn
      | succ n =>
        rw [scanAt t n (fun j hj _ => by cases j with
          | zero => omega
          | succ j => exact h j)] at hn
        simp [hz] at hn
  · intro t _ h
    obtain ⟨n, hn⟩ := found t h
    obtain ⟨cfg, hr, hl⟩ := limitExists t
    refine ⟨cfg, hr, hl.mpr fun k => ?_⟩
    exact ⟨n + k, by omega, stayLit t n 0 k hn⟩

theorem halting (φ : Nat → Nat → Option Nat) (diag : HasDiag φ) (ct : FormalCT φ) :
    ¬ ∃ h : Nat → Nat, ∀ e, (∃ y, φ e e = some y) ↔ h e = 0 := by
  rintro ⟨h, hh⟩
  obtain ⟨d, hd⟩ := diag h (ct h)
  by_cases e : h d = 0
  · obtain ⟨y, hy⟩ := (hh d).mpr e
    simpa [hd d, e] using hy
  · exact e ((hh d).mp ⟨0, by simp [hd d, e]⟩)

end OMA.P_mo_298291

open OMA.P_mo_298291

theorem OMA.solution : type_of% @OMA.S_mo_298291.main :=
  ⟨unique, ⟨scanner, scannerSpec⟩, halting, equiv,
    fun p => ⟨translateC, fun h => CProv.mp (equiv p).2 (CProv.ofIProv h)⟩, excluded⟩
