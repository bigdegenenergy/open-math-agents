import OMAStatements.S_mo_251145

open OMA.S_mo_251145
open Turing StateTransition

namespace OMA.P_mo_251145

abbrev scanAlphabet (α : Type) : Bool → Type
  | false => α
  | true => Bool

abbrev scanMachine {α Q : Type} [Fintype α] [Fintype Q]
    (next : Q → α → Q) (out : Q → Bool) (start : Q) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := scanAlphabet α
  Λ := Q
  main := start
  σ := Option α
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype α)
  m q := .pop false (fun _ a => a)
    (.branch Option.isSome (.goto fun a => a.elim q (next q))
      (.push true (fun _ => out q) .halt))

def scanStacks {α : Type} (xs : List α) (ys : List Bool) :
    (k : Bool) → List (scanAlphabet α k)
  | false => xs
  | true => ys

def scanConfig {α Q : Type} [Fintype α] [Fintype Q]
    (next : Q → α → Q) (out : Q → Bool) (start q : Q)
    (last : Option α) (xs : List α) : (scanMachine next out start).Cfg :=
  ⟨some q, last, scanStacks xs []⟩

lemma scan_input {α : Type} (xs tail : List α) (ys : List Bool) :
    Function.update (scanStacks xs ys) false tail = scanStacks tail ys := by
  funext k
  cases k
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne (by decide : true ≠ false) _ _

lemma scan_output {α : Type} (xs : List α) (ys bs : List Bool) :
    Function.update (scanStacks xs ys) true bs = scanStacks xs bs := by
  funext k
  cases k
  · exact Function.update_of_ne (by decide : false ≠ true) _ _
  · exact Function.update_self _ _ _

lemma scan_step_cons {α Q : Type} [Fintype α] [Fintype Q]
    (next : Q → α → Q) (out : Q → Bool) (start q : Q)
    (last : Option α) (a : α) (xs : List α) :
    (scanMachine next out start).step (scanConfig next out start q last (a :: xs)) =
      some (scanConfig next out start (next q a) (some a) xs) := by
  change some (⟨some (next q a), some a, Function.update (scanStacks (a :: xs) []) false xs⟩ :
    (scanMachine next out start).Cfg) = _
  rw [scan_input]
  rfl

lemma scan_step_nil {α Q : Type} [Fintype α] [Fintype Q]
    (next : Q → α → Q) (out : Q → Bool) (start q : Q) (last : Option α) :
    (scanMachine next out start).step (scanConfig next out start q last []) =
      some (haltList (scanMachine next out start) [out q]) := by
  change some (⟨none, none,
    Function.update (Function.update (scanStacks ([] : List α) []) false []) true [out q]⟩ :
    (scanMachine next out start).Cfg) = _
  rw [scan_input, scan_output]
  apply congrArg some
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

lemma scan_run {α Q : Type} [Fintype α] [Fintype Q]
    (next : Q → α → Q) (out : Q → Bool) (start : Q) (xs : List α)
    (q : Q) (last : Option α) :
    (flip bind (scanMachine next out start).step)^[xs.length + 1]
        (some (scanConfig next out start q last xs)) =
      some (haltList (scanMachine next out start) [out (xs.foldl next q)]) := by
  induction xs generalizing q last with
  | nil => exact scan_step_nil next out start q last
  | cons a xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (scanMachine next out start).step)^[xs.length + 1]
      ((scanMachine next out start).step (scanConfig next out start q last (a :: xs))) = _
    rw [scan_step_cons]
    exact ih (next q a) (some a)

noncomputable def scanPoly {α Q β : Type} [Fintype α] [Fintype Q]
    (next : Q → α → Q) (out : Q → Bool) (start : Q) (enc : β → List α) :
    TM2ComputableInPolyTime enc Computability.encodeBool
      (fun x => out ((enc x).foldl next start)) where
  tm := scanMachine next out start
  inputAlphabet := Equiv.refl α
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun x := by
    change TM2OutputsInTime (scanMachine next out start) (List.map id (enc x))
      (some (List.map id [out ((enc x).foldl next start)])) _
    simp only [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    refine ⟨⟨(enc x).length + 1, ?_⟩, le_rfl⟩
    have hi : initList (scanMachine next out start) (enc x) =
        scanConfig next out start start none (enc x) := by
      change (⟨some start, none, _⟩ : (scanMachine next out start).Cfg) = _
      unfold scanConfig
      congr 1
      funext k
      cases k <;> rfl
    change (flip bind (scanMachine next out start).step)^[(enc x).length + 1]
      (some (initList (scanMachine next out start) (enc x))) = _
    rw [hi]
    exact scan_run next out start (enc x) start none

def wordStep (q : Fin 3) (bit : Bool) : Fin 3 :=
  if q = 0 ∧ bit = true then 1 else 2

lemma word_reject (xs : Word) : xs.foldl wordStep 2 = 2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simpa [List.foldl_cons, wordStep, show (2 : Fin 3) ≠ 0 by decide] using ih

lemma word_seen (xs : Word) : xs.foldl wordStep 1 = 1 ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons a xs =>
    have h : wordStep 1 a = 2 := by
      simp [wordStep, show (1 : Fin 3) ≠ 0 by decide]
    rw [List.foldl_cons, h, word_reject]
    simp [show (2 : Fin 3) ≠ 1 by decide]

lemma word_accept (x : Word) : x.foldl wordStep 0 = 1 ↔ x = [true] := by
  cases x with
  | nil => simp [show (0 : Fin 3) ≠ 1 by decide]
  | cons a xs =>
    cases a
    · have h : wordStep 0 false = 2 := rfl
      rw [List.foldl_cons, h, word_reject]
      simp [show (2 : Fin 3) ≠ 1 by decide]
    · have h : wordStep 0 true = 1 := rfl
      rw [List.foldl_cons, h, word_seen]
      simp

def pairStep (q : Bool × Fin 3) (a : Option Bool) : Bool × Fin 3 :=
  if q.1 then q else a.elim (true, q.2) (fun bit => (false, wordStep q.2 bit))

lemma pair_input (x : Word) (q : Fin 3) :
    (x.map some).foldl pairStep (false, q) = (false, x.foldl wordStep q) := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih => exact ih (wordStep q b)

lemma pair_certificate (xs : List (Option Bool)) (q : Fin 3) :
    xs.foldl pairStep (true, q) = (true, q) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

lemma pair_accept (x w : Word) :
    ((encodePair (x, w)).foldl pairStep (false, 0)).2 = 1 ↔ x = [true] := by
  unfold encodePair
  rw [List.foldl_append, pair_input]
  change (((w.map some).foldl pairStep (true, x.foldl wordStep 0)).2 = 1) ↔ _
  rw [pair_certificate]
  exact word_accept x

def selected (b : Bool) : Language :=
  if b then oneWord else oneWordᶜ

def flag (b : Bool) (q : Fin 3) : Bool :=
  decide (q = 1) == b

lemma selected_iff (b : Bool) (x : Word) (q : Fin 3)
    (hq : q = 1 ↔ x = [true]) : x ∈ selected b ↔ flag b q = true := by
  by_cases hx : x = [true]
  · have heq := hq.mpr hx
    cases b <;> simp [selected, flag, oneWord, hx, heq]
  · have hne : q ≠ 1 := fun h => hx (hq.mp h)
    cases b <;> simp [selected, flag, oneWord, hx, hne]

lemma selected_in_p (b : Bool) : InP (selected b) := by
  refine ⟨fun x => flag b (x.foldl wordStep 0), ⟨scanPoly wordStep (flag b) 0 id⟩, ?_⟩
  intro x
  exact selected_iff b x _ (word_accept x)

lemma selected_in_np (b : Bool) : InNP (selected b) := by
  let out : Bool × Fin 3 → Bool := fun q => flag b q.2
  refine ⟨fun p => out ((encodePair p).foldl pairStep (false, 0)), 0,
    ⟨scanPoly pairStep out (false, 0) encodePair⟩, ?_⟩
  intro x
  constructor
  · intro h
    exact ⟨[], by simp, (selected_iff b x _ (pair_accept x [])).mp h⟩
  · rintro ⟨w, _, hw⟩
    exact (selected_iff b x _ (pair_accept x w)).mpr hw

lemma karp_to_one {A : Language} (h : InP A) : Karp A oneWord := by
  obtain ⟨d, ⟨m⟩, hd⟩ := h
  refine ⟨fun x => [d x], ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩, ?_⟩
  intro x
  simpa [oneWord] using hd x

def flipBit : Bool ≃ Bool where
  toFun b := !b
  invFun b := !b
  left_inv := Bool.not_not
  right_inv := Bool.not_not

lemma karp_to_complement {A : Language} (h : InP A) : Karp A oneWordᶜ := by
  obtain ⟨d, ⟨m⟩, hd⟩ := h
  refine ⟨fun x => [!d x], ⟨{
    tm := m.tm
    inputAlphabet := m.inputAlphabet
    outputAlphabet := m.outputAlphabet.trans flipBit
    time := m.time
    outputsFun := fun x => ?_
  }⟩, ?_⟩
  · change TM2OutputsInTime m.tm (List.map m.inputAlphabet.invFun x)
      (some [m.outputAlphabet.invFun (!(!d x))]) (m.time.eval x.length)
    rw [Bool.not_not]
    exact m.outputsFun x
  · intro x
    simpa [oneWord] using hd x

lemma no_injective : ¬ ∃ f : Word → Word, Reduces oneWordᶜ oneWord f ∧ Function.Injective f := by
  rintro ⟨f, hf, hinj⟩
  have h₀ : f [] = [true] := (hf []).mp (by simp [oneWord])
  have h₁ : f [false] = [true] := (hf [false]).mp (by simp [oneWord])
  have he := hinj (h₀.trans h₁.symm)
  simp at he

end OMA.P_mo_251145

open OMA.P_mo_251145

theorem OMA.solution : type_of% @OMA.S_mo_251145.main := by
  have hp₁ : InP oneWord := selected_in_p true
  have hp₂ : InP oneWordᶜ := selected_in_p false
  have hk := karp_to_one hp₂
  have complete : Collapse → NPComplete oneWord ∧ NPComplete oneWordᶜ := by
    intro collapse
    exact ⟨⟨selected_in_np true, fun A hA => karp_to_one (collapse A hA)⟩,
      ⟨selected_in_np false, fun A hA => karp_to_complement (collapse A hA)⟩⟩
  refine ⟨hp₁, hp₂, hk, no_injective, complete, ?_⟩
  intro upgrade collapse
  obtain ⟨h₁, h₂⟩ := complete collapse
  obtain ⟨f, _, hf, hi⟩ := upgrade oneWordᶜ oneWord h₂ h₁ hk
  exact no_injective ⟨f, hf, hi⟩
