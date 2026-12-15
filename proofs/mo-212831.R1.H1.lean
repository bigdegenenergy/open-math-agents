import OMAReductions.R_mo_212831_R1

/-!
Credit: @bigdegenenergy

The input stack is consumed one symbol per transition. The local state tracks
both the current automaton state and whether the last pop found a symbol.
On an empty pop the machine writes the appropriate fixed output and halts.
-/

open OMA.S_mo_212831 Turing

private theorem fixedOutput {σ : Type} [Fintype σ] (A : DFA Bool σ)
    (accept : σ → Bool) (yes no : ℕ × ℕ × ℕ) :
    PolyTime id tripleCode (fun x => if accept (A.eval x) then yes else no) := by
  let Γ : Bool → Type := fun
    | false => Bool
    | true => Option Bool
  let contents : Bits → List (Option Bool) → (∀ k, List (Γ k)) :=
    fun x out k => match k with
      | false => x
      | true => out
  let St := TM2.Stmt Γ Unit (σ × Bool)
  let finish : St := .load (fun _ => (A.start, false)) .halt
  let push : Option Bool → St → St := fun b => .push true (fun _ => b)
  let emit : List (Option Bool) → St := fun out => out.reverse.foldr push finish
  let program : St :=
    .pop false (fun p b => match b with
      | some a => (A.step p.1 a, true)
      | none => (p.1, false))
      (.branch Prod.snd (.goto (fun _ => ()))
        (.branch (accept ∘ Prod.fst) (emit (tripleCode yes)) (emit (tripleCode no))))
  let tm : FinTM2 := {
    K := Bool
    k₀ := false
    k₁ := true
    Γ := Γ
    Λ := Unit
    main := ()
    σ := σ × Bool
    initialState := (A.start, false)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := fun _ => program }
  let scan : σ → Bool → Bits → tm.Cfg := fun q flag x =>
    ⟨some (), (q, flag), contents x []⟩
  have setInput (x y : Bits) (out : List (Option Bool)) :
      Function.update (contents x out) false y = contents y out := by
    funext k
    cases k <;> simp [contents, Function.update]
  have setOutput (x : Bits) (out new : List (Option Bool)) :
      Function.update (contents x out) true new = contents x new := by
    funext k
    cases k <;> simp [contents, Function.update]
  -- Pushing a list from left to right leaves its reversal on the stack.
  have pushRun (bs acc : List (Option Bool)) (p : σ × Bool) :
      TM2.stepAux (bs.foldr push finish) p (contents [] acc) =
        (⟨none, (A.start, false), contents [] (bs.reverse ++ acc)⟩ : tm.Cfg) := by
    induction bs generalizing acc with
    | nil => rfl
    | cons b bs ih =>
      change TM2.stepAux (bs.foldr push finish) p
        (Function.update (contents [] acc) true (b :: acc)) = _
      rw [setOutput, ih, List.reverse_cons, List.append_assoc]
      rfl
  have emitRun (out acc : List (Option Bool)) (p : σ × Bool) :
      TM2.stepAux (emit out) p (contents [] acc) =
        (⟨none, (A.start, false), contents [] (out ++ acc)⟩ : tm.Cfg) := by
    simpa only [emit, List.reverse_reverse] using pushRun out.reverse acc p
  have haltForm (out : List (Option Bool)) :
      haltList tm out = ⟨none, (A.start, false), contents [] out⟩ := by
    change (⟨none, (A.start, false), (haltList tm out).stk⟩ : tm.Cfg) = _
    congr 1
    funext k
    cases k <;> simp [haltList, tm, contents]
  have stepSymbol (q : σ) (flag b : Bool) (x : Bits) :
      tm.step (scan q flag (b :: x)) = some (scan (A.step q b) true x) := by
    change some (⟨some (), (A.step q b, true),
      Function.update (contents (b :: x) []) false x⟩ : tm.Cfg) = _
    rw [setInput]
    rfl
  have stepEnd (q : σ) (flag : Bool) :
      tm.step (scan q flag []) =
        some (haltList tm (tripleCode (if accept q then yes else no))) := by
    change some (cond (accept q)
      (TM2.stepAux (emit (tripleCode yes)) (q, false) (Function.update (contents [] []) false []))
      (TM2.stepAux (emit (tripleCode no)) (q, false) (Function.update (contents [] []) false []))) = _
    rw [setInput, emitRun, emitRun]
    cases accept q <;> simp [haltForm] <;> rfl
  let tick : Option tm.Cfg → Option tm.Cfg := fun c => c.bind tm.step
  have scanRun (x : Bits) (q : σ) (flag : Bool) :
      tick^[x.length + 1] (some (scan q flag x)) =
        some (haltList tm (tripleCode (if accept (A.evalFrom q x) then yes else no))) := by
    induction x generalizing q flag with
    | nil => exact stepEnd q flag
    | cons b x ih =>
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      change tick^[x.length + 1] (tm.step (scan q flag (b :: x))) = _
      rw [stepSymbol, DFA.evalFrom_cons]
      exact ih (A.step q b) true
  have initForm (x : Bits) : initList tm x = scan A.start false x := by
    change (⟨some (), (A.start, false), _⟩ : tm.Cfg) =
      ⟨some (), (A.start, false), contents x []⟩
    congr 1
    funext k
    cases k <;> simp [tm, contents]
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl (Option Bool)
    time := Polynomial.X + Polynomial.C 1
    outputsFun := ?_ }, ?_⟩
  · intro x
    change TM2OutputsInTime tm (List.map id x)
      (some (List.map id (tripleCode (if accept (A.eval x) then yes else no))))
      ((Polynomial.X + Polynomial.C 1 : Polynomial ℕ).eval x.length)
    simp only [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    refine ⟨⟨x.length + 1, ?_⟩, le_rfl⟩
    change tick^[x.length + 1] (some (initList tm x)) = _
    rw [initForm]
    exact scanRun x A.start false
  · intro k
    cases k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite (Option Bool))

theorem OMA.solution : OMA.R_mo_212831_R1.H1 := by
  classical
  intro σ _ A
  let accept : σ → Bool := fun q => decide (q ∈ A.accept)
  refine ⟨_, fixedOutput A accept (2, 2, 2) (2, 2, 3), ?_⟩
  intro x
  constructor
  · intro h
    simp [accept, (A.mem_accepts).mp h]
  · intro h
    have hn : A.eval x ∉ A.accept := fun ha => h ((A.mem_accepts).mpr ha)
    simp [accept, hn]
