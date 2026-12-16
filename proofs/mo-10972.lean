import OMAStatements.S_mo_10972

open OMA.S_mo_10972

namespace OMA.P_mo_10972

variable {a b c q r q' r' : Ty} {σ τ β : Type}

@[simp]
theorem unit_value (x : Unit) : x = () := Subsingleton.elim _ _

def plug (replacement : Code q' r' q r) :
    ∀ {a b : Ty}, Code q r a b → Code q' r' a b
  | _, _, .ident => .ident
  | _, _, .const v => .const v
  | _, _, .prim p => .prim p
  | _, _, .fst => .fst
  | _, _, .snd => .snd
  | _, _, .seq f g => .seq (plug replacement f) (plug replacement g)
  | _, _, .pair f g => .pair (plug replacement f) (plug replacement g)
  | _, _, .branch f g h => .branch (plug replacement f) (plug replacement g) (plug replacement h)
  | _, _, .loop c w f g =>
    .loop (plug replacement c) (plug replacement w) (plug replacement f) (plug replacement g)
  | _, _, .ask => replacement

theorem run_plug (replacement : Code q' r' q r) (c : Code q r a b)
    (o : Oracle q' r' σ) (x : a.Val) (s : σ) :
    (plug replacement c).run o x s = c.run (replacement.run o) x s := by
  induction c generalizing s with
  | loop count width start step hcount hwidth hstart hstep =>
    have he : (fun i => (plug replacement step).run o (x, i)) =
        (fun i => step.run (replacement.run o) (x, i)) := by
      funext i t
      exact hstep (x, i) t
    simp [plug, Code.run, hcount, hwidth, hstart, he]
  | seq f g hf hg => simp [plug, Code.run, hf, hg]
  | pair f g hf hg => simp [plug, Code.run, hf, hg]
  | branch test yes no ht hy hn => simp [plug, Code.run, ht, hy, hn]
  | ident | const | prim | fst | snd | ask => rfl

theorem loop_map (g : σ → τ) (f : β → σ → β × σ) (f' : β → τ → β × τ)
    (h : ∀ v s, Prod.map id g (f v s) = f' v (g s))
    (clip : β → β) (v : β) (s : σ) (n : ℕ) :
    Prod.map id g (runLoop f clip v s n) = runLoop f' clip v (g s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases e : runLoop f clip v s n with
    | mk w t =>
      cases d : f w t with
      | mk u z =>
        rw [runLoop, runLoop, ← ih]
        simpa [e, d, Prod.map, show f' w (g t) = (u, g z) by simpa [d] using (h w t).symm]

theorem run_map (g : σ → τ) (o : Oracle q r σ) (o' : Oracle q r τ)
    (h : ∀ x s, Prod.map id g (o x s) = o' x (g s))
    (c : Code q r a b) (x : a.Val) (s : σ) :
    Prod.map id g (c.run o x s) = c.run o' x (g s) := by
  induction c generalizing s with
  | ident | const | prim | fst | snd => rfl
  | ask => exact h x s
  | seq f f' hf hf' =>
    cases e : f.run o x s with
    | mk y t => simpa [Code.run, e, ← hf, Prod.map] using hf' y t
  | pair f f' hf hf' =>
    cases e : f.run o x s with
    | mk y t =>
      cases d : f'.run o x t with
      | mk z u => simp [Code.run, ← hf, ← hf', e, d, Prod.map]
  | branch f yes no hf hy hn =>
    cases e : f.run o x s with
    | mk v t =>
      cases v
      · simpa [Code.run, ← hf, e, Prod.map] using hn x t
      · simpa [Code.run, ← hf, e, Prod.map] using hy x t
  | loop count width start step hc hw hz ht =>
    cases ec : count.run o x s with
    | mk n t =>
      cases ew : width.run o x t with
      | mk w u =>
        cases ez : start.run o x u with
        | mk z v =>
          simpa [Code.run, ← hc, ← hw, ← hz, ec, ew, ez, Prod.map] using
            loop_map g (fun i => step.run o (x, i)) (fun i => step.run o' (x, i))
              (fun i k => ht (x, i) k) _ _ v n.length

def liftPure (c : Pure a b) : Code q r a b := plug (.const ()) c

@[simp]
theorem liftPure_run (c : Pure a b) (o : Oracle q r σ) (x : a.Val) (s : σ) :
    (liftPure c).run o x s = (c.eval x, s) := by
  rw [liftPure, run_plug]
  exact (run_map (fun _ : Unit => s) (fun _ t => ((), t))
    ((.const () : Code q r .unit .unit).run o) (fun _ _ => rfl) c x ()).symm

def both (f g : Code q r a .bit) : Code q r a .bit := .branch f g (.const false)

def accepted (V : Verifier q) : Pure (.prod q .word) .bit :=
  both (.seq (.pair .snd (.seq .fst V.bound)) (.prim .leLength)) V.test

abbrev scanOracle : Oracle .unit .unit Unit := fun _ s => ((), s)

@[simp]
theorem eval_seq (f : Pure a b) (g : Pure b c) (x : a.Val) :
    Pure.eval (.seq f g) x = g.eval (f.eval x) := by
  simp [Pure.eval, Code.run]

@[simp]
theorem eval_pair (f : Pure a b) (g : Pure a c) (x : a.Val) :
    Pure.eval (.pair f g) x = (f.eval x, g.eval x) := by
  simp [Pure.eval, Code.run]

@[simp]
theorem eval_prim (p : Prim a b) (x : a.Val) :
    Pure.eval (.prim p : Pure a b) x = p.eval x := rfl

@[simp]
theorem eval_fst (x : (Ty.prod a b).Val) :
    Pure.eval (.fst : Pure (.prod a b) a) x = x.1 := rfl

@[simp]
theorem eval_snd (x : (Ty.prod a b).Val) :
    Pure.eval (.snd : Pure (.prod a b) b) x = x.2 := rfl

@[simp]
theorem eval_branch (f : Pure a .bit) (yes no : Pure a b) (x : a.Val) :
    Pure.eval (.branch f yes no) x = if f.eval x = true then yes.eval x else no.eval x := by
  simp only [Pure.eval, Code.run, unit_value]
  split <;> rfl

@[simp]
theorem eval_const (v : b.Val) (x : a.Val) :
    Pure.eval (.const v : Pure a b) x = v := rfl

@[simp]
theorem eval_both (f g : Pure a .bit) (x : a.Val) :
    Pure.eval (both f g) x = true ↔ f.eval x = true ∧ g.eval x = true := by
  rw [both, eval_branch, eval_const]
  by_cases h : f.eval x = true <;> simp [h]

@[simp]
theorem eval_accepted (V : Verifier q) (x : q.Val) (w : Word) :
    (accepted V).eval (x, w) = true ↔ V.accepts x w := by
  rw [accepted, eval_both]
  simp [Prim.eval, Verifier.accepts]

abbrev Restricted (q : Ty) := Ty.prod q (.prod .bit .word)

def restricted (V : Verifier q) : Verifier (Restricted q) where
  bound := .seq .fst V.bound
  test :=
    both (.seq (.pair (.seq .fst .fst) .snd) V.test)
      (.branch (.seq .fst (.seq .snd .fst))
        (.seq (.pair (.seq .fst (.seq .snd .snd)) .snd) (.prim .equal))
        (.seq (.pair (.seq .fst (.seq .snd .snd)) .snd) (.prim .initialSegment)))

def Extends (V : Verifier q) (x : q.Val) (p : Word) : Prop :=
  ∃ w, V.accepts x w ∧ p <+: w

theorem restricted_accepts (V : Verifier q) (x : q.Val) (exactOnly : Bool) (p w : Word) :
    (restricted V).accepts (x, exactOnly, p) w ↔
      V.accepts x w ∧ (if exactOnly then p = w else p <+: w) := by
  unfold Verifier.accepts
  simp only [restricted]
  rw [eval_both]
  cases exactOnly <;> simp [Prim.eval, and_assoc]

def askAt (exactOnly : Bool) : Code (Restricted q) .bit (.prod q .word) .bit :=
  .seq (.pair .fst (.pair (.const exactOnly) .snd)) .ask

@[simp]
theorem askAt_exact (V : Verifier q) (x : q.Val) (p : Word) :
    ((askAt true).run (membership (restricted V)) (x, p) ()).1 = true ↔ V.accepts x p := by
  classical
  simp only [askAt, Code.run, membership]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := of_decide_eq_true h
    obtain ⟨hv, rfl⟩ := (restricted_accepts V x true p w).mp hw
    exact hv
  · intro h
    apply decide_eq_true
    exact ⟨p, (restricted_accepts V x true p p).mpr ⟨h, rfl⟩⟩

@[simp]
theorem askAt_more (V : Verifier q) (x : q.Val) (p : Word) :
    ((askAt false).run (membership (restricted V)) (x, p) ()).1 = true ↔ Extends V x p := by
  classical
  simp only [askAt, Code.run, membership]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := of_decide_eq_true h
    exact ⟨w, (restricted_accepts V x false p w).mp hw⟩
  · rintro ⟨w, hw⟩
    apply decide_eq_true
    exact ⟨w, (restricted_accepts V x false p w).mpr hw⟩

def appendBit (v : Bool) : Code q r (.prod a .word) .word :=
  .seq (.pair .snd (.const v)) (.prim .snoc)

def advance : Code (Restricted q) .bit (.prod q .word) .word :=
  .branch (askAt true) .snd
    (.branch (.seq (.pair .fst (appendBit false)) (askAt false))
      (appendBit false) (appendBit true))

def findAnswer (V : Verifier q) : Code (Restricted q) .bit q Reply :=
  .branch (.seq (.pair .ident (.const [])) (askAt false))
    (.pair (.const true)
      (.loop (liftPure V.bound) (liftPure V.bound) (.const []) advance))
    (.const (false, []))

noncomputable def nextWord (V : Verifier q) (x : q.Val) (p : Word) : Word := by
  classical
  exact if V.accepts x p then p
    else if Extends V x (p ++ [false]) then p ++ [false] else p ++ [true]

theorem advance_spec (V : Verifier q) (x : q.Val) (p : Word) :
    (advance.run (membership (restricted V)) (x, p) ()).1 = nextWord V x p := by
  classical
  have he := askAt_exact V x p
  have hf := askAt_more V x (p ++ [false])
  simp only [advance, Code.run, appendBit, Prim.eval, unit_value]
  unfold nextWord
  by_cases h : V.accepts x p
  · rw [if_pos (he.mpr h), if_pos h]
  · rw [if_neg (mt he.mp h), if_neg h]
    by_cases k : Extends V x (p ++ [false])
    · rw [if_pos (hf.mpr k), if_pos k]
    · rw [if_neg (mt hf.mp k), if_neg k]

theorem extend_true (V : Verifier q) (x : q.Val) (p : Word)
    (h : Extends V x p) (he : ¬ V.accepts x p) (hf : ¬ Extends V x (p ++ [false])) :
    Extends V x (p ++ [true]) := by
  obtain ⟨w, hw, t, rfl⟩ := h
  cases t with
  | nil => exact (he (by simpa using hw)).elim
  | cons bit rest =>
    cases bit
    · exact (hf ⟨_, hw, rest, by simp⟩).elim
    · exact ⟨_, hw, rest, by simp⟩

theorem advance_progress (V : Verifier q) (x : q.Val) (p : Word)
    (h : Extends V x p) :
    let w := (advance.run (membership (restricted V)) (x, p) ()).1
    Extends V x w ∧ (V.accepts x w ∨ p.length + 1 = w.length) := by
  classical
  rw [advance_spec]
  unfold nextWord
  by_cases he : V.accepts x p
  · simp [he, h]
  by_cases hf : Extends V x (p ++ [false])
  · simp [he, hf]
  · simp [he, hf, extend_true V x p h he hf]

theorem extension_length (V : Verifier q) (x : q.Val) (p : Word)
    (h : Extends V x p) :
    p.length ≤ (V.bound.eval x).length := by
  obtain ⟨w, hw, hp⟩ := h
  exact hp.length_le.trans hw.1

theorem findAnswer_valid (V : Verifier q) (x : q.Val) (s : Unit) :
    Response V.accepts x (findAnswer V |>.run (membership (restricted V)) x s).1 := by
  classical
  cases s
  let o := membership (restricted V)
  let n := (V.bound.eval x).length
  let compute := runLoop (fun w => advance.run o (x, w)) (List.take n) [] ()
  by_cases h : Extends V x []
  · have inv (i : ℕ) :
        Extends V x (compute i).1 ∧ (V.accepts x (compute i).1 ∨ i ≤ (compute i).1.length) := by
      induction i with
      | zero => exact ⟨h, Or.inr (Nat.zero_le _)⟩
      | succ i ih =>
        obtain ⟨hi, hl⟩ := ih
        let w := (advance.run o (x, (compute i).1) ()).1
        have progress : Extends V x w ∧ (V.accepts x w ∨ (compute i).1.length + 1 = w.length) :=
          advance_progress V x _ hi
        have hc : (compute (i + 1)).1 = w := by
          have hlw := extension_length V x w progress.1
          simp [compute, w, runLoop, unit_value, List.take_of_length_le hlw, n]
        rw [hc]
        refine ⟨progress.1, ?_⟩
        rcases progress.2 with hvalid | hlen
        · exact Or.inl hvalid
        · rcases hl with hvalid | hlen'
          · left
            have e : w = (compute i).1 := by
              change (advance.run (membership (restricted V)) (x, (compute i).1) ()).1 = _
              rw [advance_spec, nextWord, if_pos hvalid]
            exact e.symm ▸ hvalid
          · exact Or.inr (by omega)
    have hcert : V.accepts x (compute n).1 := by
      rcases (inv n).2 with hvalid | hlen
      · exact hvalid
      obtain ⟨w, hw, hp⟩ := (inv n).1
      have hle := hp.length_le
      have hwl : w.length ≤ n := hw.1
      have eq : (compute n).1 = w := hp.eq_of_length_le (hwl.trans hlen)
      simpa [eq] using hw
    simp only [findAnswer, Code.run, unit_value, liftPure_run, Ty.clip, List.take_nil]
    rw [if_pos ((askAt_more V x []).mpr h)]
    exact hcert
  · simp only [findAnswer, Code.run, unit_value]
    rw [if_neg (mt (askAt_more V x []).mp h)]
    change [] = ([] : Word) ∧ ¬ ∃ w, V.accepts x w
    refine ⟨rfl, ?_⟩
    rintro ⟨w, hw⟩
    exact h ⟨w, hw, List.nil_prefix⟩

theorem search_iff_pnp (L : Set Word) : AskAndReceive L ↔ PNP L := by
  constructor
  · rintro ⟨q, V, c, hc⟩
    let replacement := findAnswer V
    let o := membership (restricted V)
    refine ⟨Restricted q, restricted V, plug replacement c, ?_⟩
    intro x s
    rw [run_plug]
    exact hc Unit (replacement.run o) (findAnswer_valid V) x s
  · rintro ⟨q, V, c, hc⟩
    let test : Code q Reply q .bit := .seq .ask .fst
    refine ⟨q, V, plug test c, ?_⟩
    intro σ o ho x s
    have hmap (y : q.Val) (t : σ) :
        Prod.map id (fun _ : σ => ()) (test.run o y t) = membership V y () := by
      classical
      rcases e : o y t with ⟨⟨v, w⟩, u⟩
      have h := ho y t
      cases v <;> simp_all [Response, test, Code.run, membership, Prod.map]
      exact ⟨w, h⟩
    rw [run_plug]
    have eq := congrArg Prod.fst (run_map (fun _ : σ => ()) (test.run o) (membership V)
      hmap c x s)
    change (c.run (test.run o) x s).1 = (c.run (membership V) x ()).1 at eq
    rw [eq]
    exact hc x ()

def branchVerifier (V : Verifier q) (W : Pure (.prod q .word) Reply) : Verifier q where
  bound := V.bound
  test := both (.seq (.pair (.seq .fst V.bound) .snd) (.prim .leLength))
    (both (.seq W .fst) (.seq (.pair .fst (.seq W .snd)) (accepted V)))

theorem branch_accepts (V : Verifier q) (W : Pure (.prod q .word) Reply)
    (x : q.Val) (b : Word) :
    (branchVerifier V W).accepts x b ↔
      b.length = (V.bound.eval x).length ∧
      (W.eval (x, b)).1 = true ∧ V.accepts x (W.eval (x, b)).2 := by
  change b.length ≤ (V.bound.eval x).length ∧ (branchVerifier V W).test.eval (x, b) = true ↔ _
  simp only [branchVerifier]
  rw [eval_both, eval_both]
  simp only [eval_seq, eval_pair, eval_fst, eval_snd, eval_prim, Prim.eval, decide_eq_true_eq]
  rw [eval_accepted]
  constructor
  · rintro ⟨hb, hb', hv, hw⟩
    exact ⟨le_antisymm hb hb', hv, hw⟩
  · rintro ⟨hb, hv, hw⟩
    exact ⟨hb.le, hb.ge, hv, hw⟩

theorem branch_exists (V : Verifier q) (W : Pure (.prod q .word) Reply) (x : q.Val) :
    (∃ b, (branchVerifier V W).accepts x b) ↔ ∃ w, ParallelCandidates V W x w := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hl, ht, hv⟩ := (branch_accepts V W x b).mp hb
    exact ⟨(W.eval (x, b)).2, hv, b, hl, Prod.ext ht rfl⟩
  · rintro ⟨w, hv, b, hb, hw⟩
    exact ⟨b, (branch_accepts V W x b).mpr ⟨hb, by simp [hw], by simpa [hw] using hv⟩⟩

def readWorker (W : Pure (.prod q .word) Reply) : Code q Reply q Reply :=
  .seq (.pair .ident .ask)
    (.branch (.seq .snd .fst)
      (.seq (.pair .fst (.seq .snd .snd)) (liftPure W))
      (.const (false, [])))

theorem readWorker_valid (V : Verifier q) (W : Pure (.prod q .word) Reply)
    (o : Oracle q Reply σ) (ho : ∀ x s, Response (branchVerifier V W).accepts x (o x s).1)
    (x : q.Val) (s : σ) :
    Response (ParallelCandidates V W) x ((readWorker W).run o x s).1 := by
  rcases e : o x s with ⟨⟨v, b⟩, u⟩
  have h := ho x s
  rw [e] at h
  cases v
  · simp only [Response, Bool.false_eq_true, if_false] at h
    have hn := mt (branch_exists V W x).mpr h.2
    simpa [readWorker, Code.run, e, Response] using hn
  · have hav : (branchVerifier V W).accepts x b := by simpa [Response] using h
    obtain ⟨hb, ht, hv⟩ := (branch_accepts V W x b).mp hav
    simp [readWorker, Code.run, e, Response, ht, ParallelCandidates]
    exact ⟨hv, b, hb, Prod.ext ht rfl⟩

theorem parallel_to_search (L : Set Word) : Parallel L → AskAndReceive L := by
  rintro ⟨q, V, W, c, hc⟩
  refine ⟨q, branchVerifier V W, plug (readWorker W) c, ?_⟩
  intro σ o ho x s
  rw [run_plug]
  exact hc σ ((readWorker W).run o) (readWorker_valid V W o ho) x s

def scanStep (V : Verifier q) :
    Pure (.prod (.prod q .word) .word) .word :=
  .branch (.seq (.pair (.seq .fst .fst) .snd) (accepted V)) .snd
    (.seq .snd (.prim .dropLast))

def scan (V : Verifier q) : Pure (.prod q .word) .word :=
  .loop .snd .snd .snd (scanStep V)

def exhaustiveWorker (V : Verifier q) : Pure (.prod q .word) Reply :=
  .seq (.pair .fst (scan V)) (.pair (accepted V) .snd)

@[simp]
theorem run_scanStep (V : Verifier q) (x : q.Val) (branch p : Word) :
    (scanStep V).run scanOracle ((x, branch), p) () =
      ((if (accepted V).eval (x, p) then p else p.dropLast), ()) := by
  change _ = ((if (Code.run scanOracle (accepted V) (x, p) ()).1 = true then p
    else p.dropLast), ())
  simp only [scanStep, Code.run, Prim.eval, unit_value]
  split <;> rfl

theorem dropLast_preserves (p w : Word) (hp : p <+: w) (hlt : p.length < w.length) :
    p <+: w.dropLast := by
  rw [List.dropLast_eq_take, List.prefix_iff_eq_take, List.take_take]
  simpa [Nat.min_eq_left (by omega : p.length ≤ w.length - 1)] using
    List.prefix_iff_eq_take.mp hp

theorem scan_succeeds (V : Verifier q) (x : q.Val) (branch witness : Word)
    (hw : V.accepts x witness) (hp : witness <+: branch) :
    V.accepts x ((scan V).eval (x, branch)) := by
  classical
  let n := branch.length
  let step : Word → Unit → Word × Unit :=
    fun p s => (scanStep V).run scanOracle ((x, branch), p) s
  let states := runLoop step (List.take n) branch ()
  have inv (i : ℕ) :
      (states i).1.length ≤ n ∧
        (V.accepts x (states i).1 ∨
          (witness <+: (states i).1 ∧ (states i).1.length ≤ n - i)) := by
    induction i with
    | zero => exact ⟨le_rfl, Or.inr ⟨hp, by simp [states, runLoop, n]⟩⟩
    | succ i ih =>
      rcases e : states i with ⟨p, ⟨⟩⟩
      simp only [e] at ih
      have next :
          (states (i + 1)).1 = (if V.accepts x p then p else p.dropLast) := by
        have hlen : p.dropLast.length ≤ n := by have hh := ih.1; simp only [List.length_dropLast]; omega
        have h' : runLoop step (List.take n) branch () i = (p, ()) := e
        change (runLoop step (List.take n) branch () (i + 1)).1 = _
        rw [runLoop, h']
        change List.take n ((scanStep V).run scanOracle ((x, branch), p) ()).1 = _
        rw [run_scanStep]
        change List.take n (if (accepted V).eval (x, p) = true then p else p.dropLast) = _
        by_cases h : V.accepts x p
        · rw [if_pos ((eval_accepted V x p).mpr h), if_pos h, List.take_of_length_le ih.1]
        · rw [if_neg (mt (eval_accepted V x p).mp h), if_neg h, List.take_of_length_le hlen]
      rw [next]
      by_cases h : V.accepts x p
      · simp [h, ih.1]
      simp only [h, if_false]
      refine ⟨by have hh := ih.1; simp only [List.length_dropLast]; omega, Or.inr ?_⟩
      obtain ⟨hpre, hsize⟩ := ih.2.resolve_left h
      have hlt : witness.length < p.length := by
        apply lt_of_le_of_ne hpre.length_le
        intro hl
        exact h ((hpre.eq_of_length hl) ▸ hw)
      have hn : i < n := by omega
      exact ⟨dropLast_preserves _ _ hpre hlt, by rw [List.length_dropLast]; omega⟩
  have hv : V.accepts x (states n).1 := by
    rcases (inv n).2 with h | ⟨hp', hlen⟩
    · exact h
    have eq := hp'.eq_of_length (by have := hp'.length_le; omega)
    exact eq ▸ hw
  simpa [scan, Pure.eval, Code.run, runLoop, Ty.clip, List.take_length, step, states,
    scanOracle, n] using hv

theorem exhaustive_exists (V : Verifier q) (x : q.Val) :
    (∃ w, ParallelCandidates V (exhaustiveWorker V) x w) ↔ ∃ w, V.accepts x w := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, hw.1⟩
  · rintro ⟨w, hw⟩
    let n := (V.bound.eval x).length
    let branch := w ++ List.replicate (n - w.length) false
    have hlen : branch.length = n := by
      simp [branch]
      have hle : w.length ≤ n := hw.1
      omega
    let result := (scan V).eval (x, branch)
    have hvalid : V.accepts x result := scan_succeeds V x branch w hw ⟨_, rfl⟩
    refine ⟨result, hvalid, branch, hlen, ?_⟩
    have htest := (eval_accepted V x result).mpr hvalid
    simpa [exhaustiveWorker, result] using htest

theorem search_to_parallel (L : Set Word) : AskAndReceive L → Parallel L := by
  rintro ⟨q, V, c, hc⟩
  refine ⟨q, V, exhaustiveWorker V, c, ?_⟩
  intro σ o ho
  apply hc σ o
  intro x s
  have h := ho x s
  simp only [Response] at h ⊢
  by_cases ht : (o x s).1.1 = true
  · rw [if_pos ht] at h ⊢
    exact h.1
  · rw [if_neg ht] at h ⊢
    exact ⟨h.1, mt (exhaustive_exists V x).mpr h.2⟩

def oneMore : Code .unit .bit (.prod .word .word) .word :=
  .seq (.pair .snd (.seq (.const ()) .ask)) (.prim .snoc)

def coins : Code .unit .bit .word .word :=
  .loop .ident .ident (.const []) oneMore

def oneBatch : Code .word .word .unit .bit :=
  .seq (.const [false]) (.seq .ask (.prim .head))

theorem length_chunk (tape : ℕ → Bool) (i n : ℕ) : (chunk tape i n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chunk, ih]

theorem coins_batch (tape : ℕ → Bool) : coins.run (coin tape) = batch tape := by
  funext request i
  have h (k : ℕ) (hk : k ≤ request.length) :
      runLoop (fun w => oneMore.run (coin tape) (request, w)) (List.take request.length)
        [] i k = (chunk tape i k, i + k) := by
    induction k with
    | zero => simp [runLoop, chunk]
    | succ k ih =>
      rw [runLoop, ih (by omega)]
      have hlen : (chunk tape i (k + 1)).length ≤ request.length := by
        simpa [length_chunk] using hk
      change (List.take request.length (chunk tape i (k + 1)), i + k + 1) =
        (chunk tape i (k + 1), i + (k + 1))
      rw [List.take_of_length_le hlen, Nat.add_assoc]
  simpa [coins, batch, Code.run, Ty.clip] using h request.length le_rfl

theorem oneBatch_coin (tape : ℕ → Bool) : oneBatch.run (batch tape) = coin tape := by
  funext u i
  simp [oneBatch, Code.run, Prim.eval, batch, coin, chunk]

theorem transfer_error (L : Set Word) (o : (ℕ → Bool) → Oracle q r ℕ)
    (o' : (ℕ → Bool) → Oracle q' r' ℕ) (replacement : Code q' r' q r)
    (h : ∀ tape, replacement.run (o' tape) = o tape) :
    BoundedError L o → BoundedError L o' := by
  rintro ⟨c, p, hb, hp⟩
  have hr (tape : ℕ → Bool) (x : Word) (i : ℕ) :
      (plug replacement c).run (o' tape) x i = c.run (o tape) x i := by rw [run_plug, h]
  refine ⟨plug replacement c, p, ?_, ?_⟩
  · simpa only [hr] using hb
  · intro x
    have eq : successes L (plug replacement c) o' x (p.eval x.length) =
        successes L c o x (p.eval x.length) := by
      classical
      unfold successes
      ext seed
      simp only [Finset.mem_filter, hr]
    rw [eq]
    exact hp x

end OMA.P_mo_10972

open OMA.P_mo_10972

theorem OMA.solution : type_of% @OMA.S_mo_10972.main := by
  refine ⟨funext fun L => propext (search_iff_pnp L), ?_, ?_⟩
  · exact funext fun L => propext
      ((⟨parallel_to_search L, search_to_parallel L⟩ : Parallel L ↔ AskAndReceive L).trans
        (search_iff_pnp L))
  · exact funext fun L => propext
      ⟨transfer_error L batch coin coins coins_batch, transfer_error L coin batch oneBatch oneBatch_coin⟩
