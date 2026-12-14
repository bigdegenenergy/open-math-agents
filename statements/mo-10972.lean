import Mathlib

/-!
# Complexity classes of question-and-answer oracles

Source: https://mathoverflow.net/questions/10972

AskAndReceive returns a witness whenever one exists for a query with a polynomial-time
verifier and a polynomial, inclusive length bound. BunchOfMonkeys returns a fresh uniform
word of the requested length. In the parallel model, a fixed polynomial-time worker receives
the query and its (N)-bit branch index, for each of the (2^N) indices. The site returns one
valid reply if any worker found one. The class for the parallel model ranges over the choice
of worker. Deterministic posters must be correct for every allowed choice of witness.

The claims are that AskAndReceive and the parallel model each yield (P^{NP}), and
BunchOfMonkeys with bounded error yields (BPP). These identify the classes in the
source's comparison with (P^{NP}) and (BPP).

We use a uniform bounded-loop string programming model for polynomial time. Programs
have finite syntax and hence fixed nesting depth. A loop has a unary iteration count
and a fixed width for its carried data, both computed on entry. The primitive operations
run in polynomial time in their operand lengths. Such loops also implement the usual
polynomially clocked multitape computation, with a pair of words per tape and a finite
control encoded by bits. The product-of-lengths primitive lets a program build unary
polynomial clocks and width bounds. Oracle calls have bounded-length results and may
occur adaptively. Query types are fixed tuples of bits and words. The fixed verifier
can take an encoded verifier program and unary clock as part of a query; the verifier
must run in uniformly polynomial time across queries. This is the usual bounded
verification convention for the NP oracle. A unary request is represented by its
length, so a word of length (N) denotes the request for (N) zeroes.
-/

namespace OMA.S_mo_10972

abbrev Word := List Bool

inductive Ty where
  | unit
  | bit
  | word
  | prod : Ty → Ty → Ty

abbrev Ty.Val : Ty → Type
  | .unit => Unit
  | .bit => Bool
  | .word => Word
  | .prod a b => a.Val × b.Val

def Ty.clip : (a : Ty) → ℕ → a.Val → a.Val
  | .unit, _, v => v
  | .bit, _, v => v
  | .word, n, v => v.take n
  | .prod a b, n, v => (a.clip n v.1, b.clip n v.2)

abbrev Reply := Ty.prod .bit .word

inductive Prim : Ty → Ty → Type where
  | head : Prim .word .bit
  | tail : Prim .word .word
  | dropLast : Prim .word .word
  | append : Prim (.prod .word .word) .word
  | snoc : Prim (.prod .word .bit) .word
  | initialSegment : Prim (.prod .word .word) .bit
  | equal : Prim (.prod .word .word) .bit
  | leLength : Prim (.prod .word .word) .bit
  | mulLength : Prim (.prod .word .word) .word

variable {a b q r : Ty} {β σ : Type}

def Prim.eval : Prim a b → a.Val → b.Val
  | .head, w => w.headD false
  | .tail, w => w.drop 1
  | .dropLast, w => w.dropLast
  | .append, (x, y) => x ++ y
  | .snoc, (x, b) => x ++ [b]
  | .initialSegment, (x, y) => decide (x <+: y)
  | .equal, (x, y) => decide (x = y)
  | .leLength, (x, y) => decide (x.length ≤ y.length)
  | .mulLength, (x, y) => List.replicate (x.length * y.length) false

inductive Code (q r : Ty) : Ty → Ty → Type where
  | ident {a : Ty} : Code q r a a
  | const {a b : Ty} : b.Val → Code q r a b
  | prim {a b : Ty} : Prim a b → Code q r a b
  | fst {a b : Ty} : Code q r (.prod a b) a
  | snd {a b : Ty} : Code q r (.prod a b) b
  | seq {a b c : Ty} : Code q r a b → Code q r b c → Code q r a c
  | pair {a b c : Ty} : Code q r a b → Code q r a c → Code q r a (.prod b c)
  | branch {a b : Ty} : Code q r a .bit → Code q r a b → Code q r a b → Code q r a b
  | loop {a b : Ty} : Code q r a .word → Code q r a .word → Code q r a b →
      Code q r (.prod a b) b → Code q r a b
  | ask : Code q r q r

def runLoop (step : β → σ → β × σ) (clip : β → β) (start : β) (s : σ) :
    ℕ → β × σ
  | 0 => (start, s)
  | n + 1 =>
    let (v, t) := runLoop step clip start s n
    let (w, u) := step v t
    (clip w, u)

abbrev Oracle (q r : Ty) (σ : Type) := q.Val → σ → r.Val × σ

def Code.run (o : Oracle q r σ) : ∀ {a b : Ty}, Code q r a b → a.Val → σ → b.Val × σ
  | _, _, .ident, x, s => (x, s)
  | _, _, .const v, _, s => (v, s)
  | _, _, .prim p, x, s => (p.eval x, s)
  | _, _, .fst, x, s => (x.1, s)
  | _, _, .snd, x, s => (x.2, s)
  | _, _, .seq f g, x, s =>
    let (y, t) := f.run o x s
    g.run o y t
  | _, _, .pair f g, x, s =>
    let (y, t) := f.run o x s
    let (z, u) := g.run o x t
    ((y, z), u)
  | _, _, .branch test yes no, x, s =>
    let (v, t) := test.run o x s
    if v then yes.run o x t else no.run o x t
  | _, _, @Code.loop _ _ _ b count width init step, x, s =>
    let (n, t) := count.run o x s
    let (w, u) := width.run o x t
    let (z, v) := init.run o x u
    runLoop (fun i => step.run o (x, i)) (b.clip w.length) (b.clip w.length z) v n.length
  | _, _, .ask, x, s => o x s

abbrev Pure := Code .unit .unit

def Pure.eval (c : Pure a b) (x : a.Val) : b.Val :=
  (c.run (fun (_ : Unit) (s : Unit) => ((), s)) x ()).1

structure Verifier (q : Ty) where
  bound : Pure q .word
  test : Pure (.prod q .word) .bit

def Verifier.accepts (V : Verifier q) (x : q.Val) (w : Word) : Prop :=
  w.length ≤ (V.bound.eval x).length ∧ V.test.eval (x, w) = true

def Correct (L : Set Word) (c : Code q r .word .bit) (o : Oracle q r σ) : Prop :=
  ∀ x s, (c.run o x s).1 = true ↔ x ∈ L

def Response (candidates : q.Val → Word → Prop) (x : q.Val) (a : Reply.Val) : Prop :=
  if a.1 = true then candidates x a.2 else a.2 = [] ∧ ¬ ∃ w, candidates x w

def WithSearch (L : Set Word) (candidates : q.Val → Word → Prop) : Prop :=
  ∃ c : Code q Reply .word .bit, ∀ (σ : Type) (o : Oracle q Reply σ),
    (∀ x s, Response candidates x (o x s).1) → Correct L c o

def AskAndReceive (L : Set Word) : Prop :=
  ∃ (q : Ty) (V : Verifier q), WithSearch L V.accepts

def ParallelCandidates (V : Verifier q) (W : Pure (.prod q .word) Reply)
    (x : q.Val) (w : Word) : Prop :=
  V.accepts x w ∧ ∃ branch : Word, branch.length = (V.bound.eval x).length ∧
    W.eval (x, branch) = (true, w)

def Parallel (L : Set Word) : Prop :=
  ∃ (q : Ty) (V : Verifier q) (W : Pure (.prod q .word) Reply),
    WithSearch L (ParallelCandidates V W)

noncomputable def membership (V : Verifier q) : Oracle q .bit Unit := by
  classical
  exact fun x s => (decide (∃ w, V.accepts x w), s)

/-- Polynomial time with adaptive membership queries to a language in NP. -/
def PNP (L : Set Word) : Prop :=
  ∃ (q : Ty) (V : Verifier q) (c : Code q .bit .word .bit), Correct L c (membership V)

def coin (tape : ℕ → Bool) : Oracle .unit .bit ℕ :=
  fun _ i => (tape i, i + 1)

def chunk (tape : ℕ → Bool) (i : ℕ) : ℕ → Word
  | 0 => []
  | n + 1 => chunk tape i n ++ [tape (i + n)]

def batch (tape : ℕ → Bool) : Oracle .word .word ℕ :=
  fun request i => (chunk tape i request.length, i + request.length)

def seedTape {n : ℕ} (seed : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then seed ⟨i, h⟩ else false

noncomputable def successes (L : Set Word) (c : Code q r .word .bit)
    (o : (ℕ → Bool) → Oracle q r ℕ) (x : Word) (n : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun seed => (c.run (o (seedTape seed)) x 0).1 = true ↔ x ∈ L

def BoundedError (L : Set Word) (o : (ℕ → Bool) → Oracle q r ℕ) : Prop :=
  ∃ (c : Code q r .word .bit) (p : Polynomial ℕ),
    (∀ x tape, (c.run (o tape) x 0).2 ≤ p.eval x.length) ∧
    ∀ x, 2 * 2 ^ (p.eval x.length) ≤ 3 * (successes L c o x (p.eval x.length)).card

def BPP (L : Set Word) : Prop := BoundedError L coin

def BunchOfMonkeys (L : Set Word) : Prop := BoundedError L batch

theorem main : AskAndReceive = PNP ∧ Parallel = PNP ∧ BunchOfMonkeys = BPP := by
  sorry

end OMA.S_mo_10972
