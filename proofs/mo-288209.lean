import OMAStatements.S_mo_288209
import Mathlib

open OMA.S_mo_288209

namespace OMA.P_mo_288209

abbrev tri (n : Nat) := (n + 1).choose 2

theorem tri_step (n : Nat) : tri (n + 1) = tri n + (n + 1) := by
  change ((n + 1) + 1).choose (1 + 1) = (n + 1).choose 2 + (n + 1)
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

theorem pair_eq (a b : Nat) : pair a b = tri (a+b) + b := by
  simp [pair, tri, Nat.choose_two_right, Nat.mul_comm]

theorem aux_pair (s r : Nat) :
    pair (unpairAux s r).1 (unpairAux s r).2 = tri s + r := by
  rw [unpairAux]
  split
  · rw [pair_eq]
    dsimp
    congr 2
    omega
  · rename_i h
    rw [aux_pair, tri_step]
    omega
termination_by r
decreasing_by omega

theorem projections (n : Nat) : pair (unpair1 n) (unpair2 n) = n := by
  simpa [unpair1, unpair2, tri] using aux_pair 0 n

theorem pair_inj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  rw [pair_eq, pair_eq] at h
  have step (x y : Nat) (hlt : x < y) : tri x + x < tri y := by
    have hm := Nat.choose_mono 2 (by omega : x + 1 + 1 ≤ y + 1)
    change tri (x+1) ≤ tri y at hm
    rw [tri_step] at hm
    omega
  rcases lt_trichotomy (a+b) (c+d) with hlt | heq | hgt
  · have := step _ _ hlt
    omega
  · rw [heq] at h
    omega
  · have := step _ _ hgt
    omega

@[simp] theorem fst_pair (a b : Nat) : unpair1 (pair a b) = a :=
  (pair_inj (projections (pair a b))).1

@[simp] theorem snd_pair (a b : Nat) : unpair2 (pair a b) = b :=
  (pair_inj (projections (pair a b))).2

theorem pair_bound (a b : Nat) : b ≤ pair a b ∧ a ≤ pair a b := by
  have ht (n : Nat) : n ≤ tri n := by
    induction n with
    | zero => omega
    | succ n ih => rw [tri_step]; omega
  rw [pair_eq]
  have := ht (a+b)
  omega

abbrev E := OracleExpr

def replaceOracle (g : E) : E → E
  | .pair a b => .pair (replaceOracle g a) (replaceOracle g b)
  | .comp a b => .comp (replaceOracle g a) (replaceOracle g b)
  | .prec a b => .prec (replaceOracle g a) (replaceOracle g b)
  | .mu a => .mu (replaceOracle g a)
  | .oracle => g
  | e => e

theorem replace_eval {g : E} {X Y : Nat → Nat} (hg : Computes g X Y)
    {e n v u} (h : EvalUse e Y n v u) :
    ∃ w, EvalUse (replaceOracle g e) X n v w := by
  classical
  induction h with
  | zero => exact ⟨_, .zero⟩
  | succ => exact ⟨_, .succ⟩
  | id => exact ⟨_, .id⟩
  | fst => exact ⟨_, .fst⟩
  | snd => exact ⟨_, .snd⟩
  | oracle => exact hg _
  | pair _ _ i j =>
    obtain ⟨_, i⟩ := i hg
    obtain ⟨_, j⟩ := j hg
    exact ⟨_, .pair i j⟩
  | comp _ _ i j =>
    obtain ⟨_, i⟩ := i hg
    obtain ⟨_, j⟩ := j hg
    exact ⟨_, .comp i j⟩
  | prec_zero eq _ i =>
    obtain ⟨_, i⟩ := i hg
    exact ⟨_, .prec_zero eq i⟩
  | prec_succ eq _ _ i j =>
    obtain ⟨_, i⟩ := i hg
    obtain ⟨_, j⟩ := j hg
    exact ⟨_, .prec_succ eq i j⟩
  | @mu e Y x v u0 u r us _ _ _ _ i j =>
    have hi : ∀ k, ∃ w, k < v → EvalUse (replaceOracle g e) X (pair x k) (r k + 1) w := by
      intro k
      by_cases hk : k < v
      · obtain ⟨w, hw⟩ := i k hk hg
        exact ⟨w, fun _ => hw⟩
      · exact ⟨0, fun h => (hk h).elim⟩
    choose w hw using hi
    obtain ⟨z, hz⟩ := j hg
    exact ⟨max z ((Finset.range v).sup w), .mu hw
      (fun k hk => le_trans (Finset.le_sup (f := w) (Finset.mem_range.mpr hk)) (le_max_right ..))
      hz (le_max_left ..)⟩

theorem agrees {e X n v u} (h : EvalUse e X n v u) (Y : Nat → Nat)
    (hY : ∀ k < u, X k = Y k) : EvalUse e Y n v u := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | id => exact .id
  | fst => exact .fst
  | snd => exact .snd
  | oracle => rw [hY _ (Nat.lt_succ_self _)]; exact .oracle
  | pair _ _ i j =>
    exact .pair (i fun k hk => hY k (lt_of_lt_of_le hk (le_max_left ..)))
      (j fun k hk => hY k (lt_of_lt_of_le hk (le_max_right ..)))
  | comp _ _ i j =>
    exact .comp (i fun k hk => hY k (lt_of_lt_of_le hk (le_max_right ..)))
      (j fun k hk => hY k (lt_of_lt_of_le hk (le_max_left ..)))
  | prec_zero eq _ i => exact .prec_zero eq (i hY)
  | prec_succ eq _ _ i j =>
    exact .prec_succ eq
      (i fun k hk => hY k (lt_of_lt_of_le hk (le_max_left ..)))
      (j fun k hk => hY k (lt_of_lt_of_le hk (le_max_right ..)))
  | mu _ hb _ hz i j =>
    exact .mu
      (fun k hk => i k hk fun q hq => hY q (lt_of_lt_of_le hq (hb k hk))) hb
      (j fun q hq => hY q (lt_of_lt_of_le hq hz)) hz

theorem deterministic {e X n v u} (h : EvalUse e X n v u) {v' u'}
    (h' : EvalUse e X n v' u') : v = v' := by
  induction h generalizing v' u' <;> cases h' <;> try grind

def code : E → Nat
  | .zero => Nat.pair 0 0
  | .succ => Nat.pair 1 0
  | .id => Nat.pair 2 0
  | .fst => Nat.pair 3 0
  | .snd => Nat.pair 4 0
  | .oracle => Nat.pair 5 0
  | .pair a b => Nat.pair 6 (Nat.pair (code a) (code b))
  | .comp a b => Nat.pair 7 (Nat.pair (code a) (code b))
  | .prec a b => Nat.pair 8 (Nat.pair (code a) (code b))
  | .mu a => Nat.pair 9 (code a)

theorem code_inj : Function.Injective code := by
  intro a b h
  induction a generalizing b <;> cases b <;> simp_all [code, Nat.pair_eq_pair] <;> grind

def toBij {α β : Type} (e : α ≃ β) : Bij α β :=
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

def bits (S : Nat → Bool) (n : Nat) : Nat := if S n then 1 else 0

def first (S : Nat → Bool) : CountableStruct :=
  ⟨Nat, fun n _ => S n, toBij (Equiv.refl _)⟩

def diagram (S : Nat → Bool) (n : Nat) : Nat := bits S (unpair1 n)

theorem first_copy (S : Nat → Bool) : Copies (first S) (diagram S) :=
  ⟨(first S).enum, fun n x => by change bits S (unpair1 (pair n x)) = bits S n; rw [fst_pair]⟩

theorem first_value {S Y} (h : Copies (first S) Y) (n x : Nat) :
    Y (pair n x) = bits S n := by
  obtain ⟨f, hf⟩ := h
  exact hf n x

abbrev Domain := Option (Nat × Finset Nat)

def second (S : Nat → Bool) (en : Domain ≃ Nat) : CountableStruct :=
  ⟨Domain, fun n x => match x with
    | none => S n
    | some (_, s) => decide (n ∈ s), toBij en⟩

theorem finite_copy (S : Nat → Bool) (en : Domain ≃ Nat) (X : Nat → Nat)
    (hx : ∀ n, X n = 0 ∨ X n = 1) (u : Nat) :
    ∃ Y, Copies (second S en) Y ∧ ∀ k < u, X k = Y k := by
  classical
  let g (x : Fin u) : Domain := some (x.val, (Finset.range u).filter fun n => X (pair n x.val) = 1)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : Fin u => en.symm x.val) g
    (fun a b h => Fin.ext (en.symm.injective h))
    (fun a b h => Fin.ext (congrArg Prod.fst (Option.some.inj h)))
  let f := toBij ((en.symm.trans σ).symm)
  let Y (k : Nat) : Nat := if (second S en).pred (unpair1 k) (f.invFun (unpair2 k)) then 1 else 0
  refine ⟨Y, ⟨f, fun n x => by simp [Y]⟩, ?_⟩
  intro k hk
  obtain ⟨n, x, rfl⟩ : ∃ n x, pair n x = k := ⟨_, _, projections k⟩
  have ⟨hx', hn'⟩ := pair_bound n x
  have hf : f.invFun x = g ⟨x, by omega⟩ := hσ ⟨x, by omega⟩
  have hn : n < u := by omega
  rcases hx (pair n x) with hz | ho
  · simp [Y, hf, second, g, hn, hz]
  · simp [Y, hf, second, g, hn, ho]

end OMA.P_mo_288209

open OMA.P_mo_288209

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_288209.main := by
  classical
  have chain₁ : ∀ A B, MedvedevStruct A B → MedModParams A B := by
    intro A B ⟨e, he⟩
    refine ⟨0, Fin.elim0, .comp e .snd, fun X f hf => ?_⟩
    obtain ⟨Y, hY, h⟩ := he X ⟨f, hf⟩
    refine ⟨Y, hY, fun n => ?_⟩
    obtain ⟨u, hu⟩ := h n
    refine ⟨u, ?_⟩
    have hs := EvalUse.snd (X := X) (x := pair (encodeTuple (fun i : Fin 0 => f.toFun (Fin.elim0 i))) n)
    rw [snd_pair] at hs
    simpa using EvalUse.comp hs hu
  have numeral (p : Nat) : ∃ e, ∀ X, Computes e X (fun _ => p) := by
    induction p with
    | zero => exact ⟨.zero, fun _ _ => ⟨0, .zero⟩⟩
    | succ p ih =>
      obtain ⟨e, he⟩ := ih
      exact ⟨.comp .succ e, fun X n => by obtain ⟨_, h⟩ := he X n; exact ⟨_, .comp h .succ⟩⟩
  have chain₂ : ∀ A B, MedModParams A B → MuchnikStruct A B := by
    intro A B ⟨k, b, e, he⟩ X ⟨f, hf⟩
    obtain ⟨Y, hy, h⟩ := he X f hf
    obtain ⟨c, hc⟩ := numeral (encodeTuple fun i => f.toFun (b i))
    refine ⟨.comp e (.pair c .id), Y, hy, fun n => ?_⟩
    obtain ⟨_, hh⟩ := h n
    obtain ⟨_, hcn⟩ := hc X n
    exact ⟨_, .comp (.pair hcn .id) hh⟩
  let S (n : Nat) : Bool := decide (∃ e X u, code e = n ∧
    (∀ k, X k = 0 ∨ X k = 1) ∧ EvalUse e X (pair n 0) 0 u)
  obtain ⟨en⟩ : Nonempty (Domain ≃ Nat) := nonempty_equiv_of_countable
  have not_uniform : ¬ MedvedevStruct (first S) (second S en) := by
    rintro ⟨e, he⟩
    have hzero : ¬ ∃ X u, (∀ k, X k = 0 ∨ X k = 1) ∧ EvalUse e X (pair (code e) 0) 0 u := by
      rintro ⟨X, u, hx, hu⟩
      obtain ⟨Y, hY, hXY⟩ := finite_copy S en X hx u
      obtain ⟨Z, hZ, h⟩ := he Y hY
      obtain ⟨w, hw⟩ := h (pair (code e) 0)
      rw [first_value hZ] at hw
      have hs : S (code e) = true := decide_eq_true ⟨e, X, u, rfl, hx, hu⟩
      have := deterministic (agrees hu Y hXY) hw
      simp [bits, hs] at this
    obtain ⟨Y, hY, _⟩ := finite_copy S en (fun _ => 0) (fun _ => Or.inl rfl) 0
    obtain ⟨Z, hZ, h⟩ := he Y hY
    obtain ⟨w, hw⟩ := h (pair (code e) 0)
    rw [first_value hZ] at hw
    have hs : S (code e) = false := decide_eq_false (by
      rintro ⟨e', X, u, hn, hx, hu⟩
      obtain rfl := code_inj hn
      exact hzero ⟨X, u, hx, hu⟩)
    refine hzero ⟨Y, w, ?_, by simpa [bits, hs] using hw⟩
    obtain ⟨f, hf⟩ := hY
    intro k
    rw [← projections k, hf]
    split <;> simp
  have with_param : MedModParams (first S) (second S en) := by
    refine ⟨1, fun _ => none, .comp .oracle (.pair (.comp .fst .snd) (.comp .fst .fst)),
      fun X f h => ⟨diagram S, first_copy S, fun n => ?_⟩⟩
    change Bij Domain Nat at f
    let p := f.toFun none
    change ∃ u, EvalUse _ X (pair (pair p 0) n) (diagram S n) u
    have hq : X (pair (unpair1 n) p) = diagram S n := by
      rw [h]
      change (if (second S en).pred _ (f.invFun (f.toFun none)) then 1 else 0) = _
      rw [f.left_inv]
      rfl
    rw [← hq]
    have hn : EvalUse .snd X (pair (pair p 0) n) n 0 := by
      simpa using (EvalUse.snd (X := X) (x := pair (pair p 0) n))
    have hp : EvalUse .fst X (pair (pair p 0) n) (pair p 0) 0 := by
      simpa using (EvalUse.fst (X := X) (x := pair (pair p 0) n))
    have hp' : EvalUse .fst X (pair p 0) p 0 := by
      simpa using (EvalUse.fst (X := X) (x := pair p 0))
    exact ⟨_, .comp (.pair (.comp hn .fst) (.comp hp hp')) .oracle⟩
  have collapse : ∀ A B : CountableStruct,
      (∃ X, Copies A X ∧ IsComputable X) → MedvedevStruct A B := by
    intro A B ⟨Y, hy, e, he⟩
    exact ⟨replaceOracle .zero e, fun X _ => ⟨Y, hy, fun n => by
      obtain ⟨_, h⟩ := he n
      exact replace_eval (fun _ => ⟨0, .zero⟩) h⟩⟩
  refine ⟨⟨?_, ?_, ?_, ?_, chain₁, chain₂⟩, collapse, ?_,
    ⟨first S, second S en, with_param, not_uniform⟩, ?_⟩
  · intro A
    exact ⟨.oracle, fun X h => ⟨X, h, fun n => ⟨n+1, .oracle⟩⟩⟩
  · intro A B C ⟨e, he⟩ ⟨g, hg⟩
    refine ⟨replaceOracle g e, fun X hX => ?_⟩
    obtain ⟨Y, hY, hXY⟩ := hg X hX
    obtain ⟨Z, hZ, hYZ⟩ := he Y hY
    exact ⟨Z, hZ, fun n => by obtain ⟨_, h⟩ := hYZ n; exact replace_eval hXY h⟩
  · intro A X h
    exact ⟨.oracle, X, h, fun n => ⟨n+1, .oracle⟩⟩
  · intro A B C he hg X hX
    obtain ⟨g, Y, hY, hXY⟩ := hg X hX
    obtain ⟨e, Z, hZ, hYZ⟩ := he Y hY
    exact ⟨replaceOracle g e, Z, hZ, fun n => by obtain ⟨_, h⟩ := hYZ n; exact replace_eval hXY h⟩
  · refine ⟨S, fun ⟨e, he⟩ => not_uniform (collapse _ _ ⟨diagram S, first_copy S, .intro
      (.comp e .fst) (fun n => ?_)⟩)⟩
    obtain ⟨u, h⟩ := he (unpair1 n)
    exact ⟨_, .comp .fst h⟩
  · exact ⟨Copies (first S), Copies (second S en), ⟨_, first_copy S⟩,
      by obtain ⟨Y, hY, _⟩ := finite_copy S en (fun _ => 0) (fun _ => Or.inl rfl) 0
         exact ⟨Y, hY⟩, chain₂ _ _ with_param, not_uniform⟩
