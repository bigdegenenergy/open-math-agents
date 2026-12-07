import OMAStatements.S_mo_187286

open OMA.S_mo_187286

namespace OMA.P_mo_187286
open Turing

abbrev Short (α : Type) (n : ℕ) := {l : List α // l.length ≤ n}
instance (α : Type) [Finite α] (n : ℕ) : Finite (Short α n) :=
  (List.finite_length_le α n).to_subtype
abbrev Instr := Option (Option Symbol)
abbrev State (n m : ℕ) := Option (Short Symbol n) ⊕ Short Instr m

def pack (n : ℕ) (l : List Symbol) : Option (Short Symbol n) :=
  if h : l.length ≤ n then some ⟨l,h⟩ else none

def push (n : ℕ) (s : Option (Short Symbol n)) (a : Symbol) :=
  s.bind fun p => pack n (p.val ++ [a])

lemma push_pack (n : ℕ) (l : List Symbol) (a : Symbol) :
    push n (pack n l) a = pack n (l ++ [a]) := by
  unfold pack
  split <;> simp_all [push, pack]
  omega

def script : List Symbol → List Instr
  | [] => []
  | a :: l => none :: script l ++ [some none, some (some a)]

lemma script_length (l : List Symbol) : (script l).length = 3 * l.length := by
  induction l <;> simp_all [script] <;> omega

def command : Instr → TM0.Stmt Symbol
  | none => .move .right
  | some none => .move .left
  | some (some a) => .write a

def act (T : Tape Symbol) (i : Instr) : Tape Symbol :=
  match command i with
  | .move d => T.move d
  | .write a => T.write a

lemma script_correct (l : List Symbol) (L : ListBlank Symbol) :
    (script l).foldl act (Tape.mk' L (ListBlank.mk [])) = Tape.mk' L (ListBlank.mk l) := by
  induction l generalizing L with
  | nil => rfl
  | cons a l ih =>
    simp only [script, List.foldl_cons, List.foldl_append, List.foldl_nil]
    simp only [act, command, Tape.move_right_mk', ListBlank.head_mk, ListBlank.tail_mk, List.headI_nil, List.tail_nil]
    rw [ih]
    simp [act, command, Tape.move_left_mk', Tape.write_mk']

def machine {n m q : ℕ} (e : State n m ≃ Fin (q+1))
    (out : Option (Short Symbol n) → List Symbol)
    (h : ∀ s, (script (out s)).length ≤ m) : TM0.Machine Symbol (Fin (q+1)) :=
  fun i a => match e.symm i with
  | .inl s => if a = default then
      some (e (.inr ⟨script (out s), h s⟩), .move .right)
    else some (e (.inl (push n s a)), .move .right)
  | .inr ⟨[], _⟩ => none
  | .inr ⟨i :: l, hl⟩ => some (e (.inr ⟨l, by simp at hl; omega⟩), command i)

lemma scan {n m q : ℕ} (e : State n m ≃ Fin (q+1))
    (out : Option (Short Symbol n) → List Symbol) (h : ∀ s, (script (out s)).length ≤ m)
    (l p : List Symbol) (L : ListBlank Symbol) (hl : ∀ a ∈ l, a ≠ default) :
    (advance (machine e out h))^[l.length]
      ⟨e (.inl (pack n p)), Tape.mk' L (ListBlank.mk l)⟩ =
      ⟨e (.inl (pack n (p ++ l))), Tape.mk' (ListBlank.append l.reverse L) (ListBlank.mk [])⟩ := by
  induction l generalizing L p with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have ha : a ≠ (0 : Symbol) := hl a (by simp)
    have step : advance (machine e out h)
        ⟨e (.inl (pack n p)), Tape.mk' L (ListBlank.mk (a :: l))⟩ =
        ⟨e (.inl (pack n (p ++ [a]))), Tape.mk' (L.cons a) (ListBlank.mk l)⟩ := by
      simp [advance, TM0.step, machine, ha, push_pack]
    rw [step, ih (p ++ [a]) (L.cons a) (fun b hb => hl b (by simp [hb]))]
    simp [List.append_assoc, List.reverse_cons, ListBlank.append_assoc]

lemma execute {n m q : ℕ} (e : State n m ≃ Fin (q+1))
    (out : Option (Short Symbol n) → List Symbol) (h : ∀ s, (script (out s)).length ≤ m)
    (l : List Instr) (hl : l.length ≤ m) (T : Tape Symbol) :
    (advance (machine e out h))^[l.length] ⟨e (.inr ⟨l,hl⟩), T⟩ =
      ⟨e (.inr ⟨[], Nat.zero_le _⟩), l.foldl act T⟩ := by
  induction l generalizing T with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : l.length ≤ m := by simp at hl; omega
    have step : advance (machine e out h) ⟨e (.inr ⟨i :: l,hl⟩), T⟩ =
        ⟨e (.inr ⟨l,hs⟩), act T i⟩ := by
      cases hc : command i <;> simp [advance, TM0.step, machine, act, hc]
    rw [step, ih hs]
    rfl

lemma finite_machine (n m : ℕ) (out : Option (Short Symbol n) → List Symbol)
    (h : ∀ s, (script (out s)).length ≤ m) :
    ∃ q : ℕ, ∃ M : TM0.Machine Symbol (Fin (q+1)),
      ∀ l : List Symbol, (∀ a ∈ l, a ≠ default) →
        ∃ t : ℕ, t ≤ l.length + 1 + m ∧
          TM0.step M (run M t l) = none ∧
          (run M t l).Tape.right₀ = ListBlank.mk (out (pack n l)) := by
  classical
  letI := Fintype.ofFinite (State n m)
  let s₀ : State n m := .inl (pack n [])
  have hp : 0 < Fintype.card (State n m) := Fintype.card_pos_iff.mpr ⟨s₀⟩
  let q := Fintype.card (State n m) - 1
  let e₀ : State n m ≃ Fin (q+1) := Fintype.equivFinOfCardEq (by dsimp [q]; omega)
  let e := e₀.trans (Equiv.swap (e₀ s₀) 0)
  have he : e s₀ = 0 := by simp [e]
  let M := machine e out h
  refine ⟨q,M,fun l hl => ?_⟩
  let o := out (pack n l)
  let L := ListBlank.append l.reverse (ListBlank.mk [])
  have hs : run M l.length l = ⟨e (.inl (pack n l)), Tape.mk' L (ListBlank.mk [])⟩ := by
    simpa [run, TM0.init, Tape.mk₁, Tape.mk₂, L, s₀, he, M] using scan e out h l [] (ListBlank.mk []) hl
  have hb : advance M ⟨e (.inl (pack n l)), Tape.mk' L (ListBlank.mk [])⟩ =
      ⟨e (.inr ⟨script o,h _⟩), Tape.mk' (L.cons default) (ListBlank.mk [])⟩ := by
    simp [M, advance, TM0.step, machine, o]
  refine ⟨(script o).length + (1 + l.length), by have : (script o).length ≤ m := h (pack n l); omega, ?_⟩
  have ht : run M ((script o).length + (1 + l.length)) l =
      ⟨e (.inr ⟨[],Nat.zero_le _⟩), Tape.mk' (L.cons default) (ListBlank.mk o)⟩ := by
    unfold run
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    change (advance M)^[(script o).length] (advance M (run M l.length l)) = _
    rw [hs,hb,execute e out h,script_correct]
  rw [ht]
  simp [M, TM0.step, machine, o]

lemma input_nonblank (B : ℤ) : ∀ a ∈ encodeInteger B, a ≠ default := by
  intro a ha
  simp [encodeInteger, binaryDigits] at ha
  rcases ha with ha | ⟨d, _, rfl⟩ | rfl
  · split at ha <;> subst a <;> decide
  · split <;> decide
  · decide

lemma input_length (B : ℤ) : (encodeInteger B).length = (Nat.digits 2 B.natAbs).length + 2 := by
  simp [encodeInteger,binaryDigits]

lemma abs_eq (B D : ℤ) (h : encodeInteger B = encodeInteger D) : B.natAbs = D.natAbs := by
  have hm : binaryDigits B.natAbs = binaryDigits D.natAbs := by
    unfold encodeInteger at h
    exact List.append_cancel_right (List.cons.inj h).2
  have hd := congrArg (List.map (fun a : Symbol => if a = 1 then 0 else 1)) hm
  have decode (n : ℕ) :
      (binaryDigits n).map (fun a : Symbol => if a = 1 then 0 else 1) = Nat.digits 2 n := by
    unfold binaryDigits
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
    refine List.map_congr_left fun d hd => ?_
    have := Nat.digits_lt_base (by decide : 1 < 2) hd
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> decide
  rw [decode,decode] at hd
  exact Nat.digits.injective 2 hd

end OMA.P_mo_187286

open OMA.P_mo_187286 Turing

theorem OMA.solution : type_of% @OMA.S_mo_187286.main := by
  classical
  intro f g _
  let P := fun n : ℕ => ∃ h, ValidPerturbation f g h (n : ℤ)
  have valid (B : ℤ) (h : Polynomial ℤ) : ValidPerturbation f g h B ↔ ValidPerturbation f g h (B.natAbs : ℤ) := by
    simp only [ValidPerturbation, Int.natAbs_natCast]
  by_cases hex : ∃ n, P n
  · let r := Nat.find hex
    obtain ⟨w, hw⟩ := Nat.find_spec hex
    have good (B : ℤ) (hB : r ≤ B.natAbs) : ValidPerturbation f g w B := by
      obtain ⟨h₁,h₂,h₃⟩ := hw
      exact ⟨fun i => (by simpa [r] using (h₁ i).trans (by simpa [r] using hB)),h₂,h₃⟩
    have bad (B : ℤ) (hB : B.natAbs < r) : ¬ ∃ h, ValidPerturbation f g h B := by
      rintro ⟨w', hw'⟩
      exact Nat.find_min hex hB ⟨w', (valid B w').mp hw'⟩
    let n := (Nat.digits 2 r).length + 2
    let o := encodePolynomial w
    let out : Option (Short Symbol n) → List Symbol :=
      fun s => if ∃ B : ℤ, B.natAbs < r ∧ pack n (encodeInteger B) = s then [2] else o
    have hout (s : Option (Short Symbol n)) : (script (out s)).length ≤ 3 * (o.length + 1) := by
      rw [script_length]
      dsimp [out]
      split <;> simp <;> omega
    obtain ⟨q,M,hM⟩ := finite_machine n _ out hout
    refine ⟨q,M,3*(o.length+1)+2,1,by omega,fun B => ?_⟩
    obtain ⟨t,ht,halt,hout'⟩ := hM (encodeInteger B) (input_nonblank B)
    refine ⟨t,?_,halt,?_⟩
    · have hl := input_length B
      simp only [pow_one]
      nlinarith
    · rw [hout']
      by_cases hB : B.natAbs < r
      · right
        refine ⟨bad B hB,?_⟩
        simp [out, show ∃ D : ℤ, D.natAbs < r ∧ pack n (encodeInteger D) = pack n (encodeInteger B) from ⟨B,hB,rfl⟩]
      · left
        refine ⟨w, good B (by omega),?_⟩
        have hn : ¬ ∃ D : ℤ, D.natAbs < r ∧ pack n (encodeInteger D) = pack n (encodeInteger B) := by
          rintro ⟨D,hD,he⟩
          have hDl : (encodeInteger D).length ≤ n := by
            rw [input_length]
            exact Nat.add_le_add_right (Nat.le_length_digits_le 2 D.natAbs r (by omega)) _
          unfold pack at he
          rw [dif_pos hDl] at he
          split at he
          · have hh := abs_eq D B (congrArg Subtype.val (Option.some.inj he))
            omega
          · contradiction
        simp [out, hn, o]
  · obtain ⟨q,M,hM⟩ := finite_machine 0 3 (fun _ => [2]) (by intro; decide)
    refine ⟨q,M,5,1,by decide,fun B => ?_⟩
    obtain ⟨t,ht,halt,hout⟩ := hM (encodeInteger B) (input_nonblank B)
    refine ⟨t,?_,halt,Or.inr ⟨?_,hout⟩⟩
    · have hl := input_length B
      simp only [pow_one]
      omega
    · rintro ⟨w,hw⟩
      exact hex ⟨B.natAbs,w,(valid B w).mp hw⟩
