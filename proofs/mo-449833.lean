import OMAStatements.S_mo_449833
import Mathlib

open OMA.S_mo_449833

namespace OMA.P_mo_449833

variable {V : AbGrp}

@[local simp] theorem addZ (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

@[local simp] theorem negZ : V.neg V.zero = V.zero := by
  simpa only [V.zero_add] using V.add_neg V.zero

theorem negneg (x : V.Carrier) : V.neg (V.neg x) = x := by
  calc
    _ = V.add (V.add x (V.neg x)) (V.neg (V.neg x)) := by rw [V.add_neg, V.zero_add]
    _ = x := by rw [V.add_assoc, V.add_neg, addZ]

@[local simp] theorem smulZero (k : Int) : OMA.S_mo_449833.zsmul V k V.zero = V.zero := by
  have h (n : Nat) : zsmulNat V n V.zero = V.zero := by
    induction n with
    | zero => rfl
    | succ n ih => simp [zsmulNat, ih, V.zero_add]
  cases k <;> simp [OMA.S_mo_449833.zsmul, h]

theorem rightLen {α : Type} (xs : List (Int × α)) (i j : Nat)
    {t} (ht : t ∈ unshuffles i j xs) : t.2.2.length = j := by
  induction xs generalizing i j t with
  | nil => cases i <;> cases j <;> simp [unshuffles] at ht <;> simp_all
  | cons x xs ih =>
    cases i <;> cases j <;> simp only [unshuffles, List.mem_append, List.mem_map] at ht
    · simp at ht
    · obtain ⟨s, hs, rfl⟩ := ht
      simp [ih _ _ (t := s) hs]
    · obtain ⟨s, hs, rfl⟩ := ht
      exact ih _ _ (t := s) hs
    · rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ih _ _ (t := s) hs
      · simp [ih _ _ (t := s) hs]

@[local simp] theorem full {α : Type} (xs : List (Int × α)) :
    unshuffles xs.length 0 xs = [(1, xs, [])] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [unshuffles, ih]

@[local simp] theorem rangeBound {n i : Nat} (h : i ∈ range1 n) : 1 ≤ i ∧ i ≤ n := by
  induction n with
  | zero => simp [range1] at h
  | succ n ih =>
    simp only [range1, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have := ih h
      omega
    · omega

theorem sumAppend (l r : List V.Carrier) :
    sumAb V (l ++ r) = V.add (sumAb V l) (sumAb V r) := by
  induction l with
  | nil => simp [sumAb, V.zero_add]
  | cons x l ih => simp [sumAb, ih, V.add_assoc]

theorem sumFlat {α : Type} (l : List α) (f : α → List V.Carrier) :
    sumAb V (l.flatMap f) = sumAb V (l.map (fun a => sumAb V (f a))) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [sumAppend, sumAb, ih]

theorem sumZero (l : List V.Carrier) (h : ∀ x ∈ l, x = V.zero) : sumAb V l = V.zero := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [sumAb, h x (by simp), V.zero_add, ih (fun y hy => h y (by simp [hy]))]

theorem onlyTop (b : OpFamily V) (c : Int) (xs : List (DegElem V)) (hn : 0 < xs.length) :
    proj1 V ((coderivWord V b xs).map (fun out => (c * out.1, out.2))) =
      OMA.S_mo_449833.zsmul V c (b xs.length xs) := by
  obtain ⟨n, hn'⟩ : ∃ n, xs.length = n + 1 := ⟨xs.length - 1, by omega⟩
  unfold proj1 coderivWord
  simp only [hn', range1, List.flatMap_append, List.map_append, sumAppend]
  refine (congrArg (fun k => V.add k _) (show _ = V.zero from ?_)).trans ?_
  · apply sumZero
    intro x hx
    simp only [List.map_map, List.map_flatMap, List.mem_flatMap, List.mem_map, Function.comp_apply] at hx
    obtain ⟨i, hi, t, ht, rfl⟩ := hx
    have hb := (rangeBound hi).2
    have hl := rightLen xs i (n + 1 - i) ht
    cases hr : t.2.2 with
    | nil => simp [hr] at hl; omega
    | cons y ys => rfl
  · have ht : unshuffles (n + 1) 0 xs = [(1, xs, [])] := hn' ▸ full xs
    simp [ht, sumAb, V.zero_add]

theorem bar (b : OpFamily V) (xs : List (DegElem V)) :
    proj1 V (coderiv V b (coderivWord V b xs)) = linfJacobi V b xs.length xs := by
  unfold proj1 coderiv
  rw [List.map_flatMap, sumFlat]
  change sumAb V ((coderivWord V b xs).map (fun term =>
    proj1 V ((coderivWord V b term.2).map (fun out => (term.1 * out.1, out.2))))) = _
  unfold coderivWord linfJacobi
  rw [List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro i hi
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_apply]
  erw [onlyTop _ _ _ (by simp), List.length_cons, rightLen _ _ _ ht]

theorem binomChoose (n k : Nat) : binom n k = n.choose k := by
  induction n generalizing k <;> cases k <;> simp_all [binom, Nat.choose_succ_succ]

theorem count (α : Type) (i j : Nat) (xs : List (Int × α)) (h : xs.length = i + j) :
    (unshuffles i j xs).length = binom (i + j) i := by
  induction xs generalizing i j with
  | nil =>
    have : i = 0 ∧ j = 0 := by simp at h; omega
    obtain ⟨rfl, rfl⟩ := this
    rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    cases i with
    | zero =>
      cases j <;> simp_all only [unshuffles, List.length_map, Nat.zero_add, Nat.add_zero]
      · omega
      · rw [ih 0 _ (by omega)]
        simp [binom]
    | succ i =>
      cases j with
      | zero =>
        simp [unshuffles, ih i 0 (by omega), binomChoose]
      | succ j =>
        simp only [unshuffles, List.length_map, List.length_append]
        rw [ih i (j + 1) (by omega), ih (i + 1) j (by omega)]
        rw [show i + 1 + (j + 1) = (i + (j + 1)) + 1 by omega, binom]
        congr 2 <;> omega

abbrev act (V : AbGrp) (k : Int) (x : V.Carrier) :=
  OMA.S_mo_449833.zsmul V (signPow k) x

@[local simp] theorem smulOne (x : V.Carrier) :
    OMA.S_mo_449833.zsmul V 1 x = x := V.zero_add x

theorem signAdd (a b : Int) : signPow (a + b) = signPow a * signPow b := by
  unfold signPow
  rw [Int.add_emod]
  split <;> split <;> split <;> simp_all <;> omega

@[local simp] theorem smulNegOne (x : V.Carrier) :
    OMA.S_mo_449833.zsmul V (-1) x = V.neg x := by
  change V.neg (V.add V.zero x) = V.neg x
  rw [V.zero_add]

theorem actAct (a b : Int) (x : V.Carrier) : act V a (act V b x) = act V (a + b) x := by
  unfold act
  rw [signAdd]
  unfold signPow
  split <;> split <;> simp [negneg]

abbrev out (b : OpFamily V) (k : Nat) (l : List (DegElem V)) : DegElem V :=
  (sumDeg l + 1, b k l)

theorem arityOne (b : OpFamily V) (x : DegElem V) :
    linfJacobi V b 1 [x] = b 1 [out b 1 [x]] := by
  simp [linfJacobi, range1, unshuffles, sumAb]

theorem actReduce (a b : Int) (x : V.Carrier) : act V (a + (b + b)) x = act V a x := by
  unfold act
  rw [signAdd, signAdd]
  unfold signPow
  split <;> split <;> rfl

theorem arityTwo (b : OpFamily V) (sym : IsSym2 V b) (x y : DegElem V) :
    linfJacobi V b 2 [x,y] =
      V.add (V.add (b 2 [out b 1 [x],y]) (act V x.1 (b 2 [x,out b 1 [y]])))
        (b 1 [out b 2 [x,y]]) := by
  have h := sym x (out b 1 [y])
  simp only [linfJacobi, range1, List.nil_append, List.cons_append,
    unshuffles, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, sumAb, smulOne, one_mul, sumDeg, add_zero]
  simp only [out, sumDeg, add_zero] at h
  rw [h]
  change V.add _ (V.add (act V (x.1 * y.1) (act V (x.1 * (y.1 + 1)) _)) _) = _
  rw [actAct, show x.1 * y.1 + x.1 * (y.1 + 1) = x.1 + (x.1 * y.1 + x.1 * y.1) by ring,
    actReduce, V.add_assoc]
  simp [out, sumDeg, unshuffles, sumAb]

theorem high (b : OpFamily V) (n : Nat) (xs : List (DegElem V))
    (h : ∀ i ∈ range1 n, ∀ t ∈ unshuffles i (n-i) xs,
      b (n-i+1) (out b i t.2.1 :: t.2.2) = V.zero) :
    linfJacobi V b n xs = V.zero := by
  unfold linfJacobi
  apply sumZero
  intro a ha
  obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  rw [h i hi t ht, smulZero]

theorem arityThreeRaw (b : OpFamily V) (x y z : DegElem V) :
    linfJacobi V b 3 [x,y,z] =
      V.add (b 3 [out b 1 [x],y,z])
      (V.add (act V (x.1*y.1) (b 3 [out b 1 [y],x,z]))
      (V.add (act V ((x.1+y.1)*z.1) (b 3 [out b 1 [z],x,y]))
      (V.add (b 2 [out b 2 [x,y],z])
      (V.add (act V (y.1*z.1) (b 2 [out b 2 [x,z],y]))
      (V.add (act V (x.1*(y.1+z.1)) (b 2 [out b 2 [y,z],x]))
        (b 1 [out b 3 [x,y,z]])))))) := by
  simp only [linfJacobi, range1, List.nil_append, List.cons_append,
    unshuffles, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, sumAb, smulOne, one_mul, sumDeg, add_zero]
  simp [out, sumDeg, unshuffles, sumAb, act, add_mul, signAdd,
    mul_comm (signPow (y.1 * z.1))]

theorem passAct (b : OpFamily V) (neg : IsNegLin2 V b) (a d : Int) (v : V.Carrier)
    (y : DegElem V) : b 2 [(d, act V a v), y] = act V a (b 2 [(d,v),y]) := by
  unfold act signPow
  split
  · simp
  · change b 2 [(d, V.neg (V.add V.zero v)), y] = V.neg (V.add V.zero (b 2 [(d,v),y]))
    simpa only [V.zero_add] using neg d v y

theorem flipInner (b : OpFamily V) (sym : IsSym2 V b) (neg : IsNegLin2 V b)
    (x y z : DegElem V) :
    act V (y.1*z.1) (b 2 [out b 2 [x,z],y]) =
    act V (z.1*(x.1+y.1)) (b 2 [out b 2 [z,x],y]) := by
  have h := sym z x
  simp only [out, sumDeg, add_zero]
  rw [h, show x.1 + z.1 = z.1 + x.1 by ring]
  rw [passAct _ neg, actAct, show y.1*z.1 + z.1*x.1 = z.1*(x.1+y.1) by ring]

theorem truncThree (b : OpFamily V) (sym : IsSym2 V b) (neg : IsNegLin2 V b)
    (zero : VanishesOnZero V b) (trunc : ∀ k, k ≥ 3 → ∀ l, b k l = V.zero)
    (x y z : DegElem V) : linfJacobi V b 3 [x,y,z] = jacobiator V b x y z := by
  rw [arityThreeRaw, flipInner _ sym neg]
  have hz : b 1 [out b 3 [x,y,z]] = V.zero :=
    zero _ _ ⟨sumDeg [x,y,z] + 1, by simp [out, trunc]⟩
  rw [hz]
  simp [trunc, act, V.zero_add, jacobiator, out, sumDeg]
  exact congrArg (V.add _) (V.add_comm _ _)

theorem homotopy (b : OpFamily V) (sym : IsSym2 V b) (neg : IsNegLin2 V b)
    (s3 : IsSym3 V b) (x y z : DegElem V) :
    linfJacobi V b 3 [x,y,z] =
      V.add
        (V.add (V.add (b 3 [out b 1 [x],y,z])
          (V.add (act V x.1 (b 3 [x,out b 1 [y],z]))
            (act V (x.1+y.1) (b 3 [x,y,out b 1 [z]]))))
          (jacobiator V b x y z))
        (b 1 [(x.1+y.1+z.1+1,b 3 [x,y,z])]) := by
  rw [arityThreeRaw, flipInner _ sym neg, s3.1 x (out b 1 [y]) z,
    s3.1 x (out b 1 [z]) y, s3.2 x y (out b 1 [z])]
  simp only [out, sumDeg, add_zero]
  have foldAct (a : Int) (v : V.Carrier) : OMA.S_mo_449833.zsmul V (signPow a) v = act V a v := rfl
  simp only [foldAct, actAct]
  rw [show x.1*y.1 + x.1*(y.1+1) = x.1+(x.1*y.1+x.1*y.1) by ring,
    show (x.1+y.1)*z.1 + (x.1*(z.1+1) + y.1*(z.1+1)) =
      (x.1+y.1) + ((x.1+y.1)*z.1 + (x.1+y.1)*z.1) by ring,
    actReduce, actReduce, ← add_assoc x.1 y.1 z.1]
  unfold jacobiator
  let : Std.Commutative V.add := ⟨V.add_comm⟩
  let : Std.Associative V.add := ⟨V.add_assoc⟩
  ac_rfl

def group : AbGrp where
  Carrier := Fin (2^3)
  zero := 0
  add := (· ^^^ ·)
  neg := id
  add_comm x y := Fin.ext (by simp [Fin.xor_val_of_two_pow (w := 3), Nat.xor_comm])
  add_assoc x y z := Fin.ext (by simp [Fin.xor_val_of_two_pow (w := 3), Nat.xor_assoc])
  zero_add x := Fin.ext (by simp [Fin.xor_val_of_two_pow (w := 3)])
  add_neg x := Fin.ext (by simp)

def core : Nat → List (Fin (2^3)) → Fin (2^3)
  | 1, w => if w = [1] then 3 else 0
  | 2, w => if w = [1,1] then 2 else if w = [1,2] ∨ w = [2,1] then 4 else 0
  | 3, w => if w = [3,1,1] ∨ w = [1,3,1] ∨ w = [1,1,3] then 4 else 0
  | _, _ => 0

def bracket : OpFamily group := fun k l => core k (l.map Prod.snd)

@[local simp] theorem groupAct (a : Int) (v : group.Carrier) : act group a v = v := by
  unfold act signPow
  split <;> exact group.zero_add v

theorem groupSym : IsSym2 group bracket := by
  intro x y
  change bracket 2 [y,x] = act group _ (bracket 2 [x,y])
  rw [groupAct]
  change core 2 [y.2,x.2] = core 2 [x.2,y.2]
  have h : ∀ x y : Fin (2^3), core 2 [y,x] = core 2 [x,y] := by decide +kernel
  exact h x.2 y.2

theorem groupSymThree : IsSym3 group bracket := by
  constructor
  · intro x y z
    change bracket 3 [y,x,z] = act group _ (bracket 3 [x,y,z])
    rw [groupAct]
    have h : ∀ x y z : Fin (2^3), core 3 [y,x,z] = core 3 [x,y,z] := by decide +kernel
    exact h x.2 y.2 z.2
  · intro x y z
    change bracket 3 [x,z,y] = act group _ (bracket 3 [x,y,z])
    rw [groupAct]
    have h : ∀ x y z : Fin (2^3), core 3 [x,z,y] = core 3 [x,y,z] := by decide +kernel
    exact h x.2 y.2 z.2

theorem groupHigh (i j : Nat) (l r : List (DegElem group)) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : 5 ≤ i+j) : bracket j (out bracket i l :: r) = group.zero := by
  change core j (core i (l.map Prod.snd) :: r.map Prod.snd) = 0
  have hbig (k : Nat) (hk : 4 ≤ k) (w : List (Fin (2^3))) : core k w = 0 := by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 4 := ⟨k-4, by omega⟩
    rfl
  by_cases hj' : 4 ≤ j
  · rw [hbig j hj']
  by_cases hi' : 4 ≤ i
  · rw [hbig i hi']
    interval_cases j <;> simp [core]
  interval_cases i <;> interval_cases j <;> simp [core] <;> split_ifs <;> simp_all

theorem groupNilSq (xs : List (DegElem group)) :
    proj1 group (coderiv group bracket (coderivWord group bracket xs)) = group.zero := by
  rw [bar]
  by_cases h : xs.length ≥ 4
  · apply high
    intro i hi t _
    have hb := rangeBound hi
    exact groupHigh _ _ _ _ hb.1 (by omega) (by omega)
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩⟩
  · rfl
  · rw [show [x].length = 1 by rfl, arityOne]
    have h : ∀ a : Fin (2^3), core 1 [core 1 [a]] = 0 := by decide +kernel
    exact h x.2
  · rw [show [x,y].length = 2 by rfl, arityTwo _ groupSym, groupAct]
    have h : ∀ a b : Fin (2^3),
        (core 2 [core 1 [a],b] ^^^ core 2 [a,core 1 [b]]) ^^^ core 1 [core 2 [a,b]] = 0 := by
      decide +kernel
    exact h x.2 y.2
  · rw [show [x,y,z].length = 3 by rfl, arityThreeRaw]
    simp only [groupAct]
    have h : ∀ a b c : Fin (2^3),
        core 3 [core 1 [a],b,c] ^^^ (core 3 [core 1 [b],a,c] ^^^ (core 3 [core 1 [c],a,b] ^^^
          (core 2 [core 2 [a,b],c] ^^^ (core 2 [core 2 [a,c],b] ^^^ (core 2 [core 2 [b,c],a] ^^^
            core 1 [core 3 [a,b,c]]))))) = 0 := by decide +kernel
    exact h x.2 y.2 z.2
  · simp at h

end OMA.P_mo_449833

open OMA.P_mo_449833

theorem OMA.solution : type_of% @OMA.S_mo_449833.main := by
  refine ⟨fun _ => bar, count, ?_, ?_, ?_⟩
  · intro V b sym neg zero trunc
    refine ⟨fun x => ?_, fun x y => ?_, truncThree b sym neg zero trunc, ?_⟩
    · simpa [out, sumDeg] using arityOne b x
    · simpa [out, sumDeg] using arityTwo b sym x y
    · intro n xs hn _
      apply high
      intro i hi t _
      have hb := rangeBound hi
      by_cases h : 3 ≤ n-i+1
      · exact trunc _ h _
      · have h' : 3 ≤ i := by omega
        apply zero
        exact ⟨sumDeg t.2.1 + 1, by simp [out, trunc _ h']⟩
  · intro V b sym neg s3 x y z
    simpa [out, sumDeg] using homotopy b sym neg s3 x y z
  · refine ⟨group, bracket, (0, (1 : Fin (2^3))), groupSym, fun _ _ _ => rfl, groupSymThree, groupNilSq, ?_⟩
    change (4 : Fin (2^3)) ≠ 0
    decide
