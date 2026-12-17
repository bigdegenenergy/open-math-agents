import OMAStatements.S_mo_251180
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_251180

namespace OMA.P_mo_251180

variable {K L : Type} (R : CommRingData K) (S : CommRingData L)

lemma mapSum (F : K → L) (hz : F R.zero = S.zero)
    (ha : ∀ a b, F (R.add a b) = S.add (F a) (F b)) {n : Nat} (f : Fin n → K) :
    F (finSum R f) = finSum S (fun i => F (f i)) := by
  induction n with
  | zero => exact hz
  | succ n ih => simp only [finSum, ha, ih]

lemma sumAdd {n : Nat} (f g : Fin n → K) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  induction n with
  | zero => simp [finSum, R.zero_add]
  | succ n ih =>
    have lc (a b c : K) : R.add a (R.add b c) = R.add b (R.add a c) := by
      rw [← R.add_assoc, R.add_comm a b, R.add_assoc]
    simp only [finSum, ih, R.add_assoc, R.add_comm, lc]

lemma mulZero (a : K) : R.mul a R.zero = R.zero := by rw [R.mul_comm, R.zero_mul]

lemma sumMul (a : K) {n : Nat} (f : Fin n → K) :
    R.mul a (finSum R f) = finSum R (fun i => R.mul a (f i)) :=
  mapSum R R (R.mul a) (mulZero R a) (R.left_distrib a) f

lemma sumZero {n : Nat} : finSum R (fun _ : Fin n => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [finSum, R.zero_add] using ih

lemma sumSwap {n m : Nat} (f : Fin n → Fin m → K) :
    finSum R (fun i => finSum R (f i)) = finSum R (fun j => finSum R (fun i => f i j)) := by
  induction n with
  | zero => simp only [finSum, sumZero]
  | succ n ih => simp only [finSum, sumAdd, ih]

lemma delta {n : Nat} (u : Fin n) (a : K) :
    finSum R (fun i => if u = i then a else R.zero) = a := by
  induction n with
  | zero => exact u.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun u => ?_) u
    · have h (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
      simp [finSum, h, sumZero, R.add_zero]
    · simp [finSum, Fin.succ_ne_zero, ih, R.zero_add]

lemma basisSum {n : Nat} (v : Fin n → K) (u : Fin n) :
    finSum R (fun i => R.mul (v i) (basisVec R i u)) = v u := by
  rw [← delta R u (v u)]
  congr 1
  funext i
  by_cases h : u = i <;> simp [basisVec, h, R.mul_one, mulZero]

lemma dotSum {n m : Nat} (v : Fin m → Fin n → K) (c : Fin n → K) :
    dot R (fun i => finSum R (fun j => v j i)) c = finSum R (fun j => dot R (v j) c) := by
  unfold dot
  calc
    _ = finSum R (fun i => finSum R (fun j => R.mul (c i) (v j i))) := by
      congr 1
      funext i
      rw [R.mul_comm, sumMul]
    _ = finSum R (fun j => finSum R (fun i => R.mul (c i) (v j i))) := sumSwap R _
    _ = _ := by
      congr 1
      funext j
      congr 1
      funext i
      exact R.mul_comm _ _

lemma dotScale {n : Nat} (a : K) (v c : Fin n → K) :
    dot R (fun i => R.mul a (v i)) c = R.mul a (dot R v c) := by
  simp only [dot, R.mul_assoc, sumMul]

lemma dotComm {n : Nat} (v c : Fin n → K) : dot R v c = dot R c v := by
  unfold dot
  congr 1
  funext i
  exact R.mul_comm _ _

lemma dotSub {n : Nat} (v w c : Fin n → K) (h : dot R (vecSub R v w) c = R.zero) :
    dot R v c = dot R w c := by
  have he (i : Fin n) : R.add (R.mul (vecSub R v w i) (c i)) (R.mul (w i) (c i)) =
      R.mul (v i) (c i) := by
    rw [R.mul_comm _ (c i), R.mul_comm (w i) (c i), ← R.left_distrib]
    simp [vecSub, R.add_assoc, R.add_left_neg, R.add_zero, R.mul_comm]
  have hh := sumAdd R (fun i => R.mul (vecSub R v w i) (c i)) (fun i => R.mul (w i) (c i))
  simp only [he] at hh
  change dot R v c = R.add (dot R (vecSub R v w) c) (dot R w c) at hh
  simpa only [h, R.zero_add] using hh

variable {N m : Nat} {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
variable (G : GroebnerNF R gens normal)

lemma general (c : Fin N → K) :
    InOrtho R gens c ↔ ∀ v, InSpan R gens v → dot R v c = R.zero := by
  constructor
  · rintro h v ⟨a, ha⟩
    rw [show v = _ from funext ha, dotSum]
    have hz (j : Fin m) : dot R (gens j) c = R.zero := h j
    simp only [dotScale, hz, mulZero, sumZero]
  · intro h j
    apply h
    refine ⟨fun i => basisVec R i j, fun u => ?_⟩
    simp only [fun i => R.mul_comm (basisVec R i j) (gens i u), basisSum]

lemma nfBasis (v : Fin N → K) (t : Fin N) : G.nf v t = dot R v (coPBW R G t) := by
  have hn : G.nf (fun _ => R.zero) t = R.zero := by
    simpa only [R.zero_mul] using G.nf_smul R.zero v t
  have hs {n : Nat} (f : Fin n → Fin N → K) :
      G.nf (fun i => finSum R (fun j => f j i)) t = finSum R (fun j => G.nf (f j) t) := by
    induction n with
    | zero => exact hn
    | succ n ih => simp only [finSum, G.nf_add, ih]
  calc
    _ = G.nf (fun u => finSum R (fun i => R.mul (v i) (basisVec R i u))) t :=
      congrArg (fun w => G.nf w t) (funext fun u => (basisSum R v u).symm)
    _ = _ := by simp only [hs, G.nf_smul, dot, coPBW]

lemma expandDot (a : Fin N → K) (u : Fin N) : coPBWExpand R G a u = dot R (G.nf (basisVec R u)) a := by
  unfold coPBWExpand dot coPBW
  congr 1
  funext t
  cases ht : normal t
  · simp [ht, G.nf_supp _ _ ht, R.zero_mul]
  · simp [ht, R.mul_comm]

lemma expandNormal (a : Fin N → K) (u : Fin N) (hu : normal u = true) :
    coPBWExpand R G a u = a u := by
  rw [expandDot, dot]
  simp only [G.nf_normal u _ hu, basisVec]
  trans finSum R (fun i => if u = i then a u else R.zero)
  · congr 1
    funext i
    by_cases h : u = i
    · subst i
      simp [R.one_mul]
    · simp [h, Ne.symm h, R.zero_mul]
  · exact delta R u _

lemma allGeneral :
    (∀ c, InOrtho R gens c ↔ ∀ v, InSpan R gens v → dot R v c = R.zero) ∧
    (∀ t, normal t = true → InOrtho R gens (coPBW R G t)) ∧
    (∀ t s, normal t = true → normal s = true → coPBW R G t s = if s = t then R.one else R.zero) ∧
    (∀ c, InOrtho R gens c → ∀ u, c u = coPBWExpand R G c u) ∧
    (∀ a, (∀ i, normal i = false → a i = R.zero) → (∀ u, coPBWExpand R G a u = R.zero) →
      ∀ t, normal t = true → a t = R.zero) ∧
    (∀ a, (∀ i, normal i = false → a i = R.zero) → InOrtho R gens (coPBWExpand R G a) ∧
      ∀ i, (if normal i then coPBWExpand R G a i else R.zero) = a i) := by
  have mem (t : Fin N) : InOrtho R gens (coPBW R G t) := fun j =>
    (nfBasis R G (gens j) t).symm.trans (G.nf_gen_zero j t)
  refine ⟨general R, fun t _ => mem t, ?_, ?_, ?_, ?_⟩
  · intro t s _ h
    unfold coPBW
    rw [G.nf_normal s t h]
    simp only [basisVec, eq_comm]
  · intro c hc u
    rw [expandDot, ← dotSub R _ _ _ ((general R c).mp hc _ (G.nf_sub_inSpan (basisVec R u))), dot]
    rw [← basisSum R c u]
    congr 1
    funext i
    rw [R.mul_comm (c i)]
    by_cases h : i = u
    · subst i
      rfl
    · simp [basisVec, h, Ne.symm h]
  · intro a _ h t ht
    simpa only [expandNormal R G a t ht] using h t
  · intro a ha
    constructor
    · intro j
      have he (u : Fin N) : coPBWExpand R G a u =
          finSum R (fun t => R.mul (a t) (coPBW R G t u)) := by
        unfold coPBWExpand coPBW
        congr 1
        funext t
        cases ht : normal t
        · simp [ht, ha t ht, R.zero_mul]
        · simp [ht]
      change dot R (gens j) (coPBWExpand R G a) = R.zero
      rw [dotComm, funext he, dotSum]
      have hz (t : Fin N) : dot R (gens j) (coPBW R G t) = R.zero := mem t j
      simp only [dotScale, fun t => dotComm R (coPBW R G t) (gens j), hz, mulZero, sumZero]
    · intro i
      cases hi : normal i
      · simp [hi, ha i hi]
      · simp [hi, expandNormal R G a i hi]

def assNF (v : Fin 5 → Int) (i : Fin 5) : Int :=
  if i = 0 then v 0 + v 1 + v 2 + v 3 + v 4 else 0

def monNF (v : Fin 5 → Int) (i : Fin 5) : Int := if i = 4 then v i else 0

def assCoeff (v : Fin 5 → Int) (j : Fin 5) : Int :=
  if j.val = 0 then 0 else if j.val = 1 then v 1 else
  if j.val = 2 then v 1 + v 2 else if j.val = 3 then v 1 + v 2 + v 3
  else v 1 + v 2 + v 3 + v 4

lemma pentagonEntry (j i : Fin 5) :
    pentagonGens j i = if i.val = j.val then 1 else if i.val = (j.val + 1) % 5 then -1 else 0 := by
  fin_cases j <;> fin_cases i <;> decide

lemma monEntry (j : Fin 4) (i : Fin 5) : monGens j i = if i.val = j.val then 1 else 0 := by
  fin_cases j <;> fin_cases i <;> decide

lemma intDot (v c : Fin 5 → Int) :
    dot intRing v c = v 0 * c 0 + (v 1 * c 1 + (v 2 * c 2 + (v 3 * c 3 + v 4 * c 4))) := by
  change v 0 * c 0 + (v 1 * c 1 + (v 2 * c 2 + (v 3 * c 3 + (v 4 * c 4 + 0)))) = _
  rw [Int.add_zero]

lemma assPair (c : Fin 5 → Int) (j : Fin 5) :
    dot intRing (pentagonGens j) c = c j - c (j + 1) := by
  fin_cases j <;> norm_num [intDot, pentagonEntry] <;> try rfl
  change -c 0 + c 4 = c 4 - c 0
  ring

lemma monPair (c : Fin 5 → Int) (j : Fin 4) :
    dot intRing (monGens j) c = c ⟨j.val, by omega⟩ := by
  fin_cases j <;> norm_num [intDot, monEntry] <;> rfl

def assG : GroebnerNF intRing pentagonGens assNormal where
  nf := assNF
  nf_add := by
    intro u v i
    unfold assNF
    split <;> simp [intRing] <;> ring
  nf_smul := by
    intro a v i
    unfold assNF
    split <;> simp [intRing] <;> ring
  nf_supp := by
    intro v i h
    by_cases hi : i = 0
    · subst i
      contradiction
    · simp [assNF, hi, intRing]
  nf_normal := by
    intro t i ht
    fin_cases t <;> fin_cases i <;> first | contradiction | decide
  nf_sub_inSpan := by
    intro v
    refine ⟨assCoeff v, fun i => ?_⟩
    fin_cases i <;> norm_num [vecSub, assNF, assCoeff, intRing, finSum, Fin.succ, pentagonEntry, Fin.ext_iff]
    all_goals simp only [show Int.neg = (fun x : Int => -x) from rfl, neg_zero, add_zero]
    all_goals try ring_nf
    all_goals apply congrArg v
    all_goals decide
  nf_gen_zero := by
    intro j i
    fin_cases j <;> fin_cases i <;> decide

def monG : GroebnerNF intRing monGens monNormal where
  nf := monNF
  nf_add := by
    intro u v i
    unfold monNF
    split <;> simp [intRing]
  nf_smul := by
    intro a v i
    unfold monNF
    split <;> simp [intRing]
  nf_supp := by
    intro v i h
    by_cases hi : i = 4
    · subst i
      contradiction
    · simp [monNF, hi, intRing]
  nf_normal := by
    intro t i ht
    fin_cases t <;> fin_cases i <;> first | contradiction | decide
  nf_sub_inSpan := by
    intro v
    refine ⟨fun j => v ⟨j.val, by omega⟩, fun i => ?_⟩
    fin_cases i <;> norm_num [vecSub, monNF, intRing, finSum, Fin.succ, monEntry, Fin.ext_iff] <;>
      simp only [show Int.neg = (fun x : Int => -x) from rfl, neg_zero, add_neg_cancel]
  nf_gen_zero := by
    intro j i
    fin_cases j <;> fin_cases i <;> decide

lemma assOrtho (c : Fin 5 → Int) :
    InOrtho intRing pentagonGens c ↔ ∀ i : Fin 5, c i = c 0 := by
  constructor
  · intro h i
    have h0 : c 0 - c 1 = 0 := (assPair c 0).symm.trans (h 0)
    have h1 : c 1 - c 2 = 0 := (assPair c 1).symm.trans (h 1)
    have h2 : c 2 - c 3 = 0 := (assPair c 2).symm.trans (h 2)
    have h3 : c 3 - c 4 = 0 := (assPair c 3).symm.trans (h 3)
    fin_cases i
    · rfl
    · change c 1 = c 0
      omega
    · change c 2 = c 0
      omega
    · change c 3 = c 0
      omega
    · change c 4 = c 0
      omega
  · intro h j
    rw [assPair, h j, h (j + 1)]
    exact Int.sub_self _

lemma monOrtho (c : Fin 5 → Int) :
    InOrtho intRing monGens c ↔ ∀ i : Fin 5, i ≠ 4 → c i = 0 := by
  constructor
  · intro h i hi
    have hj : i.val < 4 := by
      have hn : i.val ≠ 4 := fun he => hi (Fin.ext he)
      omega
    exact (monPair c ⟨i.val, hj⟩).symm.trans (h ⟨i.val, hj⟩)
  · intro h j
    rw [monPair]
    apply h
    intro he
    have hv := congrArg Fin.val he
    have hj := j.isLt
    change j.val = 4 at hv
    omega

end OMA.P_mo_251180

open OMA.P_mo_251180

theorem OMA.solution : type_of% @OMA.S_mo_251180.main := by
  refine ⟨?_, ⟨assG, ?_, assOrtho⟩, ⟨monG, ?_, monOrtho⟩⟩
  · intro K R N m gens normal G
    exact allGeneral R G
  · intro u
    fin_cases u <;> decide
  · intro u
    fin_cases u <;> decide
