import OMAStatements.S_mo_284298
import Mathlib

open OMA.S_mo_284298

namespace OMA.P_mo_284298

variable (K : OMA.S_mo_284298.Field)

@[simp] theorem addZero (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

@[simp] theorem mulZero (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.mul a K.zero = K.add (K.mul a K.zero) (K.mul a K.zero) := by
    have hh := K.left_distrib a K.zero K.zero
    rwa [K.zero_add] at hh
  have h' := congrArg (K.add (K.neg (K.mul a K.zero))) h
  rw [← K.add_assoc, K.add_comm (K.neg _) (K.mul a K.zero), K.add_neg,
    K.zero_add] at h'
  exact h'.symm

@[simp] theorem zeroMul (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mulZero]

@[simp] theorem mulOne (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

abbrev R0 : Q4Rep K :=
  ⟨![0,0,1,0], fun _ j => j.elim0, fun _ j => j.elim0,
    fun i _ => i.elim0, fun i _ => i.elim0⟩

abbrev R1 : Q4Rep K :=
  ⟨![0,1,0,1], fun i _ => i.elim0, fun i _ => i.elim0,
    fun _ _ => K.one, fun _ j => j.elim0⟩

abbrev R2 : Q4Rep K :=
  ⟨![1,0,1,0], fun _ _ => K.one, fun _ j => j.elim0,
    fun i _ => i.elim0, fun i _ => i.elim0⟩

abbrev R3 : Q4Rep K :=
  ⟨![0,2,1,1], fun _ j => j.elim0, fun _ => ![K.zero,K.one],
    fun _ => ![K.one,K.zero], fun _ _ => K.one⟩

def maps {X Y : Q4Rep K} (a : Mat K (Y.dim 0) (X.dim 0))
    (b : Mat K (Y.dim 1) (X.dim 1)) (c : Mat K (Y.dim 2) (X.dim 2))
    (d : Mat K (Y.dim 3) (X.dim 3)) : (v : Fin 4) → Mat K (Y.dim v) (X.dim v)
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b
  | ⟨2,_⟩ => c
  | ⟨3,_⟩ => d

def pι0 : RepHom K (projRep K 3) (projRep K 2) := by
  refine ⟨maps K (X := (projRep K 3)) (Y := (projRep K 2)) (fun i _ => i.elim0) (fun i _ => i.elim0) (fun _ j => j.elim0) (fun _ _ => K.one), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def pπ0 : RepHom K (projRep K 2) (R0 K) := by
  refine ⟨maps K (X := (projRep K 2)) (Y := (R0 K)) (fun i _ => i.elim0) (fun i _ => i.elim0) (fun _ _ => K.one) (fun i _ => i.elim0), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def ij0 : RepHom K (R1 K) (injRep K 3) := by
  refine ⟨maps K (X := (R1 K)) (Y := (injRep K 3)) (fun _ j => j.elim0) ![(fun _ => K.one),(fun _ => K.zero)] (fun _ j => j.elim0) (fun _ _ => K.one), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def iν0 : RepHom K (injRep K 3) (injRep K 2) := by
  refine ⟨maps K (X := (injRep K 3)) (Y := (injRep K 2)) (fun _ _ => K.one) (fun _ => ![K.zero,K.one]) (fun _ _ => K.one) (fun i _ => i.elim0), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def pι1 : RepHom K (projRep K 2) (projRep K 1) := by
  refine ⟨maps K (X := (projRep K 2)) (Y := (projRep K 1)) (fun i _ => i.elim0) (fun _ j => j.elim0) (fun _ _ => K.one) ![(fun _ => K.zero),(fun _ => K.one)], ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def pπ1 : RepHom K (projRep K 1) (R1 K) := by
  refine ⟨maps K (X := (projRep K 1)) (Y := (R1 K)) (fun i _ => i.elim0) (fun _ _ => K.one) (fun i _ => i.elim0) (fun _ => ![K.one,K.zero]), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def ij1 : RepHom K (R2 K) (injRep K 2) := by
  refine ⟨maps K (X := (R2 K)) (Y := (injRep K 2)) (fun _ _ => K.one) (fun _ j => j.elim0) (fun _ _ => K.one) (fun i _ => i.elim0), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def iν1 : RepHom K (injRep K 2) (injRep K 1) := by
  refine ⟨maps K (X := (injRep K 2)) (Y := (injRep K 1)) (fun i _ => i.elim0) (fun _ _ => K.one) (fun i _ => i.elim0) (fun i _ => i.elim0), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def pι2 : RepHom K (projRep K 3) (projRep K 0) := by
  refine ⟨maps K (X := (projRep K 3)) (Y := (projRep K 0)) (fun _ j => j.elim0) (fun i _ => i.elim0) (fun _ j => j.elim0) (fun _ _ => K.one), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def pπ2 : RepHom K (projRep K 0) (R2 K) := by
  refine ⟨maps K (X := (projRep K 0)) (Y := (R2 K)) (fun _ _ => K.one) (fun i _ => i.elim0) (fun _ _ => K.one) (fun i _ => i.elim0), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def ij2 : RepHom K (R3 K) (injRep K 3) := by
  refine ⟨maps K (X := (R3 K)) (Y := (injRep K 3)) (fun _ j => j.elim0) ![![K.one,K.zero],![K.zero,K.one]] (fun _ _ => K.one) (fun _ _ => K.one), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def iν2 : RepHom K (injRep K 3) (injRep K 0) := by
  refine ⟨maps K (X := (injRep K 3)) (Y := (injRep K 0)) (fun _ _ => K.one) (fun i _ => i.elim0) (fun i _ => i.elim0) (fun i _ => i.elim0), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

def h02 : RepHom K (R0 K) (R2 K) := by
  refine ⟨maps K (X := (R0 K)) (Y := (R2 K)) (fun _ j => j.elim0) (fun i _ => i.elim0) (fun _ _ => K.one) (fun i _ => i.elim0), ?_, ?_, ?_, ?_⟩
  all_goals funext i j; fin_cases i <;> fin_cases j <;> simp [maps, R0, R1, R2, R3, projRep, injRep, matMul, sumFin, K.one_mul, K.zero_add]

theorem ar0 : IsARTranslate K (R0 K) (R1 K) := by
  letI : Nonempty K.Carrier := ⟨K.zero⟩
  refine ⟨3, 2, pι0 K, pπ0 K, ij0 K, iν0 K, ?_, ?_⟩
  all_goals
    intro v
    fin_cases v <;>
      simp [pι0, pπ0, ij0, iν0, maps, R0, R1, R2, R3, projRep, injRep, matVec, sumFin, K.one_mul, K.zero_add,
        funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
        Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi] <;> try grind

theorem ar1 : IsARTranslate K (R1 K) (R2 K) := by
  letI : Nonempty K.Carrier := ⟨K.zero⟩
  refine ⟨2, 1, pι1 K, pπ1 K, ij1 K, iν1 K, ?_, ?_⟩
  all_goals
    intro v
    fin_cases v <;>
      simp [pι1, pπ1, ij1, iν1, maps, R0, R1, R2, R3, projRep, injRep, matVec, sumFin, K.one_mul, K.zero_add,
        funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
        Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi] <;> try grind

theorem ar2 : IsARTranslate K (R2 K) (R3 K) := by
  letI : Nonempty K.Carrier := ⟨K.zero⟩
  refine ⟨3, 0, pι2 K, pπ2 K, ij2 K, iν2 K, ?_, ?_⟩
  all_goals
    intro v
    fin_cases v <;>
      simp [pι2, pπ2, ij2, iν2, maps, R0, R1, R2, R3, projRep, injRep, matVec, sumFin, K.one_mul, K.zero_add,
        funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
        Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi] <;> try grind

theorem brick0 : IsBrick K (R0 K) := by
  refine ⟨⟨2, Nat.zero_lt_succ 0⟩, fun h => ⟨h.map 2 (0 : Fin 1) (0 : Fin 1), ?_⟩⟩
  intro v i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp

theorem bricks : IsBrick K (R1 K) ∧ IsBrick K (R2 K) ∧ IsBrick K (R3 K) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨1, Nat.zero_lt_succ 0⟩, fun h => ⟨h.map 1 (0 : Fin 1) (0 : Fin 1), ?_⟩⟩
    have hc := congrFun (congrFun h.comm13 (0 : Fin 1)) (0 : Fin 1)
    simp [R1, matMul, sumFin, K.one_mul, K.zero_add] at hc
    intro v i j
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [hc]
  · refine ⟨⟨0, Nat.zero_lt_succ 0⟩, fun h => ⟨h.map 0 (0 : Fin 1) (0 : Fin 1), ?_⟩⟩
    have hc := congrFun (congrFun h.comm02 (0 : Fin 1)) (0 : Fin 1)
    simp [R2, matMul, sumFin, K.one_mul, K.zero_add] at hc
    intro v i j
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [hc]
  · refine ⟨⟨2, Nat.zero_lt_succ 0⟩, fun h => ⟨h.map 2 (0 : Fin 1) (0 : Fin 1), ?_⟩⟩
    have ha0 := congrFun (congrFun h.comm12 (0 : Fin 1)) (0 : Fin 2)
    have ha1 := congrFun (congrFun h.comm12 (0 : Fin 1)) (1 : Fin 2)
    have hb0 := congrFun (congrFun h.comm13 (0 : Fin 1)) (0 : Fin 2)
    have hb1 := congrFun (congrFun h.comm13 (0 : Fin 1)) (1 : Fin 2)
    have hc := congrFun (congrFun h.comm23 (0 : Fin 1)) (0 : Fin 1)
    simp [R3, matMul, sumFin, K.one_mul, K.zero_add] at ha0 ha1 hb0 hb1 hc
    intro v i j
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp_all <;> try grind

theorem no01 : ¬ HasNonzeroHom K (R0 K) (R1 K) := by
  rintro ⟨h, v, i, j, _⟩
  fin_cases v <;> first | exact i.elim0 | exact j.elim0

theorem no03 : ¬ HasNonzeroHom K (R0 K) (R3 K) := by
  rintro ⟨h, v, i, j, hn⟩
  fin_cases v <;> first | exact j.elim0 | skip
  fin_cases i
  fin_cases j
  apply hn
  simpa [R0, R3, matMul, sumFin, K.one_mul, K.zero_add] using congrFun (congrFun h.comm23 (0 : Fin 1)) (0 : Fin 1)

def base : Fin 4 → Int := ![0,0,1,0]

theorem dim0 : dimVec (R0 K) = base := by
  funext v
  fin_cases v <;> rfl

def Fwd (x : Fin 4 → Int) : Prop :=
  0 ≤ x 0 ∧ 0 ≤ x 3 ∧ x 3 ≤ x 1 ∧ x 3 < x 2 ∧ x 2 < x 0 + x 1

def Back (x : Fin 4 → Int) : Prop :=
  0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ x 2 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ 0 < x 3

theorem fwdStep (x : Fin 4 → Int) (h : Fwd x) : Fwd (coxeterMap x) := by
  unfold Fwd at *
  simp only [coxeterMap, Fin.isValue]
  omega

theorem backStep (x : Fin 4 → Int) (h : Back x) : Back (coxeterInv x) := by
  unfold Back at *
  simp only [coxeterInv, Fin.isValue]
  omega

theorem fwd (m : Nat) : Fwd (iterMap coxeterMap (m + 4) base) := by
  induction m with
  | zero => unfold Fwd; decide
  | succ m ih => exact fwdStep _ ih

theorem back (m : Nat) : Back (iterMap coxeterInv (m + 1) base) := by
  induction m with
  | zero => unfold Back; decide
  | succ m ih => exact backStep _ ih

theorem fwdPos (m : Nat) :
    let x := iterMap coxeterMap m base
    (∀ v, 0 ≤ x v) ∧ 0 < x 0 + x 1 + x 2 + x 3 := by
  rcases m with _ | _ | _ | _ | m
  all_goals try decide
  let x := iterMap coxeterMap (m + 4) base
  change (∀ v, 0 ≤ x v) ∧ 0 < x 0 + x 1 + x 2 + x 3
  have h : Fwd x := fwd m
  unfold Fwd at h
  exact ⟨fun v => by fin_cases v <;> simp only [id_eq, Fin.reduceFinMk] <;> omega, by omega⟩

theorem backPos (m : Nat) :
    let x := iterMap coxeterInv m base
    (∀ v, 0 ≤ x v) ∧ 0 < x 0 + x 1 + x 2 + x 3 := by
  cases m with
  | zero => decide
  | succ m =>
    have h := back m
    unfold Back at h
    exact ⟨fun v => by fin_cases v <;> simp only [id_eq, Fin.reduceFinMk] <;> omega, by omega⟩

end OMA.P_mo_284298

open OMA.P_mo_284298

theorem OMA.solution : type_of% @OMA.S_mo_284298.main := by
  refine ⟨⟨![1,2,2,2], by decide⟩, ?_, ?_, ?_⟩
  · intro x
    constructor <;> funext v <;> fin_cases v <;> simp [coxeterMap, coxeterInv] <;> ring
  · intro x y
    simp [eulerForm, wildQ4Arrows, coxeterMap]
    ring
  · intro K
    obtain ⟨b1, b2, b3⟩ := bricks K
    refine ⟨R0 K, R1 K, R2 K, R3 K, by rfl, brick0 K, by rfl, ?_,
      ar0 K, ar1 K, ar2 K, b1, b2, b3, ?_, ?_, ?_, no01 K,
      ⟨h02 K, 2, (0 : Fin 1), (0 : Fin 1), Ne.symm K.zero_ne_one⟩, by rfl, no03 K, ?_⟩
    · intro m
      rw [dim0]
      exact ⟨(fwdPos m).1, (backPos m).1, (fwdPos m).2, (backPos m).2⟩
    · funext v; fin_cases v <;> rfl
    · funext v; fin_cases v <;> rfl
    · funext v; fin_cases v <;> rfl
    · intro m hm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_comm, dim0]
      have h := (fwd n).2.2.2.1
      simpa [eulerForm, wildQ4Arrows, base, sub_pos] using h
