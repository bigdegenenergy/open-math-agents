import OMAStatements.S_mo_492612
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic

open OMA.S_mo_492612

namespace OMA.P_mo_492612

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def t (D : CartanDatum ι) (n : ℕ) := ((-1 : ℤ) ^ n) • nakayama D

theorem cn (D : CartanDatum ι) : D.C * nakayama D = D.C.transpose := by
  simp [nakayama, ← mul_assoc, D.mul_inv]

theorem normal (D : CartanDatum ι) (n l : ℕ) (σ : Equiv.Perm ι) :
    IsNHomogeneous D n l σ ↔ t D n ^ l * nakayama D = permMatrix σ := by
  have h : tauN n D * D.C = D.C * t D n := by
    rw [tauN, t, smul_mul_assoc, mul_smul_comm, cn, mul_assoc, D.inv_mul, mul_one]
  have hp : tauN n D ^ l * D.C = D.C * t D n ^ l := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc]
  unfold IsNHomogeneous
  rw [← cn D, ← mul_assoc, hp, mul_assoc]
  constructor
  · intro he
    simpa only [← mul_assoc, D.inv_mul, one_mul] using congrArg (D.Cinv * ·) he
  · exact congrArg (D.C * ·)

theorem twisted (D : CartanDatum ι) (n l : ℕ) (σ : Equiv.Perm ι) :
    IsNHomogeneous D n l σ ↔ IsTwistedFracCY D n l σ := by
  rw [normal, t, smul_pow, smul_mul_assoc, ← pow_mul, ← pow_succ]
  unfold IsTwistedFracCY
  have h : ((-1 : ℤ) ^ (n * l)) * (-1 : ℤ) ^ (n * l) = 1 := by
    rw [← mul_pow]
    simp
  constructor <;> intro he <;>
    simpa only [smul_smul, h, one_smul] using congrArg (((-1 : ℤ) ^ (n * l)) • ·) he

open scoped Kronecker

theorem kronMul (A C : Matrix ι ι ℤ) (B D : Matrix κ κ ℤ) :
    kron A B * kron C D = kron (A * C) (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

theorem kronOne : kron (1 : Matrix ι ι ℤ) (1 : Matrix κ κ ℤ) = 1 :=
  Matrix.one_kronecker_one

def tensor (D : CartanDatum ι) (E : CartanDatum κ) : CartanDatum (ι × κ) :=
  ⟨kron D.C E.C, kron D.Cinv E.Cinv,
    by rw [kronMul, D.mul_inv, E.mul_inv, kronOne],
    by rw [kronMul, D.inv_mul, E.inv_mul, kronOne]⟩

theorem tensorN (D : CartanDatum ι) (E : CartanDatum κ) :
    nakayama (tensor D E) = kron (nakayama D) (nakayama E) :=
  kronMul D.Cinv D.C.transpose E.Cinv E.C.transpose

theorem tensorH (D : CartanDatum ι) (E : CartanDatum κ) (n m l : ℕ)
    (σ : Equiv.Perm ι) (ρ : Equiv.Perm κ)
    (h : IsNHomogeneous D n l σ) (g : IsNHomogeneous E m l ρ) :
    IsNHomogeneous (tensor D E) (n + m) l (Equiv.prodCongr σ ρ) := by
  have ht : t (tensor D E) (n + m) = kron (t D n) (t E m) := by
    unfold t
    rw [tensorN, pow_add]
    change _ = (((-1 : ℤ) ^ n • nakayama D) ⊗ₖ ((-1 : ℤ) ^ m • nakayama E))
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    rfl
  have hp : t (tensor D E) (n + m) ^ l = kron (t D n ^ l) (t E m ^ l) := by
    clear h g
    induction l with
    | zero => simp only [pow_zero, kronOne]
    | succ l ih => rw [pow_succ, ih, ht, kronMul, ← pow_succ, ← pow_succ]
  rw [normal] at h g ⊢
  rw [hp, tensorN, kronMul, h, g]
  ext i j
  by_cases hi : i.1 = σ j.1 <;> by_cases hj : i.2 = ρ j.2 <;>
    simp [kron, permMatrix, Prod.ext_iff, hi, hj]

theorem matEq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ ij : Fin n × Fin n, A ij.1 ij.2 = B ij.1 ij.2) : A = B :=
  Matrix.ext fun i j => h (i, j)

theorem noProj {n : ℕ} (D : CartanDatum (Fin n))
    (h : ∀ jk : Fin n × Fin n, ∃ i, D.C.transpose i jk.1 ≠ D.C i jk.2) : IsNoProjInj D := by
  intro j k e
  obtain ⟨i, hi⟩ := h (j, k)
  exact hi (congrFun e i)

set_option maxHeartbeats 1000000 in
def a3 : CartanDatum (Fin 3) :=
  ⟨cartanA3Alt, !![1,0,0; -1,1,-1; 0,0,1],
    matEq (by decide +kernel), matEq (by decide +kernel)⟩

set_option maxHeartbeats 1000000 in
def a5 : CartanDatum (Fin 5) :=
  ⟨cartanA5Sym, !![1,0,0,0,0; -1,1,0,0,0; 0,-1,1,-1,0; 0,0,0,1,-1; 0,0,0,0,1],
    matEq (by decide +kernel), matEq (by decide +kernel)⟩

set_option maxHeartbeats 1000000 in
def d4 : CartanDatum (Fin 4) :=
  ⟨cartanD4Star, !![1,0,0,0; 0,1,0,0; 0,0,1,0; -1,-1,-1,1],
    matEq (by decide +kernel), matEq (by decide +kernel)⟩

set_option maxHeartbeats 1000000 in
def can : CartanDatum (Fin 6) :=
  ⟨cartanCan2222, !![1,0,0,0,0,0; -1,1,0,0,0,0; -1,0,1,0,0,0;
    -1,0,0,1,0,0; -1,0,0,0,1,0; 2,-1,-1,-1,-1,1],
    matEq (by decide +kernel), matEq (by decide +kernel)⟩

def a2 : CartanDatum (Fin 2) :=
  ⟨cartanA2, !![1,0; -1,1], matEq (by decide +kernel), matEq (by decide +kernel)⟩

def a3lin : CartanDatum (Fin 3) :=
  ⟨cartanA3Lin, !![1,0,0; -1,1,0; 0,-1,1], matEq (by decide +kernel), matEq (by decide +kernel)⟩

def a4 : CartanDatum (Fin 4) :=
  ⟨cartanA4Alt, !![1,0,0,0; -1,1,-1,0; 0,0,1,0; 0,0,-1,1],
    matEq (by decide +kernel), matEq (by decide +kernel)⟩

set_option maxHeartbeats 3000000 in
theorem a3h : IsNHomogeneous a3 1 1 Fin.revPerm := (normal ..).2 (matEq (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem d4h : IsNHomogeneous d4 1 2 (Equiv.refl _) := (normal ..).2 (matEq (by decide +kernel))

theorem existTensor (D : CartanDatum ι) (l : ℕ) (σ : Equiv.Perm ι) (h : IsNHomogeneous D 1 l σ) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
        (E : CartanDatum α) (ρ : Equiv.Perm α),
        Fintype.card α = Fintype.card ι ^ n ∧ IsNHomogeneous E n l ρ ∧
        (σ = Equiv.refl ι → ρ = Equiv.refl α) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨ι, inferInstance, inferInstance, D, σ, by rw [pow_one], h, id⟩
    · obtain ⟨α, f, d, E, ρ, hc, hh, he⟩ := ih (by omega)
      refine ⟨α × ι, inferInstance, inferInstance, tensor E D, Equiv.prodCongr ρ σ,
        ?_, tensorH E D n 1 l ρ σ hh h, ?_⟩
      · rw [Fintype.card_prod, hc, pow_succ]
      · intro e
        rw [he e, e]
        exact Equiv.ext fun _ => rfl

theorem impossible {n p : ℕ} (D : CartanDatum (Fin (n + 1))) (hp : 0 < p)
    (h : t D 1 ^ p = 1)
    (hr : ∀ r : Fin p, (∑ j, (t D 1 ^ r.val * nakayama D) 0 j) ≠ 1)
    (l : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : ¬ IsNHomogeneous D 1 l σ := by
  rw [normal, pow_eq_pow_mod l h]
  intro he
  apply hr ⟨l % p, Nat.mod_lt _ hp⟩
  change (∑ j, (t D 1 ^ (l % p) * nakayama D) 0 j) = 1
  rw [he]
  have hcol (j : Fin (n + 1)) : (0 : Fin (n + 1)) = σ j ↔ σ.symm 0 = j := by
    constructor
    · intro e
      simpa using congrArg σ.symm e
    · intro e
      simpa using congrArg σ e
  simp [permMatrix, hcol]

end OMA.P_mo_492612

open OMA.P_mo_492612

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_492612.main := by
  refine ⟨fun _ _ _ D n l σ => ⟨cn D, twisted D n l σ⟩, ?_, ?_, ?_, ?_⟩
  · intro ι κ _ _ _ _ D E
    exact ⟨tensor D E, rfl, rfl, tensorN D E, tensorH D E⟩
  · intro n hn
    obtain ⟨ι, f, d, D, σ, hc, hh, _⟩ := existTensor a3 1 Fin.revPerm a3h n hn
    obtain ⟨κ, f', d', E, ρ, hc', hh', he⟩ := existTensor d4 2 (Equiv.refl _) d4h n hn
    exact ⟨⟨ι, f, d, D, σ, hc, hh⟩, ⟨κ, f', d', E, hc', he rfl ▸ hh'⟩⟩
  · exact ⟨⟨a3, Fin.revPerm, rfl, a3h, noProj a3 (by decide +kernel)⟩,
      ⟨a5, Fin.revPerm, rfl, (normal ..).2 (matEq (by decide +kernel)), noProj a5 (by decide +kernel)⟩,
      ⟨d4, rfl, d4h, noProj d4 (by decide +kernel)⟩,
      ⟨can, rfl, (normal ..).2 (matEq (by decide +kernel)), noProj can (by decide +kernel)⟩⟩
  · exact ⟨⟨a2, rfl, impossible a2 (p := 3) (by decide) (matEq (by decide +kernel)) (by decide +kernel)⟩,
      ⟨a3lin, rfl, impossible a3lin (p := 4) (by decide) (matEq (by decide +kernel)) (by decide +kernel)⟩,
      ⟨a4, rfl, impossible a4 (p := 5) (by decide) (matEq (by decide +kernel)) (by decide +kernel)⟩⟩
