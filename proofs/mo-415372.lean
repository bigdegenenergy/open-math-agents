import OMAStatements.S_mo_415372
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic

open OMA.S_mo_415372 Matrix
open scoped BigOperators

namespace OMA.P_mo_415372

instance (K : CharNeTwoField) : Field K.Carrier := by
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Inv K.Carrier := ⟨fun a => @ite _ (a = K.zero) (K.decEq a K.zero) K.zero (K.inv a)⟩
  refine Field.ofMinimalAxioms _ K.add_assoc K.zero_add (fun a => ?_) K.mul_assoc
    K.mul_comm K.one_mul (fun a ha => ?_) ?_ K.left_distrib ⟨_, _, K.one_ne_zero⟩
  · exact (K.add_comm _ _).trans (K.add_neg a)
  · change K.mul a (@ite _ (a = K.zero) (K.decEq a K.zero) K.zero (K.inv a)) = K.one
    rw [if_neg (show a ≠ K.zero from ha)]
    exact K.mul_inv_cancel a ha
  · change @ite _ (K.zero = K.zero) (K.decEq K.zero K.zero) K.zero (K.inv K.zero) = K.zero
    exact if_pos rfl

theorem sum_eq (K : CharNeTwoField) {n} (f : Fin n → K.Carrier) :
    sumFin K f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]; rfl
  | succ n ih =>
    rw [sumFin, Fin.sum_univ_castSucc]
    change (sumFin K _ : K.Carrier) + _ = _
    rw [ih]
    rfl

theorem mul_eq (K : CharNeTwoField) {m p k}
    (A : Mat K m p) (B : Mat K p k) :
    matMul K A B = @HMul.hMul (Matrix (Fin m) (Fin p) K.Carrier)
      (Matrix (Fin p) (Fin k) K.Carrier) (Matrix (Fin m) (Fin k) K.Carrier)
      inferInstance A B := by
  funext i j
  exact sum_eq K _

theorem id_eq (K : CharNeTwoField) (n : Nat) :
    matId K n = (1 : Matrix (Fin n) (Fin n) K.Carrier) := by
  funext i j
  rw [Matrix.one_apply]
  exact if_congr Fin.ext_iff.symm rfl rfl

theorem single_closed {F : Type*} [Field F] {n : Nat}
    (P : Matrix (Fin n) (Fin n) F → Prop)
    (inv : ∀ D E, D * E = 1 → E * D = 1 → P D)
    (sub : ∀ D E, P D → P E → P (D - E))
    (mul : ∀ D E, P D → P E → P (D * E)) (i j : Fin n) :
    P (single i j 1) := by
  have h1 : P 1 := inv 1 1 (one_mul _) (one_mul _)
  have off (a b : Fin n) (h : a ≠ b) : P (single a b 1) := by
    let E : Matrix (Fin n) (Fin n) F := single a b 1
    have hE : E * E = 0 := single_mul_single_of_ne 1 a b a h.symm 1
    have hp : P (1 + E) := inv (1 + E) (1 - E)
      (by simp [add_mul, mul_sub, hE]) (by simp [sub_mul, mul_add, hE])
    simpa [E] using sub (1 + E) 1 hp h1
  by_cases hij : i = j
  · subst j
    by_cases h : ∃ b : Fin n, i ≠ b
    · obtain ⟨b, hb⟩ := h
      simpa using mul _ _ (off i b hb) (off b i hb.symm)
    · have he (a : Fin n) : a = i := by by_contra hn; exact h ⟨a, Ne.symm hn⟩
      have hs : (single i i 1 : Matrix (Fin n) (Fin n) F) = 1 := by
        ext a b
        simp [he a, he b, Matrix.one_apply]
      exact hs ▸ h1
  · exact off i j hij

theorem representation (K : CharNeTwoField) (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
      (∀ Φ : Mat K m k → Mat K m k,
        IsLinearMap K Φ → IsLeviEquivariant K Φ →
        (∃ c : K.Carrier, (∀ M, Φ M = matSmul K c M) ∧
          (∀ c' : K.Carrier, (∀ M, Φ M = matSmul K c' M) → c' = c))) ∧
      (∀ Φ : Mat K m k → Mat K m k,
        IsLinearMap K Φ → IsLeviEquivariant K Φ → (∀ M, Φ (Φ M) = Φ M) →
        (∀ M, Φ M = matZero K m k) ∨ (∀ M, Φ M = M)) ∧
      (∀ W : Mat K m k → Prop,
        IsInvariantSubspace K W →
        (∃ M, W M ∧ M ≠ matZero K m k) →
        ∀ N, W N) ∧
      (¬ ∃ W : Mat K m k → Prop,
        IsInvariantSubspace K W ∧
        (∃ M, W M ∧ M ≠ matZero K m k) ∧
        (∃ N, ¬ W N)) := by
  let p : Fin m := ⟨0, hm⟩
  let q : Fin k := ⟨0, hk⟩
  let Im : Matrix (Fin m) (Fin m) K.Carrier := 1
  let Ik : Matrix (Fin k) (Fin k) K.Carrier := 1
  have hIm : Im * Im = 1 := Matrix.one_mul Im
  have hIk : Ik * Ik = 1 := Matrix.one_mul Ik
  have simple (Φ : Mat K m k → Mat K m k) (hl : IsLinearMap K Φ)
      (he : IsLeviEquivariant K Φ) :
      ∃! c : K.Carrier, ∀ M, Φ M = matSmul K c M := by
    let f : Matrix (Fin m) (Fin k) K.Carrier →ₗ[K.Carrier]
        Matrix (Fin m) (Fin k) K.Carrier := ⟨⟨Φ, hl.1⟩, hl.2⟩
    simp only [IsLeviEquivariant, ↓mul_eq, id_eq] at he
    have left (i j : Fin m) : ∀ M, f (single i j (1 : K.Carrier) * M) = single i j (1 : K.Carrier) * f M :=
      single_closed (fun D => ∀ M, f (D * M) = D * f M)
        (fun D E h h' M => by simpa [f, Ik] using! he D E Ik Ik h h' hIk hIk M)
        (fun D E hd he M => by simp [Matrix.sub_mul, hd, he])
        (fun D E hd he M => by simp [Matrix.mul_assoc, hd, he]) i j
    have right (i j : Fin k) : ∀ M, f (M * single i j (1 : K.Carrier)) = f M * single i j (1 : K.Carrier) :=
      single_closed (fun D => ∀ M, f (M * D) = f M * D)
        (fun D E h h' M => by
          have hf := he Im Im E D hIm hIm h' h M
          change f (Im * M * D) = Im * f M * D at hf
          rwa [Matrix.one_mul M, Matrix.one_mul (f M)] at hf)
        (fun D E hd he M => by simp [Matrix.mul_sub, hd, he])
        (fun D E hd he M => by simp [← Matrix.mul_assoc, hd, he]) i j
    let B : Matrix (Fin m) (Fin k) K.Carrier := single p q 1
    refine ⟨f B p q, fun M => ?_, fun c hc => ?_⟩
    · change Matrix (Fin m) (Fin k) K.Carrier at M
      funext i j
      have h := congrArg (fun X : Matrix (Fin m) (Fin k) K.Carrier => X p q)
        ((right j q (single p i (1 : K.Carrier) * M)).trans
          (congrArg (fun X : Matrix (Fin m) (Fin k) K.Carrier => X * single j q (1 : K.Carrier))
            (left p i M)))
      simp only [single_mul_mul_single, one_mul, mul_one, single_apply_same] at h
      have hs : single p q (M i j) = M i j • B := by simp [B]
      rw [hs, map_smul] at h
      change M i j * f B p q = f M i j at h
      change f M i j = f B p q * M i j
      exact h.symm.trans (mul_comm _ _)
    · have h := congrFun (congrFun (hc B) p) q
      change f B p q = c * (single p q 1 : Matrix (Fin m) (Fin k) K.Carrier) p q at h
      simpa using h.symm
  have irreducible (W : Mat K m k → Prop) (hW : IsInvariantSubspace K W)
      (h : ∃ M, W M ∧ M ≠ matZero K m k) : ∀ N, W N := by
    let S : Submodule K.Carrier (Matrix (Fin m) (Fin k) K.Carrier) :=
      { carrier := {M | W M}, zero_mem' := hW.1, add_mem' := fun ha hb => hW.2.1 _ _ ha hb
        smul_mem' := fun c M hM => hW.2.2.1 c M hM }
    have inv := hW.2.2.2
    simp only [↓mul_eq, id_eq] at inv
    have left (i j : Fin m) : ∀ M ∈ S, single i j (1 : K.Carrier) * M ∈ S :=
      single_closed (fun D => ∀ M ∈ S, D * M ∈ S)
        (fun D E h h' M hM => by simpa [Ik, S] using! inv D E Ik Ik h h' hIk hIk M hM)
        (fun D E hd he M hM => by rw [Matrix.sub_mul]; exact S.sub_mem (hd M hM) (he M hM))
        (fun D E hd he M hM => by rw [Matrix.mul_assoc]; exact hd _ (he M hM)) i j
    have right (i j : Fin k) : ∀ M ∈ S, M * single i j (1 : K.Carrier) ∈ S :=
      single_closed (fun D => ∀ M ∈ S, M * D ∈ S)
        (fun D E h h' M hM => by simpa [Im, S] using! inv Im Im E D hIm hIm h' h M hM)
        (fun D E hd he M hM => by rw [Matrix.mul_sub]; exact S.sub_mem (hd M hM) (he M hM))
        (fun D E hd he M hM => by rw [← Matrix.mul_assoc]; exact he _ (hd M hM)) i j
    obtain ⟨M, hM, hn⟩ := h
    change Matrix (Fin m) (Fin k) K.Carrier at M
    have nz : ∃ i j, M i j ≠ 0 := by
      by_contra h
      exact hn (funext fun i => funext fun j => by by_contra hij; exact h ⟨i, j, hij⟩)
    obtain ⟨i, j, hij⟩ := nz
    intro N
    change N ∈ S
    rw [Matrix.matrix_eq_sum_single N]
    refine S.sum_mem fun a _ => S.sum_mem fun b _ => ?_
    have hb : single a i (1 : K.Carrier) * M * single j b (1 : K.Carrier) ∈ S :=
      right j b _ (left a i M hM)
    simp only [single_mul_mul_single, one_mul, mul_one] at hb
    have hs := S.smul_mem (N a b / M i j) hb
    simpa only [smul_single, smul_eq_mul, div_mul_cancel₀ _ hij] using hs
  refine ⟨simple, ?_, irreducible, ?_⟩
  · intro Φ hl he hi
    obtain ⟨c, hc, _⟩ := simple Φ hl he
    let B : Matrix (Fin m) (Fin k) K.Carrier := single p q 1
    have hiB := hi B
    rw [hc (Φ B), hc B] at hiB
    have h := congrFun (congrFun hiB p) q
    change c * (c * (single p q (1 : K.Carrier)) p q) = c * (single p q (1 : K.Carrier)) p q at h
    simp only [single_apply_same, mul_one] at h
    rcases (mul_eq_zero.mp (show c * (c - 1) = 0 by rw [mul_sub, mul_one, h, sub_self])) with h | h
    · exact Or.inl fun M => (hc M).trans (funext fun i => funext fun j => by
        change c * M i j = 0
        simp [h])
    · exact Or.inr fun M => (hc M).trans (funext fun i => funext fun j => by
        change c * M i j = M i j
        simp [sub_eq_zero.mp h])
  · rintro ⟨W, hW, hM, N, hN⟩
    exact hN (irreducible W hW hM N)

end OMA.P_mo_415372

theorem OMA.solution : type_of% @OMA.S_mo_415372.main := by
  refine ⟨OMA.P_mo_415372.representation, ?_, ⟨?_, ⟨2, 2, 2, by decide⟩⟩, ?_⟩
  · intro k n hk hn
    unfold grassmannRank grassmannDeg
    have hp : 0 < k * (n - k) := Nat.mul_pos (by omega) (by omega)
    rw [show n - (n - k) = k by omega, Nat.mul_comm (n - k) k]
    omega
  · rintro a b ⟨hs, hp⟩
    have hh : 0 ≤ (a - 1) * (a - 2) := by
      by_cases ha : a ≤ 1
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith [congrArg (fun x : Int => a * x) hs]
  · refine ⟨{
      Carrier := ZMod 3, decEq := inferInstance, zero := 0, one := 1
      add := (· + ·), neg := Neg.neg, mul := (· * ·), inv := Inv.inv
      add_assoc := add_assoc, add_comm := add_comm, zero_add := zero_add
      add_neg := add_neg_cancel, mul_assoc := mul_assoc, mul_comm := mul_comm
      one_mul := one_mul, left_distrib := mul_add
      one_ne_zero := one_ne_zero, two_ne_zero := by decide
      mul_inv_cancel := fun a ha => mul_inv_cancel₀ ha }, trivial⟩
