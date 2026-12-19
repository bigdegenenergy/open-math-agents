import OMAStatements.S_mo_397408
import Mathlib

/-! Proof for mo-397408. Credit: @bigdegenenergy. -/

namespace OMA.P397408

open OMA.S_mo_397408

theorem fix_iff (m : Nat) (t : Fin (m + 1)) (w : SignedPerm m) :
    (∃ g : AffineWeylElem m, g.linear = w ∧ g.act (alcoveVertex m t) = alcoveVertex m t) ↔
      ∀ i : Fin m, ((w.invFun i).val < t.val ↔ i.val < t.val) := by
  constructor
  · rintro ⟨g, hg, h⟩ i
    have := congrFun h i
    subst hg
    simp only [AffineWeylElem.act, SignedPerm.act, alcoveVertex] at this
    split_ifs at this <;> omega
  · intro h
    refine ⟨⟨fun i => if w.sign i = true ∧ (w.invFun i).val < t.val then 1 else 0, w⟩, rfl, ?_⟩
    funext i
    have hi := h i
    simp only [AffineWeylElem.act, SignedPerm.act, alcoveVertex]
    split_ifs <;> simp_all <;> omega

theorem pp_iff (m : Nat) (t : Fin (m + 1)) (w : SignedPerm m) :
    PreservesPrefix t w ↔ ∀ i : Fin m, ((w.invFun i).val < t.val ↔ i.val < t.val) := by
  constructor
  · intro h i
    have := h (w.invFun i)
    rw [w.right_inv] at this
    exact this.symm
  · intro h i
    have := h (w.toFun i)
    rw [w.left_inv] at this
    exact this.symm

theorem full_iff (m : Nat) (t : Fin (m + 1)) :
    HasFullWeylStabilizer m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m := by
  constructor
  · intro h
    by_contra hc
    have ht := t.isLt
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨m - 1, by omega⟩
    let w : SignedPerm m :=
      { toFun := Equiv.swap a b, invFun := Equiv.swap a b,
        left_inv := fun i => Equiv.swap_apply_self a b i,
        right_inv := fun i => Equiv.swap_apply_self a b i,
        sign := fun _ => false }
    have := (fix_iff m t w).1 (h w) a
    have e : w.invFun a = b := Equiv.swap_apply_left a b
    rw [e] at this
    simp only [a, b] at this
    omega
  · intro h w
    apply (fix_iff m t w).2
    intro i
    have := (w.invFun i).isLt
    have := i.isLt
    omega

theorem special_iff (m : Nat) (t : Fin (m + 1)) :
    IsSpecialVertex m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m := by
  have ht := t.isLt
  constructor
  · intro h
    by_contra hc
    have := (h ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (by simp; omega)).1
    simp only [alcoveVertex] at this
    split_ifs at this <;> omega
  · intro h i j _
    have := i.isLt
    have := j.isLt
    simp only [alcoveVertex]
    split_ifs <;> omega

theorem sum_lemma (t : Nat) : ∀ k : Nat,
    sumFin k (fun i => if i.val < t then (2 : Int) else 0) = 2 * (min k t : Nat)
  | 0 => by simp [sumFin]
  | k + 1 => by
    simp only [sumFin, Fin.coe_castSucc]
    rw [sum_lemma t k]
    split_ifs <;> omega

theorem solution_aux :
    (∀ (m : Nat) (t : Fin (m + 1)),
      (IsSpecialVertex m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m) ∧
      (HasFullWeylStabilizer m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m)) ∧
    (∀ (m : Nat) (t : Fin (m + 1)),
      IsHyperspecialVertex m (alcoveVertex m t) ↔ t.val = 0) ∧
    (∀ (m : Nat) (t : Fin (m + 1)) (w : SignedPerm m),
      (∃ g : AffineWeylElem m, g.linear = w ∧ g.act (alcoveVertex m t) = alcoveVertex m t) ↔
      PreservesPrefix t w) ∧
    (∀ (m : Nat) (t : Fin (m + 1)), 0 < t.val → t.val < m →
      ¬ IsSpecialVertex m (alcoveVertex m t) ∧ ¬ HasFullWeylStabilizer m (alcoveVertex m t)) ∧
    (∀ (m : Nat) (t : Fin (m + 1)),
      (stdLattice m t).IsParahoricChain ∧
      quotientDualDim m (stdLattice m t) = 2 * (t.val : Int) ∧
      ((stdLattice m t).IsSelfDual ↔ t.val = 0)) ∧
    (∀ (m : Nat) (t : Fin (m + 1)) (z : Int),
      HasFullWeylStabilizerGU m (alcoveVertex m t, z) ↔ t.val = 0 ∨ t.val = m) ∧
    (∀ (m : Nat) (vc vdet : Int),
      ((2 * m + 1 : Nat) : Int) * vc = 2 * vdet → 2 ∣ vc) := by
  refine ⟨fun m t => ⟨special_iff m t, full_iff m t⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m t
    have ht := t.isLt
    constructor
    · rintro ⟨_, h⟩
      by_contra hc
      have := h ⟨0, by omega⟩
      simp only [alcoveVertex] at this
      split_ifs at this <;> omega
    · intro h0
      refine ⟨(special_iff m t).2 (Or.inl h0), fun i => ?_⟩
      simp only [alcoveVertex]
      split_ifs <;> omega
  · intro m t w
    rw [fix_iff, pp_iff]
  · intro m t h1 h2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := (special_iff m t).1 h; omega
    · have := (full_iff m t).1 h; omega
  · intro m t
    have ht := t.isLt
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun i => ?_, ?_, fun i => ?_⟩
      · simp only [stdLattice, LatticeProfile.dual]
        split_ifs <;> omega
      · simp [stdLattice, LatticeProfile.dual]
      · simp only [stdLattice, LatticeProfile.dual]
        split_ifs <;> omega
    · unfold quotientDualDim
      have hf : (fun i : Fin m => ((stdLattice m t).posVal i - (stdLattice m t).dual.posVal i) +
          ((stdLattice m t).negVal i - (stdLattice m t).dual.negVal i)) =
          fun i => if i.val < t.val then (2 : Int) else 0 := by
        funext i
        simp only [stdLattice, LatticeProfile.dual]
        split_ifs <;> omega
      rw [hf, sum_lemma]
      simp only [stdLattice, LatticeProfile.dual]
      have : min m t.val = t.val := by omega
      rw [this]
      omega
    · constructor
      · intro h
        by_contra hc
        have := congrFun (congrArg LatticeProfile.posVal h) ⟨0, by omega⟩
        simp only [stdLattice, LatticeProfile.dual] at this
        split_ifs at this <;> omega
      · intro h0
        unfold LatticeProfile.IsSelfDual
        simp only [stdLattice, LatticeProfile.dual, h0, LatticeProfile.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · funext i; simp
        · simp
        · funext i; simp
  · intro m t z
    rw [← full_iff m t]
    unfold HasFullWeylStabilizerGU HasFullWeylStabilizer AffineWeylElem.actGU
    simp only [Prod.mk.injEq, and_true]
  · intro m vc vdet h
    refine ⟨vdet - (m : Int) * vc, ?_⟩
    push_cast at h
    linear_combination h

end OMA.P397408

theorem OMA.solution : type_of% @OMA.S_mo_397408.main := OMA.P397408.solution_aux
