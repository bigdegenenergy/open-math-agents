import OMAStatements.S_mo_471756
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators

namespace OMA.P_mo_471756

abbrev Triple (F : Type) := Fin 3 → F

def Minors {F : Type} [Field F] (x y : Triple F) : Prop :=
  ∀ i j, x i * y j = x j * y i

def mat {F : Type} [Field F] (d : F) (x : Triple F) :
    Matrix (Fin 2) (Fin 2) F :=
  !![d + x 0, x 1; x 2, d]

def coords (F : Type) [Field F] : (F × Triple F) ≃ Matrix (Fin 2) (Fin 2) F where
  toFun p := mat p.1 p.2
  invFun A := (A 1 1, ![A 0 0 - A 1 1, A 0 1, A 1 0])
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> simp [mat]
  right_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, add_comm]

lemma comm_iff {F : Type} [Field F] (d e : F) (x y : Triple F) :
    mat d x * mat e y = mat e y * mat d x ↔ Minors x y := by
  constructor
  · intro h
    have h₀₁ := congrFun (congrFun h 0) 1
    have h₀₂ := congrFun (congrFun h 1) 0
    have h₁₂ := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat] at h₀₁ h₀₂ h₁₂
    have a : x 0 * y 1 = x 1 * y 0 := by linear_combination h₀₁
    have b : x 0 * y 2 = x 2 * y 0 := by linear_combination -h₀₂
    have c : x 1 * y 2 = x 2 * y 1 := by linear_combination h₁₂
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact a
      | exact a.symm
      | exact b
      | exact b.symm
      | exact c
      | exact c.symm
  · intro h
    have a := h 0 1
    have b := h 0 2
    have c := h 1 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mat] <;>
      first
      | linear_combination a
      | linear_combination (-b)
      | linear_combination c
      | linear_combination (-c)

def pairCoords (F : Type) [Field F] :
    ((F × F) × (Triple F × Triple F)) ≃
      (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) where
  toFun p := (coords F (p.1.1, p.2.1), coords F (p.1.2, p.2.2))
  invFun p :=
    let a := (coords F).symm p.1
    let b := (coords F).symm p.2
    ((a.1, b.1), (a.2, b.2))
  left_inv p := by simp
  right_inv p := by simp

def fiberEquiv {F : Type} [Field F] (x : Triple F) (i : Fin 3) (hi : x i ≠ 0) :
    F ≃ {y : Triple F // Minors x y} where
  toFun t := ⟨fun j => t * x j, fun j k => by ring⟩
  invFun y := y.val i / x i
  left_inv t := by simp [hi]
  right_inv y := by
    apply Subtype.ext
    funext j
    change y.val i / x i * x j = y.val j
    rw [div_mul_eq_mul_div, div_eq_iff hi]
    simpa only [mul_comm] using (y.property j i)

lemma fiberCard {F : Type} [Field F] (x : Triple F) (hx : x ≠ 0) :
    Nat.card {y : Triple F // Minors x y} = Nat.card F := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := h
  exact Nat.card_congr (fiberEquiv x i hi).symm

lemma zeroCard (F : Type) [Field F] :
    Nat.card {y : Triple F // Minors 0 y} = Nat.card (Triple F) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => by intro i j; simp)

end OMA.P_mo_471756

open OMA.P_mo_471756

theorem OMA.solution : type_of% @OMA.S_mo_471756.main := by
  intro F _ _
  classical
  let q := Fintype.card F
  have hf : Nat.card F = q := Nat.card_eq_fintype_card
  have ht : Nat.card (Triple F) = q ^ 3 := by
    rw [Nat.card_fun, hf]
    simp
  have ht' : Fintype.card (Triple F) = q ^ 3 := Nat.card_eq_fintype_card.symm.trans ht
  let p := fun (x y : Triple F) => Minors x y
  let e := (pairCoords F).subtypeEquiv
    (p := fun z => p z.2.1 z.2.2)
    (q := fun z => z.1 * z.2 = z.2 * z.1)
    (fun z => (comm_iff z.1.1 z.1.2 z.2.1 z.2.2).symm)
  rw [Nat.card_congr e.symm]
  let split : {z : (F × F) × (Triple F × Triple F) // p z.2.1 z.2.2} ≃
      (F × F) × {z : Triple F × Triple F // p z.1 z.2} :=
    { toFun := fun z => (z.val.1, ⟨z.val.2, z.property⟩)
      invFun := fun z => ⟨(z.1, z.2.val), z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr split, Nat.card_prod, Nat.card_prod, hf,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype p), Nat.card_sigma]
  let s := (Finset.univ : Finset (Triple F)).erase 0
  have hs : s.card + 1 = q ^ 3 := by
    simpa [s, ht'] using Finset.card_erase_add_one (Finset.mem_univ (0 : Triple F))
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Triple F))]
  change q * q * ((∑ x ∈ s, Nat.card {y : Triple F // Minors x y}) +
    Nat.card {y : Triple F // Minors 0 y}) = _
  have hsum : (∑ x ∈ s, Nat.card {y : Triple F // Minors x y}) = s.card * q := by
    rw [Finset.sum_congr rfl (g := fun _ => q) (fun x hx =>
      (fiberCard x (Finset.ne_of_mem_erase hx)).trans hf)]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum, zeroCard, ht]
  have hmul : s.card * q + q = q ^ 3 * q := by
    simpa [Nat.add_mul] using congrArg (fun n => n * q) hs
  have hmul₂ := congrArg (fun n => (q * q) * n) hmul
  rw [Nat.mul_add] at hmul₂
  have hpow : q * q * q = q ^ 3 := by ring
  have hpow' : q * q * (q ^ 3 * q) = q ^ 6 := by ring
  have hpow'' : q * q * q ^ 3 = q ^ 5 := by ring
  rw [hpow, hpow'] at hmul₂
  change q * q * (s.card * q + q ^ 3) = q ^ 6 + q ^ 5 - q ^ 3
  rw [Nat.mul_add, hpow'']
  omega
