import OMAStatements.S_mo_71791
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Module.Torsion.Pi

open OMA.S_mo_71791

namespace OMA.P_mo_71791

variable {R : Type*} [CommRing R]

noncomputable def m (n : ℤ) (a : R) : LaurentPolynomial R := AddMonoidAlgebra.single n a

theorem shift (k n : ℤ) (a : R) (f : LaurentPolynomial R) :
    (m k a * f).coeff n = a * f.coeff (n - k) :=
  AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff _ (by intros; omega)

theorem mono (k n : ℤ) (a : R) : (m k a).coeff n = if k = n then a else 0 := by
  simp only [m, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem m_mul (i j : ℤ) (a b : R) : m i a * m j b = m (i + j) (a * b) :=
  AddMonoidAlgebra.single_mul_single i j a b

theorem m_one : m 0 (1 : R) = 1 := rfl

theorem m_neg (i : ℤ) (a : R) : m i (-a) = -m i a :=
  AddMonoidAlgebra.single_neg _ _

theorem m_smul (i : ℤ) (a b : R) : a • m i b = m i (a * b) :=
  AddMonoidAlgebra.smul_single' _ _ _

noncomputable def g (a : R) : Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial R) where
  val := !![m 2 1, 0; m 1 a, 1]
  inv := !![m (-2) 1, 0; m (-1) (-a), 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, m_mul, m_one, m_neg]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, m_mul, m_one, m_neg]

theorem calcG (a : R) (x : Fin 2 → posSubmodule R) (y : Fin 2 → negSubmodule R) :
    cechMap R (g a) (x, y) =
      ![(x 0).1 - m 2 1 * (y 0).1, (x 1).1 - (m 1 a * (y 0).1 + (y 1).1)] := by
  funext i
  fin_cases i <;> simp [cechMap, g, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]

theorem calcD (a : R) (x : Fin 2 → posSubmodule R) (y : Fin 2 → negSubmodule R) :
    cechMap R (dualTransition (g a)) (x, y) =
      ![(x 0).1 - (m (-2) 1 * (y 0).1 + m (-1) (-a) * (y 1).1),
        (x 1).1 - (y 1).1] := by
  funext i
  fin_cases i <;>
    simp [cechMap, dualTransition, g, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]

def cut (f : LaurentPolynomial R) : LaurentPolynomial R :=
  AddMonoidAlgebra.ofCoeff (f.coeff.filter (· < 0))

theorem cut_coeff (f : LaurentPolynomial R) (n : ℤ) :
    (cut f).coeff n = if n < 0 then f.coeff n else 0 := rfl

noncomputable def shiftNeg (k : ℤ) (hk : k ≤ 0) (f : LaurentPolynomial R) :
    negSubmodule R :=
  ⟨-(m k 1 * cut f), fun n hn => by
    have h : ¬ n - k < 0 := by omega
    simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, shift, cut_coeff,
      if_neg h, mul_zero, neg_zero]⟩

theorem onto (a : R) : Function.Surjective (cechMap R (g a)) := by
  intro f
  let y₀ := shiftNeg (-2) (by decide) (f 0)
  let w := f 1 + m 1 a * y₀.1
  let y₁ := shiftNeg 0 (by decide) w
  let x₀ : posSubmodule R := ⟨f 0 + m 2 1 * y₀.1, fun n hn => by
    change (f 0 + m 2 1 * -(m (-2) 1 * cut (f 0))).coeff n = 0
    rw [mul_neg, ← mul_assoc, m_mul]
    change (f 0 + -(m 0 (1 * 1) * cut (f 0))).coeff n = 0
    simp [one_mul, m_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, cut_coeff, hn]⟩
  let x₁ : posSubmodule R := ⟨w + y₁.1, fun n hn => by
    simp [y₁, shiftNeg, m_one, cut_coeff, hn]⟩
  refine ⟨(![x₀, x₁], ![y₀, y₁]), ?_⟩
  rw [calcG]
  funext i
  fin_cases i <;> simp [x₀, x₁, w]

noncomputable def recordCoeffs (a : R) : H0 R (g a) →ₗ[R] (Fin 3 → R × R) where
  toFun z i := ((z.1.2 0).1.coeff (-↑(i : ℕ)), (z.1.2 1).1.coeff (-↑(i : ℕ)))
  map_add' z w := by ext i <;> rfl
  map_smul' c z := by ext i <;> rfl

theorem record_inj (a : R) : Function.Injective (recordCoeffs a) := by
  suffices zeroOnly : ∀ z : H0 R (g a), recordCoeffs a z = 0 → z = 0 by
    intro x y e
    refine sub_eq_zero.mp (zeroOnly (x - y) ?_)
    calc
      recordCoeffs a (x - y) = recordCoeffs a x - recordCoeffs a y :=
        (recordCoeffs a).map_sub x y
      _ = 0 := sub_eq_zero.mpr e
  intro z hz
  have k : cechMap R (g a) z.1 = 0 := z.2
  have h : ∀ i : Fin 3, (recordCoeffs a z) i = 0 :=
    fun i => congrFun hz i
  change cechMap R (g a) (z.1.1, z.1.2) = 0 at k
  rw [calcG] at k
  have e₀ (n : ℤ) : (z.1.1 0).1.coeff (n + 2) = (z.1.2 0).1.coeff n := by
    have he := congrArg (fun f : Fin 2 → LaurentPolynomial R => (f 0).coeff (n + 2)) k
    change ((z.1.1 0).1 - m 2 1 * (z.1.2 0).1).coeff (n + 2) = 0 at he
    simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, shift, add_sub_cancel_right,
      one_mul, sub_eq_zero] using he
  have e₁ (n : ℤ) :
      (z.1.1 1).1.coeff n = a * (z.1.2 0).1.coeff (n - 1) + (z.1.2 1).1.coeff n := by
    have he := congrArg (fun f : Fin 2 → LaurentPolynomial R => (f 1).coeff n) k
    change ((z.1.1 1).1 - (m 1 a * (z.1.2 0).1 + (z.1.2 1).1)).coeff n = 0 at he
    simpa only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
      Finsupp.add_apply, shift, sub_eq_zero] using he
  have van (j : Fin 2) (n : ℤ) (hn : -2 ≤ n) (hn' : n ≤ 0) :
      (z.1.2 j).1.coeff n = 0 := by
    let i : Fin 3 := ⟨(-n).toNat, by omega⟩
    have hi : -(↑(i : ℕ) : ℤ) = n := by dsimp [i]; omega
    fin_cases j
    · simpa [recordCoeffs, hi] using congrArg Prod.fst (h i)
    · simpa [recordCoeffs, hi] using congrArg Prod.snd (h i)
  have hy₀ : (z.1.2 0).1 = 0 := by
    apply LaurentPolynomial.ext
    intro n
    simp only [AddMonoidAlgebra.coeff_zero]
    by_cases hp : 0 < n
    · exact (z.1.2 0).2 n hp
    by_cases hl : -2 ≤ n
    · exact van 0 n hl (by omega)
    have hz₀ : (z.1.1 0).1.coeff (n + 2) = 0 := (z.1.1 0).2 _ (by omega)
    simpa [hz₀] using (e₀ n).symm
  have hy₁ : (z.1.2 1).1 = 0 := by
    apply LaurentPolynomial.ext
    intro n
    simp only [AddMonoidAlgebra.coeff_zero]
    by_cases hp : 0 < n
    · exact (z.1.2 1).2 n hp
    by_cases hl : -2 ≤ n
    · exact van 1 n hl (by omega)
    have hz₁ : (z.1.1 1).1.coeff n = 0 := (z.1.1 1).2 _ (by omega)
    simpa [hz₁, hy₀] using (e₁ n).symm
  apply Subtype.ext
  have hy : z.1.2 = 0 := by
    funext i
    apply Subtype.ext
    fin_cases i <;> assumption
  have hx : z.1.1 = 0 := by
    funext i
    apply Subtype.ext
    have hh := congrFun k i
    rw [hy] at hh
    fin_cases i <;> simpa using hh
  exact Prod.ext hx hy

end OMA.P_mo_71791

open OMA.P_mo_71791

theorem OMA.solution : type_of% @OMA.S_mo_71791.main := by
  intro R _ _ h
  let _ := h
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible R
  refine ⟨2, g a, ?_, ?_, ?_⟩
  · let _ := Module.Finite.of_injective (recordCoeffs a) (record_inj a)
    let _ : Module.IsTorsionFree R (H0 R (g a)) :=
      Function.Injective.moduleIsTorsionFree (R := R)
        (recordCoeffs a : H0 R (g a) → Fin 3 → R × R) (record_inj a)
        (fun c z => (recordCoeffs a).map_smul c z)
    exact Module.free_of_finite_type_torsion_free' (R := R) (M := H0 R (g a))
  · change Module.Free R (_ ⧸ (cechMap R (g a)).range)
    rw [LinearMap.range_eq_top.mpr (onto a)]
    infer_instance
  · intro hf
    let _ := hf
    let D := cechMap R (dualTransition (g a))
    let v : Fin 2 → LaurentPolynomial R := ![m (-1) 1, 0]
    have hv : a • v ∈ D.range := by
      let p : posSubmodule R := ⟨m 0 1, fun n hn => by
        rw [mono, if_neg (show (0 : ℤ) ≠ n by omega)]⟩
      let q : negSubmodule R := ⟨m 0 1, fun n hn => by
        rw [mono, if_neg (show (0 : ℤ) ≠ n by omega)]⟩
      refine ⟨(![0, p], ![0, q]), ?_⟩
      change cechMap R (dualTransition (g a)) _ = _
      rw [calcD]
      funext i
      fin_cases i <;> simp [p, q, v, m_one, m_neg, m_smul]
    have hz : a • (Submodule.Quotient.mk v : H1 R (dualTransition (g a))) = 0 := by
      change (Submodule.Quotient.mk (a • v) : H1 R (dualTransition (g a))) = 0
      exact (Submodule.Quotient.mk_eq_zero D.range).mpr hv
    have hv0 := (smul_eq_zero_iff_right ha.ne_zero).mp hz
    obtain ⟨⟨x, y⟩, he⟩ := (Submodule.Quotient.mk_eq_zero D.range).mp hv0
    have hx : (x 0).1.coeff (-1) = 0 := (x 0).2 _ (by decide)
    have hy : (y 0).1.coeff 1 = 0 := (y 0).2 _ (by decide)
    change cechMap R (dualTransition (g a)) (x, y) = v at he
    rw [calcD] at he
    have he' := congrArg (fun f : Fin 2 → LaurentPolynomial R => (f 0).coeff (-1)) he
    change ((x 0).1 - (m (-2) 1 * (y 0).1 + m (-1) (-a) * (y 1).1)).coeff (-1) =
      (m (-1) (1 : R)).coeff (-1) at he'
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
      Finsupp.add_apply, shift, hx, show (-1 : ℤ) - (-2) = 1 by decide, hy,
      sub_self, mul_zero, zero_add, neg_mul, zero_sub, neg_neg, mono] at he'
    exact ha.not_isUnit (isUnit_iff_dvd_one.mpr ⟨(y 1).1.coeff 0, he'.symm⟩)
