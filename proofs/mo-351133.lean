import OMAStatements.S_mo_351133

open OMA.S_mo_351133
open PowerSeries

namespace OMA.P_mo_351133

def Agree (n : ℕ) (u v : Series) : Prop :=
  ∀ k < n, coeff k u = coeff k v

lemma mul_agree {n : ℕ} {u v a b : Series}
    (hu : Agree n u v) (ha : Agree n a b) : Agree n (u * a) (v * b) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h := Finset.mem_antidiagonal.mp hp
  rw [hu _ (by omega), ha _ (by omega)]

lemma pow_agree {n : ℕ} {u v : Series} (h : Agree n u v) (d : ℕ) :
    Agree n (u ^ d) (v ^ d) := by
  induction d with
  | zero =>
    intro k hk
    simp
  | succ d ih =>
    simpa only [pow_succ] using mul_agree ih h

lemma subst_agree {n : ℕ} {u v : Series} (hu : constantCoeff u = 0)
    (hv : constantCoeff v = 0) (h : Agree n u v) (f : Series) :
    Agree n (f.subst u) (f.subst v) := by
  intro k hk
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hu),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hv)]
  apply finsum_congr
  intro d
  rw [pow_agree h d k hk]

lemma mul_agree_next {n : ℕ} {u v a b : Series}
    (hu : Agree n u v) (ha : Agree n a b)
    (hu0 : constantCoeff u = 0) (hv0 : constantCoeff v = 0)
    (ha0 : constantCoeff a = 0) (hb0 : constantCoeff b = 0) :
    Agree (n + 1) (u * a) (v * b) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 = 0
  · simp [h1, coeff_zero_eq_constantCoeff_apply, hu0, hv0]
  by_cases h2 : p.2 = 0
  · simp [h2, coeff_zero_eq_constantCoeff_apply, ha0, hb0]
  rw [hu _ (by omega), ha _ (by omega)]

lemma advance_zero (A u : Series) (hu : constantCoeff u = 0) :
    constantCoeff (advance A u) = 0 := by
  simp [advance, hu]

lemma approx_zero (A : Series) (n : ℕ) :
    constantCoeff (approximate A n) = 0 := by
  induction n with
  | zero => simp [approximate]
  | succ n ih => exact advance_zero A _ ih

lemma advance_agree {n : ℕ} (A : Series) {u v : Series}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : Agree n u v) : Agree (n + 1) (advance A u) (advance A v) := by
  have hsub := subst_agree hu hv h A
  have hin := mul_agree h hsub
  have z1 : constantCoeff (u * A.subst u) = 0 := by simp [hu]
  have z2 : constantCoeff (v * A.subst v) = 0 := by simp [hv]
  have hprod := mul_agree_next h hin hu hv z1 z2
  intro k hk
  simp only [advance, pow_two, mul_assoc, map_add]
  rw [hprod k hk]

lemma approx_agree (A T : Series) (hT : constantCoeff T = 0)
    (hfix : advance A T = T) (n : ℕ) : Agree n T (approximate A n) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h := advance_agree A hT (approx_zero A n) ih
    rw [hfix] at h
    exact h

end OMA.P_mo_351133

open OMA.P_mo_351133

theorem OMA.solution : type_of% @OMA.S_mo_351133.main := by
  intro A a₁ T hT hfix n
  exact subst_agree hT (approx_zero A (n + 1))
    (approx_agree A T hT hfix (n + 1)) a₁ n (by omega)
