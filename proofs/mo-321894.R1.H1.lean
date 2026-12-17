import OMAReductions.R_mo_321894_R1

-- Credit: @bigdegenenergy.

open OMA.S_mo_321894 (BInf braidRels σ sh shiftedConj Term LDEq eval)

private def laver (a b : Fin 4) : Fin 4 :=
  (![![1, 3, 1, 3], ![2, 3, 2, 3], ![3, 3, 3, 3], ![0, 1, 2, 3]] :
    Fin 4 → Fin 4 → Fin 4) a b

private theorem laver_ld (a b c : Fin 4) :
    laver a (laver b c) = laver (laver a b) (laver a c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private def laverEval : Term → Fin 4
  | .var => 0
  | .op s t => laver (laverEval s) (laverEval t)

private theorem laver_sound {s t : Term} (h : LDEq s t) : laverEval s = laverEval t := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr _ _ ih₁ ih₂ => exact congrArg₂ laver ih₁ ih₂
  | ld a b c => exact laver_ld (laverEval a) (laverEval b) (laverEval c)

private theorem shift_sig (i : ℕ) : sh (σ i) = σ (i + 1) := by
  simpa only [sh, σ] using (PresentedGroup.toGroup.of (x := i) _ : _)

private theorem first_braid : σ 0 * σ 1 * σ 0 = σ 1 * σ 0 * σ 1 := by
  have h : (FreeGroup.of (0 : ℕ) * FreeGroup.of 1 * FreeGroup.of 0) *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ ∈ braidRels :=
    Or.inl ⟨0, rfl⟩
  simpa only [map_mul, PresentedGroup.of, σ] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem h

theorem OMA.solution : OMA.R_mo_321894_R1.H1 := by
  dsimp only [OMA.R_mo_321894_R1.H1]
  constructor
  · intro h
    have hh := laver_sound h
    have hs : ¬ ((1 : Fin 4) = 3) := by decide
    exact hs hh
  · intro N hN hshift hsq
    let _ : N.Normal := hN
    let q : BInf →* BInf ⧸ N := QuotientGroup.mk' N
    have hsquares (i : ℕ) : σ i ^ 2 ∈ N := by
      induction i with
      | zero => exact hsq
      | succ i ih => simpa only [map_pow, shift_sig] using hshift _ ih
    have hmul (i : ℕ) : q (σ i) * q (σ i) = 1 := by
      have hq : q (σ i ^ 2) = 1 := (QuotientGroup.eq_one_iff (σ i ^ 2)).2 (hsquares i)
      rwa [map_pow, pow_two] at hq
    let a := q (σ 0)
    let b := q (σ 1)
    let c := q (σ 2)
    have haa : a * a = 1 := hmul 0
    have hbb : b * b = 1 := hmul 1
    have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
    have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (hmul 2)
    have hr : a * b * a = b * a * b := by
      simpa only [map_mul] using congrArg q first_braid
    apply (QuotientGroup.eq_one_iff _).1
    change q (_⁻¹ * _) = 1
    rw [map_mul, map_inv]
    apply inv_mul_eq_one.mpr
    simp only [eval, shiftedConj, map_one, one_mul, inv_one, mul_one, map_mul, map_inv,
      shift_sig]
    change b * a * b * a * (c * b)⁻¹ = a * a * b⁻¹ * b * a * (b * b * c⁻¹)⁻¹
    simp only [mul_inv_rev, hbi, hci, haa, hbb, one_mul]
    calc
      b * a * b * a * (b * c) = a * (b * ((a * a) * b)) * c := by
        rw [← hr]
        simp only [mul_assoc]
      _ = a * c := by rw [haa, one_mul, hbb, mul_one]
