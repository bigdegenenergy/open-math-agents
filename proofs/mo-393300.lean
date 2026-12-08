import OMAStatements.S_mo_393300

open OMA.S_mo_393300

namespace OMA.P_mo_393300

open Matrix

variable {F : Type} [Field F]

noncomputable def d (a : Fˣ) : GeneralLinearGroup (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : F), 0; 0, 1] (by
    simpa [det_fin_two_of] using a.ne_zero)

noncomputable def dh : Fˣ →* ProjGenLinGroup (Fin 2) F where
  toFun a := ProjGenLinGroup.mk (d a)
  map_one' := by
    have h : d (1 : Fˣ) = 1 := by
      apply Units.ext
      simp [d, one_fin_two]
    rw [h, map_one]
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, Matrix.mul_apply, Fin.sum_univ_two]

lemma dh_inj : Function.Injective (dh (F := F)) := by
  apply (injective_iff_map_eq_one dh).mpr
  intro a ha
  change ProjGenLinGroup.mk (d a) = 1 at ha
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at ha
  obtain ⟨r, hr⟩ := ha
  have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 2) F => m 0 0) hr
  have h1 := congrArg (fun m : Matrix (Fin 2) (Fin 2) F => m 1 1) hr
  simp [d, Matrix.scalar_apply] at h0 h1
  exact Units.ext (by simpa [h1] using h0.symm)

lemma make (a b : Fˣ) (ha : (a : F) ≠ 1) (hb : (b : F) ≠ 1) :
    ∃ x y : ProjGenLinGroup (Fin 2) F,
      orderOf x = orderOf a ∧ orderOf y = orderOf b ∧ orderOf (x*y) = 2 := by
  let c : F := ((b : F) + 1) / (1 - (a : F))
  have hc : c - (a : F)*c = (b : F)+1 := by
    have h := div_mul_cancel₀ ((b : F)+1) (sub_ne_zero.mpr (Ne.symm ha))
    change c * (1 - (a : F)) = _ at h
    linear_combination h
  let Y : GeneralLinearGroup (Fin 2) F :=
    GeneralLinearGroup.mkOfDetNeZero
      !![c, 1; -(a : F)*c*c-(b : F), -(a : F)*c] (by
        rw [det_fin_two_of]
        convert b.ne_zero using 1
        ring)
  let S : GeneralLinearGroup (Fin 2) F :=
    GeneralLinearGroup.mkOfDetNeZero !![1, 1; (b : F)-c, 1-c] (by
      rw [det_fin_two_of]
      intro h
      apply hb
      linear_combination -h)
  have hYS : Y * S = S * d b := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, S, d, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | (linear_combination (b : F) * hc) | (linear_combination hc) | ring
  let x := dh a
  let y := ProjGenLinGroup.mk Y
  have hy : orderOf (dh b) = orderOf y := by
    apply SemiconjBy.orderOf_eq (ProjGenLinGroup.mk S)
    change ProjGenLinGroup.mk S * ProjGenLinGroup.mk (d b) =
        ProjGenLinGroup.mk Y * ProjGenLinGroup.mk S
    rw [← map_mul, ← map_mul, hYS]
  refine ⟨x, y, orderOf_injective dh dh_inj a, hy.symm.trans (orderOf_injective dh dh_inj b), ?_⟩
  have hsq : (d a * Y)^2 ∈ Subgroup.center (GeneralLinearGroup (Fin 2) F) := by
    rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨-(a : F)*(b : F), ?_⟩
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] <;> ring
  apply orderOf_eq_prime (p := 2)
  · change (ProjGenLinGroup.mk (d a) * ProjGenLinGroup.mk Y)^2 = 1
    rw [← map_mul, ← map_pow, ProjGenLinGroup.mk_eq_one]
    exact hsq
  · change ProjGenLinGroup.mk (d a) * ProjGenLinGroup.mk Y ≠ 1
    rw [← map_mul]
    intro h
    rw [ProjGenLinGroup.mk_eq_one,
      GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h
    obtain ⟨r, hr⟩ := h
    have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) F => m 0 1) hr
    simp [d, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] at h
    exact a.ne_zero h.symm

end OMA.P_mo_393300

open OMA.P_mo_393300

theorem OMA.solution : type_of% @OMA.S_mo_393300.main := by
  intro p q hp hq
  classical
  obtain ⟨r, hr, hr2, hm⟩ := Nat.exists_prime_gt_modEq_one (k := p*q) 2 (by positivity)
  letI : Fact r.Prime := ⟨hr⟩
  have hd : p*q ∣ r-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mp hm.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod r)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hp' : p ∣ orderOf g := by rw [hg]; exact (dvd_mul_right p q).trans hd
  have hq' : q ∣ orderOf g := by rw [hg]; exact (dvd_mul_left q p).trans hd
  let a := g ^ (orderOf g / p)
  let b := g ^ (orderOf g / q)
  have ha : orderOf a = p := orderOf_pow_orderOf_div (hg ▸ by omega) hp'
  have hb : orderOf b = q := orderOf_pow_orderOf_div (hg ▸ by omega) hq'
  have ha' : (a : ZMod r) ≠ 1 := by
    intro h
    have : a = 1 := Units.ext h
    simp [this] at ha
    omega
  have hb' : (b : ZMod r) ≠ 1 := by
    intro h
    have : b = 1 := Units.ext h
    simp [this] at hb
    omega
  obtain ⟨x, y, hx, hy, hxy⟩ := make a b ha' hb'
  let G := Subgroup.closure {x, y}
  letI : Finite (Matrix.ProjGenLinGroup (Fin 2) (ZMod r)) :=
    Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  let x' : G := ⟨x, Subgroup.subset_closure (by simp)⟩
  let y' : G := ⟨y, Subgroup.subset_closure (by simp)⟩
  refine ⟨G, inferInstance, inferInstance, x', y', ?_, ?_, ?_, ?_⟩
  · have h : ({x', y'} : Set G) = ((↑) : G → _) ⁻¹' {x, y} := by
      ext z
      simp [x', y', Subtype.ext_iff]
    rw [h]
    exact Subgroup.closure_closure_coe_preimage
  · simpa [x', ha] using hx
  · simpa [y', hb] using hy
  · exact (orderOf_injective G.subtype Subtype.coe_injective (x' * y')).symm.trans hxy
