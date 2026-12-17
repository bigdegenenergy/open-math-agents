import OMAStatements.S_mo_406669

open OMA.S_mo_406669

namespace OMA.P_mo_406669

private def weight (i : Fin 3) : ℂ := (i.val : ℂ)

private theorem weight_injective : Function.Injective weight := by
  intro i j h
  apply Fin.ext
  change (i.val : ℂ) = (j.val : ℂ) at h
  exact_mod_cast h

private def A : Conic := Matrix.diagonal weight

private def B : Conic := Matrix.diagonal fun _ => 1

private def coefficient (p : Fin 2 → ℂ) (i : Fin 3) : ℂ :=
  p 0 * weight i + p 1

private theorem member_mulVec (p : Fin 2 → ℂ) (x : Fin 3 → ℂ) (i : Fin 3) :
    (member A B p).mulVec x i = coefficient p i * x i := by
  rw [member, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, A, B]
  simp [coefficient, smul_eq_mul, Pi.smul_apply, Matrix.mulVec_diagonal, add_mul, mul_assoc]

private theorem B_mulVec (x : Fin 3 → ℂ) : B.mulVec x = x := by
  funext i
  rw [B, Matrix.mulVec_diagonal, one_mul]

private def representative (i : Fin 3) : Fin 2 → ℂ := ![1, -weight i]

private theorem representative_ne_zero (i : Fin 3) : representative i ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [representative] at h0

private noncomputable def parameter (i : Fin 3) : Parameter :=
  Projectivization.mk ℂ (representative i) (representative_ne_zero i)

private theorem parameter_injective : Function.Injective parameter := by
  intro i j h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ
    (representative i) (representative j)
    (representative_ne_zero i) (representative_ne_zero j)).mp h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [representative, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [h0, one_mul] at h1
  exact weight_injective h1.symm

private theorem pivot_of_kernel {p : Fin 2 → ℂ} {x : Fin 3 → ℂ}
    (hx : x ≠ 0) (hk : (member A B p).mulVec x = 0) :
    ∃ i, x i ≠ 0 ∧ coefficient p i = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have he := congrFun hk i
  rw [member_mulVec] at he
  exact ⟨i, hi, (mul_eq_zero.mp he).resolve_right hi⟩

private theorem first_ne_zero {p : Fin 2 → ℂ} {i : Fin 3}
    (hp : p ≠ 0) (hi : coefficient p i = 0) : p 0 ≠ 0 := by
  intro h0
  have h1 : p 1 = 0 := by simpa [coefficient, h0] using hi
  apply hp
  funext j
  fin_cases j
  · exact h0
  · exact h1

private theorem coefficient_zero_iff {p : Fin 2 → ℂ} {i : Fin 3}
    (hp : p ≠ 0) (hi : coefficient p i = 0) (j : Fin 3) :
    coefficient p j = 0 ↔ j = i := by
  refine ⟨fun hj => ?_, fun h => h.symm ▸ hi⟩
  apply weight_injective
  exact mul_left_cancel₀ (first_ne_zero hp hi)
    (add_right_cancel (show p 0 * weight j + p 1 = p 0 * weight i + p 1 from
      hj.trans hi.symm))

private theorem eq_smul_representative {p : Fin 2 → ℂ} {i : Fin 3}
    (hi : coefficient p i = 0) : p = p 0 • representative i := by
  have h1 : p 1 = -(p 0 * weight i) := by
    unfold coefficient at hi
    linear_combination hi
  funext j
  fin_cases j
  · simp [representative, Pi.smul_apply, smul_eq_mul]
  · simpa [representative, Pi.smul_apply, smul_eq_mul, mul_neg] using h1

private def axis (i : Fin 3) : Fin 3 → ℂ := Pi.single i 1

private theorem axis_ne_zero (i : Fin 3) : axis i ≠ 0 := by
  intro h
  have h0 := congrFun h i
  simp [axis] at h0

private theorem kernel_span {p : Fin 2 → ℂ} {i : Fin 3}
    (hp : p ≠ 0) (hi : coefficient p i = 0) (x : Fin 3 → ℂ) :
    (member A B p).mulVec x = 0 ↔ ∃ c : ℂ, x = c • axis i := by
  constructor
  · intro h
    refine ⟨x i, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst j
      simp [axis]
    · have hj := congrFun h j
      rw [member_mulVec] at hj
      have hxj : x j = 0 :=
        (mul_eq_zero.mp hj).resolve_left (mt (coefficient_zero_iff hp hi j).mp hji)
      simp [axis, Pi.single_eq_of_ne hji, hxj]
  · rintro ⟨c, rfl⟩
    funext j
    rw [member_mulVec]
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp [axis, Pi.single_eq_of_ne hji]

private theorem singular_eq :
    singularParameters A B = Set.range parameter := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl, x, hx, hk⟩
    obtain ⟨i, _, hi⟩ := pivot_of_kernel hx hk
    refine ⟨i, ?_⟩
    symm
    exact (Projectivization.mk_eq_mk_iff' ℂ p (representative i)
      hp (representative_ne_zero i)).mpr ⟨p 0, (eq_smul_representative hi).symm⟩
  · rintro ⟨i, rfl⟩
    have hi : coefficient (representative i) i = 0 := by
      simp [coefficient, representative]
    refine ⟨representative i, representative_ne_zero i, rfl, axis i, axis_ne_zero i, ?_⟩
    exact (kernel_span (representative_ne_zero i) hi (axis i)).mpr ⟨1, by simp⟩

private theorem lefschetz : IsLefschetz A B := by
  refine ⟨Matrix.isSymm_diagonal _, Matrix.isSymm_diagonal _, ?_, ?_, ?_, ?_⟩
  · intro p hp h
    have hz (i : Fin 3) : coefficient p i = 0 := by
      have hm := member_mulVec p (fun _ => 1) i
      simpa [h] using hm.symm
    have hf := (coefficient_zero_iff hp (hz 0) 1).mp (hz 1)
    exact (by decide : (1 : Fin 3) ≠ 0) hf
  · intro x hx _ hB p hp h
    obtain ⟨i, hxi, hi⟩ := pivot_of_kernel hx h
    obtain ⟨c, hc⟩ := (kernel_span hp hi x).mp h
    have hci : x i = c := by simp [hc, axis]
    have hd : dotProduct x (B.mulVec x) = x i * x i := by
      rw [B_mulVec]
      conv_lhs => arg 2; rw [hc]
      simp only [axis, ← Pi.single_smul, smul_eq_mul, mul_one, dotProduct_single, ← hci]
    rw [hd] at hB
    exact hxi ((mul_eq_zero.mp hB).elim id id)
  · intro p hp ⟨x, hx, hk⟩
    obtain ⟨i, _, hi⟩ := pivot_of_kernel hx hk
    exact ⟨axis i, axis_ne_zero i, kernel_span hp hi⟩
  · rw [singular_eq]
    exact Set.finite_range _

theorem odd_count : (singularParameters A B).ncard = 3 := by
  rw [singular_eq, Set.ncard_range_of_injective parameter_injective]
  simp

end OMA.P_mo_406669

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406669.main) := by
  intro h
  have he := h _ _ OMA.P_mo_406669.lefschetz
  rw [OMA.P_mo_406669.odd_count] at he
  obtain ⟨n, hn⟩ := he
  omega
