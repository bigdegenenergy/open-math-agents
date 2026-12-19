import OMAStatements.S_mo_422918

open OMA.S_mo_422918

namespace OMA.P_mo_422918

section Charts

open MvPolynomial

private lemma exceptional_jacobian {K : Type*} [Field K] (G : OMA.S_mo_422918.Poly K) (z d : K) :
    singular ((X 0 : OMA.S_mo_422918.Poly K) ^ 2 + X 2 * G) ![0, z, 0, d] ↔
      eval ![0, z, 0, d] G = 0 := by
  constructor
  · intro h
    simpa [pderiv_pow, pderiv_mul] using h.2 2
  · intro h
    refine ⟨by simp, fun i => ?_⟩
    simp [pderiv_pow, pderiv_mul, h]

private lemma conic_jacobian {K : Type*} [Field K] (A B : Binary K)
    (swapLine swapDir : Bool) (H J : OMA.S_mo_422918.Poly K) (z d : K) :
    let Y := if swapLine then 1 else z
    let Z := if swapLine then z else 1
    let s := if swapDir then d else 1
    let t := if swapDir then 1 else d
    singular (conicChart A B swapLine swapDir H J) ![0, z, 0, d] ↔
      (A.pencil B s t).val Y Z = 0 := by
  unfold conicChart
  rw [exceptional_jacobian]
  cases swapLine <;> cases swapDir <;>
    simp [binaryChart, Binary.pencil, Binary.val] <;>
    ring_nf

private lemma affine_jacobian {K : Type*} [Field K] (p : Fin 4 → K) :
    ¬singular (affineChart false) p ∧
      (singular (affineChart true) p ↔ p 0 = 0 ∧ p 2 = 0 ∧ p 3 = 0) := by
  constructor
  · intro h
    have h2 := h.2 2
    simp [affineChart, Derivation.map_sub, pderiv_X, smul_eq_mul] at h2
  · constructor
    · intro h
      have h2 := h.2 2
      have h3 := h.2 3
      have hy : p 2 = 0 := by
        simpa [affineChart, Derivation.map_sub, pderiv_mul, pderiv_pow,
          pderiv_X, smul_eq_mul] using h3
      have hd : p 3 = 0 := by
        simpa [affineChart, Derivation.map_sub, pderiv_mul, pderiv_pow,
          pderiv_X, smul_eq_mul] using h2
      have hsq : p 0 ^ 2 = 0 := by simpa [affineChart, hy] using h.1
      exact ⟨sq_eq_zero_iff.mp hsq, hy, hd⟩
    · rintro ⟨hx, hy, hd⟩
      refine ⟨by simp [affineChart, hx, hy], fun i => ?_⟩
      simp [affineChart, Derivation.map_sub, smul_eq_mul, hx, hy, hd]

end Charts

section Pencil

open Polynomial

private lemma eval_pencil {K : Type*} [Field K] (A B : Binary K) (s t Y Z : K) :
    (A.pencil B s t).val Y Z = s * A.val Y Z + t * B.val Y Z := by
  unfold Binary.pencil Binary.val
  dsimp
  ring

private lemma factors {K : Type*} [Field K] [IsAlgClosed K] (q : Binary K)
    (hq : q.Nonzero) :
    ∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) ∧
      ∀ Y Z, q.val Y Z = (a * Y + b * Z) * (c * Y + d * Z) := by
  by_cases ha : q.a = 0
  · refine ⟨0, 1, q.b, q.c, Or.inr one_ne_zero, hq.resolve_left (not_ne_iff.mpr ha), fun Y Z => ?_⟩
    simp [Binary.val, ha]
    ring
  · let f := C q.a * X ^ 2 + C q.b * X + C q.c
    have hc : f.coeff 2 = q.a := by
      simp [f, coeff_C_mul]
    have hdeg : f.degree ≠ 0 := by
      intro h
      apply ha
      rw [← hc]
      apply coeff_eq_zero_of_degree_lt
      rw [h]
      norm_num
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hdeg
    have hroot : q.a * r ^ 2 + q.b * r + q.c = 0 := by
      simpa [f, IsRoot.def] using hr
    refine ⟨1, -r, q.a, q.b + q.a * r, Or.inl one_ne_zero, Or.inl ha, fun Y Z => ?_⟩
    unfold Binary.val
    linear_combination Z ^ 2 * hroot

private lemma projective_zero {K : Type*} [Field K] [IsAlgClosed K] (q : Binary K) :
    ∃ Y Z, (Y ≠ 0 ∨ Z ≠ 0) ∧ q.val Y Z = 0 := by
  by_cases h : q.Nonzero
  · obtain ⟨a, b, c, d, hab, _, hfac⟩ := factors q h
    refine ⟨-b, a, ?_, ?_⟩
    · rcases hab with ha | hb
      · exact Or.inr ha
      · exact Or.inl (neg_ne_zero.mpr hb)
    · rw [hfac]
      have he : a * -b + b * a = 0 := by ring
      rw [he, zero_mul]
  · unfold Binary.Nonzero at h
    push Not at h
    exact ⟨1, 0, Or.inl one_ne_zero, by simp [Binary.val, h.1]⟩

private lemma pencil_nonzero {K : Type*} [Field K] [IsAlgClosed K]
    (A B : Binary K) (h : NoCommonZero A B) (s t : K) (hst : s ≠ 0 ∨ t ≠ 0) :
    (A.pencil B s t).Nonzero := by
  by_contra hn
  have hz (Y Z : K) : s * A.val Y Z + t * B.val Y Z = 0 := by
    rw [← eval_pencil]
    change ¬ (_ ≠ 0 ∨ _ ≠ 0 ∨ _ ≠ 0) at hn
    push Not at hn
    simp [Binary.val, hn.1, hn.2.1, hn.2.2]
  rcases hst with hs | ht
  · obtain ⟨Y, Z, hp, hB⟩ := projective_zero B
    have he := (h Y Z hp).resolve_right (not_ne_iff.mpr hB)
    have hh := hz Y Z
    rw [hB, mul_zero, add_zero] at hh
    exact (mul_ne_zero hs he) hh
  · obtain ⟨Y, Z, hp, hA⟩ := projective_zero A
    have he := (h Y Z hp).resolve_left (not_ne_iff.mpr hA)
    have hh := hz Y Z
    rw [hA, mul_zero, zero_add] at hh
    exact (mul_ne_zero ht he) hh

private lemma direction {K : Type*} [Field K] (A B : Binary K)
    (h : NoCommonZero A B) (Y Z : K) (hp : Y ≠ 0 ∨ Z ≠ 0) :
    ∃ s t, (s ≠ 0 ∨ t ≠ 0) ∧
      ∀ u v, (A.pencil B u v).val Y Z = 0 ↔ u * t = v * s := by
  refine ⟨-B.val Y Z, A.val Y Z, ?_, fun u v => ?_⟩
  · rcases h Y Z hp with hA | hB
    · exact Or.inr hA
    · exact Or.inl (neg_ne_zero.mpr hB)
  · rw [eval_pencil, mul_neg, add_eq_zero_iff_eq_neg]

private lemma disc_of_repeated {K : Type*} [Field K] (q : Binary K) (h : Repeated q) :
    q.disc = 0 := by
  obtain ⟨a, b, c, d, _, _, hf, hdet⟩ := h
  have ha : q.a = a * c := by simpa [Binary.val] using hf 1 0
  have hc : q.c = b * d := by simpa [Binary.val] using hf 0 1
  have hs : q.a + q.b + q.c = (a + b) * (c + d) := by
    simpa [Binary.val] using hf 1 1
  have hb : q.b = a * d + b * c := by linear_combination hs - ha - hc
  rw [Binary.disc, ha, hb, hc]
  linear_combination (a * d - b * c) * hdet

private lemma square_coeffs {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (q : Binary K) (hq : q.Nonzero) (hd : q.disc = 0) :
    ∃ k a b : K, k ≠ 0 ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      q = ⟨k * a ^ 2, 2 * k * a * b, k * b ^ 2⟩ := by
  obtain ⟨A, B, C⟩ := q
  change A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 at hq
  change B ^ 2 - 4 * A * C = 0 at hd
  by_cases ha : A = 0
  · subst A
    have hb : B = 0 := sq_eq_zero_iff.mp (by simpa using hd : B ^ 2 = 0)
    subst B
    refine ⟨C, 0, 1, (hq.resolve_left (not_ne_iff.mpr rfl)).resolve_left (not_ne_iff.mpr rfl), Or.inr one_ne_zero, ?_⟩
    simp
  · refine ⟨A, 1, B / (2 * A), ha, Or.inl one_ne_zero, ?_⟩
    congr 1
    · simp
    · field_simp
    · field_simp
      linear_combination -hd

private noncomputable def discPoly {K : Type*} [Field K] (A B : Binary K) : Polynomial K :=
  C A.disc + C (2 * A.b * B.b - 4 * (A.a * B.c + B.a * A.c)) * X +
    C B.disc * X ^ 2

private lemma eval_disc {K : Type*} [Field K] (A B : Binary K) (d : K) :
    (discPoly A B).eval d = (A.pencil B 1 d).disc := by
  simp [discPoly, Binary.disc, Binary.pencil]
  ring

private lemma discPoly_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    (A B : Binary K) (h : NoCommonZero A B) (h2 : (2 : K) ≠ 0) :
    discPoly A B ≠ 0 := by
  intro hz
  have hA : A.disc = 0 := by
    simpa [discPoly] using congrArg (fun f : Polynomial K => f.eval 0) hz
  have hB : B.disc = 0 := by
    simpa [discPoly, coeff_C_mul, coeff_C, coeff_X] using
      congrArg (fun f : Polynomial K => f.coeff 2) hz
  have hsum : (A.pencil B 1 1).disc = 0 := by rw [← eval_disc, hz, eval_zero]
  have hAn : A.Nonzero := by
    simpa [Binary.pencil, Binary.Nonzero] using pencil_nonzero A B h 1 0 (Or.inl one_ne_zero)
  have hBn : B.Nonzero := by
    simpa [Binary.pencil, Binary.Nonzero] using pencil_nonzero A B h 0 1 (Or.inr one_ne_zero)
  obtain ⟨k, a, b, hk, hab, rfl⟩ := square_coeffs h2 A hAn hA
  obtain ⟨l, c, d, hl, _, rfl⟩ := square_coeffs h2 B hBn hB
  have hfour : (4 : K) ≠ 0 := by
    convert mul_ne_zero h2 h2 using 1
    norm_num
  have hp : -(4 : K) * k * l * (a * d - b * c) ^ 2 = 0 := by
    simp only [Binary.pencil, Binary.disc, one_mul] at hsum
    linear_combination hsum
  have hdet : a * d - b * c = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr hfour) hk) hl))
  have hn : -b ≠ 0 ∨ a ≠ 0 := hab.elim Or.inr (fun hb => Or.inl (neg_ne_zero.mpr hb))
  rcases h (-b) a hn with hleft | hright
  · apply hleft
    unfold Binary.val
    dsimp
    ring
  · apply hright
    unfold Binary.val
    dsimp
    linear_combination l * (a * d - b * c) * hdet

private lemma finite_repeated {K : Type*} [Field K] [IsAlgClosed K]
    (A B : Binary K) (h : NoCommonZero A B) (h2 : (2 : K) ≠ 0) :
    Set.Finite {p : Option K |
      Repeated (match p with
        | none => A.pencil B 0 1
        | some d => A.pencil B 1 d)} := by
  have hf := finite_setOfPred_isRoot (discPoly_ne_zero A B h h2)
  refine ((Set.finite_singleton (none : Option K)).union (hf.image some)).subset ?_
  intro p hp
  cases p with
  | none => exact Or.inl rfl
  | some d =>
    refine Or.inr ⟨d, ?_, rfl⟩
    change (discPoly A B).eval d = 0
    rw [eval_disc]
    exact disc_of_repeated _ hp

end Pencil

private lemma double_line_ideal {R : Type*} [CommRing R] (x u v A B : R)
    (h : x ^ 2 + u * A + v * B = 0) (hB : IsUnit B) :
    Ideal.span ({u, v} : Set R) = Ideal.span ({u, x ^ 2} : Set R) := by
  obtain ⟨b, rfl⟩ := hB
  have hi : (↑b⁻¹ : R) * ↑b = 1 := Units.inv_mul b
  have hv : (-A * ↑b⁻¹) * u + (-↑b⁻¹ : R) * x ^ 2 = v := by
    linear_combination -(↑b⁻¹ : R) * h + v * hi
  have hx : -A * u + (-↑b : R) * v = x ^ 2 := by
    linear_combination -h
  apply le_antisymm <;> apply Ideal.span_le.mpr <;> intro r hr
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mem_span_pair.mpr ⟨_, _, hv⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mem_span_pair.mpr ⟨_, _, hx⟩

theorem solve : type_of% @OMA.S_mo_422918.main := by
  refine ⟨conic_jacobian, ?_, affine_jacobian, ?_⟩
  · intro K _ _ A B h
    exact ⟨direction A B h, fun s t hp => factors _ (pencil_nonzero A B h s t hp),
      finite_repeated A B h⟩
  · intro R _ x u v A B h
    refine ⟨double_line_ideal x u v A B h, fun hA => ?_⟩
    rw [Ideal.span_pair_comm (x := u) (y := v)]
    exact double_line_ideal x v u B A (by linear_combination h) hA

end OMA.P_mo_422918

theorem OMA.solution : type_of% @OMA.S_mo_422918.main := OMA.P_mo_422918.solve
