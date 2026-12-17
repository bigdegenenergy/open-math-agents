import OMAStatements.S_mo_290682

namespace OMA.P_mo_290682

open OMA.S_mo_290682

private noncomputable def firstVector : OMA.S_mo_290682.Vector := ![0, 0, 1, 0]

private noncomputable def secondVector (a b : ℂ) : OMA.S_mo_290682.Vector := ![a, b, 0, 1]

private theorem pencil_independent (a b : ℂ) :
    ∃ j, minors firstVector (secondVector a b) j ≠ 0 := by
  refine ⟨(2, 3), ?_⟩
  simp [minors, firstVector, secondVector]

private noncomputable def pencil (a b : ℂ) : ChowLine :=
  lineOf firstVector (secondVector a b) (pencil_independent a b)

private theorem pencil_mem (a b : ℂ) :
    pencil a b ∈ intersectionLocus ↔ a ≠ 0 ∨ b = 0 := by
  change {x : OMA.S_mo_290682.Vector |
    x ∈ spanPair firstVector (secondVector a b) ∧ x 0 = 0 ∧ x 1 = 1}.Finite ↔ _
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨ha, hb⟩ := hbad
    subst a
    let f : ℂ → OMA.S_mo_290682.Vector := fun t => ![0, 1, t, b⁻¹]
    have hf : Function.Injective f := by
      intro t t' h
      simpa [f] using congrFun h (2 : Fin 4)
    apply Set.infinite_range_of_injective hf
    apply h.subset
    rintro _ ⟨t, rfl⟩
    refine ⟨⟨t, b⁻¹, ?_⟩, by simp [f], by simp [f]⟩
    funext j
    fin_cases j <;> simp [f, firstVector, secondVector, hb]
  · intro hgood
    apply Set.Finite.subset Set.finite_empty
    rintro _ ⟨⟨r, s, rfl⟩, h0, h1⟩
    have hsa : s * a = 0 := by simpa [firstVector, secondVector] using h0
    have hsb : s * b = 1 := by simpa [firstVector, secondVector] using h1
    have hs : s ≠ 0 := by
      rintro rfl
      simp at hsb
    rcases hgood with ha | rfl
    · exact (ha ((mul_eq_zero.mp hsa).resolve_left hs)).elim
    · simp at hsb

private noncomputable def secondPolynomial (A B : Polynomial ℂ) :
    Fin 4 → Polynomial ℂ := ![A, B, 0, 1]

private theorem eval_secondPolynomial (A B : Polynomial ℂ) (t : ℂ) (j : Fin 4) :
    (secondPolynomial A B j).eval t = secondVector (A.eval t) (B.eval t) j := by
  fin_cases j <;> simp [secondPolynomial, secondVector]

private noncomputable def restrictToPencil (A B : Polynomial ℂ)
    (f : MvPolynomial MinorIndex ℂ) : Polynomial ℂ :=
  f.eval₂ Polynomial.C fun j =>
    Polynomial.C (firstVector j.1) * secondPolynomial A B j.2 -
      Polynomial.C (firstVector j.2) * secondPolynomial A B j.1

private theorem eval_restrictToPencil (A B : Polynomial ℂ)
    (f : MvPolynomial MinorIndex ℂ) (t : ℂ) :
    (restrictToPencil A B f).eval t =
      MvPolynomial.eval (minors firstVector (secondVector (A.eval t) (B.eval t))) f := by
  change Polynomial.evalRingHom t (restrictToPencil A B f) = _
  unfold restrictToPencil
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ :=
    RingHom.ext fun c => by simp
  rw [hc]
  change MvPolynomial.eval _ f = MvPolynomial.eval _ f
  apply congrArg (fun v : MinorIndex → ℂ => MvPolynomial.eval v f)
  funext j
  simp [Function.comp_apply, minors, eval_secondPolynomial]

private theorem pencil_at_zero_of_closed (S : Set ChowLine) (hS : ChowClosed S)
    (A B : Polynomial ℂ)
    (hmem : ∀ t : ℂ, t ≠ 0 → pencil (A.eval t) (B.eval t) ∈ S) :
    pencil (A.eval 0) (B.eval 0) ∈ S := by
  obtain ⟨F, _, hF⟩ := hS
  apply (hF _ _ (pencil_independent _ _)).2
  intro f hf
  let q := restrictToPencil A B f
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
    intro t ht
    have ht0 : t ≠ 0 := by simpa using ht.2
    change (restrictToPencil A B f).eval t = 0
    rw [eval_restrictToPencil]
    exact (hF _ _ (pencil_independent _ _)).1 (hmem t ht0) f hf
  rw [← eval_restrictToPencil A B f 0]
  change q.eval 0 = 0
  simp [hq]

end OMA.P_mo_290682

open OMA.S_mo_290682 OMA.P_mo_290682 in
theorem OMA.solution : type_of% @OMA.S_mo_290682.main := by
  constructor
  · intro h
    have hzero : pencil 0 0 ∈ intersectionLocusᶜ := by
      simpa using pencil_at_zero_of_closed _ h 0 Polynomial.X (by
        intro t ht
        simp [pencil_mem, ht])
    exact hzero ((pencil_mem 0 0).2 (Or.inr rfl))
  · intro h
    have hzero : pencil 0 1 ∈ intersectionLocus := by
      simpa using pencil_at_zero_of_closed _ h Polynomial.X 1 (by
        intro t ht
        simp [pencil_mem, ht])
    simp [pencil_mem] at hzero
