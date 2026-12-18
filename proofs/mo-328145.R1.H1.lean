import OMAReductions.R_mo_328145_R1

-- Credit: @bigdegenenergy

open Matrix
open OMA.S_mo_328145 (upperB SpringerFiber)

private abbrev G := GeneralLinearGroup (Fin 2) ℂ
private abbrev Q := G ⧸ upperB 2

private lemma mem_upper_two (x : G) : x ∈ upperB 2 ↔ x.val 1 0 = 0 := by
  change BlockTriangular x.val id ↔ _
  constructor
  · intro hx
    exact hx (show (0 : Fin 2) < 1 by decide)
  · intro hx i j hij
    fin_cases i <;> fin_cases j <;> first | exact hx | exfalso; exact (by decide : ¬ (id _ < id _)) hij

private lemma coset_one (x : G) : (x : Q) = ((1 : G) : Q) ↔ x ∈ upperB 2 := by
  constructor
  · intro hx
    have hm := (QuotientGroup.leftRel_apply (s := upperB 2)).mp (Quotient.exact hx.symm)
    simpa using hm
  · intro hx
    symm
    exact Quotient.sound ((QuotientGroup.leftRel_apply (s := upperB 2)).mpr (by simpa using hx))

private lemma fiber_subsingleton (u : G) (t : ℂ) (hu : u.val = !![1, t; 0, 1])
    (ht : t ≠ 0) : Subsingleton (SpringerFiber 2 u) := by
  have center (p : SpringerFiber 2 u) : p.val = ((1 : G) : Q) := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective p.val
    have hm := (mem_upper_two _).mp (p.property x hx)
    let y : G := x⁻¹ * u * x
    change y.val 1 0 = 0 at hm
    have he : x * y = u * x := by simp [y, ← mul_assoc]
    have em : x.val * y.val = u.val * x.val := congrArg Units.val he
    have e0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) em
    have e1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) em
    simp [hu, Matrix.mul_apply, Fin.sum_univ_two, hm] at e0 e1
    rw [← hx]
    apply (coset_one x).mpr
    apply (mem_upper_two x).mpr
    by_contra hc
    have hy : y.val 0 0 = 1 := by
      apply mul_left_cancel₀ hc
      simpa only [mul_one] using e1
    rw [hy, mul_one] at e0
    exact (mul_ne_zero ht hc) (by linear_combination -e0)
  exact ⟨fun p q => Subtype.ext ((center p).trans (center q).symm)⟩

private lemma fiber_one_not_subsingleton : ¬ Subsingleton (SpringerFiber 2 (1 : G)) := by
  intro hs
  let w : G := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])
  have point (x : G) : (x : Q) ∈ SpringerFiber 2 (1 : G) := by
    intro y _
    simp
  have he := congrArg Subtype.val (hs.elim ⟨(w : Q), point w⟩ ⟨((1 : G) : Q), point 1⟩)
  have hz := (mem_upper_two w).mp ((coset_one w).mp he)
  change (1 : ℂ) = 0 at hz
  exact one_ne_zero hz

private lemma eq_one_of_zero (u : G) (hu : u.val = !![1, u.val 0 1; 0, 1])
    (hz : u.val 0 1 = 0) : u = 1 := by
  apply Units.ext
  rw [hu, hz]
  change !![(1 : ℂ), 0; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma conj_nonzero (g h : G) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hg : g.val = !![1, a; 0, 1]) (hh : h.val = !![1, b; 0, 1]) : IsConj h g := by
  let d : G := GeneralLinearGroup.mkOfDetNeZero !![a / b, 0; 0, 1]
    (by simpa [Matrix.det_fin_two] using div_ne_zero ha hb)
  have hd : d.val = !![a / b, 0; 0, 1] := rfl
  have he : d * h = g * d := by
    apply Units.ext
    change d.val * h.val = g.val * d.val
    rw [hd, hh, hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
  exact isConj_iff.mpr ⟨d, by rw [he, mul_assoc, mul_inv_cancel, mul_one]⟩

theorem OMA.solution : OMA.R_mo_328145_R1.H1 := by
  intro g h hg hh e
  obtain ⟨e⟩ := e
  by_cases ga : g.val 0 1 = 0
  · have hg1 := eq_one_of_zero g hg ga
    by_cases hb : h.val 0 1 = 0
    · rw [hg1, eq_one_of_zero h hh hb]
    · exfalso
      have hs := fiber_subsingleton h _ hh hb
      have hs' : Subsingleton (SpringerFiber 2 g) :=
        ⟨fun p q => e.symm.injective (hs.elim (e.symm p) (e.symm q))⟩
      rw [hg1] at hs'
      exact fiber_one_not_subsingleton hs'
  · by_cases hb : h.val 0 1 = 0
    · exfalso
      have hs := fiber_subsingleton g _ hg ga
      have hs' : Subsingleton (SpringerFiber 2 h) :=
        ⟨fun p q => e.injective (hs.elim (e p) (e q))⟩
      rw [eq_one_of_zero h hh hb] at hs'
      exact fiber_one_not_subsingleton hs'
    · exact conj_nonzero g h _ _ ga hb hg hh
