import OMAReductions.R_mo_403657_R1

/- Credit: @bigdegenenergy -/

open OMA.S_mo_403657

namespace OMA.Mo403657Fixed

private abbrev fixed (t : ℤ) : EncodedQuadraticInput :=
  (3, [1, 0, 0, 0, -1, 0, 0, 0, 1], t)

private theorem fixedEntry (t : ℤ) (i j : Fin 3) :
    encodedEntry (fixed t) i j =
      if i = j then (if i = 1 then -1 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem fixedBilinear (t : ℤ) (x y : Fin 3 → ℝ) :
    encodedRealBilinearForm (fixed t) x y =
      x 0 * y 0 - x 1 * y 1 + x 2 * y 2 := by
  simp only [encodedRealBilinearForm, Fin.sum_univ_three, fixedEntry]
  norm_num [Fin.ext_iff, Fin.val_ofNat] <;> ring

private theorem fixedQuadratic (t : ℤ) (x : Fin 3 → ℤ) :
    encodedIntegerQuadraticForm (fixed t) x = x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 := by
  simp only [encodedIntegerQuadraticForm, Fin.sum_univ_three, fixedEntry]
  norm_num [Fin.ext_iff, Fin.val_ofNat] <;> ring

private theorem fixedSignature (t : ℤ) : IsEncodedHyperbolicInput (fixed t) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have h0 := hx (![1, 0, 0])
    have h1 := hx (![0, 1, 0])
    have h2 := hx (![0, 0, 1])
    simp [fixedBilinear] at h0 h1 h2
    funext i
    fin_cases i <;> assumption
  · refine ⟨![0, 1, 0], ?_, ?_⟩
    · rw [encodedRealQuadraticForm, fixedBilinear]
      change (0 : ℝ) * 0 - 1 * 1 + 0 * 0 < 0
      norm_num
    · intro x hx ho
      have h1 : x 1 = 0 := by simpa [fixedBilinear] using ho
      rw [encodedRealQuadraticForm, fixedBilinear, h1]
      by_contra! h
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 0)]
      have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 0)]
      apply hx
      funext i
      fin_cases i <;> assumption

private theorem fixedRepresents (t : ℤ) : EncodedRepresentsTarget (fixed t) := by
  change ∃ x : Fin 3 → ℤ, encodedIntegerQuadraticForm (fixed t) x = t
  by_cases h : t % 2 = 0
  · refine ⟨![t / 2, t / 2 - 1, 1], ?_⟩
    rw [fixedQuadratic]
    change (t / 2) ^ 2 - (t / 2 - 1) ^ 2 + (1 : ℤ) ^ 2 = t
    calc
      _ = 2 * (t / 2) := by ring
      _ = t := by omega
  · refine ⟨![t / 2 + 1, t / 2, 0], ?_⟩
    rw [fixedQuadratic]
    change (t / 2 + 1) ^ 2 - (t / 2) ^ 2 + (0 : ℤ) ^ 2 = t
    calc
      _ = 2 * (t / 2) + 1 := by ring
      _ = t := by omega

private theorem gate : ComputablePred fun input : EncodedQuadraticInput =>
    (input.1, input.2.1) = (3, [1, 0, 0, 0, -1, 0, 0, 0, 1]) := by
  have h : Primrec (fun input : EncodedQuadraticInput => (input.1, input.2.1)) :=
    Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
  exact (Primrec.eq.comp h (Primrec.const _)).computablePred

end OMA.Mo403657Fixed

open OMA.Mo403657Fixed in
theorem OMA.solution : OMA.R_mo_403657_R1.H1 := by
  unfold OMA.R_mo_403657_R1.H1
  apply gate.of_eq
  rintro ⟨n, entries, t⟩
  constructor
  · intro h
    have hn := congrArg Prod.fst h
    have he := congrArg Prod.snd h
    dsimp at hn he
    subst n
    subst entries
    exact ⟨rfl, fixedSignature t, fixedRepresents t⟩
  · exact And.left
