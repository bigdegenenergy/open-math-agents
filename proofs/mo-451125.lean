import OMAStatements.S_mo_451125

namespace OMA.P_mo_451125

open OMA.S_mo_451125

/-- At the point `(-1, 1)` of the complex torus, an alleged lift must square
to the identity. Its projective class and determinant force the opposite. -/
lemma noLiftAtIdentity
    (h : DelignePoints →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ¬ IsLift 1 h := by
  intro hlift
  let e : DelignePoints := (-1, 1)
  have he : e * e = 1 := by
    apply Prod.ext
    · apply Units.ext
      change (-1 : ℂ) * (-1) = 1
      norm_num
    · change (1 : ℂˣ) * 1 = 1
      exact one_mul _
  have hrep : rotationRep e = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
    have ha : ((-1 : ℂ) + 1) / 2 = 0 := by norm_num
    have hb : ((1 : ℂ) - (-1)) * Complex.I / 2 = Complex.I := by ring
    change !![((-1 : ℂ) + 1) / 2, -((1 - (-1)) * Complex.I / 2);
      (1 - (-1)) * Complex.I / 2, ((-1 : ℂ) + 1) / 2] = _
    rw [ha, hb]
  obtain ⟨c, hc⟩ := hlift.2.2 e
  have hg : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)
  have hmatrix : (h e : Matrix (Fin 2) (Fin 2) ℂ) =
      (c : ℂ) • !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
    simpa only [hg, Matrix.mul_one, Matrix.one_mul, hrep] using hc
  have hsquare : (h e : Matrix (Fin 2) (Fin 2) ℂ) * (h e : Matrix (Fin 2) (Fin 2) ℂ) =
      1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, he, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  have hdet := Matrix.SpecialLinearGroup.det_coe (h e)
  rw [hmatrix, Matrix.det_fin_two] at hdet
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hsquare
  change ((h e : Matrix (Fin 2) (Fin 2) ℂ) * (h e : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 =
    (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at hentry
  rw [hmatrix] at hentry
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at hdet hentry
  have hcontr : (0 : ℂ) = 2 := by linear_combination hdet + hentry
  norm_num at hcontr

end OMA.P_mo_451125

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451125.main) := by
  intro h
  obtain ⟨f, hf⟩ := h 1 (by simp)
  exact OMA.P_mo_451125.noLiftAtIdentity f hf
