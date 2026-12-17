import OMAStatements.S_mo_22335

open OMA.S_mo_22335

open AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_22335

lemma noHom (φ : ℂ →+* ℝ) : False := by
  have h : φ Complex.I * φ Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (φ Complex.I)]

instance subX : Subsingleton (Spec (CommRingCat.of ℂ)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))

instance subY : Subsingleton (Spec (CommRingCat.of ℝ)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum ℝ))

lemma flatProj : Flat (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
  rw [Flat.SpecMap_iff]
  exact .of_isField (Field.toIsField ℝ) _

lemma surjProj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) :=
  ⟨fun _ => ⟨(default : PrimeSpectrum ℂ), Subsingleton.elim _ _⟩⟩

end OMA.P_mo_22335

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22335.main) := by
  intro h
  obtain ⟨g, -⟩ := h _ _ (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))
    OMA.P_mo_22335.flatProj OMA.P_mo_22335.surjProj
    (Spec (CommRingCat.of ℂ)) (𝟙 _)
    (fun x x' _ => by
      have e : x = x' := Subsingleton.elim x x'
      subst e
      rfl)
  exact OMA.P_mo_22335.noHom (Spec.preimage g).hom
