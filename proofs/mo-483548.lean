import OMAStatements.S_mo_483548

open OMA.S_mo_483548

namespace OMA.P_mo_483548

lemma companion_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (companion A).map f = companion B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companion, Matrix.map_apply]

lemma companion_det_unit (A : Type) [CommRing A] : IsUnit (companion A).det := by
  simp [companion, Matrix.det_fin_two_of]

lemma companion_mem_centralizer (A : Type) [CommRing A] :
    companion A ∈ centralizerPoints A := by
  refine ⟨companion_det_unit A, ?_⟩
  intro B _ f Y hY
  rw [companion_map]
  exact hY.2.symm

lemma commutes_with_companion {A : Type} [CommRing A] {X : Mat₂ A}
    (hX : X ∈ centralizerPoints A) : X * companion A = companion A * X := by
  have h := hX.2 A (RingHom.id A) (companion A) ⟨companion_det_unit A, rfl⟩
  change X.map id * companion A = companion A * X.map id at h
  simpa only [Matrix.map_id] using h

lemma eigenvector_coordinates (a x y : ZMod 2) :
    y = x * a → x + y = y * a → x = 0 ∧ y = 0 := by
  revert a x y
  decide

end OMA.P_mo_483548

open OMA.P_mo_483548

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483548.main) := by
  intro h
  rcases h with hall | ⟨P, hP, hdiag⟩
  · let J : Mat₂ (ZMod 2) := !![0, 1; 1, 0]
    have hJ : IsUnit J.det := by simp [J, Matrix.det_fin_two_of]
    have hm := commutes_with_companion
      ((hall (ZMod 2) (RingHom.id _) J).2 hJ)
    have he := congrArg (fun X : Mat₂ (ZMod 2) => X 0 1) hm
    have hne : ¬ ((J * companion (ZMod 2)) 0 1 = (companion (ZMod 2) * J) 0 1) := by
      simp [J, companion, Matrix.mul_apply, Fin.sum_univ_two]
    exact hne he
  · obtain ⟨_, a, b, he⟩ :=
      (hdiag (ZMod 2) (RingHom.id _) (companion (ZMod 2))).1
        (companion_mem_centralizer _)
    change companion (ZMod 2) * P.map id = P.map id * !![a, 0; 0, b] at he
    rw [Matrix.map_id] at he
    have h₀ : P 1 0 = P 0 0 * a := by
      simpa [companion, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun X : Mat₂ (ZMod 2) => X 0 0) he
    have h₁ : P 0 0 + P 1 0 = P 1 0 * a := by
      simpa [companion, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun X : Mat₂ (ZMod 2) => X 1 0) he
    obtain ⟨hx, hy⟩ := eigenvector_coordinates a (P 0 0) (P 1 0) h₀ h₁
    simpa [Matrix.det_fin_two, hx, hy] using hP
