import OMAStatements.S_mo_207544

namespace OMA.P_mo_207544

open OMA.S_mo_207544

private theorem noPerfectPushforward {R A : Type} [CommRing R] [Nontrivial R]
    [CommRing A] [Algebra R A] {n : ℕ} (hA : A ≃ₗ[R] (Fin 2 → R)) (hn : 0 < n)
    (p : PushforwardPairing R A n) : ¬ Function.Bijective p := by
  letI : Module.Free R A := Module.Free.of_equiv hA.symm
  letI : Module.Finite R A := Module.Finite.equiv hA.symm
  have rankA : Module.finrank R A = 2 := by
    rw [hA.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have rankV : Module.finrank R (Fin n → A) = n * 2 := by
    rw [Module.finrank_pi_fintype]
    simp [rankA, Finset.sum_const, nsmul_eq_mul]
  intro hp
  have ranks := (LinearEquiv.ofBijective p hp).finrank_eq
  rw [Module.finrank_linearMap, rankV, rankA] at ranks
  omega

private theorem compatible_changeFrame {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] {n : ℕ} (σ : A ≃ₐ[R] A) (G : Matrix.SpecialLinearGroup (Fin n) A)
    (p : PushforwardPairing R A n) :
    Compatible σ (changeFrame G p) ↔ Compatible σ p := by
  let g : (Fin n → A) ≃ₗ[A] (Fin n → A) := G.toLin'
  have applyFrame (v w : Fin n → A) : changeFrame G p v w = p (g v) (g w) := rfl
  constructor
  · rintro ⟨balance, symmetry⟩
    constructor
    · intro a v w
      simpa only [applyFrame, map_smul, LinearEquiv.apply_symm_apply] using
        balance a (g.symm v) (g.symm w)
    · intro v w
      simpa only [applyFrame, LinearEquiv.apply_symm_apply] using
        symmetry (g.symm v) (g.symm w)
  · rintro ⟨balance, symmetry⟩
    constructor
    · intro a v w
      simpa only [applyFrame, map_smul] using balance a (g v) (g w)
    · intro v w
      simpa only [applyFrame] using symmetry (g v) (g w)

end OMA.P_mo_207544

open OMA.S_mo_207544 OMA.P_mo_207544 in
theorem OMA.solution : type_of% @OMA.S_mo_207544.main := by
  intro R A _ _ _ n _ hA hn σ _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, _, hp⟩
    exact noPerfectPushforward hA hn p hp
  · let e := (LinearEquiv.piRing A A (Fin n) A).symm
    exact ⟨e.toLinearMap, e.bijective⟩
  · intro G p q
    refine ⟨?_, compatible_changeFrame σ G p⟩
    constructor
    · rintro rfl v w
      rfl
    · intro h
      exact LinearMap.ext fun v => LinearMap.ext fun w => h v w
