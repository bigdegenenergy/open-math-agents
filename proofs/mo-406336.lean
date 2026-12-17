import OMAStatements.S_mo_406336

open OMA.S_mo_406336

namespace OMA.P_mo_406336

theorem app {R : Type} [CommRing R] (l₁ l₂ : List R) (T : R) :
    eulerPoly (l₁ ++ l₂) T = eulerPoly l₁ T * eulerPoly l₂ T := by
  induction l₁ with
  | nil => simp [eulerPoly]
  | cons a as ih => simp only [List.cons_append, eulerPoly, ih]; ring

theorem one {R : Type} [CommRing R] (l : List R) (T : R) :
    eulerPoly (twistParams (1 : R) l) T = eulerPoly l T := by
  induction l with
  | nil => simp [twistParams, eulerPoly]
  | cons a as ih =>
    simp only [twistParams, List.map_cons, eulerPoly] at ih ⊢
    rw [ih]; ring

theorem sqr {R : Type} [CommRing R] (l : List R) (T : R) :
    eulerPoly (l.map (fun a => a * a)) (T * T)
      = eulerPoly l T * eulerPoly (twistParams (-1 : R) l) T := by
  induction l with
  | nil => simp [twistParams, eulerPoly]
  | cons a as ih =>
    simp only [twistParams, List.map_cons, eulerPoly] at ih ⊢
    rw [ih]; ring

theorem negsq {R : Type} [CommRing R] (l : List R) (T : R) :
    eulerPoly ((twistParams (-1 : R) l).map (fun a => a * a)) T
      = eulerPoly (l.map (fun a => a * a)) T := by
  induction l with
  | nil => simp [twistParams, eulerPoly]
  | cons a as ih =>
    simp only [twistParams, List.map_cons, eulerPoly] at ih ⊢
    rw [ih]; ring

theorem part1 {R : Type} [CommRing R] (s : SplitType) (α : List R) (T : R) :
    baseChangeEuler s α T = eulerPoly α T * eulerPoly (twistParams (quadSign s) α) T := by
  cases s with
  | split => simp only [baseChangeEuler, quadSign, one]
  | inert => simp only [baseChangeEuler, quadSign, sqr]

end OMA.P_mo_406336

open OMA.P_mo_406336 in
theorem OMA.solution : type_of% @OMA.S_mo_406336.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ s α T
    exact part1 s α T
  · intro R _ s α T
    cases s with
    | split => simp only [baseChangeEuler, quadSign, one]
    | inert => simp only [baseChangeEuler, quadSign, negsq]
  · intro R _ β₁ β₂ T
    refine ⟨?_, ?_⟩
    · simp only [automorphicIndEuler, app]
    · simp only [automorphicIndEuler, app]; ring
  · intro R _ β₁ β₂ γ T
    refine ⟨?_, ?_⟩
    · simp only [automorphicIndEuler]
      rw [show (-T) * (-T) = T * T by ring]
    · intro h
      simp only [automorphicIndEuler, h, app, sqr]
  · intro R _ s α T
    rw [app]; exact part1 s α T
