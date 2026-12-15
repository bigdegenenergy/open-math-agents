import OMAStatements.S_mo_353514

open OMA.S_mo_353514

namespace OMA.P_mo_353514

theorem size_min (t : Term) : 2 ≤ size t := by
  cases t <;> simp [size] <;> omega

theorem closed_min (t : Term) (h : ClosedAt 0 t) : 4 ≤ size t := by
  cases t with
  | var n =>
    change n < 0 at h
    omega
  | lam t =>
    have := size_min t
    simp [size]
    omega
  | app t u =>
    have := size_min t
    have := size_min u
    simp [size]
    omega

theorem small_closed (t : Term) (hc : ClosedAt 0 t) (hs : size t ≤ 7) :
    t = .lam (.var 0) ∨ t = .lam (.lam (.var 0)) ∨ t = .lam (.lam (.var 1)) := by
  cases t with
  | var n =>
    change n < 0 at hc
    omega
  | app t u =>
    change ClosedAt 0 t ∧ ClosedAt 0 u at hc
    have := closed_min t hc.1
    have := closed_min u hc.2
    simp [size] at hs
    omega
  | lam t =>
    cases t with
    | var n =>
      change n < 1 at hc
      have hn : n = 0 := by omega
      subst n
      exact Or.inl rfl
    | app t u =>
      have := size_min t
      have := size_min u
      simp [size] at hs
      omega
    | lam t =>
      cases t with
      | var n =>
        change n < 2 at hc
        have hn : n = 0 ∨ n = 1 := by omega
        rcases hn with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      | lam t =>
        have := size_min t
        simp [size] at hs
        omega
      | app t u =>
        have := size_min t
        have := size_min u
        simp [size] at hs
        omega

theorem var_normal (n : ℕ) : IsNormal (.var n) := by
  intro u h
  cases h

theorem lam_normal {t : Term} (hn : IsNormal t) : IsNormal (.lam t) := by
  intro u h
  cases h with
  | lam h => exact hn _ h

theorem body_normal : IsNormal (.app (.var 0) (.var 0)) := by
  intro u h
  cases h with
  | appL h => cases h
  | appR h => cases h

theorem omega_step {u : Term} (h : Step omegaTerm u) : u = omegaTerm := by
  unfold omegaTerm at h ⊢
  cases h with
  | beta => rfl
  | appL h => exact (lam_normal body_normal _ h).elim
  | appR h => exact (lam_normal body_normal _ h).elim

theorem omega_reachable {u : Term} (h : Relation.ReflTransGen Step omegaTerm u) :
    u = omegaTerm := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    rw [ih] at h
    exact omega_step h

end OMA.P_mo_353514

open OMA.P_mo_353514

theorem OMA.solution : type_of% @OMA.S_mo_353514.main := by
  refine ⟨?_, ?_, lam_normal (var_normal 0), ?_, lam_normal (lam_normal (var_normal 0)),
    ?_, lam_normal (lam_normal (var_normal 1)), ?_⟩
  · intro t hc
    by_cases hs : size t ≤ 7
    · rcases small_closed t hc hs with rfl | rfl | rfl <;> decide
    · omega
  · intro t
    constructor
    · rintro ⟨hc, hs⟩
      rcases small_closed t hc (by omega) with rfl | rfl | rfl <;> simp [size] at *
    · rintro rfl
      exact ⟨by simp [ClosedAt], by decide⟩
  · intro t
    constructor
    · rintro ⟨hc, hs⟩
      rcases small_closed t hc (by omega) with rfl | rfl | rfl <;> simp [size] at *
    · rintro rfl
      exact ⟨by simp [ClosedAt], by decide⟩
  · intro t
    constructor
    · rintro ⟨hc, hs⟩
      rcases small_closed t hc (by omega) with rfl | rfl | rfl <;> simp [size] at *
    · rintro rfl
      exact ⟨by simp [ClosedAt], by decide⟩
  · refine ⟨?_, by decide, fun _ h => omega_reachable h, ?_⟩
    · change ((0 < 1 ∧ 0 < 1) ∧ (0 < 1 ∧ 0 < 1))
      decide
    · rintro ⟨u, h, hn⟩
      have he := omega_reachable h
      subst u
      apply hn omegaTerm
      exact Step.beta _ _
