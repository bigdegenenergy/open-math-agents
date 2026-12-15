import OMAStatements.S_mo_250532
import Mathlib.Tactic.Linarith

open OMA.S_mo_250532

theorem OMA.solution : type_of% @OMA.S_mo_250532.main := by
  intro M Γ _ _ _ iso sep
  let F (x y : M) : ℝ := ⨅ g : Γ, dist x (g • y)
  have term (x y : M) (g : Γ) : F x y ≤ dist x (g • y) := by
    apply ciInf_le _ g
    refine ⟨0, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact dist_nonneg
  have nonneg (x y : M) : 0 ≤ F x y :=
    le_ciInf fun _ => dist_nonneg
  have le_dist (x y : M) : F x y ≤ dist x y := by
    simpa only [one_smul] using term x y 1
  have symm_le (x y : M) : F x y ≤ F y x := by
    apply le_ciInf
    intro g
    calc
      F x y ≤ dist x (g⁻¹ • y) := term x y g⁻¹
      _ = dist (g • x) y := by rw [← iso g x (g⁻¹ • y), smul_inv_smul]
      _ = dist y (g • x) := dist_comm _ _
  have symm (x y : M) : F x y = F y x :=
    le_antisymm (symm_le x y) (symm_le y x)
  have tri (x y z : M) : F x z ≤ F x y + F y z := by
    have aux (g h : Γ) : F x z ≤ dist x (g • y) + dist y (h • z) := by
      calc
        F x z ≤ dist x ((g * h) • z) := term x z (g * h)
        _ ≤ dist x (g • y) + dist (g • y) ((g * h) • z) := dist_triangle _ _ _
        _ = _ := by rw [mul_smul, iso]
    have aux' (g : Γ) : F x z - dist x (g • y) ≤ F y z := by
      apply le_ciInf
      intro h
      linarith only [aux g h]
    have step : F x z - F y z ≤ F x y := by
      apply le_ciInf
      intro g
      linarith only [aux' g]
    linarith only [step]
  have zero (x y : M) (h : MulAction.orbitRel Γ M x y) : F x y = 0 := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    refine le_antisymm ?_ (nonneg x y)
    simpa only [hg, dist_self] using term x y g
  have respect (a b c e : M) (hac : MulAction.orbitRel Γ M a c)
      (hbe : MulAction.orbitRel Γ M b e) : F a b = F c e := by
    have hac' := zero a c hac
    have hbe' := zero b e hbe
    have hca := symm c a
    have heb := symm e b
    apply le_antisymm
    · linarith only [tri a c b, tri c e b, hac', hbe', heb]
    · linarith only [tri c a e, tri a b e, hac', hbe', hca]
  let mk := Quotient.mk (MulAction.orbitRel Γ M)
  let d (u v : MulAction.orbitRel.Quotient Γ M) : ℝ :=
    Quotient.liftOn₂' u v F respect
  have d_mk (x y : M) : d (mk x) (mk y) = F x y := rfl
  refine ⟨d, ?_, ?_, ?_, ?_, d_mk, ?_⟩
  · intro u
    refine Quotient.inductionOn u ?_
    intro x
    exact zero x x ((MulAction.orbitRel Γ M).refl x)
  · intro u v
    exact Quotient.inductionOn₂' u v nonneg
  · intro u v
    exact Quotient.inductionOn₂' u v symm
  · intro u v w
    exact Quotient.inductionOn₃' u v w tri
  · intro x
    obtain ⟨r, hr, hsep⟩ := sep x
    refine ⟨r / 4, by linarith, ?_, ?_⟩
    · intro y hy z hz
      change dist y x < r / 4 at hy
      change dist z x < r / 4 at hz
      rw [d_mk]
      refine le_antisymm (le_dist y z) ?_
      apply le_ciInf
      intro g
      by_cases hg : g = 1
      · simp [hg]
      · have h₁ := dist_triangle y x z
        have h₂ := dist_triangle x y (g • x)
        have h₃ := dist_triangle y (g • z) (g • x)
        rw [iso] at h₃
        linarith only [h₁, h₂, h₃, hy, hz, hsep g hg,
          dist_comm x y, dist_comm x z, dist_comm x (g • x)]
    · intro w
      refine Quotient.inductionOn w ?_
      intro z
      change F x z < r / 4 ↔ ∃ y ∈ Metric.ball x (r / 4), mk y = mk z
      constructor
      · intro h
        obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt (f := fun g : Γ => dist x (g • z)) h
        refine ⟨g • z, ?_, Quotient.sound ⟨g, rfl⟩⟩
        change dist (g • z) x < r / 4
        rwa [dist_comm]
      · rintro ⟨y, hy, heq⟩
        change dist y x < r / 4 at hy
        rw [dist_comm] at hy
        rw [← d_mk, ← heq, d_mk]
        exact lt_of_le_of_lt (le_dist x y) hy
