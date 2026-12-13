import OMAStatements.S_mo_267456
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_267456

namespace OMA.P_mo_267456

variable {R G O A₁ A₂ A₃ M₁ M₂ M₃ : Type} [CommRing R]
  [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [Module R M₁] [Module R M₂] [Module R M₃]
  {br : G → G → G} {κ : G → G → R} {mul : O → O → O}
  {m₁ : A₁ → A₁ → A₁} {m₂ : A₂ → A₂ → A₂} {m₃ : A₃ → A₃ → A₃}
  {ω₁ : A₁ → A₁ → R} {ω₂ : A₂ → A₂ → R} {ω₃ : A₃ → A₃ → R}
  {e₁ : O → A₁} {e₂ : O → A₂} {e₃ : O → A₃} {k₁ k₂ k₃ : R}
  {ρ₁ : G → A₁ → M₁ → M₁} {ρ₂ : G → A₂ → M₂ → M₂} {ρ₃ : G → A₃ → M₃ → M₃}
  {Y : M₁ → M₂ → M₃}

lemma mapSub {U V : Type} [AddCommGroup U] [AddCommGroup V] {F : U → V}
    (h : ∀ a b, F (a + b) = F a + F b) (a b : U) :
    F (a - b) = F a - F b := by
  apply eq_sub_of_add_eq
  rw [← h, sub_add_cancel]

lemma wardComm (E₁ : IsAlgMulHom mul m₁ e₁) (E₂ : IsAlgMulHom mul m₂ e₂)
    (E₃ : IsAlgMulHom mul m₃ e₃) (H₁ : IsAffineAction br κ m₁ ω₁ k₁ ρ₁)
    (H₂ : IsAffineAction br κ m₂ ω₂ k₂ ρ₂)
    (add₃ : ∀ x a u v, ρ₃ x a (u + v) = ρ₃ x a u + ρ₃ x a v)
    (bil : IsBiLinear (R := R) Y) (ward : IsWardEquiv e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ Y)
    (x y : G) (f g : O) (u : M₁) (v : M₂) :
    ρ₃ x (e₃ f) (ρ₃ y (e₃ g) (Y u v)) - ρ₃ y (e₃ g) (ρ₃ x (e₃ f) (Y u v)) =
      ρ₃ (br x y) (e₃ (mul f g)) (Y u v) +
        (k₁ * κ x y * ω₁ (e₁ f) (e₁ g) + k₂ * κ x y * ω₂ (e₂ f) (e₂ g)) • Y u v := by
  unfold IsWardEquiv at ward
  rcases bil with ⟨add₁, add₂, smul₁, smul₂⟩
  calc
    _ = Y (ρ₁ x (e₁ f) (ρ₁ y (e₁ g) u) - ρ₁ y (e₁ g) (ρ₁ x (e₁ f) u)) v +
        Y u (ρ₂ x (e₂ f) (ρ₂ y (e₂ g) v) - ρ₂ y (e₂ g) (ρ₂ x (e₂ f) v)) := by
      rw [mapSub (F := fun w => Y w v) (fun a b => add₁ a b v), mapSub (add₂ u)]
      simp only [ward, add₃]
      abel
    _ = _ := by
      rw [H₁.2, H₂.2, ← E₁ f g, ← E₂ f g, add₁, add₂, smul₁, smul₂, ward, add_smul]
      abel

lemma wardCentral (E₁ : IsAlgMulHom mul m₁ e₁) (E₂ : IsAlgMulHom mul m₂ e₂)
    (E₃ : IsAlgMulHom mul m₃ e₃) (H₁ : IsAffineAction br κ m₁ ω₁ k₁ ρ₁)
    (H₂ : IsAffineAction br κ m₂ ω₂ k₂ ρ₂) (H₃ : IsAffineAction br κ m₃ ω₃ k₃ ρ₃)
    (bil : IsBiLinear (R := R) Y) (ward : IsWardEquiv e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ Y)
    (x y : G) (f g : O) (u : M₁) (v : M₂) :
    (κ x y * (k₃ * ω₃ (e₃ f) (e₃ g) - k₁ * ω₁ (e₁ f) (e₁ g) -
      k₂ * ω₂ (e₂ f) (e₂ g))) • Y u v = 0 := by
  have h := wardComm E₁ E₂ E₃ H₁ H₂ H₃.1 bil ward x y f g u v
  rw [H₃.2, ← E₃ f g] at h
  have hs := add_left_cancel h
  rw [show κ x y * (k₃ * ω₃ (e₃ f) (e₃ g) - k₁ * ω₁ (e₁ f) (e₁ g) -
      k₂ * ω₂ (e₂ f) (e₂ g)) = k₃ * κ x y * ω₃ (e₃ f) (e₃ g) -
      (k₁ * κ x y * ω₁ (e₁ f) (e₁ g) + k₂ * κ x y * ω₂ (e₂ f) (e₂ g)) by ring,
    sub_smul, hs, sub_self]

lemma diagCentral {A : Type} {m : A → A → A} {ω : A → A → R}
    {r₁ : G → A → M₁ → M₁} {r₂ : G → A → M₂ → M₂} {r₃ : G → A → M₃ → M₃}
    (H₁ : IsAffineAction br κ m ω k₁ r₁) (H₂ : IsAffineAction br κ m ω k₂ r₂)
    (H₃ : IsAffineAction br κ m ω k₃ r₃) (bil : IsBiLinear (R := R) Y)
    (diag : IsDiagEquiv r₁ r₂ r₃ Y) (x y : G) (a b : A) (u : M₁) (v : M₂) :
    ((k₃ - (k₁ + k₂)) * κ x y * ω a b) • Y u v = 0 := by
  have E : IsAlgMulHom m m id := fun _ _ => rfl
  have h := wardCentral E E E H₁ H₂ H₃ bil
    (show IsWardEquiv id id id r₁ r₂ r₃ Y from diag) x y a b u v
  change (κ x y * (k₃ * ω a b - k₁ * ω a b - k₂ * ω a b)) • Y u v = 0 at h
  rwa [show (k₃ - (k₁ + k₂)) * κ x y * ω a b =
    κ x y * (k₃ * ω a b - k₁ * ω a b - k₂ * ω a b) by ring]

lemma diagLevel {A : Type} {m : A → A → A} {ω : A → A → R}
    {r₁ : G → A → M₁ → M₁} {r₂ : G → A → M₂ → M₂} {r₃ : G → A → M₃ → M₃}
    (H₁ : IsAffineAction br κ m ω k₁ r₁) (H₂ : IsAffineAction br κ m ω k₂ r₂)
    (H₃ : IsAffineAction br κ m ω k₃ r₃) (bil : IsBiLinear (R := R) Y)
    (diag : IsDiagEquiv r₁ r₂ r₃ Y) (x y : G) (a b : A) (u : M₁) (v : M₂)
    (unit : κ x y * ω a b = 1) (faith : IsFaithfulVec (R := R) (Y u v)) :
    k₃ = k₁ + k₂ := by
  apply sub_eq_zero.mp
  apply faith
  simpa only [mul_assoc, unit, mul_one] using diagCentral H₁ H₂ H₃ bil diag x y a b u v

end OMA.P_mo_267456

open OMA.P_mo_267456

theorem OMA.solution : type_of% @OMA.S_mo_267456.main := by
  intro R G _ br κ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A M₁ M₂ M₃ _ _ _ _ _ _ m ω k₁ k₂ k₃ r₁ r₂ r₃ Y h₁ h₂ h₃ bil diag
    exact ⟨diagCentral h₁ h₂ h₃ bil diag, diagLevel h₁ h₂ h₃ bil diag⟩
  · intro A M₁ M₂ M₃ _ _ _ _ _ _ m ω k₁ k₂ r₁ r₂ r₃ Y h₁ h₂ ad bil diag x y a b u v
    have E : IsAlgMulHom m m id := fun _ _ => rfl
    rw [add_mul, add_mul]
    exact wardComm E E E h₁ h₂ ad bil
      (show IsWardEquiv id id id r₁ r₂ r₃ Y from diag) x y a b u v
  · intro O A₁ A₂ A₃ M₁ M₂ M₃ _ _ _ _ _ _ m m₁ m₂ m₃ ω₁ ω₂ ω₃ e₁ e₂ e₃
      k₁ k₂ k₃ r₁ r₂ r₃ Y E₁ E₂ E₃ H₁ H₂ H₃ bil ward
    exact wardCentral E₁ E₂ E₃ H₁ H₂ H₃ bil ward
  · intro O A₁ A₂ A₃ M₁ M₂ M₃ _ _ _ _ _ _ m m₁ m₂ m₃ ω₁ ω₂ ω₃ e₁ e₂ e₃
      k₁ k₂ k₃ r₁ r₂ r₃ Y E₁ E₂ E₃ H₁ H₂ H₃ bil ward
      ⟨f, g, hf₁, hf₂, hf₃⟩ ⟨p, q, hp₁, hp₂, hp₃⟩ ⟨x, y, hk⟩ ⟨u, v, faith⟩
    have h₁ : k₃ = k₁ := sub_eq_zero.mp (faith _ (by
      simpa only [hk, hf₁, hf₂, hf₃, mul_one, mul_zero, one_mul, sub_zero] using
        wardCentral E₁ E₂ E₃ H₁ H₂ H₃ bil ward x y f g u v))
    have h₂ : k₃ = k₂ := sub_eq_zero.mp (faith _ (by
      simpa only [hk, hp₁, hp₂, hp₃, mul_one, mul_zero, one_mul, sub_zero] using
        wardCentral E₁ E₂ E₃ H₁ H₂ H₃ bil ward x y p q u v))
    exact ⟨h₁.symm, h₂.symm, h₁.symm.trans h₂⟩
  · intro O A₁ A₂ A₃ e₁ e₂ e₃ ω₁ ω₂ ω₃ k res x y f g
    rw [res f g]
    ring
  · intro A O A₁ A₂ A₃ M₁ M₂ Mt Mf _ _ _ _ _ _ _ _ m ω mul m₁ m₂ m₃ ω₁ ω₂ ω₃
      e₁ e₂ e₃ k kt kf r₁ r₂ rt s₁ s₂ sf Φ Y H₁ H₂ Ht bil diag
      ⟨x, y, a, b, unit⟩ ⟨u, v, faith⟩ E₁ E₂ E₃ S₁ S₂ Sf ybil ward
      ⟨f, g, hf₁, hf₂, hf₃⟩ ⟨p, q, hk⟩ ⟨w, z, yfaith⟩
    have ht := diagLevel H₁ H₂ Ht bil diag x y a b u v unit faith
    have hf : kf = k := sub_eq_zero.mp (yfaith _ (by
      simpa only [hk, hf₁, hf₂, hf₃, mul_one, mul_zero, one_mul, sub_zero] using
        wardCentral E₁ E₂ E₃ S₁ S₂ Sf ybil ward p q f g w z))
    refine ⟨ht, hf, ?_, ?_⟩
    · rw [ht, hf, add_sub_cancel_right]
    · rw [ht, hf]
      exact ⟨fun h => add_right_cancel (h.trans (zero_add k).symm),
        fun h => by simp [h]⟩
