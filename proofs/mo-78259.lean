import OMAStatements.S_mo_78259
import Mathlib.Tactic.Ring

open OMA.S_mo_78259

namespace OMA.P_mo_78259

variable {L : Type*} [NonUnitalNormedRing L] [NormedSpace ℂ L]

theorem extend_char (φ : L →ₙₐ[ℂ] ℂ) :
    IsUnitalChar (fun a : L × ℂ => φ a.1 + a.2) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rintro ⟨f, c⟩ ⟨g, d⟩
    change φ (f + g) + (c + d) = (φ f + c) + (φ g + d)
    rw [map_add]
    ring
  · rintro z ⟨f, c⟩
    change φ (z • f) + z * c = z * (φ f + c)
    rw [map_smul]
    change z * φ f + z * c = z * (φ f + c)
    ring
  · rintro ⟨f, c⟩ ⟨g, d⟩
    change φ (f * g + c • g + d • f) + c * d = (φ f + c) * (φ g + d)
    simp only [map_add, map_mul, map_smul, smul_eq_mul]
    ring

theorem char_apply (ψ : L × ℂ → ℂ) (h : IsUnitalChar ψ) (f : L) (c : ℂ) :
    ψ (f, c) = ψ (f, 0) + c := by
  obtain ⟨hone, hadd, hsmul, _⟩ := h
  have hs : c • ((0 : L), (1 : ℂ)) = (0, c) := by
    ext
    · change c • (0 : L) = 0
      exact smul_zero c
    · change c * 1 = c
      exact mul_one c
  have hsum : ((f, 0) : L × ℂ) + (0, c) = (f, c) := by
    ext <;> simp
  calc
    ψ (f, c) = ψ ((f, 0) + (0, c)) := congrArg ψ hsum.symm
    _ = ψ (f, 0) + c := by rw [hadd, ← hs, hsmul, hone, mul_one]

def restrictChar (ψ : L × ℂ → ℂ) (h : IsUnitalChar ψ) : L →ₙₐ[ℂ] ℂ where
  toFun f := ψ (f, 0)
  map_zero' := by
    apply add_left_cancel (a := ψ (0, 0))
    calc
      ψ (0, 0) + ψ (0, 0) = ψ ((0, 0) + (0, 0)) := (h.2.1 _ _).symm
      _ = ψ (0, 0) + 0 := by simp
  map_add' f g := by
    simpa using h.2.1 (f, 0) (g, 0)
  map_smul' z f := by
    have hs : z • ((f, 0) : L × ℂ) = (z • f, 0) := by
      ext
      · rfl
      · change z * 0 = 0
        exact mul_zero z
    change ψ (z • f, 0) = z * ψ (f, 0)
    rw [← hs, h.2.2.1]
  map_mul' f g := by
    simpa [mulU] using h.2.2.2 (f, 0) (g, 0)

end OMA.P_mo_78259

open OMA.P_mo_78259

theorem OMA.solution : type_of% @OMA.S_mo_78259.main := by
  intro L _ _ _ _
  refine ⟨by simp [normU], ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f, c⟩ ⟨g, d⟩
    change ‖f + g‖ + ‖c + d‖ ≤ ‖f‖ + ‖c‖ + (‖g‖ + ‖d‖)
    calc
      _ ≤ (‖f‖ + ‖g‖) + (‖c‖ + ‖d‖) := add_le_add (norm_add_le f g) (norm_add_le c d)
      _ = _ := by ring
  · rintro z ⟨f, c⟩
    change ‖z • f‖ + ‖z * c‖ = ‖z‖ * (‖f‖ + ‖c‖)
    rw [norm_smul, Complex.norm_mul, mul_add]
  · rintro ⟨f, c⟩ ⟨g, d⟩
    change ‖f * g + c • g + d • f‖ + ‖c * d‖ ≤ (‖f‖ + ‖c‖) * (‖g‖ + ‖d‖)
    calc
      _ ≤ (‖f * g + c • g‖ + ‖d • f‖) + ‖c * d‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖f * g‖ + ‖c • g‖) + ‖d • f‖) + ‖c * d‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ((‖f‖ * ‖g‖ + ‖c‖ * ‖g‖) + ‖d‖ * ‖f‖) + ‖c‖ * ‖d‖ := by
        rw [norm_smul, norm_smul, Complex.norm_mul]
        exact add_le_add (add_le_add (add_le_add (norm_mul_le f g) le_rfl) le_rfl) le_rfl
      _ = _ := by ring
  · intro φ
    refine ⟨fun a => φ a.1 + a.2, ⟨extend_char φ, by simp⟩, ?_⟩
    rintro ψ ⟨hψ, hφ⟩
    funext a
    rcases a with ⟨f, c⟩
    exact (char_apply ψ hψ f c).trans (congrArg (· + c) (hφ f))
  · rintro ⟨f, c⟩
    constructor
    · intro h
      have hc := h _ (extend_char (0 : L →ₙₐ[ℂ] ℂ))
      change (0 : L →ₙₐ[ℂ] ℂ) f + c = 0 at hc
      rw [NonUnitalAlgHom.zero_apply, zero_add] at hc
      refine ⟨hc, fun φ => ?_⟩
      have hφ := h _ (extend_char φ)
      change φ f + c = 0 at hφ
      simpa [hc] using hφ
    · rintro ⟨hc, hφ⟩ ψ hψ
      have hf : ψ (f, 0) = 0 := hφ (restrictChar ψ hψ)
      change c = 0 at hc
      rw [char_apply ψ hψ f c, hf, hc, add_zero]
