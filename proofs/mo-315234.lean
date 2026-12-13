import OMAStatements.S_mo_315234
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Tactic.Ring

open OMA.S_mo_315234

namespace OMA.P_mo_315234

theorem sum_mem_of_mem {S : Type} [CommRing S] {P : S → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    {T : Type} (l : List T) (f : T → S) (h : ∀ x ∈ l, P (f x)) :
    P (l.map f).sum := by
  induction l with
  | nil => exact h0
  | cons x xs ih =>
    exact hadd _ _ (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem scaling {S : Type} [CommRing S] (A : ℕ → S → Prop)
    (u : Sˣ) (σ : S ≃+* S) (hσ : IsGradedAut A σ)
    (hs : ∀ d a, A d a → σ a = (u : S) ^ d * a) :
    (∀ P : ProjPt A, projMap A σ hσ P = P) ∧
    (∀ d m f a, A d f → A (m * d) a → f ^ m * σ a = (σ f) ^ m * a) := by
  constructor
  · intro P
    rcases P.2 with ⟨h0, hadd, hmul, _, _, hhom, _⟩
    have hmem (d : ℕ) (a : S) (ha : A d a) : P.1 (σ a) ↔ P.1 a := by
      rw [hs d a ha]
      constructor
      · intro h
        have hz := hmul (↑((u ^ d)⁻¹) : S) _ h
        rwa [← mul_assoc, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_mul] at hz
      · exact hmul _ _
    apply Subtype.ext
    funext s
    apply propext
    change P.1 (σ s) ↔ P.1 s
    constructor
    · intro h
      obtain ⟨l, rfl, hl⟩ := ((projMap A σ hσ P).2.2.2.2.2.2.1 s).mp h
      exact sum_mem_of_mem h0 hadd l (fun x => x.2.1)
        (fun x hx => (hmem _ _ x.2.2).mp (hl x hx))
    · intro h
      obtain ⟨l, rfl, hl⟩ := (hhom s).mp h
      rw [map_list_sum, List.map_map]
      exact sum_mem_of_mem h0 hadd l (fun x => σ x.2.1)
        (fun x hx => (hmem _ _ x.2.2).mpr (hl x hx))
  · intro d m f a hf ha
    rw [hs (m * d) a ha, hs d f hf, mul_pow, ← pow_mul, Nat.mul_comm d m]
    ring

open Polynomial

noncomputable def signHom : Polynomial ℤ →+* Polynomial ℤ := eval₂RingHom C (-X)

theorem signHom_C (c : ℤ) : signHom (C c) = C c := by
  simp [signHom]

theorem signHom_X : signHom X = -X := by
  simp [signHom]

noncomputable def signEquiv : Polynomial ℤ ≃+* Polynomial ℤ :=
  RingEquiv.ofRingHom signHom signHom (by
    apply Polynomial.ringHom_ext
    · intro c
      simp [signHom_C]
    · simp [signHom_X, map_neg]) (by
    apply Polynomial.ringHom_ext
    · intro c
      simp [signHom_C]
    · simp [signHom_X, map_neg])

theorem sign_scale (d : ℕ) (a : Polynomial ℤ) (ha : polyGrading d a) :
    signEquiv a = (-1 : Polynomial ℤ) ^ d * a := by
  obtain ⟨c, rfl⟩ := ha
  change signHom (monomial d c) = _
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, signHom_C, signHom_X,
    show (-X : Polynomial ℤ) = -1 * X by simp, mul_pow]
  ring

theorem sign_preserves (d : ℕ) (a : Polynomial ℤ) (ha : polyGrading d a) :
    polyGrading d (signEquiv a) := by
  rw [sign_scale d a ha]
  obtain ⟨c, rfl⟩ := ha
  refine ⟨(-1) ^ d * c, ?_⟩
  have hC : C ((-1 : ℤ) ^ d) = (-1 : Polynomial ℤ) ^ d := by simp
  rw [← hC, C_mul_monomial]

theorem sign_graded : IsGradedAut polyGrading signEquiv := by
  intro d a
  refine ⟨sign_preserves d a, fun h => ?_⟩
  have hs := sign_preserves d (signEquiv a) h
  change polyGrading d (signEquiv.symm (signEquiv a)) at hs
  simpa only [RingEquiv.symm_apply_apply] using hs

theorem poly_grading : IsNatGrading polyGrading := by
  refine ⟨fun d => ⟨0, by simp⟩, ?_, ?_, ⟨1, by simp⟩, ?_⟩
  · rintro d _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (map_add (monomial d) a b).symm⟩
  · rintro d _ ⟨a, rfl⟩
    exact ⟨-a, (monomial_neg d a).symm⟩
  · rintro d e _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, monomial_mul_monomial d e a b⟩

theorem poly_point : Nonempty (ProjPt polyGrading) := by
  refine ⟨⟨fun p => p = 0, rfl, ?_, ?_, one_ne_zero, ?_, ?_, 1, X,
    le_rfl, ⟨1, monomial_one_one_eq_X.symm⟩, X_ne_zero⟩⟩
  · rintro _ _ rfl rfl
    exact add_zero _
  · rintro r _ rfl
    exact mul_zero r
  · exact fun _ _ => mul_eq_zero.mp
  · intro p
    constructor
    · rintro rfl
      exact ⟨[], rfl, by simp⟩
    · rintro ⟨l, rfl, hl⟩
      exact sum_mem_of_mem (P := fun p : Polynomial ℤ => p = 0) rfl
        (fun a b ha hb => by simp [ha, hb]) l (fun x => x.2.1) hl

end OMA.P_mo_315234

open OMA.P_mo_315234
theorem OMA.solution : type_of% @OMA.S_mo_315234.main := by
  refine ⟨?_, ?_, ?_, fun _ _ => scaling, ?_⟩
  · intro S _ A φ ψ hφ hψ
    refine ⟨fun _ => rfl, fun _ => rfl, fun P => Subtype.ext ?_⟩
    funext s
    change P.1 (φ (φ.symm s)) = P.1 s
    rw [φ.apply_symm_apply]
  · intro S _ A φ hφ d k f x y
    unfold FracEq
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, by simpa only [mapFrac, map_mul, map_pow, map_sub, map_zero] using congrArg φ hr⟩
    · rintro ⟨r, hr⟩
      refine ⟨r, φ.injective ?_⟩
      simpa only [mapFrac, map_mul, map_pow, map_sub, map_zero] using hr
  · intro S _ A φ hφ k
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro s
      apply Subtype.ext
      funext d f hd hf
      apply Subtype.ext
      simp only [pullbackSec, mapFrac, φ.symm_apply_apply, Prod.mk.eta]
      have eq_at (g : S) (hg : A d g) (h : g = f) :
          (s.1 d g hd hg).1 = (s.1 d f hd hf).1 := by
        subst g
        rfl
      exact eq_at _ _ (φ.symm_apply_apply f)
    · intro ψ hψ hinj heq a ha
      exact congrArg Subtype.val (hinj ⟨φ a, (hφ k a).mp ha⟩
        ⟨ψ a, (hψ k a).mp ha⟩ (heq (canonSec A k ⟨a, ha⟩)))
  · refine ⟨poly_grading, poly_point, signEquiv, sign_graded, ?_, ?_⟩
    · intro h
      have hX : -(Polynomial.X : Polynomial ℤ) = Polynomial.X := by
        exact signHom_X.symm.trans (congrArg (fun e : Polynomial ℤ ≃+* Polynomial ℤ => e Polynomial.X) h)
      have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) hX
      simpa using hc
    · apply scaling polyGrading (-1) signEquiv sign_graded
      intro d a ha
      simpa using sign_scale d a ha
