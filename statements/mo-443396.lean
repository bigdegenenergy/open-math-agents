import Mathlib

/-!
Source: https://mathoverflow.net/questions/443396

Let (B) be the upper triangular Borel of (mathrm{SL}_2) and let
(Gamma=langlesigma
angle) for a hyperbolic element of infinite order
in (mathrm{SL}_2(mathbb Q_p)). On the big Zariski site of
(mathbb Q_p)-schemes, take the sheafification of the presheaf sending
(X) to (Gammaackslashmathrm{SL}_2(mathcal O(X))/B(mathcal O(X))).
The question asks whether the resulting sheaf is represented by a
scheme or an algebraic space. The claim is that neither exists.

Hyperbolic means split with eigenvalues (a,a^{-1}) of unequal
(p)-adic absolute value. An eigenbasis can be rescaled to have
determinant one. The cyclic action uses all integer powers, mapped
from the base field to the global sections of each test scheme.
-/

namespace OMA.S_mo_443396

open AlgebraicGeometry CategoryTheory Opposite
open Matrix.SpecialLinearGroup

noncomputable section

abbrev SL (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

def borel (R : Type) [CommRing R] : Subgroup (SL R) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a.val 1 0 = 0 at ha
    change b.val 1 0 = 0 at hb
    simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_mem' := by
    intro a ha
    change a.val 1 0 = 0 at ha
    simp [coe_inv, Matrix.adjugate_fin_two, ha]

def doubleCosets {R : Type} [CommRing R] (s : SL R) : Setoid (SL R) where
  r a b := ∃ (n : ℤ) (u : borel R), b = s ^ n * a * u.val
  iseqv := by
    constructor
    · intro a
      exact ⟨0, 1, by simp⟩
    · rintro a b ⟨n, u, rfl⟩
      refine ⟨-n, u⁻¹, ?_⟩
      simp [zpow_neg, mul_assoc]
    · rintro a b c ⟨n, u, rfl⟩ ⟨m, v, rfl⟩
      refine ⟨m + n, u * v, ?_⟩
      simp [zpow_add, mul_assoc]

def doubleCosetMap {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (s : SL R) (t : SL S) (h : map f s = t) :
    Quotient (doubleCosets s) → Quotient (doubleCosets t) :=
  Quotient.map (map f) (by
    rintro a b ⟨n, u, rfl⟩
    have hu : u.val.val 1 0 = 0 := u.property
    refine ⟨n, ⟨map f u.val, ?_⟩, ?_⟩
    · change f (u.val.val 1 0) = 0
      simp [hu]
    · simp [h])

abbrev Base (K : Type) [Field K] := Scheme.Spec.obj (op (CommRingCat.of K))

abbrev Site (K : Type) [Field K] := Over (Base K)

abbrev sections {K : Type} [Field K] (X : Site K) := Scheme.Γ.obj (op X.left)

abbrev constants {K : Type} [Field K] (X : Site K) : K →+* sections X :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ X.hom.appTop).hom

abbrev restriction {K : Type} [Field K] {X Y : Site K} (f : X ⟶ Y) :
    sections Y →+* sections X := f.left.appTop.hom

def constants_naturality {K : Type} [Field K] {X Y : Site K} (f : X ⟶ Y) :
    (restriction f).comp (constants Y) = constants X := by
  change (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ Y.hom.appTop) ≫
    f.left.appTop).hom = _
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, Over.w]

def presheaf {K : Type} [Field K] (s : SL K) : (Site K)ᵒᵖ ⥤ Type where
  obj X := Quotient (doubleCosets (map (constants X.unop) s))
  map {X Y} f := ↾doubleCosetMap (restriction f.unop) _ _ (by
    apply Subtype.ext
    ext i j
    exact DFunLike.congr_fun (constants_naturality f.unop) (s.val i j))
  map_id X := by
    ext a
    refine Quotient.inductionOn a ?_
    intro a
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    ext i j
    change (Scheme.Hom.appTop (𝟙 X.unop.left)).hom (a.val i j) = _
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    ext a
    refine Quotient.inductionOn a ?_
    intro a
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    ext i j
    change (g.unop.left ≫ f.unop.left).appTop.hom (a.val i j) =
      g.unop.left.appTop.hom (f.unop.left.appTop.hom (a.val i j))
    rw [Scheme.Hom.comp_appTop]
    rfl

abbrev zariski (K : Type) [Field K] := Scheme.zariskiTopology.over (Base K)

abbrev liftedPresheaf {K : Type} [Field K] (s : SL K) :
    (Site K)ᵒᵖ ⥤ Type 1 := presheaf s ⋙ uliftFunctor.{1}

def quotientSheaf {K : Type} [Field K] (s : SL K) : (Site K)ᵒᵖ ⥤ Type 1 :=
  sheafify (zariski K) (liftedPresheaf s)

def HasRepresentableDiagonal {C : Type 1} [Category.{0} C]
    (F : Cᵒᵖ ⥤ Type 1) : Prop :=
  ∀ ⦃X Y : C⦄ (x : F.obj (op X)) (y : F.obj (op Y)),
    ∃ (R : C) (l : R ⟶ X) (r : R ⟶ Y), F.map l.op x = F.map r.op y ∧
      ∀ ⦃T : C⦄ (a : T ⟶ X) (b : T ⟶ Y), F.map a.op x = F.map b.op y →
        ∃! c : T ⟶ R, c ≫ l = a ∧ c ≫ r = b

def IsAlgebraicSpace {K : Type} [Field K] (F : (Site K)ᵒᵖ ⥤ Type 1) : Prop :=
  let J := Scheme.etaleTopology.over (Base K)
  Presieve.IsSheaf J F ∧ HasRepresentableDiagonal F ∧
    ∃ (U : Site K) (π : uliftYoneda.{1}.obj U ⟶ F),
      (MorphismProperty.inverseImage @Etale (Over.forget (Base K))).relative uliftYoneda.{1} π ∧
      Presheaf.IsLocallySurjective J π

def Hyperbolic {p : ℕ} [Fact p.Prime] (s : SL ℚ_[p]) : Prop :=
  ∃ (a : ℚ_[p]) (ha : a ≠ 0) (g : SL ℚ_[p]),
    ‖a‖ ≠ 1 ∧ s = g * diag2 a ha * g⁻¹

theorem main : ∀ (p : ℕ) [Fact p.Prime] (s : SL ℚ_[p]),
    Hyperbolic s → ¬ IsOfFinOrder s →
    ¬ (quotientSheaf s).IsRepresentable ∧ ¬ IsAlgebraicSpace (quotientSheaf s) := by
  sorry

end
end OMA.S_mo_443396
