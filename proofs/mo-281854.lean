import OMAStatements.S_mo_281854

open OMA.S_mo_281854

namespace OMA.P_mo_281854

open CategoryTheory Abelian Limits Polynomial Pointwise

-- Section 1: Homological dimension helpers

section HomologicalHelpers

/-- `PolynomialModule.map` promoted to a `D[X]`-linear map. -/
noncomputable def polyMap (D : Type) [CommRing D]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module D M] [Module D N]
    (f : M →ₗ[D] N) : PolynomialModule D M →ₗ[D[X]] PolynomialModule D N where
  toFun := PolynomialModule.map D f
  map_add' := map_add _
  map_smul' p q := by
    change PolynomialModule.map D f (p • q) = p • PolynomialModule.map D f q
    simpa [Polynomial.map_id] using PolynomialModule.map_smul D f p q

@[simp]
lemma polyMap_single (D : Type) [CommRing D]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module D M] [Module D N]
    (f : M →ₗ[D] N) (i : ℕ) (m : M) :
    polyMap D f (PolynomialModule.single D i m) = PolynomialModule.single D i (f m) :=
  PolynomialModule.map_single D f i m

lemma polyMap_id (D : Type) [CommRing D]
    {M : Type} [AddCommGroup M] [Module D M] :
    polyMap D (LinearMap.id : M →ₗ[D] M) = LinearMap.id := by
  apply LinearMap.ext; intro p
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i m => simp

lemma polyMap_comp (D : Type) [CommRing D]
    {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    [Module D M] [Module D N] [Module D L]
    (g : N →ₗ[D] L) (f : M →ₗ[D] N) :
    (polyMap D g).comp (polyMap D f) = polyMap D (g.comp f) := by
  apply LinearMap.ext; intro p
  simp only [LinearMap.comp_apply]
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i m => simp

@[simp]
lemma coeff_polyMap (D : Type) [CommRing D]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module D M] [Module D N]
    (f : M →ₗ[D] N) (p : PolynomialModule D M) (n : ℕ) :
    (polyMap D f p).coeff n = f (p.coeff n) := by
  simp [polyMap, PolynomialModule.map, PolynomialModule.coeff_ofCoeff]

@[simp]
lemma coeff_sub_polyMod (D : Type) [CommRing D]
    {M : Type} [AddCommGroup M] [Module D M]
    (p q : PolynomialModule D M) :
    (p - q).coeff = p.coeff - q.coeff :=
  map_sub (PolynomialModule.coeffAddEquiv (R := D)) p q

/-- `PolynomialModule D (ι →₀ D) ≃ₗ[D[X]] (ι →₀ D[X])`. -/
noncomputable def polyFinsuppEquiv (D ι : Type) [CommRing D] :
    PolynomialModule D (ι →₀ D) ≃ₗ[D[X]] (ι →₀ D[X]) := by
  classical
  let toL : PolynomialModule D (ι →₀ D) →ₗ[D[X]] (ι →₀ D[X]) :=
    { toFun := fun p => p.coeff.sum fun n g => g.sum fun i c => Finsupp.single i (Polynomial.monomial n c)
      map_add' := fun p q => by
        change (p.coeff + q.coeff).sum _ = _
        rw [Finsupp.sum_add_index']
        · intro n; simp
        · intro n g₁ g₂
          rw [Finsupp.sum_add_index']
          · intro i; simp
          · intro i c₁ c₂; simp [map_add (Polynomial.monomial _), Finsupp.single_add]
      map_smul' := fun r p => by
        change (r • p).coeff.sum _ = r • p.coeff.sum _
        induction p using PolynomialModule.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [smul_add]
          have hadd : ∀ u v : PolynomialModule D (ι →₀ D),
              (u + v).coeff.sum (fun n g => g.sum fun i c => Finsupp.single i (Polynomial.monomial n c)) =
              u.coeff.sum (fun n g => g.sum fun i c => Finsupp.single i (Polynomial.monomial n c)) +
              v.coeff.sum (fun n g => g.sum fun i c => Finsupp.single i (Polynomial.monomial n c)) := by
            intro u v
            change (u.coeff + v.coeff).sum _ = _
            rw [Finsupp.sum_add_index']
            · intro n; simp
            · intro n g₁ g₂
              rw [Finsupp.sum_add_index']
              · intro i; simp
              · intro i c₁ c₂; simp [map_add (Polynomial.monomial _), Finsupp.single_add]
          rw [hadd, hadd, ha, hb, smul_add]
        | single k g =>
          induction r using Polynomial.induction_on' with
          | add r₁ r₂ h₁ h₂ =>
            rw [add_smul, add_smul]
            have hadd : ∀ u v : PolynomialModule D (ι →₀ D),
                (u + v).coeff.sum (fun n g => g.sum fun i c => Finsupp.single i (Polynomial.monomial n c)) =
                u.coeff.sum (fun n g => g.sum fun i c => Finsupp.single i (Polynomial.monomial n c)) +
                v.coeff.sum (fun n g => g.sum fun i c => Finsupp.single i (Polynomial.monomial n c)) := by
              intro u v
              change (u.coeff + v.coeff).sum _ = _
              rw [Finsupp.sum_add_index']
              · intro n; simp
              · intro n g₁ g₂
                rw [Finsupp.sum_add_index']
                · intro i; simp
                · intro i c₁ c₂; simp [map_add (Polynomial.monomial _), Finsupp.single_add]
            rw [hadd, h₁, h₂]
          | monomial m a =>
            rw [PolynomialModule.monomial_smul_single]
            simp only [PolynomialModule.single, PolynomialModule.coeff_ofCoeff]
            rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
            rw [Finsupp.smul_sum]
            induction g using Finsupp.induction_linear with
            | zero => simp
            | add g₁ g₂ h₁ h₂ =>
              rw [smul_add, Finsupp.sum_add_index' (by intro; simp) (by intro _ _ _; simp [map_add (Polynomial.monomial _), Finsupp.single_add])]
              rw [Finsupp.sum_add_index' (by intro; simp) (by intro _ _ _; simp [map_add (Polynomial.monomial _), Finsupp.single_add, smul_add])]
              rw [h₁, h₂]
            | single i c =>
              rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
              simp [Finsupp.smul_single, smul_eq_mul, Polynomial.monomial_mul_monomial] }
  let fromL : (ι →₀ D[X]) →ₗ[D[X]] PolynomialModule D (ι →₀ D) :=
    { toFun := fun f => f.sum fun i r => r • PolynomialModule.single D 0 (Finsupp.single i 1)
      map_add' := fun f g => by
        rw [Finsupp.sum_add_index']
        · intro i; simp
        · intro i r₁ r₂; simp [add_smul]
      map_smul' := fun r f => by
        change (r • f).sum _ = r • f.sum _
        rw [Finsupp.smul_sum]
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ h₁ h₂ =>
          rw [smul_add]
          rw [Finsupp.sum_add_index' (by intro; simp) (by intro _ _ _; simp [add_smul])]
          rw [Finsupp.sum_add_index' (by intro; simp) (by intro _ _ _; simp [add_smul, smul_add])]
          rw [h₁, h₂]
        | single i s =>
          rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
          simp [smul_eq_mul, mul_smul] }
  refine LinearEquiv.ofLinearMap toL fromL ?_ ?_
  · apply LinearMap.ext; intro f
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single i r =>
      simp only [toL, fromL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (by simp)]
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ h₁ h₂ =>
        rw [add_smul]
        have hadd : ∀ u v : PolynomialModule D (ι →₀ D),
            (u + v).coeff.sum (fun n g => g.sum fun i c => Finsupp.single i (Polynomial.monomial n c)) =
            u.coeff.sum (fun n g => g.sum fun i c => Finsupp.single i (Polynomial.monomial n c)) +
            v.coeff.sum (fun n g => g.sum fun i c => Finsupp.single i (Polynomial.monomial n c)) := by
          intro u v
          change (u.coeff + v.coeff).sum _ = _
          rw [Finsupp.sum_add_index']
          · intro n; simp
          · intro n g₁ g₂
            rw [Finsupp.sum_add_index']
            · intro i; simp
            · intro i c₁ c₂; simp [map_add (Polynomial.monomial _), Finsupp.single_add]
        rw [hadd, h₁, h₂, Finsupp.single_add]
      | monomial n c =>
        rw [PolynomialModule.monomial_smul_single, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
        simp only [PolynomialModule.single, PolynomialModule.coeff_ofCoeff]
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  · apply LinearMap.ext; intro p
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction p using PolynomialModule.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single n g =>
      simp only [toL, fromL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [PolynomialModule.coeff_single, Finsupp.sum_single_index (by simp)]
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ h₁ h₂ =>
        rw [Finsupp.sum_add_index' (by intro; simp) (by intro _ _ _; simp [map_add (Polynomial.monomial _), Finsupp.single_add])]
        rw [Finsupp.sum_add_index' (by intro; simp) (by intro _ _ _; simp [add_smul])]
        rw [h₁, h₂, PolynomialModule.single_add]
      | single i c =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        rw [PolynomialModule.monomial_smul_single, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma polyExt_projective (D : Type) [CommRing D]
    (M : Type) [AddCommGroup M] [Module D M] [Module.Projective D M] :
    Module.Projective D[X] (PolynomialModule D M) := by
  let e : (M →₀ D) →ₗ[D] M := Finsupp.linearCombination D id
  have he : Function.Surjective e := fun m => ⟨Finsupp.single m 1, by simp [e]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property e LinearMap.id he
  have hfree : Module.Projective D[X] (PolynomialModule D (M →₀ D)) :=
    Module.Projective.of_equiv (polyFinsuppEquiv D M).symm
  exact Module.Projective.of_split (polyMap D s) (polyMap D e)
    (by rw [polyMap_comp, hs, polyMap_id])

set_option maxHeartbeats 1000000 in
lemma polyExt_hasProjectiveDimensionLE (D : Type) [CommRing D]
    (d : ℕ) (M : ModuleCat.{0} D) [HasProjectiveDimensionLE M d] :
    HasProjectiveDimensionLE (ModuleCat.of D[X] (PolynomialModule D M)) d := by
  induction d generalizing M with
  | zero =>
    have hproj : Projective M := by
      have h : HasProjectiveDimensionLT M 1 := ‹_›
      exact projective_iff_hasProjectiveDimensionLT_one.mpr h
    have hmproj : Module.Projective D M := (IsProjective.iff_projective (R := D) M).mpr hproj
    have hpproj : Module.Projective D[X] (PolynomialModule D M) := polyExt_projective D M
    have hcat : Projective (ModuleCat.of D[X] (PolynomialModule D M)) :=
      (IsProjective.iff_projective (R := D[X]) _).mp hpproj
    exact projective_iff_hasProjectiveDimensionLT_one.mp hcat
  | succ d ih =>
    let f0 : (M →₀ D) →ₗ[D] M := Finsupp.linearCombination D id
    let f : @LinearMap D D _ _ (RingHom.id D) (M →₀ D) M
        AddCommGroup.toAddCommMonoid AddCommGroup.toAddCommMonoid _ _ :=
      { toFun := f0
        map_add' := f0.map_add
        map_smul' := f0.map_smul }
    have hf : Function.Surjective f := fun m => ⟨Finsupp.single m 1, by simp [f, f0]⟩
    let K := LinearMap.ker f
    let iK : @LinearMap D D _ _ (RingHom.id D) K (M →₀ D)
        AddCommGroup.toAddCommMonoid AddCommGroup.toAddCommMonoid _ _ :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfiK : f.comp iK = 0 := by apply LinearMap.ext; rintro ⟨x, hx⟩; exact hx
    let iK_hom : ModuleCat.of D K ⟶ ModuleCat.of D (M →₀ D) := ModuleCat.ofHom iK
    let f_hom : ModuleCat.of D (M →₀ D) ⟶ M := ModuleCat.ofHom f
    let S : ShortComplex (ModuleCat.{0} D) :=
      ShortComplex.mk iK_hom f_hom (ModuleCat.hom_ext hfiK)
    have hS : S.ShortExact := by
      refine ModuleCat.shortComplex_shortExact S ?_ Subtype.val_injective hf
      intro x
      constructor
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
    have hPfree : Projective S.X₂ :=
      (IsProjective.iff_projective (R := D) (M →₀ D)).mp inferInstance
    have hKdim : HasProjectiveDimensionLE (ModuleCat.of D K) d :=
      (hS.hasProjectiveDimensionLT_X₃_iff d hPfree).mp ‹_›
    have hPKdim : HasProjectiveDimensionLE (ModuleCat.of D[X] (PolynomialModule D K)) d :=
      ih (ModuleCat.of D K)
    have hpoly0 : (polyMap D (M := M →₀ D) (N := M) f).comp
        (polyMap D (M := K) (N := M →₀ D) iK) = 0 := by
      rw [polyMap_comp, hfiK]
      apply LinearMap.ext; intro p
      ext n; simp [coeff_polyMap]
    let iKp_hom : ModuleCat.of D[X] (PolynomialModule D K) ⟶
        ModuleCat.of D[X] (PolynomialModule D (M →₀ D)) :=
      ModuleCat.ofHom (polyMap D (M := K) (N := M →₀ D) iK)
    let fp_hom : ModuleCat.of D[X] (PolynomialModule D (M →₀ D)) ⟶
        ModuleCat.of D[X] (PolynomialModule D M) :=
      ModuleCat.ofHom (polyMap D (M := M →₀ D) (N := M) f)
    have hSp_zero : iKp_hom ≫ fp_hom = 0 := by
      show ModuleCat.ofHom (polyMap D (M := K) (N := M →₀ D) iK) ≫
        ModuleCat.ofHom (polyMap D (M := M →₀ D) (N := M) f) = 0
      rw [← ModuleCat.ofHom_comp, hpoly0, ModuleCat.ofHom_zero]
    let Sp : ShortComplex (ModuleCat.{0} D[X]) :=
      ShortComplex.mk iKp_hom fp_hom hSp_zero
    have hSp : Sp.ShortExact := by
      refine ModuleCat.shortComplex_shortExact Sp ?_ ?_ ?_
      · intro p
        constructor
        · intro hp
          have hmem : ∀ n, p.coeff n ∈ K := by
            intro n
            have h := congrArg (fun u : PolynomialModule D M => u.coeff n) hp
            change (polyMap D (M := M →₀ D) (N := M) f p).coeff n =
              (0 : PolynomialModule D M).coeff n at h
            rw [coeff_polyMap, PolynomialModule.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
            exact h
          let q : ℕ →₀ K :=
            { support := p.coeff.support
              toFun := fun n => ⟨p.coeff n, hmem n⟩
              mem_support_toFun := fun n => by
                simp only [Finsupp.mem_support_iff, ne_eq]
                exact not_congr ⟨fun h0 => Subtype.ext h0, fun h0 => congrArg Subtype.val h0⟩ }
          refine ⟨PolynomialModule.ofCoeff D q, ?_⟩
          apply PolynomialModule.ext; apply Finsupp.ext; intro n
          change (polyMap D (M := K) (N := M →₀ D) iK (PolynomialModule.ofCoeff D q)).coeff n =
            p.coeff n
          rw [coeff_polyMap, PolynomialModule.coeff_ofCoeff]
          rfl
        · rintro ⟨q, rfl⟩
          exact congrArg (fun h => h q) hpoly0
      · intro p q hpq
        apply PolynomialModule.ext; apply Finsupp.ext; intro n
        have h := congrArg (fun u : PolynomialModule D (M →₀ D) => u.coeff n) hpq
        change (polyMap D (M := K) (N := M →₀ D) iK p).coeff n =
          (polyMap D (M := K) (N := M →₀ D) iK q).coeff n at h
        rw [coeff_polyMap, coeff_polyMap] at h
        exact Subtype.val_injective h
      · intro p
        classical
        let g : ℕ →₀ (M →₀ D) := Finsupp.mapRange (fun m => if m = 0 then 0 else Classical.choose (hf m))
          (by simp) p.coeff
        refine ⟨PolynomialModule.ofCoeff D g, ?_⟩
        ext n
        change (polyMap D (M := M →₀ D) (N := M) f (PolynomialModule.ofCoeff D g)).coeff n =
          p.coeff n
        rw [coeff_polyMap, PolynomialModule.coeff_ofCoeff]
        simp only [g, Finsupp.mapRange_apply]
        split_ifs with hm
        · simp [hm]
        · exact Classical.choose_spec (hf (p.coeff n))
    have hPfree' : Projective Sp.X₂ :=
      (IsProjective.iff_projective (R := D[X]) _).mp (polyExt_projective D (M →₀ D))
    exact (hSp.hasProjectiveDimensionLT_X₃_iff d hPfree').mpr hPKdim

/-- Hilbert syzygy step: if every `D`-module has projective dimension `≤ d`,
then every `D[X]`-module has projective dimension `≤ d + 1`. -/
lemma hasProjectiveDimensionLE_polynomial (D : Type) [CommRing D] (d : ℕ)
    (hD : ∀ M : ModuleCat.{0} D, HasProjectiveDimensionLE M d)
    (M : ModuleCat.{0} D[X]) :
    HasProjectiveDimensionLE M (d + 1) := by
  let : Module D M := Module.compHom M (Polynomial.C : D →+* D[X])
  let : IsScalarTower D D[X] M :=
    { smul_assoc := fun r p m => by
        change (r • p) • m = (Polynomial.C r) • (p • m)
        rw [← Polynomial.C_mul', mul_smul] }
  let MD : ModuleCat.{0} D := ModuleCat.of D M
  have hMD : HasProjectiveDimensionLE MD d := hD MD
  have hPM : HasProjectiveDimensionLE (ModuleCat.of D[X] (PolynomialModule D M)) d :=
    polyExt_hasProjectiveDimensionLE D d MD
  -- Canonical short exact sequence `0 → D[X] ⊗ M →[φ] D[X] ⊗ M →[ψ] M → 0`
  let ψ : PolynomialModule D M →ₗ[D[X]] M :=
    { toFun := fun p => p.coeff.sum fun n m => (Polynomial.X : D[X]) ^ n • m
      map_add' := fun p q => by
        change (p.coeff + q.coeff).sum _ = _
        rw [Finsupp.sum_add_index' (by intro; simp) (by intro _ _ _; simp [smul_add])]
      map_smul' := fun r p => by
        change (r • p).coeff.sum _ = r • p.coeff.sum _
        induction p using PolynomialModule.induction_linear with
        | zero => simp
        | add a b ha hb =>
          have hadd : ∀ u v : PolynomialModule D M,
              (u + v).coeff.sum (fun n m => (Polynomial.X : D[X]) ^ n • m) =
              u.coeff.sum (fun n m => (Polynomial.X : D[X]) ^ n • m) +
              v.coeff.sum (fun n m => (Polynomial.X : D[X]) ^ n • m) := by
            intro u v
            change (u.coeff + v.coeff).sum _ = _
            rw [Finsupp.sum_add_index' (by intro; simp) (by intro _ _ _; simp [smul_add])]
          rw [smul_add, hadd, hadd, ha, hb, smul_add]
        | single k m =>
          induction r using Polynomial.induction_on' with
          | add r₁ r₂ h₁ h₂ =>
            have hadd : ∀ u v : PolynomialModule D M,
                (u + v).coeff.sum (fun n m => (Polynomial.X : D[X]) ^ n • m) =
                u.coeff.sum (fun n m => (Polynomial.X : D[X]) ^ n • m) +
                v.coeff.sum (fun n m => (Polynomial.X : D[X]) ^ n • m) := by
              intro u v
              change (u.coeff + v.coeff).sum _ = _
              rw [Finsupp.sum_add_index' (by intro; simp) (by intro _ _ _; simp [smul_add])]
            rw [add_smul, add_smul, hadd, h₁, h₂]
          | monomial n a =>
            rw [PolynomialModule.monomial_smul_single]
            simp only [PolynomialModule.single, PolynomialModule.coeff_ofCoeff]
            rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
            rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_add, mul_smul, mul_smul]
            change (Polynomial.X : D[X]) ^ n • ((Polynomial.X : D[X]) ^ k • (Polynomial.C a • m)) =
              Polynomial.C a • ((Polynomial.X : D[X]) ^ n • ((Polynomial.X : D[X]) ^ k • m))
            rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
            exact congrArg (· • m) (by ring) }
  let mulX_M : M →ₗ[D] M :=
    { toFun := fun m => (Polynomial.X : D[X]) • m
      map_add' := fun m₁ m₂ => smul_add _ _ _
      map_smul' := fun r m => by
        change (Polynomial.X : D[X]) • (Polynomial.C r • m) =
          Polynomial.C r • ((Polynomial.X : D[X]) • m)
        rw [← mul_smul, ← mul_smul, mul_comm] }
  let φ : PolynomialModule D M →ₗ[D[X]] PolynomialModule D M :=
    (Polynomial.X : D[X]) • LinearMap.id - polyMap D mulX_M
  have hψφ : ψ.comp φ = 0 := by
    apply LinearMap.ext; intro p
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single i m =>
      simp only [φ, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, polyMap_single, map_sub]
      have hX : (Polynomial.X : D[X]) • PolynomialModule.single D i m =
          PolynomialModule.single D (i + 1) m := by
        have h1 : (Polynomial.X : D[X]) = Polynomial.monomial 1 (1 : D) := by
          simp [← Polynomial.C_mul_X_pow_eq_monomial]
        rw [h1, PolynomialModule.monomial_smul_single, one_smul, add_comm]
      rw [hX]
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, PolynomialModule.single,
        PolynomialModule.coeff_ofCoeff, mulX_M]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      rw [pow_succ, mul_smul, sub_self]
  let S : ShortComplex (ModuleCat.{0} D[X]) :=
    ShortComplex.mk (ModuleCat.ofHom φ) (ModuleCat.ofHom ψ)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro p; exact congrArg (fun f => f p) hψφ)
  have hφ_coeff : ∀ (p : PolynomialModule D M) (n : ℕ),
      (φ p).coeff n = (if n = 0 then 0 else p.coeff (n - 1)) - (Polynomial.X : D[X]) • p.coeff n := by
    intro p n
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, PolynomialModule.coeff_add, Finsupp.add_apply, ha, hb]
      split_ifs <;> · simp only [smul_add]; abel
    | single i m =>
      simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        polyMap_single, coeff_sub_polyMod, Finsupp.sub_apply]
      have hX : (Polynomial.X : D[X]) • PolynomialModule.single D i m =
          PolynomialModule.single D (i + 1) m := by
        have h1 : (Polynomial.X : D[X]) = Polynomial.monomial 1 (1 : D) := by
          simp [← Polynomial.C_mul_X_pow_eq_monomial]
        rw [h1, PolynomialModule.monomial_smul_single, one_smul, add_comm]
      rw [hX]
      simp only [PolynomialModule.single, PolynomialModule.coeff_ofCoeff, Finsupp.single_apply,
        mulX_M, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      · split_ifs <;> first | rfl | omega
      · split_ifs <;> simp
  have hS : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S ?_ ?_ ?_
    · -- exactness
      intro p
      constructor
      · intro hp
        suffices hrec : ∀ N : ℕ, ∀ p : PolynomialModule D M,
            (∀ k ≥ N, p.coeff k = 0) → ψ p = 0 → ∃ q, φ q = p by
          by_cases hne : p.coeff.support.Nonempty
          · exact hrec (p.coeff.support.max' hne + 1) p
              (fun k hk => by
                by_contra hc
                have hle := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hc)
                omega) hp
          · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
            refine ⟨0, ?_⟩
            ext n
            simp [hne]
        intro N
        induction N with
        | zero =>
          intro p hdeg _
          refine ⟨0, ?_⟩
          ext n
          simp [hdeg n (Nat.zero_le n)]
        | succ N ih =>
          intro p hdeg hp
          cases N with
          | zero =>
            have hp0 : p = PolynomialModule.single D 0 (p.coeff 0) := by
              ext n
              cases n with
              | zero => simp
              | succ k => simp [hdeg (k + 1) (by omega)]
            have hm0 : p.coeff 0 = 0 := by
              rw [hp0] at hp
              simpa [ψ] using hp
            refine ⟨0, ?_⟩
            rw [hp0, hm0]
            simp
          | succ N =>
            let m := p.coeff (N + 1)
            let p' := p - φ (PolynomialModule.single D N m)
            have hp'_deg : ∀ k ≥ N + 1, p'.coeff k = 0 := by
              intro k hk
              simp only [p', coeff_sub_polyMod, Finsupp.sub_apply, hφ_coeff]
              simp only [PolynomialModule.single, PolynomialModule.coeff_ofCoeff, Finsupp.single_apply]
              by_cases hkeq : k = N + 1
              · subst hkeq
                simp [m]
              · have hkgt : k ≥ N + 2 := by omega
                rw [hdeg k hkgt]
                have h1 : k ≠ 0 := by omega
                have h2 : N ≠ k - 1 := by omega
                have h3 : N ≠ k := by omega
                simp [h1, h2, h3]
            have hp'_ψ : ψ p' = 0 := by
              simp only [p', map_sub, hp, zero_sub, neg_eq_zero]
              exact congrArg (fun f => f (PolynomialModule.single D N m)) hψφ
            obtain ⟨q', hq'⟩ := ih p' hp'_deg hp'_ψ
            refine ⟨q' + PolynomialModule.single D N m, ?_⟩
            rw [map_add, hq']
            simp [p']
      · rintro ⟨q, rfl⟩
        exact congrArg (fun f => f q) hψφ
    · -- φ is injective
      intro p₁ p₂ h
      change φ p₁ = φ p₂ at h
      have h0 : φ (p₁ - p₂) = 0 := by rw [map_sub, h, sub_self]
      suffices hzero : ∀ q : PolynomialModule D M, φ q = 0 → q = 0 by
        exact sub_eq_zero.mp (hzero (p₁ - p₂) h0)
      intro q hq
      by_contra hqne
      have hsupp : q.coeff.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro hc
        apply hqne
        ext n
        simp [hc]
      let N := q.coeff.support.max' hsupp
      have hN_mem : N ∈ q.coeff.support := Finset.max'_mem _ hsupp
      have hN_ne : q.coeff N ≠ 0 := Finsupp.mem_support_iff.mp hN_mem
      have hN1_eq : q.coeff (N + 1) = 0 := by
        by_contra hne
        have hmem : N + 1 ∈ q.coeff.support := Finsupp.mem_support_iff.mpr hne
        have hle := Finset.le_max' _ _ hmem
        omega
      have hc := hφ_coeff q (N + 1)
      rw [hq, PolynomialModule.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hN1_eq, smul_zero, sub_zero] at hc
      exact hN_ne hc.symm
    · -- ψ is surjective
      intro m
      refine ⟨PolynomialModule.single D 0 m, ?_⟩
      change ψ (PolynomialModule.single D 0 m) = m
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, PolynomialModule.coeff_single]
      rw [Finsupp.sum_single_index (by simp)]
      simp
  exact hS.hasProjectiveDimensionLT_X₃ (d + 1) hPM
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of D[X] (PolynomialModule D M)) (d + 1) (d + 2)
      (Nat.le_add_right _ 1))

lemma hasInjectiveDimensionLE_of_forall_hasProjectiveDimensionLE
    (R : Type) [CommRing R] (d : ℕ)
    (hR : ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M d)
    (Q : ModuleCat.{0} R) :
    HasInjectiveDimensionLE Q d := by
  rw [HasInjectiveDimensionLE, hasInjectiveDimensionLT_iff]
  intro i hi M x
  have hM : HasProjectiveDimensionLT M (d + 1) := hR M
  exact Ext.eq_zero_of_hasProjectiveDimensionLT x (d + 1) hi

/-- Promote `IsLocalizedModule.iso` on `R` to a `Localization S`-linear equivalence. -/
noncomputable def localizedModuleSelfEquiv (R : Type) [CommRing R] (S : Submonoid R) :
    LocalizedModule S R ≃ₗ[Localization S] Localization S := by
  let e0 : LocalizedModule S R ≃ₗ[R] Localization S :=
    IsLocalizedModule.iso S (Algebra.linearMap R (Localization S))
  refine
    { toEquiv := e0.toEquiv
      map_add' := e0.map_add
      map_smul' := fun r x => ?_ }
  obtain ⟨⟨a, s⟩, hr⟩ := IsLocalization.surj S r
  change r * algebraMap R (Localization S) s.1 = algebraMap R (Localization S) a at hr
  have hu : IsUnit (algebraMap R (Localization S) s.1) := IsLocalization.map_units _ s
  apply hu.mul_right_cancel
  have h1 : e0 (r • x) * algebraMap R (Localization S) s.1 = s.1 • e0 (r • x) := by
    rw [Algebra.smul_def s.1 (e0 (r • x)), mul_comm]
  have h2 : (r • e0 x) * algebraMap R (Localization S) s.1 = a • e0 x := by
    rw [smul_eq_mul, Algebra.smul_def a (e0 x), mul_right_comm, hr]
  change e0 (r • x) * algebraMap R (Localization S) s.1 = (r • e0 x) * algebraMap R (Localization S) s.1
  rw [h1, h2, ← e0.map_smul, ← e0.map_smul]
  congr 1
  rw [← IsScalarTower.algebraMap_smul (Localization S) s.1 (r • x),
      ← IsScalarTower.algebraMap_smul (Localization S) a x,
      smul_smul, mul_comm, hr]

lemma localGorenstein_of_hasInjectiveDimensionLE_ring
    (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ)
    (hR : HasInjectiveDimensionLE (ModuleCat.of R R) n)
    (p : PrimeSpectrum R) :
    LocalGorenstein (Localization.AtPrime p.asIdeal) := by
  have : HasInjectiveDimensionLE (ModuleCat.of R R) n := hR
  refine ⟨n, ?_⟩
  have hloc : HasInjectiveDimensionLE
      ((ModuleCat.of R R).localizedModule p.asIdeal.primeCompl) n :=
    ModuleCat.localizedModule_hasInjectiveDimensionLE n p.asIdeal.primeCompl (ModuleCat.of R R)
  have hiso : Nonempty (((ModuleCat.of R R).localizedModule p.asIdeal.primeCompl) ≃ₗ[Localization.AtPrime p.asIdeal]
      ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) := by
    let eShrink : Shrink.{0} (LocalizedModule p.asIdeal.primeCompl R) ≃ₗ[Localization.AtPrime p.asIdeal]
        LocalizedModule p.asIdeal.primeCompl R :=
      Shrink.linearEquiv (Localization.AtPrime p.asIdeal) _
    let eLoc : LocalizedModule p.asIdeal.primeCompl R ≃ₗ[Localization.AtPrime p.asIdeal]
        Localization.AtPrime p.asIdeal :=
      localizedModuleSelfEquiv R p.asIdeal.primeCompl
    exact ⟨eShrink.trans eLoc⟩
  obtain ⟨e⟩ := hiso
  have hfin : HasInjectiveDimensionLE
      (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) n :=
    (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv e n).mp hloc
  exact (injectiveDimension_le_iff _ n).mpr hfin

lemma localGorenstein_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : LocalGorenstein R) : LocalGorenstein S := by
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv e.symm
  have hle : HasInjectiveDimensionLE (ModuleCat.of R R) n := (injectiveDimension_le_iff _ n).mp hn
  let esl : ModuleCat.of R R ≃ₛₗ[RingHomClass.toRingHom e] ModuleCat.of S S :=
    { toEquiv := e.toEquiv
      map_add' := e.map_add
      map_smul' := e.map_mul }
  have hle' : HasInjectiveDimensionLE (ModuleCat.of S S) n :=
    (ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv e esl n).mp hle
  exact (injectiveDimension_le_iff _ n).mpr hle'

lemma gorenstein_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : Gorenstein R) : Gorenstein S := by
  intro q
  let p : PrimeSpectrum R := ⟨q.asIdeal.comap e.toRingHom, Ideal.IsPrime.comap e.toRingHom⟩
  have hloc : LocalGorenstein (Localization.AtPrime p.asIdeal) := h p
  let eloc : Localization.AtPrime p.asIdeal ≃+* Localization.AtPrime q.asIdeal :=
    IsLocalization.ringEquivOfRingEquiv (M := p.asIdeal.primeCompl) (T := q.asIdeal.primeCompl)
      (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) e
      (by
        ext x
        simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, p, Ideal.mem_comap]
        exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy,
          fun hx => ⟨e.symm x, by simpa [RingEquiv.apply_symm_apply] using hx, e.apply_symm_apply x⟩⟩)
  exact localGorenstein_of_ringEquiv eloc hloc

/-- Wrapper for `Hom_S(B, M)` equipped with its coinduced `B`-module structure `(r • f) b = f (r * b)`. -/
structure Coind (S B M : Type) [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] where
  hom : B →ₗ[S] M

lemma Coind.ext {S B M : Type} [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] {f g : Coind S B M}
    (h : ∀ b, f.hom b = g.hom b) : f = g := by
  cases f; cases g; simp only [Coind.mk.injEq]; apply LinearMap.ext; intro b; exact h b

instance {S B M : Type} [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] : Zero (Coind S B M) := ⟨⟨0⟩⟩
instance {S B M : Type} [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] : Add (Coind S B M) := ⟨fun f g => ⟨f.hom + g.hom⟩⟩
instance {S B M : Type} [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] : Neg (Coind S B M) := ⟨fun f => ⟨-f.hom⟩⟩
instance {S B M : Type} [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] : Sub (Coind S B M) := ⟨fun f g => ⟨f.hom - g.hom⟩⟩

instance {S B M : Type} [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] : AddCommGroup (Coind S B M) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := Coind.ext fun b => add_assoc (f.hom b) (g.hom b) (h.hom b)
  zero_add f := Coind.ext fun b => zero_add (f.hom b)
  add_zero f := Coind.ext fun b => add_zero (f.hom b)
  neg_add_cancel f := Coind.ext fun b => neg_add_cancel (f.hom b)
  add_comm f g := Coind.ext fun b => add_comm (f.hom b) (g.hom b)
  sub_eq_add_neg f g := Coind.ext fun b => sub_eq_add_neg (f.hom b) (g.hom b)

@[simp] lemma Coind.zero_hom {S B M : Type} [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] : (0 : Coind S B M).hom = 0 := rfl
@[simp] lemma Coind.add_hom {S B M : Type} [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] (f g : Coind S B M) : (f + g).hom = f.hom + g.hom := rfl

instance {S B M : Type} [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] : Module B (Coind S B M) where
  smul r f :=
    ⟨{ toFun := fun b => f.hom (r * b)
       map_add' := fun b₁ b₂ => by rw [mul_add, map_add]
       map_smul' := fun s b => by
         rw [Algebra.smul_def s b, mul_left_comm, ← Algebra.smul_def s (r * b)]
         exact f.hom.map_smul s (r * b) }⟩
  one_smul f := Coind.ext fun b => by change f.hom (1 * b) = f.hom b; rw [one_mul]
  mul_smul r₁ r₂ f := Coind.ext fun b => by
    change f.hom ((r₁ * r₂) * b) = f.hom (r₂ * (r₁ * b))
    exact congrArg f.hom (by ring)
  smul_zero _ := Coind.ext fun _ => rfl
  smul_add _ _ _ := Coind.ext fun _ => rfl
  add_smul r₁ r₂ f := Coind.ext fun b => by
    change f.hom ((r₁ + r₂) * b) = f.hom (r₁ * b) + f.hom (r₂ * b)
    rw [add_mul, map_add]
  zero_smul f := Coind.ext fun b => by change f.hom (0 * b) = 0; rw [zero_mul, map_zero]

@[simp] lemma Coind.smul_hom_apply {S B M : Type} [CommRing S] [CommRing B] [Algebra S B]
    [AddCommGroup M] [Module S M] (r b : B) (f : Coind S B M) :
    (r • f).hom b = f.hom (r * b) := rfl

/-- Coinduction `Hom_S(B, M)` preserves injective objects for any ring hom `S →+* B`. -/
lemma injective_linearMap_of_injective {S B : Type} [CommRing S] [CommRing B] [Algebra S B]
    (M : Type) [AddCommGroup M] [Module S M] [Module.Injective S M] :
    Module.Injective B (Coind S B M) where
  out X Y _ _ _ _ i hi f := by
    let : Module S X := Module.compHom X (algebraMap S B)
    let : Module S Y := Module.compHom Y (algebraMap S B)
    let : IsScalarTower S B X := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let : IsScalarTower S B Y := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let iS : X →ₗ[S] Y := i.restrictScalars S
    let f0 : X →ₗ[S] M :=
      { toFun := fun x => (f x).hom 1
        map_add' := fun x₁ x₂ => by simp
        map_smul' := fun s x => by
          change (f (algebraMap S B s • x)).hom 1 = s • (f x).hom 1
          rw [f.map_smul, Coind.smul_hom_apply, ← Algebra.smul_def s (1 : B)]
          exact (f x).hom.map_smul s 1 }
    obtain ⟨g0, hg0⟩ := (‹Module.Injective S M›).out iS hi f0
    refine ⟨{ toFun := fun y =>
                ⟨{ toFun := fun b => g0 (b • y)
                   map_add' := fun b₁ b₂ => by rw [add_smul, map_add]
                   map_smul' := fun s b => by
                     rw [smul_assoc]
                     exact g0.map_smul s (b • y) }⟩
              map_add' := fun y₁ y₂ => Coind.ext fun b => by simp [smul_add]
              map_smul' := fun b' y => Coind.ext fun b => by
                change g0 (b • (b' • y)) = g0 ((b' * b) • y)
                rw [← mul_smul, mul_comm] }, ?_⟩
    intro x; apply Coind.ext; intro b
    change g0 (b • i x) = (f x).hom b
    have hbi : b • i x = iS (b • x) := (i.map_smul b x).symm
    rw [hbi, hg0 (b • x)]
    change (f (b • x)).hom 1 = (f x).hom b
    rw [f.map_smul, Coind.smul_hom_apply, mul_one]

/-- If `B` is free of rank 2 over `S`, then `Hom_S(B, -)` preserves `HasInjectiveDimensionLE`. -/
lemma hasInjectiveDimensionLE_linearMap_of_free2 {S B : Type} [CommRing S] [CommRing B]
    [Algebra S B] (eB : B ≃ₗ[S] (Fin 2 → S))
    (n : ℕ) (M : ModuleCat.{0} S) [HasInjectiveDimensionLE M n] :
    HasInjectiveDimensionLE (ModuleCat.of B (Coind S B M)) n := by
  induction n generalizing M with
  | zero =>
    have hM : Injective M := injective_iff_hasInjectiveDimensionLT_one.mpr ‹_›
    have hMinj : Module.Injective S M := Module.injective_module_of_injective_object S M (inj := hM)
    have hBinj : Module.Injective B (Coind S B M) := injective_linearMap_of_injective M
    have hBcat : Injective (ModuleCat.of B (Coind S B M)) :=
      (Module.injective_iff_injective_object B (Coind S B M)).mp hBinj
    exact injective_iff_hasInjectiveDimensionLT_one.mp hBcat
  | succ n ih =>
    have ei : EnoughInjectives (ModuleCat.{0} S) := inferInstance
    rcases ei.1 M with ⟨E, hE, f, _⟩
    let T := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel f }
    let tf : T.X₁ →ₗ[S] T.X₂ := T.f.hom
    let tg : T.X₂ →ₗ[S] T.X₃ := T.g.hom
    have hTfn : Function.Injective tf ∧ Function.Surjective tg ∧ Function.Exact tf tg :=
      ⟨hT.moduleCat_injective_f, hT.moduleCat_surjective_g,
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact⟩
    have hCdim : HasInjectiveDimensionLE T.X₃ n :=
      (hT.hasInjectiveDimensionLT_X₃_iff n hE).mpr ‹_›
    let fB : Coind S B T.X₁ →ₗ[B] Coind S B T.X₂ :=
      { toFun := fun φ => ⟨tf.comp φ.hom⟩
        map_add' := fun _ _ => Coind.ext fun _ => by simp
        map_smul' := fun _ _ => Coind.ext fun _ => rfl }
    let gB : Coind S B T.X₂ →ₗ[B] Coind S B T.X₃ :=
      { toFun := fun φ => ⟨tg.comp φ.hom⟩
        map_add' := fun _ _ => Coind.ext fun _ => by simp
        map_smul' := fun _ _ => Coind.ext fun _ => rfl }
    let TB : ShortComplex (ModuleCat.{0} B) :=
      ShortComplex.mk (ModuleCat.ofHom fB) (ModuleCat.ofHom gB)
        (by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply Coind.ext; intro b
          change tg (tf (φ.hom b)) = 0
          exact (hTfn.2.2 (tf (φ.hom b))).mpr ⟨φ.hom b, rfl⟩)
    have hTB : TB.ShortExact := by
      refine ModuleCat.shortComplex_shortExact TB ?_ ?_ ?_
      · intro φ
        constructor
        · intro hφ
          have hmem : ∀ b, ∃ x, tf x = φ.hom b := fun b =>
            (hTfn.2.2 (φ.hom b)).mp (congrArg (fun u : Coind S B T.X₃ => u.hom b) hφ)
          let b0 := eB.symm (Pi.single 0 1)
          let b1 := eB.symm (Pi.single 1 1)
          obtain ⟨x0, hx0⟩ := hmem b0
          obtain ⟨x1, hx1⟩ := hmem b1
          let ψ : B →ₗ[S] T.X₁ :=
            { toFun := fun b => eB b 0 • x0 + eB b 1 • x1
              map_add' := fun x y => by simp [add_smul]; abel
              map_smul' := fun s x => by simp [smul_add, mul_smul] }
          refine ⟨⟨ψ⟩, Coind.ext fun b => ?_⟩
          have hb : b = eB b 0 • b0 + eB b 1 • b1 := by
            apply eB.injective
            ext i
            fin_cases i <;> simp [b0, b1]
          change tf (ψ b) = φ.hom b
          conv_rhs => rw [hb]
          simp [ψ, hx0, hx1]
        · rintro ⟨ψ, rfl⟩
          apply Coind.ext; intro b
          change tg (tf (ψ.hom b)) = 0
          exact (hTfn.2.2 (tf (ψ.hom b))).mpr ⟨ψ.hom b, rfl⟩
      · intro φ₁ φ₂ h
        apply Coind.ext; intro b
        exact hTfn.1 (congrArg (fun u : Coind S B T.X₂ => u.hom b) h)
      · intro ψ
        let b0 := eB.symm (Pi.single 0 1)
        let b1 := eB.symm (Pi.single 1 1)
        obtain ⟨y0, hy0⟩ := hTfn.2.1 (ψ.hom b0)
        obtain ⟨y1, hy1⟩ := hTfn.2.1 (ψ.hom b1)
        let φ : B →ₗ[S] T.X₂ :=
          { toFun := fun b => eB b 0 • y0 + eB b 1 • y1
            map_add' := fun x y => by simp [add_smul]; abel
            map_smul' := fun s x => by simp [smul_add, mul_smul] }
        refine ⟨⟨φ⟩, Coind.ext fun b => ?_⟩
        have hb : b = eB b 0 • b0 + eB b 1 • b1 := by
          apply eB.injective
          ext i
          fin_cases i <;> simp [b0, b1]
        change tg (φ b) = ψ.hom b
        conv_rhs => rw [hb]
        simp [φ, hy0, hy1]
    have hEB : Injective TB.X₂ := by
      have : Module.Injective S E := Module.injective_module_of_injective_object S E (inj := hE)
      exact (Module.injective_iff_injective_object B (Coind S B E)).mp
        (injective_linearMap_of_injective E)
    have hCB : HasInjectiveDimensionLE TB.X₃ n := @ih T.X₃ hCdim
    exact (hTB.hasInjectiveDimensionLT_X₃_iff n hEB).mp hCB

end HomologicalHelpers

-- Section 2: The ring P = ℂ[X][Y] and the subalgebra A

abbrev P := Polynomial (Polynomial ℂ)

noncomputable def xP : P := Polynomial.C Polynomial.X
noncomputable def yP : P := Polynomial.X

lemma coeff_C_C_mul_xP_pow_yP_pow (c : ℂ) (a b m n : ℕ) :
    ((Polynomial.C (Polynomial.C c) * xP ^ a * yP ^ b).coeff m).coeff n =
    if m = b ∧ n = a then c else 0 := by
  have hx : xP ^ a = Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ a) := (map_pow _ _ _).symm
  rw [hx, ← map_mul, Polynomial.coeff_C_mul,
    show yP ^ b = (Polynomial.X : P) ^ b from rfl, Polynomial.coeff_X_pow]
  by_cases h1 : m = b
  · rw [if_pos h1, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h2 : n = a
    · rw [if_pos h2, mul_one, if_pos ⟨h1, h2⟩]
    · rw [if_neg h2, mul_zero, if_neg fun h => h2 h.2]
  · rw [if_neg h1, mul_zero, Polynomial.coeff_zero, if_neg fun h => h1 h.1]

/-- The subalgebra `A ⊂ ℂ[X, Y]` of polynomials `f` with `f(X, 0)` even in `X` and `f(0, Y)` even in `Y`. -/
noncomputable def ASubalg : Subalgebra ℂ P where
  carrier := {f : P | (∀ n, Odd n → (f.coeff 0).coeff n = 0) ∧
                      (∀ m, Odd m → (f.coeff m).coeff 0 = 0)}
  mul_mem' {f g} hf hg := by
    constructor
    · intro n hn
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro ab hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases h1 : Odd ab.1
      · rw [hf.1 ab.1 h1, zero_mul]
      · have h2 : Odd ab.2 := by
          rw [Nat.not_odd_iff_even] at h1
          rcases h1 with ⟨k, hk⟩
          rcases hn with ⟨m, hm⟩
          exact ⟨m - k, by omega⟩
        rw [hg.1 ab.2 h2, mul_zero]
    · intro m hm
      rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro ab hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [Polynomial.mul_coeff_zero]
      by_cases h1 : Odd ab.1
      · rw [hf.2 ab.1 h1, zero_mul]
      · have h2 : Odd ab.2 := by
          rw [Nat.not_odd_iff_even] at h1
          rcases h1 with ⟨k, hk⟩
          rcases hm with ⟨r, hr⟩
          exact ⟨r - k, by omega⟩
        rw [hg.2 ab.2 h2, mul_zero]
  one_mem' := by
    constructor
    · intro n hn
      rcases hn with ⟨k, rfl⟩
      change ((1 : P).coeff 0).coeff (2 * k + 1) = 0
      rw [← Polynomial.C_1, Polynomial.coeff_C_zero, ← Polynomial.C_1, Polynomial.coeff_C_succ]
    · intro m hm
      rcases hm with ⟨k, rfl⟩
      change ((1 : P).coeff (2 * k + 1)).coeff 0 = 0
      rw [← Polynomial.C_1, Polynomial.coeff_C_succ, Polynomial.coeff_zero]
  add_mem' {f g} hf hg := by
    constructor
    · intro n hn; simp [hf.1 n hn, hg.1 n hn]
    · intro m hm; simp [hf.2 m hm, hg.2 m hm]
  zero_mem' := by simp
  algebraMap_mem' c := by
    constructor
    · intro n hn
      rcases hn with ⟨k, rfl⟩
      change ((Polynomial.C (Polynomial.C c) : P).coeff 0).coeff (2 * k + 1) = 0
      simp
    · intro m hm
      rcases hm with ⟨k, rfl⟩
      change ((Polynomial.C (Polynomial.C c) : P).coeff (2 * k + 1)).coeff 0 = 0
      simp

noncomputable abbrev ASubring : Subring P := ASubalg.toSubring

abbrev A : Type := ASubring

noncomputable instance instAlgebraCA : Algebra ℂ A := ASubalg.algebra

noncomputable def inclA : A →+* P := ASubring.subtype

@[simp]
lemma inclA_val (a : A) : inclA a = a.1 := rfl

noncomputable def x2A : A := ⟨xP ^ 2, by
  have hx : xP ^ 2 = Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ 2) :=
    (map_pow Polynomial.C Polynomial.X 2).symm
  constructor
  · intro n hn
    change ((xP ^ 2).coeff 0).coeff n = 0
    rw [hx, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; exact absurd hn (by decide)
    · rfl
  · intro m hm
    rcases hm with ⟨k, rfl⟩
    change ((xP ^ 2).coeff (2 * k + 1)).coeff 0 = 0
    rw [hx, Polynomial.coeff_C_succ, Polynomial.coeff_zero]⟩

noncomputable def y2A : A := ⟨yP ^ 2, by
  constructor
  · intro n hn
    change (((Polynomial.X : P) ^ 2).coeff 0).coeff n = 0
    simp [Polynomial.coeff_X_pow]
  · intro m hm
    change (((Polynomial.X : P) ^ 2).coeff m).coeff 0 = 0
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; exact absurd hm (by decide)
    · simp⟩

noncomputable def xyA : A := ⟨xP * yP, by
  constructor
  · intro n _
    change ((Polynomial.C Polynomial.X * Polynomial.X : P).coeff 0).coeff n = 0
    simp
  · intro m _
    change ((Polynomial.C Polynomial.X * Polynomial.X : P).coeff m).coeff 0 = 0
    rw [Polynomial.coeff_C_mul_X]
    split_ifs <;> simp⟩

noncomputable def xy2A : A := ⟨xP * yP ^ 2, by
  constructor
  · intro n _
    change ((Polynomial.C Polynomial.X * Polynomial.X ^ 2 : P).coeff 0).coeff n = 0
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro m _
    change ((Polynomial.C Polynomial.X * Polynomial.X ^ 2 : P).coeff m).coeff 0 = 0
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp⟩

noncomputable def x2yA : A := ⟨xP ^ 2 * yP, by
  have hx : xP ^ 2 = Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ 2) :=
    (map_pow Polynomial.C Polynomial.X 2).symm
  constructor
  · intro n _
    change ((xP ^ 2 * Polynomial.X : P).coeff 0).coeff n = 0
    rw [hx, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero, Polynomial.coeff_zero]
  · intro m _
    change ((xP ^ 2 * Polynomial.X : P).coeff m).coeff 0 = 0
    rw [hx, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs
    · rw [mul_one, Polynomial.coeff_X_pow]; norm_num
    · rw [mul_zero, Polynomial.coeff_zero]⟩

/-- Direct ring hom `swapPRingHom : P →+* P` sending `xP ↦ yP`, `yP ↦ xP`. -/
noncomputable def swapPRingHom : P →+* P :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) yP)
    xP

lemma swapPRingHom_C_C (c : ℂ) : swapPRingHom (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := by
  simp [swapPRingHom]

lemma swapPRingHom_xP : swapPRingHom xP = yP := by
  simp [swapPRingHom, xP, yP]

lemma swapPRingHom_yP : swapPRingHom yP = xP := by
  simp [swapPRingHom, xP, yP]

lemma swapPRingHom_comp_self : swapPRingHom.comp swapPRingHom = RingHom.id P := by
  apply Polynomial.ringHom_ext
  · intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial n c =>
      simp only [RingHom.comp_apply, RingHom.id_apply, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, swapPRingHom_C_C]
      change Polynomial.C (Polynomial.C c) * swapPRingHom (swapPRingHom xP) ^ n =
        Polynomial.C (Polynomial.C c) * xP ^ n
      rw [swapPRingHom_xP, swapPRingHom_yP]
  · change swapPRingHom (swapPRingHom yP) = yP
    rw [swapPRingHom_yP, swapPRingHom_xP]

lemma coeff_swapPRingHom (f : P) (m n : ℕ) :
    ((swapPRingHom f).coeff m).coeff n = (f.coeff n).coeff m := by
  induction f using Polynomial.induction_on' generalizing m n with
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial j q =>
    induction q using Polynomial.induction_on' generalizing m n with
    | add q₁ q₂ h₁ h₂ =>
      have : Polynomial.monomial j (q₁ + q₂) = Polynomial.monomial j q₁ + Polynomial.monomial j q₂ :=
        map_add (Polynomial.monomial j) q₁ q₂
      rw [this, map_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_add, h₁, h₂]
    | monomial i c =>
      have hmon : Polynomial.monomial j (Polynomial.monomial i c) =
          Polynomial.C (Polynomial.C c) * xP ^ i * yP ^ j := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmon, map_mul, map_mul, map_pow, map_pow, swapPRingHom_C_C, swapPRingHom_xP, swapPRingHom_yP]
      rw [show Polynomial.C (Polynomial.C c) * yP ^ i * xP ^ j =
        Polynomial.C (Polynomial.C c) * xP ^ j * yP ^ i by ring]
      rw [coeff_C_C_mul_xP_pow_yP_pow c j i m n, coeff_C_C_mul_xP_pow_yP_pow c i j n m]
      by_cases h : m = i ∧ n = j
      · simp [h]
      · have h' : ¬(n = j ∧ m = i) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [h, h']

lemma swapPRingHom_mem_A {f : P} (hf : f ∈ ASubalg) : swapPRingHom f ∈ ASubalg := by
  constructor
  · intro n hn
    rw [coeff_swapPRingHom]
    exact hf.2 n hn
  · intro m hm
    rw [coeff_swapPRingHom]
    exact hf.1 m hm

noncomputable def swapAEquiv : A ≃+* A where
  toFun a := ⟨swapPRingHom a.1, swapPRingHom_mem_A a.2⟩
  invFun a := ⟨swapPRingHom a.1, swapPRingHom_mem_A a.2⟩
  left_inv a := by
    apply Subtype.ext
    exact RingHom.congr_fun swapPRingHom_comp_self a.1
  right_inv a := by
    apply Subtype.ext
    exact RingHom.congr_fun swapPRingHom_comp_self a.1
  map_mul' a b := by apply Subtype.ext; exact map_mul swapPRingHom a.1 b.1
  map_add' a b := by apply Subtype.ext; exact map_add swapPRingHom a.1 b.1

lemma swapAEquiv_x2A : swapAEquiv x2A = y2A := by
  apply Subtype.ext
  change swapPRingHom (xP ^ 2) = yP ^ 2
  rw [map_pow, swapPRingHom_xP]

lemma swapAEquiv_y2A : swapAEquiv y2A = x2A := by
  apply Subtype.ext
  change swapPRingHom (yP ^ 2) = xP ^ 2
  rw [map_pow, swapPRingHom_yP]

-- Section 3: A as a free P-module of rank 4 via sqMap

/-- `sqMapP : P →+* P` sends `X ↦ X^2`, `Y ↦ Y^2`. -/
noncomputable def sqMapP : P →+* P :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) (xP ^ 2))
    (yP ^ 2)

lemma sqMapP_C_C (c : ℂ) : sqMapP (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := by
  simp [sqMapP]

lemma sqMapP_xP : sqMapP xP = xP ^ 2 := by
  simp [sqMapP, xP]

lemma sqMapP_yP : sqMapP yP = yP ^ 2 := by
  simp [sqMapP, yP]

lemma coeff_sqMapP (f : P) (m n : ℕ) :
    ((sqMapP f).coeff m).coeff n =
      if Even m ∧ Even n then (f.coeff (m / 2)).coeff (n / 2) else 0 := by
  induction f using Polynomial.induction_on' generalizing m n with
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, Polynomial.coeff_add, h₁, h₂]
    split_ifs <;> simp
  | monomial j q =>
    induction q using Polynomial.induction_on' generalizing m n with
    | add q₁ q₂ h₁ h₂ =>
      have : Polynomial.monomial j (q₁ + q₂) = Polynomial.monomial j q₁ + Polynomial.monomial j q₂ :=
        map_add (Polynomial.monomial j) q₁ q₂
      rw [this, map_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_add, h₁, h₂]
      split_ifs <;> simp
    | monomial i c =>
      have hmon : Polynomial.monomial j (Polynomial.monomial i c) =
          Polynomial.C (Polynomial.C c) * xP ^ i * yP ^ j := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmon, map_mul, map_mul, map_pow, map_pow, sqMapP_C_C, sqMapP_xP, sqMapP_yP,
        ← pow_mul, ← pow_mul]
      rw [coeff_C_C_mul_xP_pow_yP_pow c (2 * i) (2 * j) m n,
          coeff_C_C_mul_xP_pow_yP_pow c i j (m / 2) (n / 2)]
      by_cases h : m = 2 * j ∧ n = 2 * i
      · rcases h with ⟨rfl, rfl⟩
        have hj2 : 2 * j / 2 = j := by omega
        have hi2 : 2 * i / 2 = i := by omega
        simp [even_two_mul, hj2, hi2]
      · rw [if_neg h]
        by_cases h1 : Even m ∧ Even n
        · rw [if_pos h1]
          by_cases h2 : m / 2 = j ∧ n / 2 = i
          · exfalso; apply h
            rcases h1 with ⟨⟨j', rfl⟩, ⟨i', rfl⟩⟩
            rcases h2 with ⟨hj', hi'⟩
            omega
          · rw [if_neg h2]
        · rw [if_neg h1]

lemma sqMapP_mem_A (f : P) : sqMapP f ∈ ASubalg := by
  constructor
  · intro n hn
    rw [coeff_sqMapP]
    have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    simp [hnot]
  · intro m hm
    rw [coeff_sqMapP]
    have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hm
    simp [hnot]

noncomputable def sqMap : P →+* A where
  toFun f := ⟨sqMapP f, sqMapP_mem_A f⟩
  map_one' := by apply Subtype.ext; exact map_one sqMapP
  map_mul' f g := by apply Subtype.ext; exact map_mul sqMapP f g
  map_zero' := by apply Subtype.ext; exact map_zero sqMapP
  map_add' f g := by apply Subtype.ext; exact map_add sqMapP f g

lemma sqMap_injective : Function.Injective sqMap := by
  intro f g hfg
  have h : sqMapP f = sqMapP g := congrArg Subtype.val hfg
  ext m n
  have hc := congrArg (fun u : P => (u.coeff (2 * m)).coeff (2 * n)) h
  have hm2 : 2 * m / 2 = m := by omega
  have hn2 : 2 * n / 2 = n := by omega
  simpa [coeff_sqMapP, even_two_mul, hm2, hn2] using hc

/-- Helper to extract a polynomial from a function `ℕ → ℕ → ℂ` with finite support. -/
noncomputable def mkPoly2 (N M : ℕ) (c : ℕ → ℕ → ℂ) : P :=
  ∑ j ∈ Finset.range (M + 1), Polynomial.monomial j (∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (c j i))

lemma coeff_mkPoly2 (N M : ℕ) (c : ℕ → ℕ → ℂ) (m n : ℕ) :
    ((mkPoly2 N M c).coeff m).coeff n = if m ≤ M ∧ n ≤ N then c m n else 0 := by
  simp only [mkPoly2, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hm : m ≤ M
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hn : n ≤ N
      · rw [Finset.sum_eq_single n]
        · simp [hm, hn]
        · intro i _ hin; simp [hin]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · rw [Finset.sum_eq_zero]
        · simp [hm, hn]
        · intro i hi
          have : i ≠ n := by have := Finset.mem_range.mp hi; omega
          simp [this]
    · intro j _ hjm; simp [hjm]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · rw [Finset.sum_eq_zero]
    · simp [hm]
    · intro j hj
      have : j ≠ m := by have := Finset.mem_range.mp hj; omega
      simp [this]

lemma coeff_mul_xP_pow_yP_pow (f : P) (a b m n : ℕ) :
    ((f * xP ^ a * yP ^ b).coeff m).coeff n =
      if b ≤ m ∧ a ≤ n then (f.coeff (m - b)).coeff (n - a) else 0 := by
  have hx : xP ^ a = Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ a) := (map_pow _ _ _).symm
  have hy : yP ^ b = (Polynomial.X : P) ^ b := rfl
  rw [hy, Polynomial.coeff_mul_X_pow']
  by_cases hb : b ≤ m
  · rw [if_pos hb, hx, mul_comm f _, Polynomial.coeff_C_mul, mul_comm, Polynomial.coeff_mul_X_pow']
    by_cases ha : a ≤ n
    · rw [if_pos ha, if_pos ⟨hb, ha⟩]
    · rw [if_neg ha, if_neg fun h => ha h.2]
  · rw [if_neg hb, Polynomial.coeff_zero, if_neg fun h => hb h.1]

noncomputable def toA_map : (Fin 4 → P) →ₗ[ℂ] A where
  toFun v := sqMap (v 0) + sqMap (v 1) * xyA + sqMap (v 2) * xy2A + sqMap (v 3) * x2yA
  map_add' v w := by
    simp only [Pi.add_apply, map_add, add_mul]
    ring
  map_smul' c v := by
    simp only [Pi.smul_apply, RingHom.id_apply]
    apply Subtype.ext
    have hsmulP : ∀ (p : P), c • p = Polynomial.C (Polynomial.C c) * p := by
      intro p
      ext m n; simp [Polynomial.coeff_C_mul]
    have hsmul : ∀ (p : P), sqMapP (c • p) = Polynomial.C (Polynomial.C c) * sqMapP p := by
      intro p
      rw [hsmulP, map_mul, sqMapP_C_C]
    have h1 : (sqMap (c • v 0) + sqMap (c • v 1) * xyA + sqMap (c • v 2) * xy2A + sqMap (c • v 3) * x2yA).1 =
        sqMapP (c • v 0) + sqMapP (c • v 1) * (xP * yP) +
        sqMapP (c • v 2) * (xP * yP ^ 2) + sqMapP (c • v 3) * (xP ^ 2 * yP) := rfl
    have h2 : (c • (sqMap (v 0) + sqMap (v 1) * xyA + sqMap (v 2) * xy2A + sqMap (v 3) * x2yA)).1 =
        c • (sqMapP (v 0) + sqMapP (v 1) * (xP * yP) +
          sqMapP (v 2) * (xP * yP ^ 2) + sqMapP (v 3) * (xP ^ 2 * yP)) := rfl
    rw [h1, h2, hsmul, hsmul, hsmul, hsmul, hsmulP]
    ring

lemma ite_and_ite_zero {α : Type} [Zero α] (p1 p2 q1 q2 : Prop)
    [Decidable p1] [Decidable p2] [Decidable q1] [Decidable q2]
    [Decidable (p1 ∧ p2)] [Decidable (q1 ∧ q2)] [Decidable (p1 ∧ p2 ∧ q1 ∧ q2)] (x : α) :
    (if p1 ∧ p2 then if q1 ∧ q2 then x else 0 else 0) =
    (if p1 ∧ p2 ∧ q1 ∧ q2 then x else 0) := by
  by_cases hp1 : p1 <;> by_cases hp2 : p2 <;> by_cases hq1 : q1 <;> by_cases hq2 : q2 <;>
    simp [hp1, hp2, hq1, hq2]

lemma coeff_toA_map (u : Fin 4 → P) (m n : ℕ) :
    ((toA_map u).1.coeff m).coeff n =
      (if Even m ∧ Even n then ((u 0).coeff (m / 2)).coeff (n / 2) else 0) +
      (if 1 ≤ m ∧ 1 ≤ n ∧ Even (m - 1) ∧ Even (n - 1) then ((u 1).coeff ((m - 1) / 2)).coeff ((n - 1) / 2) else 0) +
      (if 2 ≤ m ∧ 1 ≤ n ∧ Even (m - 2) ∧ Even (n - 1) then ((u 2).coeff ((m - 2) / 2)).coeff ((n - 1) / 2) else 0) +
      (if 1 ≤ m ∧ 2 ≤ n ∧ Even (m - 1) ∧ Even (n - 2) then ((u 3).coeff ((m - 1) / 2)).coeff ((n - 2) / 2) else 0) := by
  have h1 : (toA_map u).1 = sqMapP (u 0) + sqMapP (u 1) * xP ^ 1 * yP ^ 1 +
      sqMapP (u 2) * xP ^ 1 * yP ^ 2 + sqMapP (u 3) * xP ^ 2 * yP ^ 1 := by
    change sqMapP (u 0) + sqMapP (u 1) * (xP * yP) +
      sqMapP (u 2) * (xP * yP ^ 2) + sqMapP (u 3) * (xP ^ 2 * yP) = _
    simp only [pow_one, mul_assoc]
  rw [h1]
  simp only [Polynomial.coeff_add, coeff_sqMapP, coeff_mul_xP_pow_yP_pow, ite_and_ite_zero]

set_option maxHeartbeats 1000000 in
lemma toA_map_injective : Function.Injective toA_map := by
  intro v w hvw
  have h : (toA_map v).1 = (toA_map w).1 := congrArg Subtype.val hvw
  funext k
  ext m n
  fin_cases k
  · have := congrArg (fun f : P => (f.coeff (2 * m)).coeff (2 * n)) h
    rw [coeff_toA_map v, coeff_toA_map w] at this
    have h1 : ¬ (1 ≤ 2 * m ∧ 1 ≤ 2 * n ∧ Even (2 * m - 1) ∧ Even (2 * n - 1)) := by
      rintro ⟨_, _, ⟨k, hk⟩, _⟩; omega
    have h2 : ¬ (2 ≤ 2 * m ∧ 1 ≤ 2 * n ∧ Even (2 * m - 2) ∧ Even (2 * n - 1)) := by
      rintro ⟨_, _, _, ⟨k, hk⟩⟩; omega
    have h3 : ¬ (1 ≤ 2 * m ∧ 2 ≤ 2 * n ∧ Even (2 * m - 1) ∧ Even (2 * n - 2)) := by
      rintro ⟨_, _, ⟨k, hk⟩, _⟩; omega
    have h0 : Even (2 * m) ∧ Even (2 * n) := ⟨even_two_mul m, even_two_mul n⟩
    have h2m : 2 * m / 2 = m := by omega
    have h2n : 2 * n / 2 = n := by omega
    simp only [if_pos h0, if_neg h1, if_neg h2, if_neg h3, h2m, h2n, add_zero] at this
    simpa using this
  · have := congrArg (fun f : P => (f.coeff (2 * m + 1)).coeff (2 * n + 1)) h
    rw [coeff_toA_map v, coeff_toA_map w] at this
    have h0 : ¬ (Even (2 * m + 1) ∧ Even (2 * n + 1)) := by rintro ⟨⟨k, hk⟩, _⟩; omega
    have h1 : 1 ≤ 2 * m + 1 ∧ 1 ≤ 2 * n + 1 ∧ Even (2 * m + 1 - 1) ∧ Even (2 * n + 1 - 1) :=
      ⟨by omega, by omega, ⟨m, by omega⟩, ⟨n, by omega⟩⟩
    have h2 : ¬ (2 ≤ 2 * m + 1 ∧ 1 ≤ 2 * n + 1 ∧ Even (2 * m + 1 - 2) ∧ Even (2 * n + 1 - 1)) := by
      rintro ⟨_, _, ⟨k, hk⟩, _⟩; omega
    have h3 : ¬ (1 ≤ 2 * m + 1 ∧ 2 ≤ 2 * n + 1 ∧ Even (2 * m + 1 - 1) ∧ Even (2 * n + 1 - 2)) := by
      rintro ⟨_, _, _, ⟨k, hk⟩⟩; omega
    have h2m : (2 * m + 1 - 1) / 2 = m := by omega
    have h2n : (2 * n + 1 - 1) / 2 = n := by omega
    simp only [if_neg h0, if_pos h1, if_neg h2, if_neg h3, h2m, h2n, add_zero, zero_add] at this
    simpa using this
  · have := congrArg (fun f : P => (f.coeff (2 * m + 2)).coeff (2 * n + 1)) h
    rw [coeff_toA_map v, coeff_toA_map w] at this
    have h0 : ¬ (Even (2 * m + 2) ∧ Even (2 * n + 1)) := by rintro ⟨_, ⟨k, hk⟩⟩; omega
    have h1 : ¬ (1 ≤ 2 * m + 2 ∧ 1 ≤ 2 * n + 1 ∧ Even (2 * m + 2 - 1) ∧ Even (2 * n + 1 - 1)) := by
      rintro ⟨_, _, ⟨k, hk⟩, _⟩; omega
    have h2 : 2 ≤ 2 * m + 2 ∧ 1 ≤ 2 * n + 1 ∧ Even (2 * m + 2 - 2) ∧ Even (2 * n + 1 - 1) :=
      ⟨by omega, by omega, ⟨m, by omega⟩, ⟨n, by omega⟩⟩
    have h3 : ¬ (1 ≤ 2 * m + 2 ∧ 2 ≤ 2 * n + 1 ∧ Even (2 * m + 2 - 1) ∧ Even (2 * n + 1 - 2)) := by
      rintro ⟨_, _, ⟨k, hk⟩, _⟩; omega
    have h2m : (2 * m + 2 - 2) / 2 = m := by omega
    have h2n : (2 * n + 1 - 1) / 2 = n := by omega
    simpa [h0, h1, h2, h3, h2m, h2n] using this
  · have := congrArg (fun f : P => (f.coeff (2 * m + 1)).coeff (2 * n + 2)) h
    rw [coeff_toA_map v, coeff_toA_map w] at this
    have h0 : ¬ (Even (2 * m + 1) ∧ Even (2 * n + 2)) := by rintro ⟨⟨k, hk⟩, _⟩; omega
    have h1 : ¬ (1 ≤ 2 * m + 1 ∧ 1 ≤ 2 * n + 2 ∧ Even (2 * m + 1 - 1) ∧ Even (2 * n + 2 - 1)) := by
      rintro ⟨_, _, _, ⟨k, hk⟩⟩; omega
    have h2 : ¬ (2 ≤ 2 * m + 1 ∧ 1 ≤ 2 * n + 2 ∧ Even (2 * m + 1 - 2) ∧ Even (2 * n + 2 - 1)) := by
      rintro ⟨_, _, _, ⟨k, hk⟩⟩; omega
    have h3 : 1 ≤ 2 * m + 1 ∧ 2 ≤ 2 * n + 2 ∧ Even (2 * m + 1 - 1) ∧ Even (2 * n + 2 - 2) :=
      ⟨by omega, by omega, ⟨m, by omega⟩, ⟨n, by omega⟩⟩
    have h2m : (2 * m + 1 - 1) / 2 = m := by omega
    have h2n : (2 * n + 2 - 2) / 2 = n := by omega
    simpa [h0, h1, h2, h3, h2m, h2n] using this

set_option maxHeartbeats 2000000 in
lemma toA_map_surjective : Function.Surjective toA_map := by
  intro a
  let M := a.1.natDegree
  let N := (a.1.support.sup fun j => (a.1.coeff j).natDegree)
  let p0 := mkPoly2 N M (fun j i => (a.1.coeff (2 * j)).coeff (2 * i))
  let p1 := mkPoly2 N M (fun j i => (a.1.coeff (2 * j + 1)).coeff (2 * i + 1))
  let p2 := mkPoly2 N M (fun j i => (a.1.coeff (2 * j + 2)).coeff (2 * i + 1))
  let p3 := mkPoly2 N M (fun j i => (a.1.coeff (2 * j + 1)).coeff (2 * i + 2))
  refine ⟨![p0, p1, p2, p3], ?_⟩
  apply Subtype.ext
  ext m n
  have h1 : (toA_map ![p0, p1, p2, p3]).1 = sqMapP p0 + sqMapP p1 * xP ^ 1 * yP ^ 1 +
      sqMapP p2 * xP ^ 1 * yP ^ 2 + sqMapP p3 * xP ^ 2 * yP ^ 1 := by
    change sqMapP p0 + sqMapP p1 * (xP * yP) +
      sqMapP p2 * (xP * yP ^ 2) + sqMapP p3 * (xP ^ 2 * yP) = _
    simp only [pow_one, mul_assoc]
  rw [h1]
  simp only [Polynomial.coeff_add, coeff_sqMapP, coeff_mul_xP_pow_yP_pow]
  have hbound : ∀ j i, (a.1.coeff j).coeff i ≠ 0 → j ≤ M ∧ i ≤ N := by
    intro j i hne
    have hjmem : j ∈ a.1.support := by
      rw [Polynomial.mem_support_iff]
      intro h0; exact hne (by simp [h0])
    refine ⟨Polynomial.le_natDegree_of_mem_supp j hjmem, ?_⟩
    exact le_trans (Polynomial.le_natDegree_of_ne_zero hne)
      (Finset.le_sup (f := fun k => (a.1.coeff k).natDegree) hjmem)
  rcases Nat.even_or_odd m with ⟨jm, rfl⟩ | ⟨jm, rfl⟩ <;>
  rcases Nat.even_or_odd n with ⟨in_, rfl⟩ | ⟨in_, rfl⟩
  · -- m = 2*jm, n = 2*in_
    have hterm1 : (if 1 ≤ jm + jm ∧ 1 ≤ in_ + in_ then
        if Even (jm + jm - 1) ∧ Even (in_ + in_ - 1) then
          (p1.coeff ((jm + jm - 1) / 2)).coeff ((in_ + in_ - 1) / 2) else 0 else 0) = 0 := by
      split_ifs with h1' h2'
      · exfalso; rcases h2' with ⟨⟨k, hk⟩, _⟩; omega
      · rfl
      · rfl
    have hterm2 : (if 2 ≤ jm + jm ∧ 1 ≤ in_ + in_ then
        if Even (jm + jm - 2) ∧ Even (in_ + in_ - 1) then
          (p2.coeff ((jm + jm - 2) / 2)).coeff ((in_ + in_ - 1) / 2) else 0 else 0) = 0 := by
      split_ifs with h1' h2'
      · exfalso; rcases h2' with ⟨_, ⟨k, hk⟩⟩; omega
      · rfl
      · rfl
    have hterm3 : (if 1 ≤ jm + jm ∧ 2 ≤ in_ + in_ then
        if Even (jm + jm - 1) ∧ Even (in_ + in_ - 2) then
          (p3.coeff ((jm + jm - 1) / 2)).coeff ((in_ + in_ - 2) / 2) else 0 else 0) = 0 := by
      split_ifs with h1' h2'
      · exfalso; rcases h2' with ⟨⟨k, hk⟩, _⟩; omega
      · rfl
      · rfl
    have hev : Even (jm + jm) ∧ Even (in_ + in_) := ⟨⟨jm, rfl⟩, ⟨in_, rfl⟩⟩
    rw [if_pos hev, hterm1, hterm2, hterm3, add_zero, add_zero, add_zero, coeff_mkPoly2]
    have hjm : (jm + jm) / 2 = jm := by omega
    have hin : (in_ + in_) / 2 = in_ := by omega
    rw [hjm, hin]
    split_ifs with hle
    · rw [two_mul, two_mul]
    · symm; by_contra hne
      have ⟨hM, hN⟩ := hbound (jm + jm) (in_ + in_) hne
      exact hle ⟨by omega, by omega⟩
  · -- m = 2*jm, n = 2*in_ + 1
    have hterm0 : (if Even (jm + jm) ∧ Even (2 * in_ + 1) then
        (p0.coeff ((jm + jm) / 2)).coeff ((2 * in_ + 1) / 2) else 0) = 0 := by
      rw [if_neg]; rintro ⟨_, ⟨k, hk⟩⟩; omega
    have hterm1 : (if 1 ≤ jm + jm ∧ 1 ≤ 2 * in_ + 1 then
        if Even (jm + jm - 1) ∧ Even (2 * in_ + 1 - 1) then
          (p1.coeff ((jm + jm - 1) / 2)).coeff ((2 * in_ + 1 - 1) / 2) else 0 else 0) = 0 := by
      split_ifs with h1' h2'
      · exfalso; rcases h2' with ⟨⟨k, hk⟩, _⟩; omega
      · rfl
      · rfl
    have hterm3 : (if 1 ≤ jm + jm ∧ 2 ≤ 2 * in_ + 1 then
        if Even (jm + jm - 1) ∧ Even (2 * in_ + 1 - 2) then
          (p3.coeff ((jm + jm - 1) / 2)).coeff ((2 * in_ + 1 - 2) / 2) else 0 else 0) = 0 := by
      split_ifs with h1' h2'
      · exfalso; rcases h2' with ⟨⟨k, hk⟩, _⟩; omega
      · rfl
      · rfl
    rw [hterm0, hterm1, hterm3, zero_add, zero_add, add_zero]
    cases jm with
    | zero =>
      rw [if_neg (by omega)]
      exact (a.2.1 (2 * in_ + 1) ⟨in_, rfl⟩).symm
    | succ jm' =>
      have h1' : 2 ≤ jm' + 1 + (jm' + 1) ∧ 1 ≤ 2 * in_ + 1 := ⟨by omega, by omega⟩
      have h2' : Even (jm' + 1 + (jm' + 1) - 2) ∧ Even (2 * in_ + 1 - 1) :=
        ⟨⟨jm', by omega⟩, ⟨in_, by omega⟩⟩
      rw [if_pos h1', if_pos h2', coeff_mkPoly2]
      have hjm : (jm' + 1 + (jm' + 1) - 2) / 2 = jm' := by omega
      have hin : (2 * in_ + 1 - 1) / 2 = in_ := by omega
      rw [hjm, hin]
      split_ifs with hle
      · congr 2; omega
      · symm; by_contra hne
        have ⟨hM, hN⟩ := hbound (jm' + 1 + (jm' + 1)) (2 * in_ + 1) hne
        exact hle ⟨by omega, by omega⟩
  · -- m = 2*jm + 1, n = 2*in_
    have hterm0 : (if Even (2 * jm + 1) ∧ Even (in_ + in_) then
        (p0.coeff ((2 * jm + 1) / 2)).coeff ((in_ + in_) / 2) else 0) = 0 := by
      rw [if_neg]; rintro ⟨⟨k, hk⟩, _⟩; omega
    have hterm1 : (if 1 ≤ 2 * jm + 1 ∧ 1 ≤ in_ + in_ then
        if Even (2 * jm + 1 - 1) ∧ Even (in_ + in_ - 1) then
          (p1.coeff ((2 * jm + 1 - 1) / 2)).coeff ((in_ + in_ - 1) / 2) else 0 else 0) = 0 := by
      split_ifs with h1' h2'
      · exfalso; rcases h2' with ⟨_, ⟨k, hk⟩⟩; omega
      · rfl
      · rfl
    have hterm2 : (if 2 ≤ 2 * jm + 1 ∧ 1 ≤ in_ + in_ then
        if Even (2 * jm + 1 - 2) ∧ Even (in_ + in_ - 1) then
          (p2.coeff ((2 * jm + 1 - 2) / 2)).coeff ((in_ + in_ - 1) / 2) else 0 else 0) = 0 := by
      split_ifs with h1' h2'
      · exfalso; rcases h2' with ⟨⟨k, hk⟩, _⟩; omega
      · rfl
      · rfl
    rw [hterm0, hterm1, hterm2, zero_add, zero_add, zero_add]
    cases in_ with
    | zero =>
      rw [if_neg (by omega)]
      exact (a.2.2 (2 * jm + 1) ⟨jm, rfl⟩).symm
    | succ in' =>
      have h1' : 1 ≤ 2 * jm + 1 ∧ 2 ≤ in' + 1 + (in' + 1) := ⟨by omega, by omega⟩
      have h2' : Even (2 * jm + 1 - 1) ∧ Even (in' + 1 + (in' + 1) - 2) :=
        ⟨⟨jm, by omega⟩, ⟨in', by omega⟩⟩
      rw [if_pos h1', if_pos h2', coeff_mkPoly2]
      have hjm : (2 * jm + 1 - 1) / 2 = jm := by omega
      have hin : (in' + 1 + (in' + 1) - 2) / 2 = in' := by omega
      rw [hjm, hin]
      split_ifs with hle
      · congr 1; omega
      · symm; by_contra hne
        have ⟨hM, hN⟩ := hbound (2 * jm + 1) (in' + 1 + (in' + 1)) hne
        exact hle ⟨by omega, by omega⟩
  · -- m = 2*jm + 1, n = 2*in_ + 1
    have hterm0 : (if Even (2 * jm + 1) ∧ Even (2 * in_ + 1) then
        (p0.coeff ((2 * jm + 1) / 2)).coeff ((2 * in_ + 1) / 2) else 0) = 0 := by
      rw [if_neg]; rintro ⟨⟨k, hk⟩, _⟩; omega
    have hterm2 : (if 2 ≤ 2 * jm + 1 ∧ 1 ≤ 2 * in_ + 1 then
        if Even (2 * jm + 1 - 2) ∧ Even (2 * in_ + 1 - 1) then
          (p2.coeff ((2 * jm + 1 - 2) / 2)).coeff ((2 * in_ + 1 - 1) / 2) else 0 else 0) = 0 := by
      split_ifs with h1' h2'
      · exfalso; rcases h2' with ⟨⟨k, hk⟩, _⟩; omega
      · rfl
      · rfl
    have hterm3 : (if 1 ≤ 2 * jm + 1 ∧ 2 ≤ 2 * in_ + 1 then
        if Even (2 * jm + 1 - 1) ∧ Even (2 * in_ + 1 - 2) then
          (p3.coeff ((2 * jm + 1 - 1) / 2)).coeff ((2 * in_ + 1 - 2) / 2) else 0 else 0) = 0 := by
      split_ifs with h1' h2'
      · exfalso; rcases h2' with ⟨_, ⟨k, hk⟩⟩; omega
      · rfl
      · rfl
    have h1' : 1 ≤ 2 * jm + 1 ∧ 1 ≤ 2 * in_ + 1 := ⟨by omega, by omega⟩
    have h2' : Even (2 * jm + 1 - 1) ∧ Even (2 * in_ + 1 - 1) :=
      ⟨⟨jm, by omega⟩, ⟨in_, by omega⟩⟩
    rw [hterm0, hterm2, hterm3, zero_add, add_zero, add_zero, if_pos h1', if_pos h2', coeff_mkPoly2]
    have hjm : (2 * jm + 1 - 1) / 2 = jm := by omega
    have hin : (2 * in_ + 1 - 1) / 2 = in_ := by omega
    rw [hjm, hin]
    split_ifs with hle
    · rfl
    · symm; by_contra hne
      have ⟨hM, hN⟩ := hbound (2 * jm + 1) (2 * in_ + 1) hne
      exact hle ⟨by omega, by omega⟩

/-- Every `f ∈ A` decomposes uniquely as `sqMap p₀ + sqMap p₁ * xy + sqMap p₂ * xy² + sqMap p₃ * x²y`. -/
noncomputable def AEquivP4 : A ≃ₗ[ℂ] (Fin 4 → P) :=
  (LinearEquiv.ofBijective toA_map ⟨toA_map_injective, toA_map_surjective⟩).symm

@[simp]
lemma AEquivP4_symm_apply (v : Fin 4 → P) :
    AEquivP4.symm v = sqMap (v 0) + sqMap (v 1) * xyA + sqMap (v 2) * xy2A + sqMap (v 3) * x2yA :=
  rfl

lemma AEquivP4_mul_sqMap (r : P) (a : A) (i : Fin 4) :
    AEquivP4 (sqMap r * a) i = r * AEquivP4 a i := by
  have h : AEquivP4 (sqMap r * a) = fun j => r * AEquivP4 a j := by
    apply AEquivP4.symm.injective
    rw [LinearEquiv.symm_apply_apply, AEquivP4_symm_apply]
    have ha := AEquivP4.symm_apply_apply a
    conv_lhs => rw [← ha, AEquivP4_symm_apply]
    simp only [map_mul]
    ring
  exact congrFun h i

instance finiteType_A : Algebra.FiniteType ℂ A := by
  refine ⟨⟨{x2A, y2A, xyA, xy2A, x2yA}, ?_⟩⟩
  rw [eq_top_iff]
  intro a _
  have hsq : ∀ p : P, sqMap p ∈ Algebra.adjoin ℂ ({x2A, y2A, xyA, xy2A, x2yA} : Set A) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact Subalgebra.add_mem _ h₁ h₂
    | monomial j q =>
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add (Polynomial.monomial _), map_add]; exact Subalgebra.add_mem _ h₁ h₂
      | monomial i c =>
        have hmon : Polynomial.monomial j (Polynomial.monomial i c) =
            Polynomial.C (Polynomial.C c) * xP ^ i * yP ^ j := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
        rw [hmon, map_mul, map_mul, map_pow, map_pow]
        have hc : sqMap (Polynomial.C (Polynomial.C c)) = algebraMap ℂ A c := by
          apply Subtype.ext; exact sqMapP_C_C c
        have hx : sqMap xP = x2A := by apply Subtype.ext; exact sqMapP_xP
        have hy : sqMap yP = y2A := by apply Subtype.ext; exact sqMapP_yP
        rw [hc, hx, hy]
        refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) i))
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) j)
  have ha := (AEquivP4.symm_apply_apply a).symm
  rw [ha, AEquivP4_symm_apply]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _
    (hsq _)
    (Subalgebra.mul_mem _ (hsq _) (Algebra.subset_adjoin (by simp))))
    (Subalgebra.mul_mem _ (hsq _) (Algebra.subset_adjoin (by simp))))
    (Subalgebra.mul_mem _ (hsq _) (Algebra.subset_adjoin (by simp)))

instance isNoetherianRing_A : IsNoetherianRing A :=
  Algebra.FiniteType.isNoetherianRing ℂ A

-- Section 4: Seminormality and Normalization of A

lemma coeff_comp_neg_X (q : Polynomial ℂ) (n : ℕ) :
    (q.comp (-Polynomial.X)).coeff n = (-1) ^ n * q.coeff n := by
  induction q using Polynomial.induction_on' generalizing n with
  | add q₁ q₂ h₁ h₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, h₁, h₂, mul_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, neg_eq_neg_one_mul, mul_pow,
      mul_left_comm, Polynomial.coeff_C_mul,
      show (-1 : Polynomial ℂ) ^ k = Polynomial.C ((-1 : ℂ) ^ k) by simp,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

lemma seminormal_A : Seminormal A := by
  intro z hz2 hz3
  rcases hz2 with ⟨a2, ha2⟩
  rcases hz3 with ⟨a3, ha3⟩
  let incl : A →+* P := inclA
  have hincl : Function.Injective incl := Subtype.val_injective
  let φ : FractionRing A →+* FractionRing P :=
    IsFractionRing.lift (g := (algebraMap P (FractionRing P)).comp incl)
      ((IsFractionRing.injective P (FractionRing P)).comp hincl)
  have hφ_inj : Function.Injective φ := RingHom.injective φ
  have hφ_alg : ∀ a : A, φ (algebraMap A (FractionRing A) a) = algebraMap P (FractionRing P) a.1 :=
    fun a => IsFractionRing.lift_algebraMap _ _
  have hint : IsIntegral P (φ z) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C a2.1, Polynomial.monic_X_pow_sub_C a2.1 (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [← map_pow, ← ha2, hφ_alg, sub_self]
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hp2 : p ^ 2 = a2.1 := by
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_pow, hp, ← map_pow, ← ha2, hφ_alg]
  have hp3 : p ^ 3 = a3.1 := by
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_pow, hp, ← map_pow, ← ha3, hφ_alg]
  have heven_aux : ∀ (q : Polynomial ℂ),
      (∀ n, Odd n → (q ^ 2).coeff n = 0) →
      (∀ n, Odd n → (q ^ 3).coeff n = 0) →
      (∀ n, Odd n → q.coeff n = 0) := by
    intro q hq2 hq3
    have hcomp : ∀ (r : Polynomial ℂ), (∀ n, Odd n → r.coeff n = 0) → r.comp (-Polynomial.X) = r := by
      intro r hr
      ext n
      rw [coeff_comp_neg_X]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hn
      · simp [← two_mul]
      · simp [hr n hn]
    have h2 : (q.comp (-Polynomial.X)) ^ 2 = q ^ 2 := by
      rw [← Polynomial.pow_comp, hcomp (q ^ 2) hq2]
    have h3 : (q.comp (-Polynomial.X)) ^ 3 = q ^ 3 := by
      rw [← Polynomial.pow_comp, hcomp (q ^ 3) hq3]
    have hqeq : q.comp (-Polynomial.X) = q := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hmul : q ^ 2 * (q - q.comp (-Polynomial.X)) = 0 := by
          calc q ^ 2 * (q - q.comp (-Polynomial.X))
              = q ^ 3 - q ^ 2 * q.comp (-Polynomial.X) := by ring
            _ = (q.comp (-Polynomial.X)) ^ 3 - (q.comp (-Polynomial.X)) ^ 2 * q.comp (-Polynomial.X) := by
                rw [← h3, ← h2]
            _ = 0 := by ring
        rcases mul_eq_zero.mp hmul with hq20 | hsub
        · exact absurd (eq_zero_of_pow_eq_zero hq20) hq0
        · exact (sub_eq_zero.mp hsub).symm
    intro n hn
    have hc := congrArg (fun r : Polynomial ℂ => r.coeff n) hqeq
    rw [coeff_comp_neg_X] at hc
    rcases hn with ⟨k, rfl⟩
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_mul] at hc
    have h2c : (2 : ℂ) * q.coeff (2 * k + 1) = 0 := by linear_combination -hc
    exact (mul_eq_zero.mp h2c).resolve_left (by norm_num)
  have hp_mem : p ∈ ASubalg := by
    constructor
    · apply heven_aux (p.coeff 0)
      · intro n hn
        have h := a2.2.1 n hn
        rw [← hp2, sq, Polynomial.mul_coeff_zero, ← sq] at h
        exact h
      · intro n hn
        have h := a3.2.1 n hn
        rw [← hp3, pow_succ, pow_two, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
          ← pow_two, ← pow_succ] at h
        exact h
    · let ev0 : P →+* Polynomial ℂ := Polynomial.mapRingHom (Polynomial.evalRingHom 0)
      have hev0 : ∀ r : P, ∀ m, (ev0 r).coeff m = (r.coeff m).coeff 0 := fun r m => by
        simp [ev0, ← Polynomial.coeff_zero_eq_eval_zero]
      intro m hm
      rw [← hev0]
      exact heven_aux (ev0 p)
        (fun n hn => by rw [← map_pow, hev0, hp2]; exact a2.2.2 n hn)
        (fun n hn => by rw [← map_pow, hev0, hp3]; exact a3.2.2 n hn)
        m hm
  refine ⟨⟨p, hp_mem⟩, ?_⟩
  apply hφ_inj
  rw [hφ_alg, hp]

set_option maxHeartbeats 2000000 in
/-- The integral closure of `A` in `FractionRing A` is isomorphic to `P`. -/
noncomputable def integralClosureEquivP : integralClosure A (FractionRing A) ≃+* P := by
  let incl : A →+* P := inclA
  have hincl : Function.Injective incl := Subtype.val_injective
  let φ : FractionRing A →+* FractionRing P :=
    IsFractionRing.lift (g := (algebraMap P (FractionRing P)).comp incl)
      ((IsFractionRing.injective P (FractionRing P)).comp hincl)
  have hφ_inj : Function.Injective φ := RingHom.injective φ
  have hφ_alg : ∀ a : A, φ (algebraMap A (FractionRing A) a) = algebraMap P (FractionRing P) a.1 :=
    fun a => IsFractionRing.lift_algebraMap _ _
  have hxy_ne : (xyA : A) ≠ 0 := by
    intro h
    have hc := congrArg (fun a : A => (a.1.coeff 1).coeff 1) h
    simp [xyA, xP, yP] at hc
  let xF : FractionRing A := algebraMap A (FractionRing A) x2yA / algebraMap A (FractionRing A) xyA
  let yF : FractionRing A := algebraMap A (FractionRing A) xy2A / algebraMap A (FractionRing A) xyA
  have hφx : φ xF = algebraMap P (FractionRing P) xP := by
    have hne : algebraMap P (FractionRing P) (xP * yP) ≠ 0 := by
      intro h
      have h0 : xP * yP = 0 := IsFractionRing.injective P (FractionRing P) (h.trans (map_zero _).symm)
      exact hxy_ne (Subtype.ext h0)
    simp only [xF, map_div₀, hφ_alg, x2yA, xyA]
    rw [div_eq_iff hne]
    rw [← map_mul]; exact congrArg (algebraMap P (FractionRing P)) (by ring)
  have hφy : φ yF = algebraMap P (FractionRing P) yP := by
    have hne : algebraMap P (FractionRing P) (xP * yP) ≠ 0 := by
      intro h
      have h0 : xP * yP = 0 := IsFractionRing.injective P (FractionRing P) (h.trans (map_zero _).symm)
      exact hxy_ne (Subtype.ext h0)
    simp only [yF, map_div₀, hφ_alg, xy2A, xyA]
    rw [div_eq_iff hne]
    rw [← map_mul]; exact congrArg (algebraMap P (FractionRing P)) (by ring)
  let cToFA : ℂ →+* FractionRing A := (algebraMap A (FractionRing A)).comp (algebraMap ℂ A)
  let ψ1 : Polynomial ℂ →+* FractionRing A := Polynomial.eval₂RingHom cToFA xF
  let ψ : P →+* FractionRing A := Polynomial.eval₂RingHom ψ1 yF
  have hφψ : ∀ p : P, φ (ψ p) = algebraMap P (FractionRing P) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial j q =>
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
        rw [map_add (Polynomial.monomial _), map_add, map_add, map_add, h₁, h₂]
      | monomial i c =>
        have hmon : Polynomial.monomial j (Polynomial.monomial i c) =
            Polynomial.C (Polynomial.C c) * xP ^ i * yP ^ j := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          rfl
        rw [hmon, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow]
        have hψC : ψ (Polynomial.C (Polynomial.C c)) = algebraMap A (FractionRing A) (algebraMap ℂ A c) := by
          simp [ψ, ψ1, cToFA]
        have hψx : ψ xP = xF := by simp [ψ, ψ1, xP]
        have hψy : ψ yP = yF := by simp [ψ, yP]
        rw [hψC, hψx, hψy, hφ_alg, hφx, hφy]
        rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
        rfl
  have hψ_int : ∀ p : P, IsIntegral A (ψ p) := by
    have hx_int : IsIntegral A xF := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C x2A, Polynomial.monic_X_pow_sub_C x2A (by norm_num), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      apply hφ_inj
      simp [map_sub, map_pow, hφx, hφ_alg, x2A]
    have hy_int : IsIntegral A yF := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C y2A, Polynomial.monic_X_pow_sub_C y2A (by norm_num), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      apply hφ_inj
      simp [map_sub, map_pow, hφy, hφ_alg, y2A]
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add h₂
    | monomial j q =>
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add (Polynomial.monomial _), map_add]; exact h₁.add h₂
      | monomial i c =>
        have hmon : Polynomial.monomial j (Polynomial.monomial i c) =
            Polynomial.C (Polynomial.C c) * xP ^ i * yP ^ j := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          rfl
        rw [hmon, map_mul, map_mul, map_pow, map_pow]
        have hψC : ψ (Polynomial.C (Polynomial.C c)) = algebraMap A (FractionRing A) (algebraMap ℂ A c) := by
          simp [ψ, ψ1, cToFA]
        have hψx : ψ xP = xF := by simp [ψ, ψ1, xP]
        have hψy : ψ yP = yF := by simp [ψ, yP]
        rw [hψC, hψx, hψy]
        exact (isIntegral_algebraMap.mul (hx_int.pow i)).mul (hy_int.pow j)
  let toIC : P →+* integralClosure A (FractionRing A) :=
    { toFun := fun p => ⟨ψ p, hψ_int p⟩
      map_one' := by ext; exact map_one ψ
      map_mul' := fun p q => by ext; exact map_mul ψ p q
      map_zero' := by ext; exact map_zero ψ
      map_add' := fun p q => by ext; exact map_add ψ p q }
  have hbij : Function.Bijective toIC := by
    constructor
    · intro p q hpq
      have h : ψ p = ψ q := congrArg Subtype.val hpq
      apply IsFractionRing.injective P (FractionRing P)
      rw [← hφψ p, ← hφψ q, h]
    · intro ⟨z, hz⟩
      have hintP : IsIntegral P (φ z) := by
        rcases hz with ⟨f, hfmon, hfeval⟩
        refine ⟨f.map incl, hfmon.map incl, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap P (FractionRing P)).comp incl = φ.comp (algebraMap A (FractionRing A)) := by
          ext a; exact (hφ_alg a).symm
        rw [hcomp, ← Polynomial.hom_eval₂, hfeval, map_zero]
      obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintP
      refine ⟨p, ?_⟩
      ext
      apply hφ_inj
      change φ (ψ p) = φ z
      rw [hφψ p, hp]
  exact (RingEquiv.ofBijective toIC hbij).symm

lemma hasInjectiveDimensionLE_P : HasInjectiveDimensionLE (ModuleCat.of P P) 2 := by
  have hC : ∀ M : ModuleCat.{0} ℂ, HasProjectiveDimensionLE M 0 := fun M => by
    have : Module.Free ℂ M := Module.Free.of_divisionRing ℂ M
    have hproj : Projective M := (IsProjective.iff_projective (R := ℂ) M).mp Module.Projective.of_free
    exact projective_iff_hasProjectiveDimensionLT_one.mp hproj
  have hCX : ∀ M : ModuleCat.{0} (Polynomial ℂ), HasProjectiveDimensionLE M 1 :=
    hasProjectiveDimensionLE_polynomial ℂ 0 hC
  have hP : ∀ M : ModuleCat.{0} P, HasProjectiveDimensionLE M 2 :=
    hasProjectiveDimensionLE_polynomial (Polynomial ℂ) 1 hCX
  exact hasInjectiveDimensionLE_of_forall_hasProjectiveDimensionLE P 2 hP (ModuleCat.of P P)

lemma gorenstein_P : Gorenstein P :=
  localGorenstein_of_hasInjectiveDimensionLE_ring P 2 hasInjectiveDimensionLE_P

lemma gorenstein_integralClosure_A : Gorenstein (integralClosure A (FractionRing A)) :=
  gorenstein_of_ringEquiv integralClosureEquivP.symm gorenstein_P

-- Section 5: Serre S2 for A

lemma regular_pair_P (a b : ℂ) :
    RingTheory.Sequence.IsRegular P [xP - Polynomial.C (Polynomial.C a), yP - Polynomial.C (Polynomial.C b)] := by
  rw [RingTheory.Sequence.isRegular_cons_iff]
  refine ⟨?_, ?_⟩
  · -- xP - a is nonzero in domain P
    intro u v huv
    have hne : xP - Polynomial.C (Polynomial.C a) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : P => (f.coeff 0).coeff 1) h0
      simp [xP] at hc
    exact mul_left_cancel₀ hne huv
  · rw [RingTheory.Sequence.isRegular_cons_iff]
    refine ⟨?_, ?_⟩
    · -- yP - b is regular on P / (xP - a)
      let evX : P →+* Polynomial ℂ := Polynomial.mapRingHom (Polynomial.evalRingHom a)
      have hker : ∀ f : P, evX f = 0 ↔ ∃ g : P, (xP - Polynomial.C (Polynomial.C a)) * g = f := by
        intro f
        constructor
        · intro hf
          have hdiv : ∀ j, (Polynomial.X - Polynomial.C a) ∣ f.coeff j := by
            intro j
            rw [Polynomial.dvd_iff_isRoot]
            have := congrArg (fun q : Polynomial ℂ => q.coeff j) hf
            simpa [evX] using this
          let g : P := ∑ j ∈ f.support, Polynomial.monomial j (Classical.choose (hdiv j))
          refine ⟨g, ?_⟩
          ext j
          have hxa : xP - Polynomial.C (Polynomial.C a) = Polynomial.C (Polynomial.X - Polynomial.C a) := by
            simp [xP]
          rw [hxa, Polynomial.coeff_C_mul]
          simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          by_cases hj : j ∈ f.support
          · rw [Finset.sum_eq_single j]
            · simp [(Classical.choose_spec (hdiv j)).symm]
            · intro k _ hkj; simp [hkj]
            · intro hnot; exact absurd hj hnot
          · rw [Finset.sum_eq_zero]
            · simp [Polynomial.notMem_support_iff.mp hj]
            · intro k hk; have : k ≠ j := fun h => hj (h ▸ hk); simp [this]
        · rintro ⟨g, rfl⟩
          rw [map_mul]
          have : evX (xP - Polynomial.C (Polynomial.C a)) = 0 := by
            ext j
            cases j <;> simp [evX, xP]
          rw [this, zero_mul]
      intro u v huv
      induction u using Submodule.Quotient.induction_on with | _ u =>
      induction v using Submodule.Quotient.induction_on with | _ v =>
      change Submodule.Quotient.mk (p := _) _ = Submodule.Quotient.mk _ at huv ⊢
      rw [Submodule.Quotient.eq] at huv ⊢
      have hmem : ∀ w : P, w ∈ (Ideal.span {xP - Polynomial.C (Polynomial.C a)} : Submodule P P) ↔
          ∃ g : P, (xP - Polynomial.C (Polynomial.C a)) * g = w := by
        intro w
        rw [Ideal.mem_span_singleton]
        exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩
      change (yP - Polynomial.C (Polynomial.C b)) * u - (yP - Polynomial.C (Polynomial.C b)) * v ∈
          (xP - Polynomial.C (Polynomial.C a)) • (⊤ : Submodule P P) at huv
      change u - v ∈ (xP - Polynomial.C (Polynomial.C a)) • (⊤ : Submodule P P)
      have hsmul : ∀ w : P, w ∈ (xP - Polynomial.C (Polynomial.C a)) • (⊤ : Submodule P P) ↔
          ∃ g : P, (xP - Polynomial.C (Polynomial.C a)) * g = w := by
        intro w
        rw [Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨fun ⟨g, _, hg⟩ => ⟨g, hg⟩, fun ⟨g, hg⟩ => ⟨g, trivial, hg⟩⟩
      rw [hsmul, ← hker] at huv ⊢
      rw [← mul_sub, map_mul] at huv
      have hne : evX (yP - Polynomial.C (Polynomial.C b)) ≠ 0 := by
        intro h0
        have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) h0
        simp [evX, yP] at hc
      exact (mul_eq_zero.mp huv).resolve_left hne
    · rw [RingTheory.Sequence.isRegular_iff]
      refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil _ _, ?_⟩
      simp only [Ideal.ofList_nil, Submodule.bot_smul]
      intro htop
      -- Show `QuotSMulTop (yP - b) (QuotSMulTop (xP - a) P)` is nontrivial via evaluation at `(a, b)`
      let evAB : P →+* ℂ :=
        Polynomial.eval₂RingHom (Polynomial.evalRingHom a) b
      have hev_xa : evAB (xP - Polynomial.C (Polynomial.C a)) = 0 := by simp [evAB, xP]
      have hev_yb : evAB (yP - Polynomial.C (Polynomial.C b)) = 0 := by simp [evAB, yP]
      have h1 : (Submodule.Quotient.mk (Submodule.Quotient.mk (1 : P)) :
          QuotSMulTop (yP - Polynomial.C (Polynomial.C b))
            (QuotSMulTop (xP - Polynomial.C (Polynomial.C a)) P)) = 0 := by
        have h1mem : (Submodule.Quotient.mk (Submodule.Quotient.mk (1 : P)) :
            QuotSMulTop (yP - Polynomial.C (Polynomial.C b))
              (QuotSMulTop (xP - Polynomial.C (Polynomial.C a)) P)) ∈ (⊥ : Submodule P _) := by
          rw [← htop]; trivial
        exact (Submodule.mem_bot P).mp h1mem
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at h1
      rcases h1 with ⟨g, _, hg⟩
      induction g using Submodule.Quotient.induction_on with | _ g =>
      change Submodule.Quotient.mk ((yP - Polynomial.C (Polynomial.C b)) * g) =
          Submodule.Quotient.mk (1 : P) at hg
      rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hg
      rcases hg with ⟨h, _, hh⟩
      have hrel : (1 : P) = (yP - Polynomial.C (Polynomial.C b)) * g -
          (xP - Polynomial.C (Polynomial.C a)) * h := by
        change (xP - Polynomial.C (Polynomial.C a)) * h =
          (yP - Polynomial.C (Polynomial.C b)) * g - 1 at hh
        linear_combination hh
      have h01 := congrArg evAB hrel
      simp [map_sub, map_mul, hev_xa, hev_yb] at h01

set_option maxHeartbeats 2000000 in
lemma isRegular_pair_A_loc (p : PrimeSpectrum A) (a b : ℂ)
    (ha : sqMap (xP - Polynomial.C (Polynomial.C a)) ∈ p.asIdeal)
    (hb : sqMap (yP - Polynomial.C (Polynomial.C b)) ∈ p.asIdeal) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime p.asIdeal)
      [algebraMap A (Localization.AtPrime p.asIdeal) (sqMap (xP - Polynomial.C (Polynomial.C a))),
       algebraMap A (Localization.AtPrime p.asIdeal) (sqMap (yP - Polynomial.C (Polynomial.C b)))] := by
  let R := Localization.AtPrime p.asIdeal
  let uP := xP - Polynomial.C (Polynomial.C a)
  let vP := yP - Polynomial.C (Polynomial.C b)
  let uA := sqMap uP
  let vA := sqMap vP
  let uR : R := algebraMap A R uA
  let vR : R := algebraMap A R vA
  have hregP := regular_pair_P a b
  rw [RingTheory.Sequence.isRegular_cons_iff, RingTheory.Sequence.isRegular_cons_iff] at hregP
  have hvP_reg : IsSMulRegular (QuotSMulTop uP P) vP := hregP.2.1
  have huR_reg : IsSMulRegular R uR := by
    intro x y hxy
    have huA_ne : uA ≠ 0 := by
      intro h0
      have h1 : uP = 0 := sqMap_injective (h0.trans (map_zero sqMap).symm)
      have hc := congrArg (fun f : P => (f.coeff 0).coeff 1) h1
      simp [uP, xP] at hc
    have huR_ne : uR ≠ 0 := by
      intro h0
      have := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl R uA).mp h0
      rcases this with ⟨⟨s, hs⟩, hsu⟩
      have hs0 : s ≠ 0 := fun h => hs (h ▸ p.asIdeal.zero_mem)
      exact absurd (mul_eq_zero.mp hsu) (not_or.mpr ⟨hs0, huA_ne⟩)
    exact mul_left_cancel₀ huR_ne hxy
  have hvA_reg : ∀ x y : A, vA * x - uA * y = 0 → ∃ z : A, x = uA * z := by
    intro x y hxy
    have hcomp : ∀ i : Fin 4, vP * AEquivP4 x i = uP * AEquivP4 y i := by
      intro i
      have h1 : AEquivP4 (vA * x) i = AEquivP4 (uA * y) i := by
        have : vA * x = uA * y := sub_eq_zero.mp hxy
        rw [this]
      rw [AEquivP4_mul_sqMap, AEquivP4_mul_sqMap] at h1
      exact h1
    have hex : ∀ i : Fin 4, ∃ zi : P, AEquivP4 x i = uP * zi := by
      intro i
      have hq : vP • (Submodule.Quotient.mk (AEquivP4 x i) : QuotSMulTop uP P) = 0 := by
        change Submodule.Quotient.mk (vP * AEquivP4 x i) = 0
        rw [Submodule.Quotient.mk_eq_zero, hcomp i]
        exact Submodule.smul_mem_pointwise_smul (AEquivP4 y i) uP ⊤ trivial
      have hq0 : (Submodule.Quotient.mk (AEquivP4 x i) : QuotSMulTop uP P) = 0 := by
        apply hvP_reg
        simpa using hq
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hq0
      rcases hq0 with ⟨zi, _, hzi⟩
      exact ⟨zi, hzi.symm⟩
    let z : A := AEquivP4.symm (fun i => Classical.choose (hex i))
    refine ⟨z, ?_⟩
    apply AEquivP4.injective
    funext i
    rw [AEquivP4_mul_sqMap]
    simp only [z, LinearEquiv.apply_symm_apply]
    exact Classical.choose_spec (hex i)
  have hvR_reg : IsSMulRegular (QuotSMulTop uR R) vR := by
    intro x y hxy
    induction x using Submodule.Quotient.induction_on with | _ x =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
    change Submodule.Quotient.mk (vR * x) = Submodule.Quotient.mk (vR * y) at hxy
    change Submodule.Quotient.mk x = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hxy ⊢
    rcases hxy with ⟨w, _, hw⟩
    obtain ⟨⟨a1, s1⟩, h1⟩ := IsLocalization.surj p.asIdeal.primeCompl (x - y)
    obtain ⟨⟨b1, t1⟩, h2⟩ := IsLocalization.surj p.asIdeal.primeCompl w
    have hmul : algebraMap A R (vA * a1 * t1.1 - uA * b1 * s1.1) = 0 := by
      simp only [map_sub, map_mul]
      have h1' : (x - y) * algebraMap A R s1.1 = algebraMap A R a1 := h1
      have h2' : w * algebraMap A R t1.1 = algebraMap A R b1 := h2
      calc algebraMap A R vA * algebraMap A R a1 * algebraMap A R t1.1 -
            algebraMap A R uA * algebraMap A R b1 * algebraMap A R s1.1
          = (vR * (x - y) - uR * w) * algebraMap A R s1.1 * algebraMap A R t1.1 := by
            rw [← h1', ← h2']; ring
        _ = 0 := by
            have hsub : vR * (x - y) = uR * w := by
              have : uR * w = vR * x - vR * y := hw
              linear_combination -this
            rw [hsub, sub_self, zero_mul, zero_mul]
    obtain ⟨⟨c, hc⟩, hc0⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl R _).mp hmul
    have hrel : vA * (c * a1 * t1.1) - uA * (c * b1 * s1.1) = 0 := by
      linear_combination hc0
    obtain ⟨z, hz⟩ := hvA_reg (c * a1 * t1.1) (c * b1 * s1.1) hrel
    let s_tot : p.asIdeal.primeCompl := ⟨c * s1.1 * t1.1, p.asIdeal.primeCompl.mul_mem
      (p.asIdeal.primeCompl.mul_mem hc s1.2) t1.2⟩
    refine ⟨IsLocalization.mk' R z s_tot, trivial, ?_⟩
    change uR * IsLocalization.mk' R z s_tot = x - y
    have hunit : IsUnit (algebraMap A R s_tot.1) := IsLocalization.map_units R s_tot
    apply hunit.mul_right_cancel
    rw [mul_assoc, IsLocalization.mk'_spec R z s_tot]
    calc uR * algebraMap A R z
        = algebraMap A R (uA * z) := (map_mul _ _ _).symm
      _ = algebraMap A R (c * a1 * t1.1) := by rw [← hz]
      _ = algebraMap A R c * ((x - y) * algebraMap A R s1.1) * algebraMap A R t1.1 := by
          simp only [map_mul, h1]
      _ = (x - y) * algebraMap A R s_tot.1 := by
          simp only [s_tot, map_mul]; ring
  rw [RingTheory.Sequence.isRegular_cons_iff, RingTheory.Sequence.isRegular_cons_iff]
  refine ⟨huR_reg, hvR_reg, ?_⟩
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil _ _, ?_⟩
  simp only [Ideal.ofList_nil, Submodule.bot_smul]
  intro htop
  have hmem : (1 : R) ∈ Ideal.span {uR, vR} := by
    have h1 : (Submodule.Quotient.mk (Submodule.Quotient.mk (1 : R)) :
        QuotSMulTop vR (QuotSMulTop uR R)) = 0 := by
      have : (Submodule.Quotient.mk (Submodule.Quotient.mk (1 : R)) :
          QuotSMulTop vR (QuotSMulTop uR R)) ∈ (⊥ : Submodule R _) := by
        rw [← htop]; trivial
      exact (Submodule.mem_bot R).mp this
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at h1
    rcases h1 with ⟨y, _, hy⟩
    induction y using Submodule.Quotient.induction_on with | _ y =>
    change Submodule.Quotient.mk (vR * y) = Submodule.Quotient.mk (1 : R) at hy
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hy
    rcases hy with ⟨z, _, hz⟩
    have h1eq : (1 : R) = uR * (-z) + vR * y := by
      change uR * z = vR * y - 1 at hz
      linear_combination hz
    rw [h1eq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have hle : Ideal.span {uR, vR} ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R p.asIdeal uA).mpr ha
    · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R p.asIdeal vA).mpr hb
  exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ (hle hmem) isUnit_one)

lemma regular_pair_A_loc (p : PrimeSpectrum A) (a b : ℂ)
    (ha : sqMap (xP - Polynomial.C (Polynomial.C a)) ∈ p.asIdeal)
    (hb : sqMap (yP - Polynomial.C (Polynomial.C b)) ∈ p.asIdeal) :
    let R := Localization.AtPrime p.asIdeal
    ∃ s : List R, s.length = 2 ∧ (∀ r ∈ s, r ∈ IsLocalRing.maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular R s := by
  intro R
  refine ⟨[algebraMap A R (sqMap (xP - Polynomial.C (Polynomial.C a))),
           algebraMap A R (sqMap (yP - Polynomial.C (Polynomial.C b)))], rfl, ?_,
           isRegular_pair_A_loc p a b ha hb⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R p.asIdeal _).mpr ha
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R p.asIdeal _).mpr hb

set_option maxHeartbeats 2000000 in
lemma serreS2_A : SerreS2 A := by
  intro p
  dsimp only
  intro n hn hdim
  let R := Localization.AtPrime p.asIdeal
  match n with
  | 0 =>
    refine ⟨[], rfl, by simp, ?_⟩
    rw [RingTheory.Sequence.isRegular_iff]
    refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil _ _, ?_⟩
    simp only [Ideal.ofList_nil, Submodule.bot_smul]
    exact (bot_ne_top (α := Submodule R R)).symm
  | 1 =>
    have hne : IsLocalRing.maximalIdeal R ≠ ⊥ := by
      intro hbot
      have h0 : ringKrullDim R = 0 := by
        let : Field R := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot |>.toField
        exact ringKrullDim_eq_zero_of_isField (Field.toIsField R)
      rw [h0] at hdim
      norm_cast at hdim
    obtain ⟨r, hrmem, hrne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨[r], rfl, by simpa using hrmem, ?_⟩
    rw [RingTheory.Sequence.isRegular_cons_iff]
    refine ⟨fun x y hxy => mul_left_cancel₀ hrne hxy, ?_⟩
    rw [RingTheory.Sequence.isRegular_iff]
    refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil _ _, ?_⟩
    simp only [Ideal.ofList_nil, Submodule.bot_smul]
    intro htop
    have h1 : (Submodule.Quotient.mk (1 : R) : QuotSMulTop r R) = 0 := by
      have : (Submodule.Quotient.mk (1 : R) : QuotSMulTop r R) ∈ (⊥ : Submodule R _) := by
        rw [← htop]; trivial
      exact (Submodule.mem_bot R).mp this
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at h1
    rcases h1 with ⟨z, _, hz⟩
    have h1mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      rw [← hz]
      exact Ideal.mul_mem_right z _ hrmem
    exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  | 2 =>
    -- Since `2 ≤ ringKrullDim R`, `p.asIdeal` has height `≥ 2`, so `q = p.comap sqMap` has height `≥ 2` in `P`.
    let : Algebra P A := sqMap.toAlgebra
    have : Module.Finite P A := by
      let eP : A ≃ₗ[P] (Fin 4 → P) :=
        { toEquiv := AEquivP4.toEquiv
          map_add' := AEquivP4.map_add
          map_smul' := fun r a => by funext i; exact AEquivP4_mul_sqMap r a i }
      exact Module.Finite.equiv eP.symm
    have : Algebra.IsIntegral P A := Algebra.IsIntegral.of_finite P A
    let q : Ideal P := p.asIdeal.comap sqMap
    have : q.IsPrime := Ideal.IsPrime.comap sqMap
    have hq_max : q.IsMaximal := by
      have hdimP : ringKrullDim P = 2 := by
        simp only [P, Polynomial.ringKrullDim_of_isNoetherianRing,
          ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ), zero_add]
        rfl
      obtain ⟨l, _⟩ := Order.le_krullDim_iff.mp (hdim : ((2 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R))
      let oiso := IsLocalization.orderIsoOfPrime p.asIdeal.primeCompl R
      let toA : PrimeSpectrum R → Ideal A := fun x => (oiso ⟨x.asIdeal, x.isPrime⟩).1
      have htoA_strict : StrictMono toA := fun x y hxy =>
        oiso.strictMono (show (⟨x.asIdeal, x.isPrime⟩ : {I : Ideal R // I.IsPrime}) < ⟨y.asIdeal, y.isPrime⟩ from hxy)
      have htoA_prime : ∀ x : PrimeSpectrum R, (toA x).IsPrime := fun x => (oiso ⟨x.asIdeal, x.isPrime⟩).2.1
      have htoA_le : ∀ x : PrimeSpectrum R, toA x ≤ p.asIdeal := fun x a ha => by
        by_contra hna
        exact Set.disjoint_left.mp (oiso ⟨x.asIdeal, x.isPrime⟩).2.2 hna ha
      let p0 := toA (l ⟨0, by omega⟩)
      let p1 := toA (l ⟨1, by omega⟩)
      let p2 := toA (l ⟨2, by omega⟩)
      have : p0.IsPrime := htoA_prime _
      have : p1.IsPrime := htoA_prime _
      have : p2.IsPrime := htoA_prime _
      have hp01 : p0 < p1 := htoA_strict (l.strictMono (Fin.mk_lt_mk.mpr (by omega)))
      have hp12 : p1 < p2 := htoA_strict (l.strictMono (Fin.mk_lt_mk.mpr (by omega)))
      have hp2p : p2 ≤ p.asIdeal := htoA_le _
      have hq01 : p0.comap sqMap < p1.comap sqMap := Ideal.IsIntegral.comap_lt_comap hp01
      have hq12 : p1.comap sqMap < p2.comap sqMap := Ideal.IsIntegral.comap_lt_comap hp12
      have hq2q : p2.comap sqMap ≤ q := Ideal.comap_mono hp2p
      have hq1q : p1.comap sqMap < q := lt_of_lt_of_le hq12 hq2q
      by_contra hnotmax
      obtain ⟨m, hmmax, hqm⟩ := Ideal.exists_le_maximal q Ideal.IsPrime.ne_top'
      have hqltm : q < m := lt_of_le_of_ne hqm (fun h => hnotmax (h ▸ hmmax))
      let chain : LTSeries (PrimeSpectrum P) :=
        { length := 3
          toFun := ![⟨p0.comap sqMap, Ideal.IsPrime.comap sqMap⟩,
                     ⟨p1.comap sqMap, Ideal.IsPrime.comap sqMap⟩,
                     ⟨q, inferInstance⟩,
                     ⟨m, hmmax.isPrime⟩]
          step := fun i => by
            fin_cases i
            · exact hq01
            · exact hq1q
            · exact hqltm }
      have h3le : ((3 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim P := Order.LTSeries.length_le_krullDim chain
      rw [hdimP] at h3le
      exact absurd h3le (by decide)
    let : Field (P ⧸ q) := Ideal.Quotient.field q
    have : Algebra.FiniteType ℂ (P ⧸ q) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ q) Ideal.Quotient.mk_surjective
    have : Module.Finite ℂ (P ⧸ q) := finite_of_finite_type_of_isJacobsonRing ℂ (P ⧸ q)
    have : Algebra.IsIntegral ℂ (P ⧸ q) := Algebra.IsIntegral.of_finite ℂ (P ⧸ q)
    have hsurj : Function.Surjective (algebraMap ℂ (P ⧸ q)) :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2
    obtain ⟨a, ha⟩ := hsurj (Ideal.Quotient.mk q xP)
    obtain ⟨b, hb⟩ := hsurj (Ideal.Quotient.mk q yP)
    have hxa : xP - Polynomial.C (Polynomial.C a) ∈ q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact ha.symm
    have hyb : yP - Polynomial.C (Polynomial.C b) ∈ q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hb.symm
    exact regular_pair_A_loc p a b hxa hyb
  | n + 3 => omega

-- Section 6: G1 (Gorenstein in codimension ≤ 1) for A

/-- The maximal ideal at the origin in `A`: `{f ∈ A | f(0, 0) = 0}`. -/
noncomputable def ev00A : A →+* ℂ :=
  (Polynomial.eval₂RingHom (Polynomial.evalRingHom 0) 0).comp inclA

lemma ev00A_surjective : Function.Surjective ev00A := fun c =>
  ⟨algebraMap ℂ A c, by
    change Polynomial.eval₂ (Polynomial.evalRingHom 0) 0 (Polynomial.C (Polynomial.C c)) = c
    simp⟩

noncomputable def mA : Ideal A := RingHom.ker ev00A

instance : mA.IsMaximal := by
  have h : (A ⧸ mA) ≃+* ℂ := RingHom.quotientKerEquivOfSurjective ev00A_surjective
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact
    { exists_pair_ne := ⟨0, 1, fun h01 => (zero_ne_one (α := ℂ)) (by simpa using congrArg h h01)⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx =>
        ⟨h.symm (h x)⁻¹, by
          apply h.injective
          rw [map_mul, map_one, h.apply_symm_apply]
          exact mul_inv_cancel₀ (fun h0 => hx (h.injective (h0.trans (map_zero h).symm)))⟩ }

/-- The height-1 prime `P₁ = (X) ∩ A` in `A`. -/
noncomputable def evX0A : A →+* Polynomial ℂ :=
  (Polynomial.mapRingHom (Polynomial.evalRingHom 0)).comp inclA

noncomputable def P1A : Ideal A := RingHom.ker evX0A

instance : P1A.IsPrime := by
  have : IsDomain (Polynomial ℂ) := inferInstance
  exact RingHom.ker_isPrime evX0A

lemma coeff_evX0A (a : A) (m : ℕ) : (evX0A a).coeff m = (a.1.coeff m).coeff 0 := by
  simp [evX0A, ← Polynomial.coeff_zero_eq_eval_zero]

lemma bot_lt_P1A : (⊥ : Ideal A) < P1A := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hx2mem : x2A ∈ P1A := by
    rw [P1A, RingHom.mem_ker]
    ext m
    rw [coeff_evX0A, Polynomial.coeff_zero]
    have hx2 : (x2A.1 : P) = Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ 2) := by
      change (Polynomial.C (Polynomial.X : Polynomial ℂ) : P) ^ 2 = _
      exact (map_pow _ _ _).symm
    rw [hx2]
    cases m with
    | zero => rw [Polynomial.coeff_C_zero, Polynomial.coeff_X_pow]; norm_num
    | succ m => rw [Polynomial.coeff_C_succ, Polynomial.coeff_zero]
  rw [hbot, Ideal.mem_bot] at hx2mem
  have hc := congrArg (fun a : A => (a.1.coeff 0).coeff 2) hx2mem
  change ((xP ^ 2).coeff 0).coeff 2 = 0 at hc
  have hx2 : xP ^ 2 = Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ 2) := by simp [xP]
  rw [hx2, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow] at hc
  norm_num at hc

lemma P1A_lt_mA : P1A < mA := by
  refine lt_of_le_of_ne ?_ ?_
  · intro a ha
    rw [P1A, RingHom.mem_ker] at ha
    rw [mA, RingHom.mem_ker]
    have h0 := congrArg (fun q : Polynomial ℂ => q.coeff 0) ha
    simpa [evX0A, ev00A, Polynomial.eval₂_at_zero] using h0
  · intro heq
    have hy2m : y2A ∈ mA := by
      rw [mA, RingHom.mem_ker]
      change Polynomial.eval₂ (Polynomial.evalRingHom 0) 0 (yP ^ 2) = 0
      simp [yP]
    rw [← heq, P1A, RingHom.mem_ker] at hy2m
    have h2 := congrArg (fun q : Polynomial ℂ => q.coeff 2) hy2m
    rw [coeff_evX0A, Polynomial.coeff_zero] at h2
    change ((yP ^ 2).coeff 2).coeff 0 = 0 at h2
    simp [yP, Polynomial.coeff_X_pow] at h2

lemma two_le_ringKrullDim_mA : (2 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime mA) := by
  let q0' : PrimeSpectrum (Localization.AtPrime mA) :=
    ⟨Ideal.map (algebraMap A (Localization.AtPrime mA)) ⊥,
      IsLocalization.isPrime_of_isPrime_disjoint mA.primeCompl _ ⊥ Ideal.isPrime_bot
        (Set.disjoint_left.mpr fun x hxc hx => hxc (by rw [Ideal.mem_bot.mp hx]; exact mA.zero_mem))⟩
  let q1' : PrimeSpectrum (Localization.AtPrime mA) :=
    ⟨Ideal.map (algebraMap A (Localization.AtPrime mA)) P1A,
      IsLocalization.isPrime_of_isPrime_disjoint mA.primeCompl _ P1A inferInstance
        (Set.disjoint_left.mpr fun x hxc hx => hxc (P1A_lt_mA.le hx))⟩
  let q2' : PrimeSpectrum (Localization.AtPrime mA) :=
    ⟨Ideal.map (algebraMap A (Localization.AtPrime mA)) mA,
      IsLocalization.isPrime_of_isPrime_disjoint mA.primeCompl _ mA inferInstance
        (Set.disjoint_left.mpr fun x hxc hx => hxc hx)⟩
  have h01 : q0' < q1' := by
    change q0'.asIdeal < q1'.asIdeal
    refine lt_of_le_of_ne (Ideal.map_mono bot_le) (fun heq => bot_lt_P1A.ne ?_)
    have h1 := IsLocalization.under_map_of_isPrime_disjoint mA.primeCompl (Localization.AtPrime mA)
      Ideal.isPrime_bot (Set.disjoint_left.mpr fun x hxc hx => hxc (by rw [Ideal.mem_bot.mp hx]; exact mA.zero_mem))
    have h2 := IsLocalization.under_map_of_isPrime_disjoint mA.primeCompl (Localization.AtPrime mA)
      (inferInstance : P1A.IsPrime) (Set.disjoint_left.mpr fun x hxc hx => hxc (P1A_lt_mA.le hx))
    exact h1.symm.trans ((congrArg (Ideal.comap (algebraMap A (Localization.AtPrime mA))) heq).trans h2)
  have h12 : q1' < q2' := by
    change q1'.asIdeal < q2'.asIdeal
    refine lt_of_le_of_ne (Ideal.map_mono P1A_lt_mA.le) (fun heq => P1A_lt_mA.ne ?_)
    have h1 := IsLocalization.under_map_of_isPrime_disjoint mA.primeCompl (Localization.AtPrime mA)
      (inferInstance : P1A.IsPrime) (Set.disjoint_left.mpr fun x hxc hx => hxc (P1A_lt_mA.le hx))
    have h2 := IsLocalization.under_map_of_isPrime_disjoint mA.primeCompl (Localization.AtPrime mA)
      (inferInstance : mA.IsPrime) (Set.disjoint_left.mpr fun x hxc hx => hxc hx)
    exact h1.symm.trans ((congrArg (Ideal.comap (algebraMap A (Localization.AtPrime mA))) heq).trans h2)
  let chain : LTSeries (PrimeSpectrum (Localization.AtPrime mA)) :=
    { length := 2
      toFun := ![q0', q1', q2']
      step := fun i => by fin_cases i; exact h01; exact h12 }
  exact Order.LTSeries.length_le_krullDim chain

lemma eq_mA_of_x2_y2_mem (p : PrimeSpectrum A) (hx : x2A ∈ p.asIdeal) (hy : y2A ∈ p.asIdeal) :
    p.asIdeal = mA := by
  have hxy : xyA ∈ p.asIdeal := by
    apply p.isPrime.mem_of_pow_mem 2
    have : xyA ^ 2 = x2A * y2A := by apply Subtype.ext; change (xP * yP) ^ 2 = xP ^ 2 * yP ^ 2; ring
    rw [this]; exact Ideal.mul_mem_right _ _ hx
  have hxy2 : xy2A ∈ p.asIdeal := by
    apply p.isPrime.mem_of_pow_mem 2
    have : xy2A ^ 2 = x2A * y2A ^ 2 := by apply Subtype.ext; change (xP * yP ^ 2) ^ 2 = xP ^ 2 * (yP ^ 2) ^ 2; ring
    rw [this]; exact Ideal.mul_mem_right _ _ hx
  have hx2y : x2yA ∈ p.asIdeal := by
    apply p.isPrime.mem_of_pow_mem 2
    have : x2yA ^ 2 = x2A ^ 2 * y2A := by apply Subtype.ext; change (xP ^ 2 * yP) ^ 2 = (xP ^ 2) ^ 2 * yP ^ 2; ring
    rw [this]; exact Ideal.mul_mem_left _ _ hy
  have hle : mA ≤ p.asIdeal := by
    intro a ha
    let v := AEquivP4 a
    have ha_eq : a = sqMap (v 0) + sqMap (v 1) * xyA + sqMap (v 2) * xy2A + sqMap (v 3) * x2yA :=
      (AEquivP4.symm_apply_apply a).symm.trans (AEquivP4_symm_apply v)
    rw [ha_eq]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hxy))
      (Ideal.mul_mem_left _ _ hxy2)) (Ideal.mul_mem_left _ _ hx2y)
    -- Show sqMap (v 0) ∈ p.asIdeal because its constant term is 0
    have h0 : ((v 0).coeff 0).coeff 0 = 0 := by
      rw [mA, RingHom.mem_ker] at ha
      have ha0 : (a.1.coeff 0).coeff 0 = 0 := by
        simpa [ev00A, Polynomial.eval₂_at_zero, ← Polynomial.coeff_zero_eq_eval_zero] using ha
      rw [ha_eq] at ha0
      simpa [sqMap, coeff_sqMapP, xyA, xy2A, x2yA, xP, yP] using ha0
    -- Every polynomial in P with constant term 0 is in Ideal.span {xP, yP}
    have hspan : v 0 ∈ Ideal.span ({xP, yP} : Set P) := by
      have hdecomp : v 0 = Polynomial.C ((v 0).coeff 0) + yP * Polynomial.divX (v 0) := by
        simpa [yP, mul_comm] using (Polynomial.X_mul_divX_add (v 0)).symm.trans (add_comm _ _)
      rw [hdecomp]
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      have hq : (v 0).coeff 0 = Polynomial.X * Polynomial.divX ((v 0).coeff 0) := by
        have := Polynomial.X_mul_divX_add ((v 0).coeff 0)
        rw [h0, map_zero, add_zero] at this
        exact this.symm
      rw [hq, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [xP]))
    have hmap : Ideal.map sqMap (Ideal.span ({xP, yP} : Set P)) ≤ p.asIdeal := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨r, hr, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · rw [show sqMap xP = x2A from Subtype.ext sqMapP_xP]; exact hx
      · rw [show sqMap yP = y2A from Subtype.ext sqMapP_yP]; exact hy
    exact hmap (Ideal.mem_map_of_mem sqMap hspan)
  exact (Ideal.IsMaximal.eq_of_le (inferInstance : mA.IsMaximal) p.isPrime.ne_top hle).symm

section AwayY2

abbrev S0_y := Localization.Away yP
abbrev B_y2 := Localization.Away y2A
abbrev Bbig_y2 := Localization.Away (yP ^ 2)

noncomputable def xB_y2 : B_y2 := algebraMap A B_y2 xy2A * IsLocalization.Away.invSelf y2A
noncomputable def yB_y2 : B_y2 := algebraMap A B_y2 y2A
noncomputable def wB_y2 : B_y2 := algebraMap A B_y2 xyA

noncomputable def ιP_y2 : P →+* B_y2 :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom ((algebraMap A B_y2).comp (algebraMap ℂ A)) xB_y2)
    yB_y2

lemma ιP_y2_yP : ιP_y2 yP = yB_y2 := by simp [ιP_y2, yP]
lemma ιP_y2_xP : ιP_y2 xP = xB_y2 := by simp [ιP_y2, xP]

lemma ιP_y2_unit (s : Submonoid.powers yP) : IsUnit (ιP_y2 s.1) := by
  rcases s with ⟨_, n, rfl⟩
  rw [map_pow, ιP_y2_yP]
  exact (IsLocalization.Away.algebraMap_isUnit y2A).pow n

noncomputable def ι_y2 : S0_y →+* B_y2 := IsLocalization.lift ιP_y2_unit

lemma ι_y2_alg (p : P) : ι_y2 (algebraMap P S0_y p) = ιP_y2 p :=
  IsLocalization.lift_eq ιP_y2_unit p

noncomputable def embA_y2 : A →+* Bbig_y2 := (algebraMap P Bbig_y2).comp inclA

lemma embA_y2_unit (s : Submonoid.powers y2A) : IsUnit (embA_y2 s.1) := by
  rcases s with ⟨_, n, rfl⟩
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Bbig_y2) (yP ^ 2)).pow n

noncomputable def emb_y2 : B_y2 →+* Bbig_y2 := IsLocalization.lift embA_y2_unit

lemma emb_y2_alg (a : A) : emb_y2 (algebraMap A B_y2 a) = algebraMap P Bbig_y2 a.1 :=
  IsLocalization.lift_eq embA_y2_unit a

lemma emb_y2_injective : Function.Injective emb_y2 := by
  intro b1 b2 hb
  obtain ⟨⟨a1, s1⟩, h1⟩ := IsLocalization.surj (Submonoid.powers y2A) b1
  obtain ⟨⟨a2, s2⟩, h2⟩ := IsLocalization.surj (Submonoid.powers y2A) b2
  have hmul : emb_y2 (algebraMap A B_y2 a1 * algebraMap A B_y2 s2.1) =
      emb_y2 (algebraMap A B_y2 a2 * algebraMap A B_y2 s1.1) := by
    have h1' : b1 * algebraMap A B_y2 s1.1 = algebraMap A B_y2 a1 := h1
    have h2' : b2 * algebraMap A B_y2 s2.1 = algebraMap A B_y2 a2 := h2
    rw [← h1', ← h2']
    simp only [map_mul, hb]
    ring
  simp only [← map_mul, emb_y2_alg] at hmul
  have h0 : algebraMap P Bbig_y2 ((a1 * s2.1).1 - (a2 * s1.1).1) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hmul
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (yP ^ 2)) Bbig_y2 _).mp h0
  have hyne : (yP ^ 2) ^ k ≠ 0 := pow_ne_zero k (pow_ne_zero 2 Polynomial.X_ne_zero)
  have haeq : a1 * s2.1 = a2 * s1.1 := Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hyne))
  have hu1 : IsUnit (algebraMap A B_y2 s1.1) := IsLocalization.map_units B_y2 s1
  have hu2 : IsUnit (algebraMap A B_y2 s2.1) := IsLocalization.map_units B_y2 s2
  apply (hu1.mul hu2).mul_right_cancel
  calc b1 * (algebraMap A B_y2 s1.1 * algebraMap A B_y2 s2.1)
      = (b1 * algebraMap A B_y2 s1.1) * algebraMap A B_y2 s2.1 := (mul_assoc _ _ _).symm
    _ = algebraMap A B_y2 (a1 * s2.1) := by rw [h1, map_mul]
    _ = algebraMap A B_y2 (a2 * s1.1) := by rw [haeq]
    _ = (b2 * algebraMap A B_y2 s2.1) * algebraMap A B_y2 s1.1 := by rw [h2, map_mul]
    _ = b2 * (algebraMap A B_y2 s1.1 * algebraMap A B_y2 s2.1) := by rw [mul_assoc, mul_comm (algebraMap A B_y2 s2.1)]

noncomputable def halfSq : P →+* P :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) xP) (yP ^ 2)

lemma coeff_halfSq (f : P) (m n : ℕ) :
    ((halfSq f).coeff m).coeff n = if Even m then (f.coeff (m / 2)).coeff n else 0 := by
  induction f using Polynomial.induction_on' generalizing m n with
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]; split_ifs <;> simp
  | monomial j q =>
    induction q using Polynomial.induction_on' generalizing m n with
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add (Polynomial.monomial _), map_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_add, Polynomial.coeff_add, h₁, h₂]
      split_ifs <;> simp
    | monomial i c =>
      have hmon : Polynomial.monomial j (Polynomial.monomial i c) =
          Polynomial.C (Polynomial.C c) * xP ^ i * yP ^ j := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
      rw [hmon, map_mul, map_mul, map_pow, map_pow]
      have h1 : halfSq (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := by simp [halfSq]
      have h2 : halfSq xP = xP := by simp [halfSq, xP]
      have h3 : halfSq yP = yP ^ 2 := by simp [halfSq, yP]
      rw [h1, h2, h3, ← pow_mul]
      rw [coeff_C_C_mul_xP_pow_yP_pow c i (2 * j) m n,
          coeff_C_C_mul_xP_pow_yP_pow c i j (m / 2) n]
      by_cases h : m = 2 * j
      · subst h; simp
      · have hne : ¬ (m = 2 * j ∧ n = i) := fun h' => h h'.1
        rw [if_neg hne]
        split_ifs with h2' h3'
        · exfalso; rcases h2' with ⟨k, rfl⟩; omega
        · rfl
        · rfl

lemma emb_y2_xB : emb_y2 xB_y2 = algebraMap P Bbig_y2 xP := by
  have hu : IsUnit (algebraMap P Bbig_y2 (yP ^ 2)) := IsLocalization.Away.algebraMap_isUnit (yP ^ 2)
  apply hu.mul_right_cancel
  have hmul : xB_y2 * algebraMap A B_y2 y2A = algebraMap A B_y2 xy2A := by
    simp only [xB_y2, mul_assoc, IsLocalization.Away.invSelf,
      IsLocalization.mk'_spec B_y2 (1 : A) ⟨y2A, Submonoid.mem_powers y2A⟩, map_one, mul_one]
  have hy2eq : emb_y2 (algebraMap A B_y2 y2A) = algebraMap P Bbig_y2 (yP ^ 2) := emb_y2_alg y2A
  rw [← hy2eq, ← map_mul, hmul, emb_y2_alg xy2A, hy2eq]
  exact map_mul (algebraMap P Bbig_y2) xP (yP ^ 2)

lemma emb_y2_ιP (p : P) : emb_y2 (ιP_y2 p) = algebraMap P Bbig_y2 (halfSq p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial j q =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add (Polynomial.monomial _), map_add, map_add, map_add, map_add, h₁, h₂]
    | monomial i c =>
      have hmon : Polynomial.monomial j (Polynomial.monomial i c) =
          Polynomial.C (Polynomial.C c) * xP ^ i * yP ^ j := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
      rw [hmon, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow,
        map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow]
      have h1 : ιP_y2 (Polynomial.C (Polynomial.C c)) = algebraMap A B_y2 (algebraMap ℂ A c) := by
        simp [ιP_y2]
      have h2 : halfSq (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := by simp [halfSq]
      have h3 : halfSq xP = xP := by simp [halfSq, xP]
      have h4 : halfSq yP = yP ^ 2 := by simp [halfSq, yP]
      rw [h1, ιP_y2_xP, ιP_y2_yP, h2, h3, h4, emb_y2_xB, emb_y2_alg (algebraMap ℂ A c)]
      have hyB : emb_y2 yB_y2 = algebraMap P Bbig_y2 (yP ^ 2) := emb_y2_alg y2A
      rw [hyB, map_pow]
      rfl

set_option maxHeartbeats 2000000 in
lemma exists_eB_y2 :
    letI := ι_y2.toAlgebra
    ∃ eB : B_y2 ≃ₗ[S0_y] (Fin 2 → S0_y), ∀ v, eB.symm v = ι_y2 (v 0) + ι_y2 (v 1) * wB_y2 := by
  let : Algebra S0_y B_y2 := ι_y2.toAlgebra
  let toB : (Fin 2 → S0_y) →ₗ[S0_y] B_y2 :=
    { toFun := fun v => ι_y2 (v 0) + ι_y2 (v 1) * wB_y2
      map_add' := fun v w => by simp [map_add, add_mul]; ring
      map_smul' := fun s v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul]
        change ι_y2 s * ι_y2 (v 0) + ι_y2 s * ι_y2 (v 1) * wB_y2 = ι_y2 s * (ι_y2 (v 0) + ι_y2 (v 1) * wB_y2)
        ring }
  have hbij : Function.Bijective toB := by
    constructor
    · intro v w hvw
      obtain ⟨⟨p0, _, k0, rfl⟩, hp0⟩ := IsLocalization.surj (Submonoid.powers yP) (v 0 - w 0)
      obtain ⟨⟨p1, _, k1, rfl⟩, hp1⟩ := IsLocalization.surj (Submonoid.powers yP) (v 1 - w 1)
      have h0 : toB (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      have h1 : emb_y2 (ι_y2 (algebraMap P S0_y (p0 * yP ^ k1)) + ι_y2 (algebraMap P S0_y (p1 * yP ^ k0)) * wB_y2) = 0 := by
        have hsum : ι_y2 (algebraMap P S0_y (p0 * yP ^ k1)) + ι_y2 (algebraMap P S0_y (p1 * yP ^ k0)) * wB_y2 =
            ι_y2 (algebraMap P S0_y (yP ^ k0 * yP ^ k1)) * toB (v - w) := by
          simp only [toB, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, map_mul]
          have hv0 : (v 0 - w 0) * algebraMap P S0_y (yP ^ k0) = algebraMap P S0_y p0 := hp0
          have hv1 : (v 1 - w 1) * algebraMap P S0_y (yP ^ k1) = algebraMap P S0_y p1 := hp1
          calc ι_y2 (algebraMap P S0_y p0) * ι_y2 (algebraMap P S0_y (yP ^ k1)) +
                ι_y2 (algebraMap P S0_y p1) * ι_y2 (algebraMap P S0_y (yP ^ k0)) * wB_y2
              = ι_y2 ((v 0 - w 0) * algebraMap P S0_y (yP ^ k0)) * ι_y2 (algebraMap P S0_y (yP ^ k1)) +
                ι_y2 ((v 1 - w 1) * algebraMap P S0_y (yP ^ k1)) * ι_y2 (algebraMap P S0_y (yP ^ k0)) * wB_y2 := by
                rw [hv0, hv1]
            _ = ι_y2 (algebraMap P S0_y (yP ^ k0)) * ι_y2 (algebraMap P S0_y (yP ^ k1)) *
                (ι_y2 (v 0 - w 0) + ι_y2 (v 1 - w 1) * wB_y2) := by simp only [map_mul]; ring
        rw [hsum, h0, mul_zero, map_zero]
      rw [emb_y2.map_add, emb_y2.map_mul, ι_y2_alg, ι_y2_alg, emb_y2_ιP, emb_y2_ιP] at h1
      have hemb_wB : emb_y2 wB_y2 = algebraMap P Bbig_y2 (xP * yP) := emb_y2_alg xyA
      rw [hemb_wB, ← map_mul, ← map_add] at h1
      obtain ⟨⟨_, r, rfl⟩, hr⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (yP ^ 2)) Bbig_y2 _).mp h1
      have hyne : (yP ^ 2) ^ r ≠ 0 := pow_ne_zero r (pow_ne_zero 2 Polynomial.X_ne_zero)
      have hpeq : halfSq (p0 * yP ^ k1) + halfSq (p1 * yP ^ k0) * (xP * yP) = 0 :=
        (mul_eq_zero.mp hr).resolve_left hyne
      have hp0_zero : p0 * yP ^ k1 = 0 := by
        ext m n
        have hc := congrArg (fun f : P => (f.coeff (2 * m)).coeff n) hpeq
        simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
        rw [coeff_halfSq, show halfSq (p1 * yP ^ k0) * (xP * yP) =
          halfSq (p1 * yP ^ k0) * xP ^ 1 * yP ^ 1 by ring, coeff_mul_xP_pow_yP_pow] at hc
        have hev : Even (2 * m) := even_two_mul m
        have h2m : (2 * m) / 2 = m := by omega
        by_cases h1m : 1 ≤ 2 * m ∧ 1 ≤ n
        · have hodd : ¬ Even (2 * m - 1) := by rintro ⟨k, hk⟩; omega
          rw [if_pos h1m, coeff_halfSq, if_neg hodd, add_zero, if_pos hev, h2m] at hc
          simpa using hc
        · rw [if_neg h1m, add_zero, if_pos hev, h2m] at hc
          simpa using hc
      have hp1_zero : p1 * yP ^ k0 = 0 := by
        ext m n
        have hc := congrArg (fun f : P => (f.coeff (2 * m + 1)).coeff (n + 1)) hpeq
        simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
        rw [coeff_halfSq, show halfSq (p1 * yP ^ k0) * (xP * yP) =
          halfSq (p1 * yP ^ k0) * xP ^ 1 * yP ^ 1 by ring, coeff_mul_xP_pow_yP_pow] at hc
        have hodd : ¬ Even (2 * m + 1) := by simp
        have hev : Even (2 * m + 1 - 1) := ⟨m, by omega⟩
        have h2m : (2 * m + 1 - 1) / 2 = m := by omega
        rw [if_neg hodd, zero_add, if_pos ⟨by omega, by omega⟩, coeff_halfSq, if_pos hev, h2m] at hc
        simpa using hc
      have hp0' : p0 = 0 := (mul_eq_zero.mp hp0_zero).resolve_right (pow_ne_zero _ Polynomial.X_ne_zero)
      have hp1' : p1 = 0 := (mul_eq_zero.mp hp1_zero).resolve_right (pow_ne_zero _ Polynomial.X_ne_zero)
      funext i
      fin_cases i
      · change v 0 = w 0
        apply sub_eq_zero.mp
        have hu : IsUnit (algebraMap P S0_y (yP ^ k0)) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := S0_y) yP).pow k0
        apply hu.mul_right_cancel
        rw [hp0, hp0', map_zero, zero_mul]
      · change v 1 = w 1
        apply sub_eq_zero.mp
        have hu : IsUnit (algebraMap P S0_y (yP ^ k1)) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := S0_y) yP).pow k1
        apply hu.mul_right_cancel
        rw [hp1, hp1', map_zero, zero_mul]
    · intro b
      obtain ⟨⟨a, _, k, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers y2A) b
      let M := a.1.natDegree
      let N := a.1.support.sup fun j => (a.1.coeff j).natDegree
      let p0 := mkPoly2 N M (fun j i => (a.1.coeff (2 * j)).coeff i)
      let p1 := mkPoly2 N M (fun j i => (a.1.coeff (2 * j + 1)).coeff (i + 1))
      have ha_decomp : a.1 = halfSq p0 + halfSq p1 * (xP * yP) := by
        ext m n
        rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_halfSq,
          show halfSq p1 * (xP * yP) = halfSq p1 * xP ^ 1 * yP ^ 1 by ring,
          coeff_mul_xP_pow_yP_pow]
        have hbound : ∀ j i, (a.1.coeff j).coeff i ≠ 0 → j ≤ M ∧ i ≤ N := by
          intro j i hne
          have hjmem : j ∈ a.1.support := by
            rw [Polynomial.mem_support_iff]; intro h0; exact hne (by simp [h0])
          exact ⟨Polynomial.le_natDegree_of_mem_supp j hjmem,
            le_trans (Polynomial.le_natDegree_of_ne_zero hne)
              (Finset.le_sup (f := fun r => (a.1.coeff r).natDegree) hjmem)⟩
        rcases Nat.even_or_odd m with ⟨jm, rfl⟩ | ⟨jm, rfl⟩
        · have hev : Even (jm + jm) := ⟨jm, rfl⟩
          have h2 : (jm + jm) / 2 = jm := by omega
          rw [if_pos hev, h2, coeff_mkPoly2]
          have hsecond : (if 1 ≤ jm + jm ∧ 1 ≤ n then ((halfSq p1).coeff (jm + jm - 1)).coeff (n - 1) else 0) = 0 := by
            split_ifs with h1
            · have hodd : ¬ Even (jm + jm - 1) := by rintro ⟨k, hk⟩; omega
              rw [coeff_halfSq, if_neg hodd]
            · rfl
          rw [hsecond, add_zero]
          split_ifs with hle
          · rw [two_mul]
          · by_contra hne
            have ⟨hM, hN⟩ := hbound (jm + jm) n hne
            exact hle ⟨by omega, hN⟩
        · have hodd : ¬ Even (2 * jm + 1) := by simp [Nat.even_iff]
          rw [if_neg hodd, zero_add]
          cases n with
          | zero =>
            simp only [Nat.not_le.mpr (by omega : 0 < 1), and_false, ↓reduceIte]
            exact a.2.2 (2 * jm + 1) ⟨jm, rfl⟩
          | succ n' =>
            have h1 : 1 ≤ 2 * jm + 1 ∧ 1 ≤ n' + 1 := ⟨by omega, by omega⟩
            have hev : Even (2 * jm + 1 - 1) := ⟨jm, by omega⟩
            have h2 : (2 * jm + 1 - 1) / 2 = jm := by omega
            rw [if_pos h1, coeff_halfSq, if_pos hev, h2, Nat.add_sub_cancel, coeff_mkPoly2]
            split_ifs with hle
            · rfl
            · by_contra hne
              have ⟨hM, hN⟩ := hbound (2 * jm + 1) (n' + 1) hne
              exact hle ⟨by omega, by omega⟩
      let ypk : Submonoid.powers yP := ⟨yP ^ k, k, rfl⟩
      let s0 : S0_y := IsLocalization.mk' S0_y p0 ypk
      let s1 : S0_y := IsLocalization.mk' S0_y p1 ypk
      refine ⟨![s0, s1], ?_⟩
      apply emb_y2_injective
      have hu : IsUnit (algebraMap P Bbig_y2 ((yP ^ 2) ^ k)) := by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := Bbig_y2) (yP ^ 2)).pow k
      apply hu.mul_right_cancel
      have hleft : emb_y2 (toB ![s0, s1]) * algebraMap P Bbig_y2 ((yP ^ 2) ^ k) =
          algebraMap P Bbig_y2 (halfSq p0 + halfSq p1 * (xP * yP)) := by
        have hsy : algebraMap P Bbig_y2 ((yP ^ 2) ^ k) = emb_y2 (ι_y2 (algebraMap P S0_y (yP ^ k))) := by
          rw [ι_y2_alg, emb_y2_ιP]
          have : halfSq (yP ^ k) = (yP ^ 2) ^ k := by rw [map_pow]; simp [halfSq, yP]
          rw [this]
        rw [hsy, ← map_mul]
        have hmul : toB ![s0, s1] * ι_y2 (algebraMap P S0_y (yP ^ k)) =
            ι_y2 (algebraMap P S0_y p0) + ι_y2 (algebraMap P S0_y p1) * wB_y2 := by
          simp only [toB, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [add_mul, ← map_mul, mul_right_comm, ← map_mul]
          rw [IsLocalization.mk'_spec S0_y p0 ypk,
              IsLocalization.mk'_spec S0_y p1 ypk]
        rw [hmul, emb_y2.map_add, emb_y2.map_mul, ι_y2_alg, ι_y2_alg, emb_y2_ιP, emb_y2_ιP]
        have hemb_wB : emb_y2 wB_y2 = algebraMap P Bbig_y2 (xP * yP) := emb_y2_alg xyA
        rw [hemb_wB, ← map_mul, ← map_add]
      rw [hleft, ← ha_decomp]
      have hright : emb_y2 b * algebraMap P Bbig_y2 ((yP ^ 2) ^ k) = algebraMap P Bbig_y2 a.1 := by
        have : algebraMap P Bbig_y2 ((yP ^ 2) ^ k) = emb_y2 (algebraMap A B_y2 (y2A ^ k)) := by
          rw [emb_y2_alg]; rfl
        rw [this, ← map_mul, hb, emb_y2_alg]
      rw [hright]
  exact ⟨(LinearEquiv.ofBijective toB hbij).symm, fun _ => rfl⟩

end AwayY2

set_option maxHeartbeats 2000000 in
/-- `A[1/y^2]` has injective dimension `≤ 2` because it is free of rank 2 over `P[1/y]`
with a nondegenerate trace pairing `B ≃ₗ[B] Hom_{P[1/y]}(B, P[1/y])`. -/
lemma hasInjectiveDimensionLE_away_y2 :
    HasInjectiveDimensionLE (ModuleCat.of (Localization.Away y2A) (Localization.Away y2A)) 2 := by
  have hS0_dim : HasInjectiveDimensionLE (ModuleCat.of S0_y S0_y) 2 := by
    have : HasInjectiveDimensionLE (ModuleCat.of P P) 2 := hasInjectiveDimensionLE_P
    have hloc := ModuleCat.localizedModule_hasInjectiveDimensionLE 2 (Submonoid.powers yP)
      (ModuleCat.of P P)
    let eShrink : Shrink.{0} (LocalizedModule (Submonoid.powers yP) P) ≃ₗ[S0_y]
        LocalizedModule (Submonoid.powers yP) P :=
      Shrink.linearEquiv S0_y _
    let eLoc : LocalizedModule (Submonoid.powers yP) P ≃ₗ[S0_y] S0_y :=
      localizedModuleSelfEquiv P (Submonoid.powers yP)
    exact (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv (eShrink.trans eLoc) 2).mp hloc
  let : Algebra S0_y B_y2 := ι_y2.toAlgebra
  obtain ⟨eB, heB_symm⟩ := exists_eB_y2
  have hwB_sq : wB_y2 * wB_y2 = ι_y2 (algebraMap P S0_y (xP ^ 2 * yP)) := by
    apply emb_y2_injective
    rw [map_mul, ι_y2_alg, emb_y2_ιP]
    have h1 : emb_y2 wB_y2 = algebraMap P Bbig_y2 (xP * yP) := emb_y2_alg xyA
    have h2 : halfSq (xP ^ 2 * yP) = xP ^ 2 * yP ^ 2 := by rw [map_mul, map_pow]; simp [halfSq, xP, yP]
    rw [h1, h2, ← map_mul]
    exact congrArg (algebraMap P Bbig_y2) (by ring)
  let Φ : B_y2 →ₗ[B_y2] Coind S0_y B_y2 S0_y :=
    { toFun := fun r =>
        ⟨{ toFun := fun s => eB (r * s) 1
           map_add' := fun s₁ s₂ => by rw [mul_add, map_add, Pi.add_apply]
           map_smul' := fun c s => by
             change eB (r * (ι_y2 c * s)) 1 = c * eB (r * s) 1
             rw [mul_left_comm]
             have := eB.map_smul c (r * s)
             exact congrArg (fun f => f 1) this }⟩
      map_add' := fun r₁ r₂ => Coind.ext fun s => by simp [add_mul]
      map_smul' := fun b r => Coind.ext fun s => by
        change eB ((b * r) * s) 1 = eB (r * (b * s)) 1
        exact congrArg (fun t => eB t 1) (by ring) }
  have hΦ_bij : Function.Bijective Φ := by
    have heB_1 : eB 1 = ![1, 0] := by
      apply eB.symm.injective
      rw [eB.symm_apply_apply, heB_symm]
      simp
    have heB_wB : eB wB_y2 = ![0, 1] := by
      apply eB.symm.injective
      rw [eB.symm_apply_apply, heB_symm]
      simp
    have hΦ_1 : ∀ r : B_y2, (Φ r).hom 1 = eB r 1 := fun r => by simp [Φ]
    have hΦ_wB : ∀ r : B_y2, (Φ r).hom wB_y2 = eB r 0 := fun r => by
      have hr : r = ι_y2 (eB r 0) + ι_y2 (eB r 1) * wB_y2 :=
        (eB.symm_apply_apply r).symm.trans (heB_symm (eB r))
      change eB (r * wB_y2) 1 = eB r 0
      conv_lhs => rw [hr]
      rw [add_mul, mul_assoc, hwB_sq, ← map_mul]
      have h1 : eB (ι_y2 (eB r 0) * wB_y2) 1 = eB r 0 := by
        change eB (eB r 0 • wB_y2) 1 = eB r 0
        rw [eB.map_smul, heB_wB]; simp
      have h2 : eB (ι_y2 (eB r 1 * algebraMap P S0_y (xP ^ 2 * yP))) 1 = 0 := by
        have : ι_y2 (eB r 1 * algebraMap P S0_y (xP ^ 2 * yP)) =
            (eB r 1 * algebraMap P S0_y (xP ^ 2 * yP)) • (1 : B_y2) := by
          change _ = _ * 1; rw [mul_one]
        rw [this, eB.map_smul, heB_1]; simp
      rw [map_add, Pi.add_apply, h1, h2, add_zero]
    constructor
    · intro r₁ r₂ hr
      apply eB.injective
      funext i
      fin_cases i
      · change eB r₁ 0 = eB r₂ 0; rw [← hΦ_wB r₁, ← hΦ_wB r₂, hr]
      · change eB r₁ 1 = eB r₂ 1; rw [← hΦ_1 r₁, ← hΦ_1 r₂, hr]
    · rintro ⟨ψ⟩
      refine ⟨eB.symm ![ψ wB_y2, ψ 1], Coind.ext fun s => ?_⟩
      have hs : s = ι_y2 (eB s 0) + ι_y2 (eB s 1) * wB_y2 :=
        (eB.symm_apply_apply s).symm.trans (heB_symm (eB s))
      change (Φ (eB.symm ![ψ wB_y2, ψ 1])).hom s = ψ s
      conv_lhs => rw [hs]
      conv_rhs => rw [hs]
      have hψ0 : ψ (ι_y2 (eB s 0)) = eB s 0 * ψ 1 := by
        have : ι_y2 (eB s 0) = eB s 0 • (1 : B_y2) := by change _ = _ * 1; rw [mul_one]
        rw [this, ψ.map_smul]; rfl
      have hψ1 : ψ (ι_y2 (eB s 1) * wB_y2) = eB s 1 * ψ wB_y2 := by
        exact ψ.map_smul (eB s 1) wB_y2
      have hΦ0 : (Φ (eB.symm ![ψ wB_y2, ψ 1])).hom (ι_y2 (eB s 0)) =
          eB s 0 * (Φ (eB.symm ![ψ wB_y2, ψ 1])).hom 1 := by
        have : ι_y2 (eB s 0) = eB s 0 • (1 : B_y2) := by change _ = _ * 1; rw [mul_one]
        rw [this, (Φ _).hom.map_smul]; rfl
      have hΦ1 : (Φ (eB.symm ![ψ wB_y2, ψ 1])).hom (ι_y2 (eB s 1) * wB_y2) =
          eB s 1 * (Φ (eB.symm ![ψ wB_y2, ψ 1])).hom wB_y2 := by
        exact (Φ _).hom.map_smul (eB s 1) wB_y2
      rw [map_add, map_add, hψ0, hψ1, hΦ0, hΦ1, hΦ_1, hΦ_wB, eB.apply_symm_apply]
      simp
  have hHom_dim : HasInjectiveDimensionLE (ModuleCat.of B_y2 (Coind S0_y B_y2 S0_y)) 2 :=
    hasInjectiveDimensionLE_linearMap_of_free2 eB 2 (ModuleCat.of S0_y S0_y)
  exact (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv
    (LinearEquiv.ofBijective Φ hΦ_bij) 2).mpr hHom_dim

set_option maxHeartbeats 2000000 in
lemma g1_A :
    ∀ p : PrimeSpectrum A, ringKrullDim (Localization.AtPrime p.asIdeal) ≤ 1 →
      LocalGorenstein (Localization.AtPrime p.asIdeal) := by
  have : IsNoetherianRing A := isNoetherianRing_A
  intro p hdim
  have hnotboth : y2A ∉ p.asIdeal ∨ x2A ∉ p.asIdeal := by
    by_contra h
    push Not at h
    have hpeq : p.asIdeal = mA := eq_mA_of_x2_y2_mem p h.2 h.1
    cases p with | mk pI hp =>
    dsimp only at hpeq hdim
    subst hpeq
    have h21 : (2 : WithBot ℕ∞) ≤ 1 := le_trans two_le_ringKrullDim_mA hdim
    exact absurd h21 (by decide)
  have haway_y2 : ∀ q : PrimeSpectrum A, y2A ∉ q.asIdeal →
      LocalGorenstein (Localization.AtPrime q.asIdeal) := by
    intro q hqy
    let B := Localization.Away y2A
    have : IsNoetherianRing B := IsLocalization.isNoetherianRing (Submonoid.powers y2A) B isNoetherianRing_A
    let qB : PrimeSpectrum B :=
      ⟨Ideal.map (algebraMap A B) q.asIdeal,
        IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers y2A) B q.asIdeal q.isPrime
          (Set.disjoint_left.mpr fun x hpow hx => by
            rcases hpow with ⟨k, rfl⟩
            exact hqy (q.isPrime.mem_of_pow_mem k hx))⟩
    have : (Ideal.map (algebraMap A B) q.asIdeal).IsPrime := qB.isPrime
    have : qB.asIdeal.IsPrime := qB.isPrime
    have hlocB : LocalGorenstein (Localization.AtPrime qB.asIdeal) :=
      localGorenstein_of_hasInjectiveDimensionLE_ring B 2 hasInjectiveDimensionLE_away_y2 qB
    -- `Localization.AtPrime qB.asIdeal ≃+* Localization.AtPrime q.asIdeal`
    let fAB : A →+* Localization.AtPrime qB.asIdeal :=
      (algebraMap B (Localization.AtPrime qB.asIdeal)).comp (algebraMap A B)
    have hfAB_unit : ∀ s : q.asIdeal.primeCompl, IsUnit (fAB s.1) := by
      rintro ⟨s, hs⟩
      refine IsLocalization.map_units (M := qB.asIdeal.primeCompl)
        (Localization.AtPrime qB.asIdeal) ⟨algebraMap A B s, ?_⟩
      intro hmem
      have hcomap : s ∈ Ideal.comap (algebraMap A B) qB.asIdeal := hmem
      have heq : Ideal.comap (algebraMap A B) qB.asIdeal = q.asIdeal :=
        IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers y2A) B q.isPrime
          (Set.disjoint_left.mpr fun x hpow hx => by
            rcases hpow with ⟨k, rfl⟩
            exact hqy (q.isPrime.mem_of_pow_mem k hx))
      rw [heq] at hcomap
      exact hs hcomap
    let gBA : B →+* Localization.AtPrime q.asIdeal :=
      IsLocalization.lift (M := Submonoid.powers y2A) (g := algebraMap A (Localization.AtPrime q.asIdeal))
        (by
          rintro ⟨_, k, rfl⟩
          rw [map_pow]
          exact (IsLocalization.map_units (Localization.AtPrime q.asIdeal)
            (⟨y2A, hqy⟩ : q.asIdeal.primeCompl)).pow k)
    have hgBA_unit : ∀ s : qB.asIdeal.primeCompl, IsUnit (gBA s.1) := by
      rintro ⟨s, hs⟩
      obtain ⟨⟨a, _, k, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers y2A) s
      have ha_not : a ∉ q.asIdeal := by
        intro hamem
        apply hs
        have h1 : s * algebraMap A B (y2A ^ k) ∈ qB.asIdeal := by
          rw [ha]; exact Ideal.mem_map_of_mem _ hamem
        rcases qB.isPrime.mem_or_mem h1 with h | h
        · exact h
        · exfalso
          have hcomap : y2A ^ k ∈ Ideal.comap (algebraMap A B) qB.asIdeal := h
          have heq : Ideal.comap (algebraMap A B) qB.asIdeal = q.asIdeal :=
            IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers y2A) B q.isPrime
              (Set.disjoint_left.mpr fun x hpow hx => by
                rcases hpow with ⟨r, rfl⟩
                exact hqy (q.isPrime.mem_of_pow_mem r hx))
          rw [heq] at hcomap
          exact hqy (q.isPrime.mem_of_pow_mem k hcomap)
      have hu_a : IsUnit (gBA (algebraMap A B a)) := by
        rw [IsLocalization.lift_eq]
        exact IsLocalization.map_units (Localization.AtPrime q.asIdeal) (⟨a, ha_not⟩ : q.asIdeal.primeCompl)
      rw [← ha, map_mul] at hu_a
      exact isUnit_of_mul_isUnit_left hu_a
    let toQ : Localization.AtPrime q.asIdeal →+* Localization.AtPrime qB.asIdeal :=
      IsLocalization.lift hfAB_unit
    let fromQ : Localization.AtPrime qB.asIdeal →+* Localization.AtPrime q.asIdeal :=
      IsLocalization.lift hgBA_unit
    have hcomp1 : fromQ.comp toQ = RingHom.id _ := by
      apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
      ext a
      simp [fromQ, toQ, fAB, gBA]
    have hcomp2 : toQ.comp fromQ = RingHom.id _ := by
      apply IsLocalization.ringHom_ext qB.asIdeal.primeCompl
      apply IsLocalization.ringHom_ext (Submonoid.powers y2A)
      ext a
      simp [fromQ, toQ, fAB, gBA]
    exact localGorenstein_of_ringEquiv
      { toFun := fromQ
        invFun := toQ
        left_inv := RingHom.congr_fun hcomp2
        right_inv := RingHom.congr_fun hcomp1
        map_mul' := fromQ.map_mul'
        map_add' := fromQ.map_add' } hlocB
  rcases hnotboth with hy | hx
  · exact haway_y2 p hy
  · let q : PrimeSpectrum A := ⟨p.asIdeal.comap swapAEquiv.toRingHom, Ideal.IsPrime.comap _⟩
    have : (p.asIdeal.comap swapAEquiv.toRingHom).IsPrime := q.isPrime
    have : q.asIdeal.IsPrime := q.isPrime
    have hqy : y2A ∉ q.asIdeal := by
      intro hmem
      have : swapAEquiv y2A ∈ p.asIdeal := hmem
      rw [swapAEquiv_y2A] at this
      exact hx this
    have hlocq : LocalGorenstein (Localization.AtPrime q.asIdeal) := haway_y2 q hqy
    let eloc : Localization.AtPrime q.asIdeal ≃+* Localization.AtPrime p.asIdeal :=
      IsLocalization.ringEquivOfRingEquiv (M := q.asIdeal.primeCompl) (T := p.asIdeal.primeCompl)
        (Localization.AtPrime q.asIdeal) (Localization.AtPrime p.asIdeal) swapAEquiv
        (by
          ext a
          simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, q, Ideal.mem_comap]
          exact ⟨fun ⟨x, hx', hxa⟩ => hxa ▸ hx', fun ha => ⟨swapAEquiv.symm a,
            by simpa [RingEquiv.apply_symm_apply] using ha, swapAEquiv.apply_symm_apply a⟩⟩)
    exact localGorenstein_of_ringEquiv eloc hlocq

-- Section 7: A_{mA} is NOT Gorenstein

/-- The 4-dimensional Artinian local `ℂ`-algebra `ℂ[e1, e2, e3]/(e1, e2, e3)^2`. -/
structure B4 where
  c : ℂ
  v : Fin 3 → ℂ

instance : Zero B4 := ⟨⟨0, 0⟩⟩
instance : One B4 := ⟨⟨1, 0⟩⟩
instance : Add B4 := ⟨fun a b => ⟨a.c + b.c, a.v + b.v⟩⟩
instance : Neg B4 := ⟨fun a => ⟨-a.c, -a.v⟩⟩
instance : Sub B4 := ⟨fun a b => ⟨a.c - b.c, a.v - b.v⟩⟩
instance : Mul B4 := ⟨fun a b => ⟨a.c * b.c, a.c • b.v + b.c • a.v⟩⟩

lemma B4.ext {a b : B4} (hc : a.c = b.c) (hv : a.v = b.v) : a = b := by
  cases a; cases b; cases hc; cases hv; rfl

@[simp] lemma B4.zero_c : (0 : B4).c = 0 := rfl
@[simp] lemma B4.zero_v : (0 : B4).v = 0 := rfl
@[simp] lemma B4.one_c : (1 : B4).c = 1 := rfl
@[simp] lemma B4.one_v : (1 : B4).v = 0 := rfl
@[simp] lemma B4.add_c (a b : B4) : (a + b).c = a.c + b.c := rfl
@[simp] lemma B4.add_v (a b : B4) : (a + b).v = a.v + b.v := rfl
@[simp] lemma B4.neg_c (a : B4) : (-a).c = -a.c := rfl
@[simp] lemma B4.neg_v (a : B4) : (-a).v = -a.v := rfl
@[simp] lemma B4.sub_c (a b : B4) : (a - b).c = a.c - b.c := rfl
@[simp] lemma B4.sub_v (a b : B4) : (a - b).v = a.v - b.v := rfl
@[simp] lemma B4.mul_c (a b : B4) : (a * b).c = a.c * b.c := rfl
@[simp] lemma B4.mul_v (a b : B4) : (a * b).v = a.c • b.v + b.c • a.v := rfl

instance : CommRing B4 where
  add_assoc a b c := B4.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := B4.ext (zero_add _) (zero_add _)
  add_zero a := B4.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := B4.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := B4.ext (add_comm _ _) (add_comm _ _)
  mul_assoc a b c := B4.ext (mul_assoc _ _ _) (by
    ext i
    simp only [B4.mul_v, B4.mul_c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  one_mul a := B4.ext (one_mul _) (by
    ext i
    simp only [B4.mul_v, B4.one_c, B4.one_v, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    ring)
  mul_one a := B4.ext (mul_one _) (by
    ext i
    simp only [B4.mul_v, B4.one_c, B4.one_v, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    ring)
  left_distrib a b c := B4.ext (left_distrib _ _ _) (by
    ext i
    simp only [B4.mul_v, B4.add_c, B4.add_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  right_distrib a b c := B4.ext (right_distrib _ _ _) (by
    ext i
    simp only [B4.mul_v, B4.add_c, B4.add_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  zero_mul a := B4.ext (zero_mul _) (by
    ext i
    simp only [B4.mul_v, B4.zero_c, B4.zero_v, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    ring)
  mul_zero a := B4.ext (mul_zero _) (by
    ext i
    simp only [B4.mul_v, B4.zero_c, B4.zero_v, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    ring)
  mul_comm a b := B4.ext (mul_comm _ _) (by
    ext i
    simp only [B4.mul_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  sub_eq_add_neg a b := B4.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : SMul ℂ B4 := ⟨fun c b => ⟨c * b.c, c • b.v⟩⟩

@[simp] lemma B4.smul_c (c : ℂ) (b : B4) : (c • b).c = c * b.c := rfl
@[simp] lemma B4.smul_v (c : ℂ) (b : B4) : (c • b).v = c • b.v := rfl

instance : Algebra ℂ B4 where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun x y => B4.ext rfl (by ext i; simp)
      map_zero' := rfl
      map_add' := fun x y => B4.ext rfl (by ext i; simp) }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := B4.ext rfl (by ext i; simp)

lemma B4.isUnit_of_c_ne_zero {a : B4} (hc : a.c ≠ 0) : IsUnit a := by
  have hinv : a.c * a.c⁻¹ = 1 := mul_inv_cancel₀ hc
  refine ⟨⟨a, ⟨a.c⁻¹, -(a.c⁻¹ * a.c⁻¹) • a.v⟩, ?_, ?_⟩, rfl⟩
  · apply B4.ext
    · exact hinv
    · ext i
      change a.c * (-(a.c⁻¹ * a.c⁻¹) * a.v i) + a.c⁻¹ * a.v i = 0
      linear_combination -(a.c⁻¹ * a.v i) * hinv
  · apply B4.ext
    · exact inv_mul_cancel₀ hc
    · ext i
      change a.c⁻¹ * a.v i + a.c * (-(a.c⁻¹ * a.c⁻¹) * a.v i) = 0
      linear_combination -(a.c⁻¹ * a.v i) * hinv

set_option maxHeartbeats 2000000 in
/-- The ring homomorphism `A →+* B4` extracting the constant terms of the 4 basis components. -/
noncomputable def toB4A : A →+* B4 where
  toFun a :=
    letI : Algebra P A := sqMap.toAlgebra
    ⟨((AEquivP4 a 0).coeff 0).coeff 0, fun i => ((AEquivP4 a i.succ).coeff 0).coeff 0⟩
  map_one' := by
    have h1 : AEquivP4 1 = ![1, 0, 0, 0] := by
      apply AEquivP4.symm.injective
      simp [AEquivP4_symm_apply]
    apply B4.ext
    · change ((AEquivP4 1 0).coeff 0).coeff 0 = 1
      rw [h1]; simp
    · ext i
      change ((AEquivP4 1 i.succ).coeff 0).coeff 0 = 0
      rw [h1]; fin_cases i <;> simp
  map_zero' := by
    apply B4.ext
    · change ((AEquivP4 0 0).coeff 0).coeff 0 = 0
      simp
    · ext i
      change ((AEquivP4 0 i.succ).coeff 0).coeff 0 = 0
      simp
  map_add' a b := by
    apply B4.ext
    · change ((AEquivP4 (a + b) 0).coeff 0).coeff 0 = _
      simp
    · ext i
      change ((AEquivP4 (a + b) i.succ).coeff 0).coeff 0 = _
      simp
  map_mul' a b := by
    -- Extract the 4 coefficients directly from `a.1` and `b.1`!
    have hcoeff : ∀ x : A,
        ((AEquivP4 x 0).coeff 0).coeff 0 = (x.1.coeff 0).coeff 0 ∧
        ((AEquivP4 x 1).coeff 0).coeff 0 = (x.1.coeff 1).coeff 1 ∧
        ((AEquivP4 x 2).coeff 0).coeff 0 = (x.1.coeff 2).coeff 1 ∧
        ((AEquivP4 x 3).coeff 0).coeff 0 = (x.1.coeff 1).coeff 2 := by
      intro x
      have hx : toA_map (AEquivP4 x) = x := AEquivP4.symm_apply_apply x
      have h00 := coeff_toA_map (AEquivP4 x) 0 0
      have h11 := coeff_toA_map (AEquivP4 x) 1 1
      have h21 := coeff_toA_map (AEquivP4 x) 2 1
      have h12 := coeff_toA_map (AEquivP4 x) 1 2
      rw [hx] at h00 h11 h21 h12
      have hnot1 : ¬ Even 1 := by decide
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using h00.symm
      · simpa [hnot1] using h11.symm
      · simpa [hnot1] using h21.symm
      · simpa [hnot1] using h12.symm
    have ha := hcoeff a
    have hb := hcoeff b
    have hab := hcoeff (a * b)
    have hmul_coeff : ∀ m n : ℕ, ((a.1 * b.1).coeff m).coeff n =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          (a.1.coeff p.1).coeff q.1 * (b.1.coeff p.2).coeff q.2 := by
      intro m n
      rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro p _
      rw [Polynomial.coeff_mul]
    have ha01 : (a.1.coeff 0).coeff 1 = 0 := a.2.1 1 ⟨0, rfl⟩
    have ha10 : (a.1.coeff 1).coeff 0 = 0 := a.2.2 1 ⟨0, rfl⟩
    have hb01 : (b.1.coeff 0).coeff 1 = 0 := b.2.1 1 ⟨0, rfl⟩
    have hb10 : (b.1.coeff 1).coeff 0 = 0 := b.2.2 1 ⟨0, rfl⟩
    apply B4.ext
    · change ((AEquivP4 (a * b) 0).coeff 0).coeff 0 =
        ((AEquivP4 a 0).coeff 0).coeff 0 * ((AEquivP4 b 0).coeff 0).coeff 0
      rw [hab.1, ha.1, hb.1]
      change ((a.1 * b.1).coeff 0).coeff 0 = _
      rw [hmul_coeff 0 0]
      simp
    · ext i
      fin_cases i
      · change ((AEquivP4 (a * b) 1).coeff 0).coeff 0 =
          ((AEquivP4 a 0).coeff 0).coeff 0 * ((AEquivP4 b 1).coeff 0).coeff 0 +
          ((AEquivP4 b 0).coeff 0).coeff 0 * ((AEquivP4 a 1).coeff 0).coeff 0
        rw [hab.2.1, ha.1, hb.2.1, hb.1, ha.2.1]
        change ((a.1 * b.1).coeff 1).coeff 1 = _
        rw [hmul_coeff 1 1]
        simp [Finset.Nat.sum_antidiagonal_succ, ha01, ha10, hb01, hb10]
        ring
      · change ((AEquivP4 (a * b) 2).coeff 0).coeff 0 =
          ((AEquivP4 a 0).coeff 0).coeff 0 * ((AEquivP4 b 2).coeff 0).coeff 0 +
          ((AEquivP4 b 0).coeff 0).coeff 0 * ((AEquivP4 a 2).coeff 0).coeff 0
        rw [hab.2.2.1, ha.1, hb.2.2.1, hb.1, ha.2.2.1]
        change ((a.1 * b.1).coeff 2).coeff 1 = _
        rw [hmul_coeff 2 1]
        simp [Finset.Nat.sum_antidiagonal_succ, ha01, ha10, hb01, hb10]
        ring
      · change ((AEquivP4 (a * b) 3).coeff 0).coeff 0 =
          ((AEquivP4 a 0).coeff 0).coeff 0 * ((AEquivP4 b 3).coeff 0).coeff 0 +
          ((AEquivP4 b 0).coeff 0).coeff 0 * ((AEquivP4 a 3).coeff 0).coeff 0
        rw [hab.2.2.2, ha.1, hb.2.2.2, hb.1, ha.2.2.2]
        change ((a.1 * b.1).coeff 1).coeff 2 = _
        rw [hmul_coeff 1 2]
        simp [Finset.Nat.sum_antidiagonal_succ, ha01, ha10, hb01, hb10]
        ring

lemma finrank_le_of_exact_linearMap {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [AddCommGroup V₂]
    [AddCommGroup V₃] [Module ℂ V₁] [Module ℂ V₂] [Module ℂ V₃]
    [Module.Finite ℂ V₁] [Module.Finite ℂ V₂] [Module.Finite ℂ V₃]
    (f : V₁ →ₗ[ℂ] V₂) (g : V₂ →ₗ[ℂ] V₃)
    (hex : ∀ x : V₂, g x = 0 → ∃ y : V₁, f y = x) :
    Module.finrank ℂ V₂ ≤ Module.finrank ℂ V₁ + Module.finrank ℂ V₃ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hker : LinearMap.ker g ≤ LinearMap.range f := fun x hx => hex x hx
  have h1 : Module.finrank ℂ (LinearMap.ker g) ≤ Module.finrank ℂ (LinearMap.range f) :=
    Submodule.finrank_mono hker
  have h2 : Module.finrank ℂ (LinearMap.range f) ≤ Module.finrank ℂ V₁ :=
    LinearMap.finrank_range_le f
  have h3 : Module.finrank ℂ (LinearMap.range g) ≤ Module.finrank ℂ V₃ :=
    Submodule.finrank_le (LinearMap.range g)
  omega

instance instIsScalarTowerExt.{w} {R : Type} [CommRing R] [Algebra ℂ R]
    [HasExt.{w} (ModuleCat.{0} R)] (X Y : ModuleCat.{0} R) (n : ℕ) :
    IsScalarTower ℂ R (Ext X Y n) where
  smul_assoc c r x := by
    have halg : ∀ (a : ℂ) (z : Ext X Y n), (algebraMap ℂ R a) • z = a • z := by
      intro a z
      rw [Ext.smul_eq_comp_mk₀, Ext.smul_eq_comp_mk₀]
      have hid : (algebraMap ℂ R a) • (𝟙 Y : Y ⟶ Y) = a • (𝟙 Y : Y ⟶ Y) := by
        ext y; rfl
      rw [hid]
    rw [Algebra.smul_def, mul_smul, halg]

set_option maxHeartbeats 2000000 in
/-- Helper: `Ext (X ⊕ Y) Z n ≃ₗ[ℂ] Ext X Z n × Ext Y Z n` via contravariant exact sequence of a split short exact sequence. -/
lemma ext_prod_equiv {R : Type} [CommRing R] [Algebra ℂ R]
    (X Y Z : ModuleCat.{0} R) (n : ℕ) :
    Nonempty ((Ext (ModuleCat.of R (X × Y)) Z n) ≃ₗ[ℂ] (Ext X Z n × Ext Y Z n)) := by
  let inl : X →ₗ[R] (X × Y) := LinearMap.inl R X Y
  let inr : Y →ₗ[R] (X × Y) := LinearMap.inr R X Y
  let fst : (X × Y) →ₗ[R] X := LinearMap.fst R X Y
  let snd : (X × Y) →ₗ[R] Y := LinearMap.snd R X Y
  let f : Ext (ModuleCat.of R (X × Y)) Z n →ₗ[ℂ] (Ext X Z n × Ext Y Z n) :=
    LinearMap.prod
      ((Ext.mk₀ (ModuleCat.ofHom inl)).precompOfLinear R Z (zero_add n) |>.restrictScalars ℂ)
      ((Ext.mk₀ (ModuleCat.ofHom inr)).precompOfLinear R Z (zero_add n) |>.restrictScalars ℂ)
  let g : (Ext X Z n × Ext Y Z n) →ₗ[ℂ] Ext (ModuleCat.of R (X × Y)) Z n :=
    (((Ext.mk₀ (ModuleCat.ofHom fst)).precompOfLinear R Z (zero_add n) |>.restrictScalars ℂ).comp
      (LinearMap.fst ℂ _ _)) +
    (((Ext.mk₀ (ModuleCat.ofHom snd)).precompOfLinear R Z (zero_add n) |>.restrictScalars ℂ).comp
      (LinearMap.snd ℂ _ _))
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_⟩
  · apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g, LinearMap.prod_apply,
        LinearMap.add_apply, LinearMap.coe_restrictScalars, LinearMap.fst_apply, LinearMap.snd_apply]
      change (Ext.mk₀ (ModuleCat.ofHom inl)).comp
          ((Ext.mk₀ (ModuleCat.ofHom fst)).comp x (zero_add n) +
           (Ext.mk₀ (ModuleCat.ofHom snd)).comp y (zero_add n)) (zero_add n) = x
      rw [Ext.comp_add, ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
        ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
        Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
      have h1 : ModuleCat.ofHom inl ≫ ModuleCat.ofHom fst = 𝟙 X := by ext; rfl
      have h2 : ModuleCat.ofHom inl ≫ ModuleCat.ofHom snd = 0 := by ext; rfl
      rw [h1, h2, Ext.mk₀_id_comp, Ext.mk₀_zero, Ext.zero_comp, add_zero]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g, LinearMap.prod_apply,
        LinearMap.add_apply, LinearMap.coe_restrictScalars, LinearMap.fst_apply, LinearMap.snd_apply]
      change (Ext.mk₀ (ModuleCat.ofHom inr)).comp
          ((Ext.mk₀ (ModuleCat.ofHom fst)).comp x (zero_add n) +
           (Ext.mk₀ (ModuleCat.ofHom snd)).comp y (zero_add n)) (zero_add n) = y
      rw [Ext.comp_add, ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
        ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
        Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
      have h1 : ModuleCat.ofHom inr ≫ ModuleCat.ofHom fst = 0 := by ext; rfl
      have h2 : ModuleCat.ofHom inr ≫ ModuleCat.ofHom snd = 𝟙 Y := by ext; rfl
      rw [h1, h2, Ext.mk₀_zero, Ext.zero_comp, Ext.mk₀_id_comp, zero_add]
  · ext w
    simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g, LinearMap.prod_apply,
      LinearMap.add_apply, LinearMap.coe_restrictScalars, LinearMap.fst_apply, LinearMap.snd_apply]
    change (Ext.mk₀ (ModuleCat.ofHom fst)).comp ((Ext.mk₀ (ModuleCat.ofHom inl)).comp w (zero_add n)) (zero_add n) +
      (Ext.mk₀ (ModuleCat.ofHom snd)).comp ((Ext.mk₀ (ModuleCat.ofHom inr)).comp w (zero_add n)) (zero_add n) = w
    rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
      ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, ← Ext.add_comp, ← Ext.mk₀_add]
    have hsum : ModuleCat.ofHom fst ≫ ModuleCat.ofHom inl +
        ModuleCat.ofHom snd ≫ ModuleCat.ofHom inr = 𝟙 (ModuleCat.of R (X × Y)) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨a, b⟩
      apply Prod.ext <;> simp [fst, snd, inl, inr]
    rw [hsum, Ext.mk₀_id_comp]

set_option maxHeartbeats 32000000 in
lemma not_localGorenstein_mA : ¬ LocalGorenstein (Localization.AtPrime mA) := by
  have : IsNoetherianRing A := isNoetherianRing_A
  let R := Localization.AtPrime mA
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing mA.primeCompl R isNoetherianRing_A
  let uR : R := algebraMap A R x2A
  let vR : R := algebraMap A R y2A
  have hreg : RingTheory.Sequence.IsRegular R [uR, vR] := by
    have hu : sqMap xP = x2A := Subtype.ext sqMapP_xP
    have hv : sqMap yP = y2A := Subtype.ext sqMapP_yP
    have hu0 : sqMap (xP - Polynomial.C (Polynomial.C 0)) = x2A := by
      rw [map_zero, map_zero, sub_zero, hu]
    have hv0 : sqMap (yP - Polynomial.C (Polynomial.C 0)) = y2A := by
      rw [map_zero, map_zero, sub_zero, hv]
    have hx2m : x2A ∈ mA := by
      rw [mA, RingHom.mem_ker]
      change Polynomial.eval₂ (Polynomial.evalRingHom 0) 0 (xP ^ 2) = 0
      rw [Polynomial.eval₂_pow, xP, Polynomial.eval₂_C]
      simp
    have hy2m : y2A ∈ mA := by
      rw [mA, RingHom.mem_ker]
      change Polynomial.eval₂ (Polynomial.evalRingHom 0) 0 (yP ^ 2) = 0
      simp [yP]
    have h := isRegular_pair_A_loc ⟨mA, inferInstance⟩ 0 0
      (by change sqMap (xP - Polynomial.C (Polynomial.C 0)) ∈ mA; rw [hu0]; exact hx2m)
      (by change sqMap (yP - Polynomial.C (Polynomial.C 0)) ∈ mA; rw [hv0]; exact hy2m)
    simpa [hu, hv, uR, vR] using h
  rw [RingTheory.Sequence.isRegular_cons_iff, RingTheory.Sequence.isRegular_cons_iff] at hreg
  have huR_reg : IsSMulRegular R uR := hreg.1
  have hvR_reg : IsSMulRegular (QuotSMulTop uR R) vR := hreg.2.1
  let R1 := QuotSMulTop uR R
  let B := QuotSMulTop vR R1
  let S1 := (ModuleCat.of R R).smulShortComplex uR
  have hS1 : S1.ShortExact := huR_reg.smulShortComplex_shortExact
  let S2 := (ModuleCat.of R R1).smulShortComplex vR
  have hS2 : S2.ShortExact := hvR_reg.smulShortComplex_shortExact
  -- Lift `toB4A : A →+* B4` to `toB4R : R →+* B4`
  have htoB4A_unit : ∀ s : mA.primeCompl, IsUnit (toB4A s.1) := by
    rintro ⟨s, hs⟩
    apply B4.isUnit_of_c_ne_zero
    intro h0
    apply hs
    change ev00A s = 0
    have hcoeff0 : ((AEquivP4 s 0).coeff 0).coeff 0 = (s.1.coeff 0).coeff 0 := by
      have hs_eq : toA_map (AEquivP4 s) = s := AEquivP4.symm_apply_apply s
      have h00 := coeff_toA_map (AEquivP4 s) 0 0
      rw [hs_eq] at h00
      simpa using h00.symm
    change (Polynomial.eval₂ (Polynomial.evalRingHom 0) 0 s.1) = 0
    rw [Polynomial.eval₂_at_zero]
    change Polynomial.eval 0 (s.1.coeff 0) = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← hcoeff0]
    exact h0
  let toB4R : R →+* B4 := IsLocalization.lift htoB4A_unit
  have htoB4R_alg : ∀ a : A, toB4R (algebraMap A R a) = toB4A a :=
    fun a => IsLocalization.lift_eq htoB4A_unit a
  let : Algebra R B4 := toB4R.toAlgebra
  have htoB4R_uR : toB4R uR = 0 := by
    rw [show uR = algebraMap A R x2A from rfl, htoB4R_alg]
    have hx2 : toB4A x2A = 0 := by
      have h1 : AEquivP4 x2A = ![xP, 0, 0, 0] := by
        apply AEquivP4.symm.injective
        rw [LinearEquiv.symm_apply_apply, AEquivP4_symm_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero]
        exact Subtype.ext sqMapP_xP.symm
      apply B4.ext
      · change ((AEquivP4 x2A 0).coeff 0).coeff 0 = 0; rw [h1]; simp [xP]
      · ext i; change ((AEquivP4 x2A i.succ).coeff 0).coeff 0 = 0; rw [h1]; fin_cases i <;> simp
    exact hx2
  have htoB4R_vR : toB4R vR = 0 := by
    rw [show vR = algebraMap A R y2A from rfl, htoB4R_alg]
    have hy2 : toB4A y2A = 0 := by
      have h1 : AEquivP4 y2A = ![yP, 0, 0, 0] := by
        apply AEquivP4.symm.injective
        rw [LinearEquiv.symm_apply_apply, AEquivP4_symm_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero]
        exact Subtype.ext sqMapP_yP.symm
      apply B4.ext
      · change ((AEquivP4 y2A 0).coeff 0).coeff 0 = 0; rw [h1]; simp [yP]
      · ext i; change ((AEquivP4 y2A i.succ).coeff 0).coeff 0 = 0; rw [h1]; fin_cases i <;> simp
    exact hy2
  -- Show `B ≃ₗ[R] B4`
  let q1 : R →ₗ[R] B4 := Algebra.linearMap R B4
  let q2 : R1 →ₗ[R] B4 := Submodule.liftQ _ q1 (by
    intro r hr
    rw [Submodule.mem_smul_pointwise_iff_exists] at hr
    rcases hr with ⟨w, _, rfl⟩
    change toB4R (uR * w) = 0
    rw [map_mul, htoB4R_uR, zero_mul])
  let qB : B →ₗ[R] B4 := Submodule.liftQ _ q2 (by
    intro r hr
    rw [Submodule.mem_smul_pointwise_iff_exists] at hr
    rcases hr with ⟨w, _, rfl⟩
    induction w using Submodule.Quotient.induction_on with | _ w =>
    change toB4R (vR * w) = 0
    rw [map_mul, htoB4R_vR, zero_mul])
  -- Construct inverse `fromB4 : B4 →ₗ[ℂ] B` and show `qB` is bijective!
  let πB : R →ₗ[R] B := (Submodule.mkQ _).comp (Submodule.mkQ _)
  have hπB_uR : ∀ r : R, πB (uR * r) = 0 := fun r => by
    change Submodule.Quotient.mk (Submodule.Quotient.mk (uR * r) : R1) = (0 : B)
    have : (Submodule.Quotient.mk (uR * r) : R1) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul r uR ⊤ trivial
    rw [this]; rfl
  have hπB_vR : ∀ r : R, πB (vR * r) = 0 := fun r => by
    change Submodule.Quotient.mk (vR • (Submodule.Quotient.mk r : R1)) = (0 : B)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ vR ⊤ trivial
  have htoB4_xy : toB4A xyA = ⟨0, ![1, 0, 0]⟩ := by
    have h1 : AEquivP4 xyA = ![0, 1, 0, 0] := by
      apply AEquivP4.symm.injective; simp [AEquivP4_symm_apply]
    apply B4.ext
    · change ((AEquivP4 xyA 0).coeff 0).coeff 0 = 0; rw [h1]; simp
    · ext i; change ((AEquivP4 xyA i.succ).coeff 0).coeff 0 = _; rw [h1]; fin_cases i <;> simp
  have htoB4_xy2 : toB4A xy2A = ⟨0, ![0, 1, 0]⟩ := by
    have h1 : AEquivP4 xy2A = ![0, 0, 1, 0] := by
      apply AEquivP4.symm.injective; simp [AEquivP4_symm_apply]
    apply B4.ext
    · change ((AEquivP4 xy2A 0).coeff 0).coeff 0 = 0; rw [h1]; simp
    · ext i; change ((AEquivP4 xy2A i.succ).coeff 0).coeff 0 = _; rw [h1]; fin_cases i <;> simp
  have htoB4_x2y : toB4A x2yA = ⟨0, ![0, 0, 1]⟩ := by
    have h1 : AEquivP4 x2yA = ![0, 0, 0, 1] := by
      apply AEquivP4.symm.injective; simp [AEquivP4_symm_apply]
    apply B4.ext
    · change ((AEquivP4 x2yA 0).coeff 0).coeff 0 = 0; rw [h1]; simp
    · ext i; change ((AEquivP4 x2yA i.succ).coeff 0).coeff 0 = _; rw [h1]; fin_cases i <;> simp
  -- Every `a ∈ A` satisfies `πB (algebraMap A R a) = πB (algebraMap A R (c0 + c1*xy + c2*xy2 + c3*x2y))`
  let liftB4 : B4 → R := fun b =>
    algebraMap A R (algebraMap ℂ A b.c + algebraMap ℂ A (b.v 0) * xyA +
      algebraMap ℂ A (b.v 1) * xy2A + algebraMap ℂ A (b.v 2) * x2yA)
  have hπB_eq_lift : ∀ a : A, πB (algebraMap A R a) = πB (liftB4 (toB4A a)) := by
    intro a
    have hsq : ∀ p : P, πB (algebraMap A R (sqMap p)) =
        πB (algebraMap A R (algebraMap ℂ A ((p.coeff 0).coeff 0))) := by
      intro p
      have hdecomp : p - Polynomial.C (Polynomial.C ((p.coeff 0).coeff 0)) ∈ Ideal.span ({xP, yP} : Set P) := by
        have h0 : ((p - Polynomial.C (Polynomial.C ((p.coeff 0).coeff 0))).coeff 0).coeff 0 = 0 := by simp
        let q := p - Polynomial.C (Polynomial.C ((p.coeff 0).coeff 0))
        have hd : q = Polynomial.C (q.coeff 0) + yP * Polynomial.divX q := by
          simpa [yP, mul_comm] using (Polynomial.X_mul_divX_add q).symm.trans (add_comm _ _)
        rw [show p - Polynomial.C (Polynomial.C ((p.coeff 0).coeff 0)) = q from rfl, hd]
        refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        have hq0 : q.coeff 0 = Polynomial.X * Polynomial.divX (q.coeff 0) := by
          have := Polynomial.X_mul_divX_add (q.coeff 0)
          rw [h0, map_zero, add_zero] at this
          exact this.symm
        rw [hq0, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [xP]))
      rw [Ideal.mem_span_pair] at hdecomp
      rcases hdecomp with ⟨g1, g2, hrel⟩
      have hpeq : p = Polynomial.C (Polynomial.C ((p.coeff 0).coeff 0)) + g1 * xP + g2 * yP := by
        linear_combination -hrel
      conv_lhs => rw [hpeq]
      simp only [map_add, map_mul]
      have hx : sqMap xP = x2A := by ext; simp [sqMap, sqMapP_xP, x2A]
      have hy : sqMap yP = y2A := by ext; simp [sqMap, sqMapP_yP, y2A]
      have hc : sqMap (Polynomial.C (Polynomial.C ((p.coeff 0).coeff 0))) =
          algebraMap ℂ A ((p.coeff 0).coeff 0) :=
        Subtype.ext (sqMapP_C_C _)
      rw [hx, hy, hc]
      have h1 : πB (algebraMap A R (sqMap g1) * algebraMap A R x2A) = 0 := by
        rw [mul_comm]; exact hπB_uR _
      have h2 : πB (algebraMap A R (sqMap g2) * algebraMap A R y2A) = 0 := by
        rw [mul_comm]; exact hπB_vR _
      rw [h1, h2, add_zero, add_zero]
    have ha : a = sqMap (AEquivP4 a 0) + sqMap (AEquivP4 a 1) * xyA +
        sqMap (AEquivP4 a 2) * xy2A + sqMap (AEquivP4 a 3) * x2yA :=
      (AEquivP4.symm_apply_apply a).symm.trans (AEquivP4_symm_apply (AEquivP4 a))
    conv_lhs => rw [ha]
    simp only [map_add, map_mul]
    have hmul_π : ∀ (r1 r2 s : R), πB r1 = πB r2 → πB (r1 * s) = πB (r2 * s) := by
      intro r1 r2 s h
      have h1 : πB (r1 * s) = s • πB r1 := by rw [mul_comm]; exact πB.map_smul s r1
      have h2 : πB (r2 * s) = s • πB r2 := by rw [mul_comm]; exact πB.map_smul s r2
      rw [h1, h2, h]
    rw [hsq (AEquivP4 a 0),
        hmul_π _ _ _ (hsq (AEquivP4 a 1)),
        hmul_π _ _ _ (hsq (AEquivP4 a 2)),
        hmul_π _ _ _ (hsq (AEquivP4 a 3))]
    simp only [liftB4, map_add, map_mul]
    rfl
  have hqB_bij : Function.Bijective qB := by
    have hqB_lift : ∀ b : B4, qB (πB (liftB4 b)) = b := by
      intro b
      change toB4R (liftB4 b) = b
      simp only [liftB4, htoB4R_alg, map_add, map_mul,
        htoB4_xy, htoB4_xy2, htoB4_x2y]
      have hc : ∀ c : ℂ, toB4A (algebraMap ℂ A c) = ⟨c, 0⟩ := by
        intro c
        have h1 : AEquivP4 (algebraMap ℂ A c) = ![Polynomial.C (Polynomial.C c), 0, 0, 0] := by
          apply AEquivP4.symm.injective; rw [LinearEquiv.symm_apply_apply, AEquivP4_symm_apply]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero]
          exact Subtype.ext (sqMapP_C_C c).symm
        apply B4.ext
        · change ((AEquivP4 (algebraMap ℂ A c) 0).coeff 0).coeff 0 = c; rw [h1]; simp
        · ext i; change ((AEquivP4 (algebraMap ℂ A c) i.succ).coeff 0).coeff 0 = 0
          rw [h1]; fin_cases i <;> simp
      rw [hc, hc, hc, hc]
      apply B4.ext
      · simp
      · ext i; fin_cases i <;> simp
    constructor
    · -- Injectivity: show `πB r = πB (liftB4 (toB4R r))` for all `r : R`!
      have hπB_liftR : ∀ r : R, πB r = πB (liftB4 (toB4R r)) := by
        intro r
        obtain ⟨⟨a, s⟩, hr⟩ := IsLocalization.surj mA.primeCompl r
        -- Since `toB4A s` is a unit in `B4`, write `b = toB4R r`, so `toB4A s * b = toB4A a`.
        -- Also in `B`, `πB (liftB4 x * liftB4 y) = πB (liftB4 (x * y))`!
        have hlift_mul : ∀ x y : B4, πB (liftB4 x * liftB4 y) = πB (liftB4 (x * y)) := by
          intro x y
          have h1 : liftB4 x * liftB4 y = algebraMap A R (
            (algebraMap ℂ A x.c + algebraMap ℂ A (x.v 0) * xyA +
              algebraMap ℂ A (x.v 1) * xy2A + algebraMap ℂ A (x.v 2) * x2yA) *
            (algebraMap ℂ A y.c + algebraMap ℂ A (y.v 0) * xyA +
              algebraMap ℂ A (y.v 1) * xy2A + algebraMap ℂ A (y.v 2) * x2yA)) := (map_mul _ _ _).symm
          rw [h1, hπB_eq_lift, map_mul]
          have hx : toB4A (algebraMap ℂ A x.c + algebraMap ℂ A (x.v 0) * xyA +
              algebraMap ℂ A (x.v 1) * xy2A + algebraMap ℂ A (x.v 2) * x2yA) = x := by
            have := hqB_lift x
            change toB4R (liftB4 x) = x at this
            simpa only [liftB4, htoB4R_alg] using this
          have hy : toB4A (algebraMap ℂ A y.c + algebraMap ℂ A (y.v 0) * xyA +
              algebraMap ℂ A (y.v 1) * xy2A + algebraMap ℂ A (y.v 2) * x2yA) = y := by
            have := hqB_lift y
            change toB4R (liftB4 y) = y at this
            simpa only [liftB4, htoB4R_alg] using this
          rw [hx, hy]
        have hu := htoB4A_unit s
        rcases hu with ⟨u, hu_eq⟩
        let sInv : B4 := ↑(u⁻¹)
        have hsInv_mul : sInv * toB4A s.1 = 1 := by rw [← hu_eq]; exact u.inv_mul
        have h1 : πB (algebraMap A R s.1 * r) = πB (algebraMap A R s.1 * liftB4 (toB4R r)) := by
          rw [mul_comm (algebraMap A R s.1) r, hr, hπB_eq_lift a]
          have hmul_π : ∀ (r1 r2 t : R), πB r1 = πB r2 → πB (r1 * t) = πB (r2 * t) := by
            intro r1 r2 t h
            have ha1 : πB (r1 * t) = t • πB r1 := by rw [mul_comm]; exact πB.map_smul t r1
            have ha2 : πB (r2 * t) = t • πB r2 := by rw [mul_comm]; exact πB.map_smul t r2
            rw [ha1, ha2, h]
          rw [hmul_π _ _ _ (hπB_eq_lift s.1), hlift_mul]
          have hprod : toB4A s.1 * toB4R r = toB4A a := by
            have := congrArg toB4R hr
            rw [map_mul, htoB4R_alg, htoB4R_alg, mul_comm] at this
            exact this
          rw [hprod]
        -- Multiply both sides by `liftB4 sInv`!
        have hmul_left : ∀ (t x y : R), πB x = πB y → πB (t * x) = πB (t * y) := by
          intro t x y h
          have ha1 : πB (t * x) = t • πB x := πB.map_smul t x
          have ha2 : πB (t * y) = t • πB y := πB.map_smul t y
          rw [ha1, ha2, h]
        have h2 := hmul_left (liftB4 sInv) _ _ h1
        have hunit_π : πB (liftB4 sInv * algebraMap A R s.1) = πB 1 := by
          rw [hmul_left (liftB4 sInv) _ _ (hπB_eq_lift s.1), hlift_mul, hsInv_mul]
          simp [liftB4]
        have hcancel : ∀ x : R, πB (liftB4 sInv * (algebraMap A R s.1 * x)) = πB x := by
          intro x
          rw [← mul_assoc]
          have ha1 : πB ((liftB4 sInv * algebraMap A R s.1) * x) = x • πB (liftB4 sInv * algebraMap A R s.1) := by
            rw [mul_comm]; exact πB.map_smul x _
          rw [ha1, hunit_π, ← πB.map_smul, smul_eq_mul, mul_one]
        rw [hcancel r, hcancel (liftB4 (toB4R r))] at h2
        exact h2
      intro b1 b2 hb
      induction b1 using Submodule.Quotient.induction_on with | _ b1 =>
      induction b1 using Submodule.Quotient.induction_on with | _ r1 =>
      induction b2 using Submodule.Quotient.induction_on with | _ b2 =>
      induction b2 using Submodule.Quotient.induction_on with | _ r2 =>
      change πB r1 = πB r2
      change toB4R r1 = toB4R r2 at hb
      rw [hπB_liftR r1, hπB_liftR r2, hb]
    · intro b
      exact ⟨πB (liftB4 b), hqB_lift b⟩
  obtain ⟨eB4, heB4⟩ : ∃ e : B ≃ₗ[R] B4, ∀ x, e x = qB x :=
    ⟨LinearEquiv.ofBijective qB hqB_bij, fun _ => rfl⟩
  clear hqB_bij
  -- Now define `K = ℂ` as an `R`-module via `resR : R →+* ℂ` (first component of `toB4R`)
  let resR : R →+* ℂ :=
    { toFun := fun r => (toB4R r).c
      map_one' := by simp [map_one]
      map_mul' := fun x y => by simp [map_mul]
      map_zero' := by simp [map_zero]
      map_add' := fun x y => by simp [map_add] }
  -- Use a wrapper `KMod` so its `Module R` instance does not clash with `Algebra ℂ R`!
  let modK : Module R (ULift.{0} ℂ) :=
    Module.compHom (ULift.{0} ℂ) resR
  let K : ModuleCat.{0} R := @ModuleCat.of R _ (ULift.{0} ℂ) _ modK
  let K3 : ModuleCat.{0} R := ModuleCat.of R (K × (K × K))
  let B4M : ModuleCat.{0} R := ModuleCat.of R B4
  -- `ℂ`-module structure on `B4` via `R` (compatible with `Algebra ℂ R`)
  have hℂ_B4 : ∀ (c : ℂ) (b : B4), (algebraMap ℂ R c) • b = ⟨c * b.c, c • b.v⟩ := by
    intro c b
    have hto : toB4R (algebraMap ℂ R c) = ⟨c, 0⟩ := by
      have : algebraMap ℂ R c = algebraMap A R (algebraMap ℂ A c) := rfl
      rw [this, htoB4R_alg]
      have h1 : AEquivP4 (algebraMap ℂ A c) = ![Polynomial.C (Polynomial.C c), 0, 0, 0] := by
        apply AEquivP4.symm.injective; rw [LinearEquiv.symm_apply_apply, AEquivP4_symm_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero]
        exact Subtype.ext (sqMapP_C_C c).symm
      apply B4.ext
      · change ((AEquivP4 (algebraMap ℂ A c) 0).coeff 0).coeff 0 = c; rw [h1]; simp
      · ext i; change ((AEquivP4 (algebraMap ℂ A c) i.succ).coeff 0).coeff 0 = 0
        rw [h1]; fin_cases i <;> simp
    change toB4R (algebraMap ℂ R c) * b = _
    rw [hto]
    apply B4.ext
    · rfl
    · ext i; simp
  have : IsScalarTower ℂ R B4 :=
    { smul_assoc := fun c r b => by
        rw [Algebra.smul_def c r, mul_smul, hℂ_B4]; rfl }
  have : SMulCommClass R ℂ B4 :=
    { smul_comm := fun r c b => by
        change toB4R r * (c • b) = c • (toB4R r * b)
        rw [Algebra.smul_def c b, Algebra.smul_def c (toB4R r * b)]
        ring }
  -- Short exact sequence `0 → K3 →[iK3] B4M →[pK] K → 0`
  let iK3 : K3 ⟶ B4M := ModuleCat.ofHom
    { toFun := fun x => ⟨0, ![x.1.down, x.2.1.down, x.2.2.down]⟩
      map_add' := fun x y => B4.ext (by simp) (by ext i; fin_cases i <;> rfl)
      map_smul' := fun r x => by
        apply B4.ext
        · change 0 = (toB4R r).c * 0; ring
        · ext i
          fin_cases i <;>
          · change (toB4R r).c * _ = (toB4R r).c * _ + 0 * _
            dsimp; ring }
  let pK : B4M ⟶ K := ModuleCat.ofHom
    { toFun := fun b => ULift.up b.c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let SK : ShortComplex (ModuleCat.{0} R) :=
    ShortComplex.mk iK3 pK (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)
  have hSK : SK.ShortExact := by
    refine ModuleCat.shortComplex_shortExact SK ?_ ?_ ?_
    · intro b
      constructor
      · intro hb
        have hc : b.c = 0 := congrArg ULift.down hb
        refine ⟨(ULift.up (b.v 0), ULift.up (b.v 1), ULift.up (b.v 2)), ?_⟩
        apply B4.ext
        · exact hc.symm
        · ext i; fin_cases i <;> rfl
      · rintro ⟨x, rfl⟩
        rfl
    · intro x y hxy
      have hv := congrArg B4.v hxy
      have h0 : x.1.down = y.1.down := congrFun hv 0
      have h1 : x.2.1.down = y.2.1.down := congrFun hv 1
      have h2 : x.2.2.down = y.2.2.down := congrFun hv 2
      exact Prod.ext (ULift.ext _ _ h0) (Prod.ext (ULift.ext _ _ h1) (ULift.ext _ _ h2))
    · intro z
      exact ⟨⟨z.down, 0⟩, rfl⟩
  -- Finiteness of `R`-modules `K`, `K3`, `R1`, `B4M`
  have hfin_K : Module.Finite R K := by
    refine Module.Finite.of_surjective
      ({ toFun := fun r => ULift.up (resR r)
         map_add' := fun r s => ULift.ext _ _ (resR.map_add r s)
         map_smul' := fun r s => ULift.ext _ _ (resR.map_mul r s) } : R →ₗ[R] K) ?_
    intro ⟨c⟩
    refine ⟨algebraMap ℂ R c, ?_⟩
    apply ULift.ext
    have h1 := hℂ_B4 c 1
    have h2 : (toB4R (algebraMap ℂ R c) * 1).c = c * 1 := congrArg B4.c h1
    simpa [resR] using h2
  have hfin_K3 : Module.Finite R K3 := inferInstance
  have hfin_R1 : Module.Finite R R1 := Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hfin_B : Module.Finite R B := Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hfin_B4 : Module.Finite R B4M := Module.Finite.equiv eB4
  -- Every `Ext N B4M i` with `Module.Finite R N` is `Module.Finite ℂ`!
  have hfinC_ext : ∀ (N : ModuleCat.{0} R) [Module.Finite R N] (i : ℕ),
      Module.Finite ℂ (Ext N B4M i) := by
    intro N _ i
    have : Module.Finite R (Ext N B4M i) := ModuleCat.finite_ext R N B4M i
    have hu_ann : uR ∈ Module.annihilator R B4M := by
      rw [Module.mem_annihilator]
      intro b
      change toB4R uR * b = 0
      rw [htoB4R_uR, zero_mul]
    have hv_ann : vR ∈ Module.annihilator R B4M := by
      rw [Module.mem_annihilator]
      intro b
      change toB4R vR * b = 0
      rw [htoB4R_vR, zero_mul]
    have hu_ext : ∀ x : Ext N B4M i, uR • x = 0 := by
      intro x
      have h0 : uR • (𝟙 B4M : B4M ⟶ B4M) = 0 := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro b
        exact Module.mem_annihilator.mp hu_ann b
      rw [Ext.smul_eq_comp_mk₀ x uR, h0, Ext.mk₀_zero, Ext.comp_zero]
    have hv_ext : ∀ x : Ext N B4M i, vR • x = 0 := by
      intro x
      have h0 : vR • (𝟙 B4M : B4M ⟶ B4M) = 0 := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro b
        exact Module.mem_annihilator.mp hv_ann b
      rw [Ext.smul_eq_comp_mk₀ x vR, h0, Ext.mk₀_zero, Ext.comp_zero]
    -- For any `r : R` and `x : Ext N B4M i`, `r • x = liftB4 (toB4R r) • x`!
    have hsmul_eq : ∀ (r : R) (x : Ext N B4M i), r • x = liftB4 (toB4R r) • x := by
      intro r x
      have hB : πB r = πB (liftB4 (toB4R r)) := by
        apply eB4.injective
        rw [heB4, heB4]
        have h1 : qB (πB r) = toB4R r := rfl
        have h2 : qB (πB (liftB4 (toB4R r))) = toB4R r := by
          change toB4R (liftB4 (toB4R r)) = toB4R r
          have hc : ∀ c : ℂ, toB4A (algebraMap ℂ A c) = ⟨c, 0⟩ := by
            intro c
            have h1' : AEquivP4 (algebraMap ℂ A c) = ![Polynomial.C (Polynomial.C c), 0, 0, 0] := by
              apply AEquivP4.symm.injective; rw [LinearEquiv.symm_apply_apply, AEquivP4_symm_apply]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero]
              exact Subtype.ext (sqMapP_C_C c).symm
            apply B4.ext
            · change ((AEquivP4 (algebraMap ℂ A c) 0).coeff 0).coeff 0 = c; rw [h1']; simp
            · ext j; change ((AEquivP4 (algebraMap ℂ A c) j.succ).coeff 0).coeff 0 = 0
              rw [h1']; fin_cases j <;> simp
          simp only [liftB4, htoB4R_alg, map_add, map_mul,
            htoB4_xy, htoB4_xy2, htoB4_x2y, hc]
          apply B4.ext
          · simp
          · ext j; fin_cases j <;> simp
        rw [h1, h2]
      have hdiff : πB (r - liftB4 (toB4R r)) = 0 := by rw [map_sub, hB, sub_self]
      change Submodule.Quotient.mk (Submodule.Quotient.mk (r - liftB4 (toB4R r)) : R1) = (0 : B) at hdiff
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hdiff
      rcases hdiff with ⟨y, _, hy⟩
      induction y using Submodule.Quotient.induction_on with | _ y =>
      change Submodule.Quotient.mk (vR * y) = Submodule.Quotient.mk (r - liftB4 (toB4R r)) at hy
      rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hy
      rcases hy with ⟨z, _, hz⟩
      change uR * z = vR * y - (r - liftB4 (toB4R r)) at hz
      have hrel : r - liftB4 (toB4R r) = vR * y - uR * z := by linear_combination hz
      apply sub_eq_zero.mp
      rw [← sub_smul, hrel, sub_smul, mul_smul, mul_smul, hv_ext, hu_ext, sub_self]
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := Ext N B4M i)
    classical
    let gens : Finset (Ext N B4M i) :=
      S ∪ (S.image fun x => (algebraMap A R xyA) • x) ∪
          (S.image fun x => (algebraMap A R xy2A) • x) ∪
          (S.image fun x => (algebraMap A R x2yA) • x)
    refine Module.Finite.of_fg_top ⟨gens, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span R (S : Set (Ext N B4M i)) := by rw [hS]; trivial
    rw [Submodule.mem_span_finset] at hx
    rcases hx with ⟨c, _, hc⟩
    rw [← hc]
    refine Submodule.sum_mem _ fun y hy => ?_
    rw [hsmul_eq (c y) y]
    have hlift : liftB4 (toB4R (c y)) • y =
        (toB4R (c y)).c • y +
        (toB4R (c y)).v 0 • ((algebraMap A R xyA) • y) +
        (toB4R (c y)).v 1 • ((algebraMap A R xy2A) • y) +
        (toB4R (c y)).v 2 • ((algebraMap A R x2yA) • y) := by
      simp only [liftB4, map_add, map_mul, add_smul, mul_smul]
      change (algebraMap ℂ R (toB4R (c y)).c) • y +
        (algebraMap ℂ R ((toB4R (c y)).v 0)) • ((algebraMap A R xyA) • y) +
        (algebraMap ℂ R ((toB4R (c y)).v 1)) • ((algebraMap A R xy2A) • y) +
        (algebraMap ℂ R ((toB4R (c y)).v 2)) • ((algebraMap A R x2yA) • y) = _
      simp only [IsScalarTower.algebraMap_smul]
    rw [hlift]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by
        simp only [gens, Finset.mem_coe, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl hy)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by
        simp only [gens, Finset.mem_coe, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ hy)))))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by
        simp only [gens, Finset.mem_coe, Finset.mem_union]
        exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hy))))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by
        simp only [gens, Finset.mem_coe, Finset.mem_union]
        exact Or.inr (Finset.mem_image_of_mem _ hy))))
  -- Step 1: Upper bounds on `finrank ℂ (Ext B4M B4M i)` and vanishing for `i ≥ 3`
  have hfin_ext_R1 : ∀ i, Module.Finite ℂ (Ext (ModuleCat.of R R1) B4M i) := fun i => hfinC_ext _ i
  have hfin_ext_B : ∀ i, Module.Finite ℂ (Ext (ModuleCat.of R B) B4M i) := fun i => hfinC_ext _ i
  have hfin_ext_B4 : ∀ i, Module.Finite ℂ (Ext B4M B4M i) := fun i => hfinC_ext _ i
  have hfin_ext_K : ∀ i, Module.Finite ℂ (Ext K B4M i) := fun i => hfinC_ext _ i
  have hfin_ext_K3 : ∀ i, Module.Finite ℂ (Ext K3 B4M i) := fun i => hfinC_ext _ i
  let e4B4 : B4 ≃ₗ[ℂ] (ℂ × (Fin 3 → ℂ)) :=
    { toFun := fun b => (b.c, b.v)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun b => B4.ext rfl rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfinC_B4 : Module.Finite ℂ B4 := Module.Finite.equiv e4B4.symm
  have hfin_B4_C : Module.finrank ℂ B4 = 4 := by
    rw [e4B4.finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_pi]
    simp
  have hdim_Ext0_R : Module.finrank ℂ (Ext (ModuleCat.of R R) B4M 0) = 4 := by
    let e0 : Ext (ModuleCat.of R R) B4M 0 ≃ₗ[R] (R →ₗ[R] B4) :=
      Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    let e1 : (R →ₗ[R] B4) ≃ₗ[R] B4 := LinearMap.ringLmapEquivSelf R R B4
    rw [((e0.trans e1).restrictScalars ℂ).finrank_eq, hfin_B4_C]
  have hdim_Ext0_R1 : Module.finrank ℂ (Ext (ModuleCat.of R R1) B4M 0) ≤ 4 := by
    let e0 : Ext (ModuleCat.of R R1) B4M 0 ≃ₗ[R] (R1 →ₗ[R] B4) :=
      Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    let ev1 : (R1 →ₗ[R] B4) →ₗ[ℂ] B4 :=
      { toFun := fun f => f (Submodule.Quotient.mk 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev1_inj : Function.Injective ev1 := by
      intro f g hfg
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with | _ r =>
      have : (Submodule.Quotient.mk r : R1) = r • (Submodule.Quotient.mk 1 : R1) := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      change f (Submodule.Quotient.mk 1) = g (Submodule.Quotient.mk 1) at hfg
      rw [this, f.map_smul, g.map_smul, hfg]
    rw [(e0.restrictScalars ℂ).finrank_eq, ← hfin_B4_C]
    exact LinearMap.finrank_le_finrank_of_injective hev1_inj
  have hdim_Ext0_B : Module.finrank ℂ (Ext (ModuleCat.of R B) B4M 0) ≤ 4 := by
    let e0 : Ext (ModuleCat.of R B) B4M 0 ≃ₗ[R] (B →ₗ[R] B4) :=
      Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    let ev1 : (B →ₗ[R] B4) →ₗ[ℂ] B4 :=
      { toFun := fun f => f (πB 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev1_inj : Function.Injective ev1 := by
      intro f g hfg
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with | _ x =>
      induction x using Submodule.Quotient.induction_on with | _ r =>
      have : πB r = r • πB 1 := by rw [← πB.map_smul, smul_eq_mul, mul_one]
      change f (πB 1) = g (πB 1) at hfg
      change f (πB r) = g (πB r)
      rw [this, f.map_smul, g.map_smul, hfg]
    rw [(e0.restrictScalars ℂ).finrank_eq, ← hfin_B4_C]
    exact LinearMap.finrank_le_finrank_of_injective hev1_inj
  have hR_proj : Projective (ModuleCat.of R R) :=
    (IsProjective.iff_projective (R := R) R).mp inferInstance
  have hR1_ext_zero : ∀ i ≥ 2, Subsingleton (Ext (ModuleCat.of R R1) B4M i) := by
    intro i hi
    have hpd : HasProjectiveDimensionLE (ModuleCat.of R R1) 1 :=
      hS1.hasProjectiveDimensionLT_X₃ 1
        (projective_iff_hasProjectiveDimensionLT_one.mp hR_proj)
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R R) 1 2 (by omega))
    exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R R1) 2 i hi B4M
  have hB_ext_zero : ∀ i ≥ 3, Subsingleton (Ext (ModuleCat.of R B) B4M i) := by
    intro i hi
    have hpd1 : HasProjectiveDimensionLE (ModuleCat.of R R1) 1 :=
      hS1.hasProjectiveDimensionLT_X₃ 1
        (projective_iff_hasProjectiveDimensionLT_one.mp hR_proj)
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R R) 1 2 (by omega))
    have hpd2 : HasProjectiveDimensionLE (ModuleCat.of R B) 2 :=
      hS2.hasProjectiveDimensionLT_X₃ 2 hpd1
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R R1) 2 3 (by omega))
    exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R B) 3 i hi B4M
  have hdim_Ext1_R1 : Module.finrank ℂ (Ext (ModuleCat.of R R1) B4M 1) ≤ 4 := by
    have : Module.Finite ℂ (Ext (ModuleCat.of R R) B4M 0) := hfinC_ext _ 0
    have : Module.Finite ℂ (Ext (ModuleCat.of R R) B4M 1) := hfinC_ext _ 1
    have : Subsingleton (Ext (ModuleCat.of R R) B4M 1) :=
      Ext.subsingleton_of_projective (ModuleCat.of R R) B4M 0
    have hle : Module.finrank ℂ (Ext (ModuleCat.of R R1) B4M 1) ≤
        Module.finrank ℂ (Ext (ModuleCat.of R R) B4M 0) +
        Module.finrank ℂ (Ext (ModuleCat.of R R) B4M 1) :=
      finrank_le_of_exact_linearMap
        ((hS1.extClass.precompOfLinear R B4M (add_comm 1 0)).restrictScalars ℂ)
        (((Ext.mk₀ S1.g).precompOfLinear R B4M (zero_add 1)).restrictScalars ℂ)
        (fun x hx => Ext.contravariant_sequence_exact₃ hS1 B4M x hx (add_comm 1 0))
    have h1zero : Module.finrank ℂ (Ext (ModuleCat.of R R) B4M 1) = 0 := Module.finrank_zero_of_subsingleton
    rw [hdim_Ext0_R, h1zero, add_zero] at hle
    exact hle
  have hdim_Ext1_B : Module.finrank ℂ (Ext (ModuleCat.of R B) B4M 1) ≤ 8 := by
    have := hfin_ext_R1 0
    have := hfin_ext_R1 1
    have := hfin_ext_B 1
    have hle : Module.finrank ℂ (Ext (ModuleCat.of R B) B4M 1) ≤
        Module.finrank ℂ (Ext (ModuleCat.of R R1) B4M 0) +
        Module.finrank ℂ (Ext (ModuleCat.of R R1) B4M 1) :=
      finrank_le_of_exact_linearMap
        ((hS2.extClass.precompOfLinear R B4M (add_comm 1 0)).restrictScalars ℂ)
        (((Ext.mk₀ S2.g).precompOfLinear R B4M (zero_add 1)).restrictScalars ℂ)
        (fun x hx => Ext.contravariant_sequence_exact₃ hS2 B4M x hx (add_comm 1 0))
    omega
  have hdim_Ext2_B : Module.finrank ℂ (Ext (ModuleCat.of R B) B4M 2) ≤ 4 := by
    have := hfin_ext_R1 1
    have := hfin_ext_R1 2
    have := hfin_ext_B 2
    have : Subsingleton (Ext (ModuleCat.of R R1) B4M 2) := hR1_ext_zero 2 (le_refl 2)
    have hle : Module.finrank ℂ (Ext (ModuleCat.of R B) B4M 2) ≤
        Module.finrank ℂ (Ext (ModuleCat.of R R1) B4M 1) +
        Module.finrank ℂ (Ext (ModuleCat.of R R1) B4M 2) :=
      finrank_le_of_exact_linearMap
        ((hS2.extClass.precompOfLinear R B4M (add_comm 1 1)).restrictScalars ℂ)
        (((Ext.mk₀ S2.g).precompOfLinear R B4M (zero_add 2)).restrictScalars ℂ)
        (fun x hx => Ext.contravariant_sequence_exact₃ hS2 B4M x hx (add_comm 1 1))
    have h2zero : Module.finrank ℂ (Ext (ModuleCat.of R R1) B4M 2) = 0 := Module.finrank_zero_of_subsingleton
    omega
  -- Transport bounds from `B` to `B4M` via `eB4 : B ≃ₗ[R] B4`
  have hext_B_B4 : ∀ i, Nonempty (Ext (ModuleCat.of R B) B4M i ≃ₗ[ℂ] Ext B4M B4M i) := by
    intro i
    let f : Ext (ModuleCat.of R B) B4M i →ₗ[ℂ] Ext B4M B4M i :=
      ((Ext.mk₀ (ModuleCat.ofHom eB4.symm.toLinearMap)).precompOfLinear R B4M (zero_add i)).restrictScalars ℂ
    let g : Ext B4M B4M i →ₗ[ℂ] Ext (ModuleCat.of R B) B4M i :=
      ((Ext.mk₀ (ModuleCat.ofHom eB4.toLinearMap)).precompOfLinear R B4M (zero_add i)).restrictScalars ℂ
    refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_⟩
    · ext x
      change (Ext.mk₀ (ModuleCat.ofHom eB4.symm.toLinearMap)).comp
        ((Ext.mk₀ (ModuleCat.ofHom eB4.toLinearMap)).comp x (zero_add i)) (zero_add i) = x
      rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add i) (zero_add i), Ext.mk₀_comp_mk₀]
      have : ModuleCat.ofHom eB4.symm.toLinearMap ≫ ModuleCat.ofHom eB4.toLinearMap = 𝟙 B4M := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro b; exact eB4.apply_symm_apply b
      rw [this, Ext.mk₀_id_comp]
    · ext x
      change (Ext.mk₀ (ModuleCat.ofHom eB4.toLinearMap)).comp
        ((Ext.mk₀ (ModuleCat.ofHom eB4.symm.toLinearMap)).comp x (zero_add i)) (zero_add i) = x
      rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add i) (zero_add i), Ext.mk₀_comp_mk₀]
      have : ModuleCat.ofHom eB4.toLinearMap ≫ ModuleCat.ofHom eB4.symm.toLinearMap = 𝟙 (ModuleCat.of R B) := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro b; exact eB4.symm_apply_apply b
      rw [this, Ext.mk₀_id_comp]
  have hdim_Ext0_B4 : Module.finrank ℂ (Ext B4M B4M 0) ≤ 4 := by
    obtain ⟨e⟩ := hext_B_B4 0; rw [← e.finrank_eq]; exact hdim_Ext0_B
  have hdim_Ext1_B4 : Module.finrank ℂ (Ext B4M B4M 1) ≤ 8 := by
    obtain ⟨e⟩ := hext_B_B4 1; rw [← e.finrank_eq]; exact hdim_Ext1_B
  have hdim_Ext2_B4 : Module.finrank ℂ (Ext B4M B4M 2) ≤ 4 := by
    obtain ⟨e⟩ := hext_B_B4 2; rw [← e.finrank_eq]; exact hdim_Ext2_B
  have hB4_ext_zero : ∀ i ≥ 3, Subsingleton (Ext B4M B4M i) := by
    intro i hi
    obtain ⟨e⟩ := hext_B_B4 i
    exact e.toEquiv.subsingleton_congr.mp (hB_ext_zero i hi)
  -- Step 2: `finrank ℂ (Ext K3 B4M i) = 3 * finrank ℂ (Ext K B4M i)`
  have hdim_K3 : ∀ i, Module.finrank ℂ (Ext K3 B4M i) = 3 * Module.finrank ℂ (Ext K B4M i) := by
    intro i
    have := hfin_ext_K i
    obtain ⟨e1⟩ := ext_prod_equiv K (ModuleCat.of R (K × K)) B4M i
    obtain ⟨e2⟩ := ext_prod_equiv K K B4M i
    have : Module.Finite ℂ (Ext (ModuleCat.of R (K × K)) B4M i) := Module.Finite.equiv e2.symm
    rw [e1.finrank_eq, Module.finrank_prod, e2.finrank_eq, Module.finrank_prod]
    omega
  -- Step 3: `finrank ℂ (Ext K B4M 0) = 3`
  have hdim_K0 : Module.finrank ℂ (Ext K B4M 0) = 3 := by
    let e0 : Ext K B4M 0 ≃ₗ[R] (K →ₗ[R] B4) :=
      Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    let toV : (K →ₗ[R] B4) →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun f => (f (ULift.up 1)).v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let fromV : (Fin 3 → ℂ) →ₗ[ℂ] (K →ₗ[R] B4) :=
      { toFun := fun v =>
          { toFun := fun x => ⟨0, x.down • v⟩
            map_add' := fun x y => B4.ext (by simp) (add_smul _ _ _)
            map_smul' := fun r x => by
              apply B4.ext
              · change 0 = (toB4R r).c * 0; ring
              · ext i
                change ((toB4R r).c * x.down) * v i = (toB4R r).c * (x.down * v i) + 0 * _
                ring }
        map_add' := fun v w => by apply LinearMap.ext; intro x; exact B4.ext (by simp) (smul_add _ _ _)
        map_smul' := fun c v => by
          apply LinearMap.ext; intro x
          apply B4.ext
          · simp
          · ext i; simp [mul_left_comm] }
    have hbij : Function.Bijective toV := by
      constructor
      · intro f g hfg
        have hc0 : ∀ h : K →ₗ[R] B4, (h (ULift.up 1)).c = 0 := by
          intro h
          have hxy0 : (algebraMap A R xyA) • (ULift.up (1 : ℂ) : K) = 0 := by
            apply ULift.ext
            change (toB4R (algebraMap A R xyA)).c * 1 = 0
            rw [htoB4R_alg, htoB4_xy]; simp
          have h0 : (algebraMap A R xyA) • h (ULift.up 1) = 0 := by
            rw [← h.map_smul, hxy0, map_zero]
          have hv0 : ((toB4R (algebraMap A R xyA)) * h (ULift.up 1)).v 0 = 0 :=
            congrFun (congrArg B4.v h0) 0
          rw [htoB4R_alg, htoB4_xy] at hv0
          simpa using hv0
        apply LinearMap.ext; rintro ⟨c⟩
        have h1 : (ULift.up c : K) = (algebraMap ℂ R c) • (ULift.up 1 : K) := by
          apply ULift.ext
          change c = (toB4R (algebraMap ℂ R c)).c * 1
          have hc' : (toB4R (algebraMap ℂ R c) * 1).c = c * 1 := congrArg B4.c (hℂ_B4 c 1)
          simp only [mul_one] at hc' ⊢
          exact hc'.symm
        rw [h1, f.map_smul, g.map_smul]
        have hf1 : f (ULift.up 1) = g (ULift.up 1) :=
          B4.ext ((hc0 f).trans (hc0 g).symm) hfg
        rw [hf1]
      · intro v
        refine ⟨fromV v, ?_⟩
        ext i; simp [toV, fromV]
    rw [(e0.restrictScalars ℂ).finrank_eq, (LinearEquiv.ofBijective toV hbij).finrank_eq,
      Module.finrank_pi]
    simp
  -- Step 4: Lower bounds `d 1 ≥ 5`, `d 2 ≥ 7`, `d 3 ≥ 17`
  have hd1 : 5 ≤ Module.finrank ℂ (Ext K B4M 1) := by
    have := hfin_ext_B4 0; have := hfin_ext_K3 0; have := hfin_ext_K 1
    have hle : Module.finrank ℂ (Ext K3 B4M 0) ≤
        Module.finrank ℂ (Ext B4M B4M 0) + Module.finrank ℂ (Ext K B4M 1) :=
      finrank_le_of_exact_linearMap
        (((Ext.mk₀ SK.f).precompOfLinear R B4M (zero_add 0)).restrictScalars ℂ)
        ((hSK.extClass.precompOfLinear R B4M (add_comm 1 0)).restrictScalars ℂ)
        (fun x hx => Ext.contravariant_sequence_exact₁ hSK B4M x (add_comm 1 0) hx)
    rw [hdim_K3 0, hdim_K0] at hle
    omega
  have hd2 : 7 ≤ Module.finrank ℂ (Ext K B4M 2) := by
    have := hfin_ext_B4 1; have := hfin_ext_K3 1; have := hfin_ext_K 2
    have hle : Module.finrank ℂ (Ext K3 B4M 1) ≤
        Module.finrank ℂ (Ext B4M B4M 1) + Module.finrank ℂ (Ext K B4M 2) :=
      finrank_le_of_exact_linearMap
        (((Ext.mk₀ SK.f).precompOfLinear R B4M (zero_add 1)).restrictScalars ℂ)
        ((hSK.extClass.precompOfLinear R B4M (add_comm 1 1)).restrictScalars ℂ)
        (fun x hx => Ext.contravariant_sequence_exact₁ hSK B4M x (add_comm 1 1) hx)
    rw [hdim_K3 1] at hle
    omega
  have hd3 : 17 ≤ Module.finrank ℂ (Ext K B4M 3) := by
    have := hfin_ext_B4 2; have := hfin_ext_K3 2; have := hfin_ext_K 3
    have hle : Module.finrank ℂ (Ext K3 B4M 2) ≤
        Module.finrank ℂ (Ext B4M B4M 2) + Module.finrank ℂ (Ext K B4M 3) :=
      finrank_le_of_exact_linearMap
        (((Ext.mk₀ SK.f).precompOfLinear R B4M (zero_add 2)).restrictScalars ℂ)
        ((hSK.extClass.precompOfLinear R B4M (add_comm 1 2)).restrictScalars ℂ)
        (fun x hx => Ext.contravariant_sequence_exact₁ hSK B4M x (add_comm 1 2) hx)
    rw [hdim_K3 2] at hle
    omega
  -- Step 5: By induction, `0 < finrank ℂ (Ext K B4M i)` for all `i ≥ 3`
  have hd_pos : ∀ i ≥ 3, 0 < Module.finrank ℂ (Ext K B4M i) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      have := hfin_ext_B4 k; have := hfin_ext_K3 k; have := hfin_ext_K (k + 1)
      have : Subsingleton (Ext B4M B4M k) := hB4_ext_zero k hk
      have hle : Module.finrank ℂ (Ext K3 B4M k) ≤
          Module.finrank ℂ (Ext B4M B4M k) + Module.finrank ℂ (Ext K B4M (k + 1)) :=
        finrank_le_of_exact_linearMap
          (((Ext.mk₀ SK.f).precompOfLinear R B4M (zero_add k)).restrictScalars ℂ)
          ((hSK.extClass.precompOfLinear R B4M (add_comm 1 k)).restrictScalars ℂ)
          (fun x hx => Ext.contravariant_sequence_exact₁ hSK B4M x (add_comm 1 k) hx)
      have h0 : Module.finrank ℂ (Ext B4M B4M k) = 0 := Module.finrank_zero_of_subsingleton
      rw [hdim_K3 k, h0, zero_add] at hle
      omega
  -- Step 6: Contradiction with `LocalGorenstein R`!
  rintro ⟨n, hn⟩
  have hR_dim : HasInjectiveDimensionLE (ModuleCat.of R R) n :=
    (injectiveDimension_le_iff _ n).mp hn
  let N := max n 2
  have hR_dimN : HasInjectiveDimensionLE (ModuleCat.of R R) N :=
    hasInjectiveDimensionLT_of_ge (ModuleCat.of R R) (n + 1) (N + 1) (by omega)
  have hR1_dimN : HasInjectiveDimensionLE (ModuleCat.of R R1) N :=
    hS1.hasInjectiveDimensionLT_X₃ (N + 1) hR_dimN
      (hasInjectiveDimensionLT_of_ge (ModuleCat.of R R) (N + 1) (N + 2) (Nat.le_add_right _ 1))
  have hB_dimN : HasInjectiveDimensionLE (ModuleCat.of R B) N :=
    hS2.hasInjectiveDimensionLT_X₃ (N + 1) hR1_dimN
      (hasInjectiveDimensionLT_of_ge (ModuleCat.of R R1) (N + 1) (N + 2) (Nat.le_add_right _ 1))
  have hB4_dimN : HasInjectiveDimensionLE B4M N :=
    (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv eB4 N).mp hB_dimN
  have hsub : Subsingleton (Ext K B4M (N + 1)) :=
    HasInjectiveDimensionLT.subsingleton B4M (N + 1) (N + 1) (le_refl _) K
  have hzero : Module.finrank ℂ (Ext K B4M (N + 1)) = 0 := Module.finrank_zero_of_subsingleton
  have hpos : 0 < Module.finrank ℂ (Ext K B4M (N + 1)) := hd_pos (N + 1) (by omega)
  omega

end OMA.P_mo_281854

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281854.main) := by
  intro hmain
  have h := hmain ℂ OMA.P_mo_281854.A
    OMA.P_mo_281854.serreS2_A
    OMA.P_mo_281854.seminormal_A
    OMA.P_mo_281854.g1_A
    OMA.P_mo_281854.gorenstein_integralClosure_A
  exact OMA.P_mo_281854.not_localGorenstein_mA (h ⟨OMA.P_mo_281854.mA, inferInstance⟩)
