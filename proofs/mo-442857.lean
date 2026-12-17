import OMAStatements.S_mo_442857

namespace OMA.P_mo_442857

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ZeroObject
open OMA.S_mo_442857

noncomputable section

abbrev V := ℕ →₀ ℚ
abbrev R := TrivSqZeroExt ℚ V
abbrev I : Ideal R := TrivSqZeroExt.kerIdeal ℚ V

lemma inr_mem (v : V) : TrivSqZeroExt.inr v ∈ I := by
  exact (TrivSqZeroExt.mem_kerIdeal_iff_inr ℚ V _).2 (by simp)

/-- Projection onto the square-zero summand would carry finite generation to an infinite basis. -/
lemma not_fg_I : ¬ I.FG := by
  intro h
  letI : Module.Finite R I := Module.Finite.iff_fg.mpr h
  let snd : I →ₛₗ[(TrivSqZeroExt.fstHom ℚ ℚ V).toRingHom] V :=
    { toFun := fun r => r.val.snd
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r x
        have hx := (TrivSqZeroExt.mem_kerIdeal_iff_inr ℚ V x.val).mp x.property
        change (r * x.val).snd = r.fst • x.val.snd
        conv_lhs => rw [hx]
        simp [TrivSqZeroExt.snd_mul] }
  letI : Module.Finite ℚ V :=
    Module.Finite.of_surjective snd (fun v => ⟨⟨TrivSqZeroExt.inr v, inr_mem v⟩, rfl⟩)
  exact Module.Finite.not_linearIndependent_of_infinite
    (fun n : ℕ => Finsupp.single n (1 : ℚ)) (Finsupp.linearIndependent_single_one ℚ ℕ)

/-- A nonzero module element killed by the square-zero ideal has that ideal as its annihilator. -/
lemma coherent_isZero (M : ModuleCat R) (h : CoherentModule R M) : IsZero M := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine (subsingleton_iff_forall_eq 0).2 fun m => ?_
  by_contra hm
  have hex : ∃ y : M, y ≠ 0 ∧ ∀ v : V, (TrivSqZeroExt.inr v : R) • y = 0 := by
    by_cases hall : ∀ v : V, (TrivSqZeroExt.inr v : R) • m = 0
    · exact ⟨m, hm, hall⟩
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      exact ⟨_, hv, fun w => by rw [← mul_smul, TrivSqZeroExt.inr_mul_inr, zero_smul]⟩
  obtain ⟨y, hy, hann⟩ := hex
  have ann (r : R) : r • y = 0 ↔ r ∈ I := by
    constructor
    · intro hr
      by_contra hn
      have hfst : r.fst ≠ 0 := by
        intro hz
        exact hn (show r.fst = 0 from hz)
      exact hy ((TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hfst)).smul_eq_zero.mp hr)
    · intro hr
      rw [(TrivSqZeroExt.mem_kerIdeal_iff_inr ℚ V r).mp hr]
      exact hann _
  let π : (Fin 1 → R) →ₗ[R] R := LinearMap.proj 0
  let f : (Fin 1 → R) →ₗ[R] M := (LinearMap.toSpanSingleton R M y).comp π
  have heq : (LinearMap.ker f).map π = I := by
    ext r
    change r ∈ (LinearMap.ker f).map π ↔ r ∈ I
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (ann _).mp (LinearMap.mem_ker.mp hz)
    · intro hr
      exact ⟨fun _ => r, LinearMap.mem_ker.mpr ((ann _).mpr hr), rfl⟩
  exact not_fg_I (heq ▸ (h.2 1 f).map π)

lemma zero_coherent (X : Scheme.{0}) : coherentSheaf X 0 := by
  intro A j hj
  let N : ModuleCat A := 0
  have hN : IsZero N := isZero_zero _
  letI : Subsingleton N := ModuleCat.isZero_iff_subsingleton.mp hN
  have ht : IsZero (tilde N) := (tilde.functor A).map_isZero hN
  have hr : IsZero ((0 : X.Modules).restrict j) :=
    ((Scheme.Modules.restrictFunctorIsoPullback j).app 0).isZero_iff.mpr
      ((Scheme.Modules.pullback j).map_isZero (isZero_zero _))
  refine ⟨N, ⟨inferInstance, ?_⟩, ⟨ht.iso hr⟩⟩
  intro n f
  have hf : f = 0 := by ext x; exact Subsingleton.elim _ _
  rw [hf, LinearMap.ker_zero]
  exact Module.Finite.fg_top

lemma all_coh_isZero (A : CommRingCat.{0})
    (h : ∀ N : ModuleCat A, CoherentModule A N → IsZero N)
    (M : Coh (Spec A)) : IsZero M := by
  obtain ⟨N, hN, ⟨e⟩⟩ := M.property A (𝟙 (Spec A))
  have ee := e ≪≫ (Scheme.Modules.restrictFunctorId (X := Spec A)).app M.obj
  exact IsZero.of_full_of_faithful_of_isZero (coherentSheaf (Spec A)).ι M
    ((ee.isZero_iff).mp ((tilde.functor A).map_isZero (h N hN)))

def cohAbelian (X : Scheme.{0}) (h : ∀ M : Coh X, IsZero M) : Abelian (Coh X) := by
  let Z : Coh X := ⟨0, zero_coherent X⟩
  letI : HasZeroObject (Coh X) := (h Z).hasZeroObject
  letI : HasLimitsOfSize.{0, 0} (Coh X) :=
    ⟨fun _ _ => ⟨fun F => ⟨⟨Cone.mk Z 0, IsLimit.ofIsZero _ (F.isZero fun _ => h _) (h Z)⟩⟩⟩⟩
  letI : HasColimitsOfSize.{0, 0} (Coh X) :=
    ⟨fun _ _ => ⟨fun F => ⟨⟨Cocone.mk Z 0, IsColimit.ofIsZero _ (F.isZero fun _ => h _) (h Z)⟩⟩⟩⟩
  letI : ∀ {M N : Coh X} (f : M ⟶ N), IsIso f := fun {M N} f => (h M).isIso (h N) f
  exact Abelian.ofCoimageImageComparisonIsIso

lemma derived_isZero {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (h : ∀ M : C, IsZero M) (M : DerivedCategory.Bounded C) : IsZero M := by
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  have hK (K : CochainComplex C ℤ) : IsZero K := by
    apply (IsZero.iff_id_eq_zero _).mpr
    ext i
    exact (h (K.X i)).eq_of_src _ _
  let F : DerivedCategory.Bounded C ⥤ DerivedCategory C := DerivedCategory.Bounded.ι
  exact IsZero.of_full_of_faithful_of_isZero F M
    ((Q.objObjPreimageIso (F.obj M)).isZero_iff.mp (Q.map_isZero (hK _)))

def zeroEquiv {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
    (hc : ∀ X : C, IsZero X) (hd : ∀ Y : D, IsZero Y) : C ≌ D := by
  let F := (Functor.const C).obj (0 : D)
  let G := (Functor.const D).obj (0 : C)
  exact CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents (fun X => (hc X).iso (hc _)) (fun {X Y} _ => (hc X).eq_of_src _ _))
    (NatIso.ofComponents (fun Y => (hd _).iso (hd Y)) (fun _ => (hd _).eq_of_src _ _))

def zeroCommShift {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    (F : C ⥤ D) (h : ∀ Y : D, IsZero Y) : F.CommShift ℤ where
  commShiftIso n := NatIso.ofComponents (fun _ => (h _).iso (h _))
    (fun _ => (h _).eq_of_src _ _)
  commShiftIso_zero := by ext; apply (h _).eq_of_src
  commShiftIso_add _ _ := by ext; apply (h _).eq_of_src

lemma zeroTriangulated {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ]
    (h : ∀ Y : D, IsZero Y) : F.IsTriangulated where
  map_distinguished T _ := by
    let S := F.mapTriangle.obj T
    exact (Pretriangulated.Triangle.distinguished_iff_of_isZero₃ S (h S.obj₃)).mpr
      ((h S.obj₁).isIso (h S.obj₂) S.mor₁)

lemma derived_equiv_of_zero (X Y : Scheme.{0}) (hx : ∀ M : Coh X, IsZero M)
    (hy : ∀ M : Coh Y, IsZero M) : derivedEquivalent X Y := by
  letI a := cohAbelian X hx
  letI b := cohAbelian Y hy
  letI := HasDerivedCategory.standard (Coh X)
  letI := HasDerivedCategory.standard (Coh Y)
  let e := zeroEquiv (derived_isZero hx) (derived_isZero hy)
  let s := zeroCommShift e.functor (derived_isZero hy)
  letI := s
  exact ⟨a, b, e, s, zeroTriangulated _ (derived_isZero hy)⟩

end

end OMA.P_mo_442857

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_442857 OMA.P_mo_442857

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442857.main) := by
  intro h
  let A := CommRingCat.of R
  let B := CommRingCat.of (ZMod 1)
  have hh : derivedEquivalent (Spec A) (Spec B) :=
    derived_equiv_of_zero _ _ (all_coh_isZero A coherent_isZero)
      (all_coh_isZero B fun N _ => ModuleCat.isZero_iff_subsingleton.mpr (Module.subsingleton B N))
  have hd := h (Spec A) (Spec B) hh
  letI : IsEmpty (Spec B) := inferInstanceAs (IsEmpty (PrimeSpectrum (ZMod 1)))
  have hne : Order.krullDim (Spec A) ≠ ⊥ :=
    Order.krullDim_ne_bot_iff.mpr (inferInstanceAs (Nonempty (PrimeSpectrum R)))
  exact hne (hd.trans Order.krullDim_eq_bot)
