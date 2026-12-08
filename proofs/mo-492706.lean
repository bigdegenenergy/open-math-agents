import OMAStatements.S_mo_492706
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_492706
open scoped TensorProduct

namespace OMA.P_mo_492706

section GeneralHelpers

lemma isShortExact_lTensor_iff_injective {R : Type} [CommRing R]
    {A B C N : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup N]
    [Module R A] [Module R B] [Module R C] [Module R N]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsShortExact f g) :
    IsShortExact (LinearMap.lTensor N f) (LinearMap.lTensor N g) ↔
      Function.Injective (LinearMap.lTensor N f) := by
  refine ⟨fun h' => h'.1, fun hinj => ⟨hinj, LinearMap.lTensor_surjective N h.2.1, ?_⟩⟩
  have hex : Function.Exact f g := LinearMap.exact_iff.mpr h.2.2.symm
  have hex' : Function.Exact (LinearMap.lTensor N f) (LinearMap.lTensor N g) :=
    lTensor_exact N hex h.2.1
  exact (LinearMap.exact_iff.mp hex').symm

lemma lTensor_injective_congr {R : Type} [CommRing R]
    {A B N N' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup N] [AddCommGroup N']
    [Module R A] [Module R B] [Module R N] [Module R N']
    (f : A →ₗ[R] B) (e : N ≃ₗ[R] N') :
    Function.Injective (LinearMap.lTensor N f) ↔ Function.Injective (LinearMap.lTensor N' f) := by
  have hcomm :
      (TensorProduct.congr e (LinearEquiv.refl R B)).toLinearMap.comp (LinearMap.lTensor N f) =
      (LinearMap.lTensor N' f).comp (TensorProduct.congr e (LinearEquiv.refl R A)).toLinearMap := by
    apply TensorProduct.ext'
    intro n a
    simp
  have hcomm_fn :
      (TensorProduct.congr e (LinearEquiv.refl R B)) ∘ (LinearMap.lTensor N f) =
      (LinearMap.lTensor N' f) ∘ (TensorProduct.congr e (LinearEquiv.refl R A)) := by
    ext x
    exact DFunLike.congr_fun hcomm x
  constructor
  · intro hinj
    have h1 : Function.Injective
        ((LinearMap.lTensor N' f) ∘ (TensorProduct.congr e (LinearEquiv.refl R A))) := by
      rw [← hcomm_fn]
      exact (TensorProduct.congr e (LinearEquiv.refl R B)).injective.comp hinj
    intro x y hxy
    have hx := (TensorProduct.congr e (LinearEquiv.refl R A)).surjective x
    have hy := (TensorProduct.congr e (LinearEquiv.refl R A)).surjective y
    rcases hx with ⟨x', rfl⟩
    rcases hy with ⟨y', rfl⟩
    exact congrArg (TensorProduct.congr e (LinearEquiv.refl R A)) (h1 hxy)
  · intro hinj
    have h1 : Function.Injective
        ((TensorProduct.congr e (LinearEquiv.refl R B)) ∘ (LinearMap.lTensor N f)) := by
      rw [hcomm_fn]
      exact hinj.comp (TensorProduct.congr e (LinearEquiv.refl R A)).injective
    exact Function.Injective.of_comp h1

lemma lTensor_quotient_injective_iff {R : Type} [CommRing R]
    {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (f : A →ₗ[R] B) (I : Ideal R) :
    Function.Injective (LinearMap.lTensor (R ⧸ I) f) ↔
      ∀ a : A, f a ∈ (I • ⊤ : Submodule R B) → a ∈ (I • ⊤ : Submodule R A) := by
  let eA := TensorProduct.quotTensorEquivQuotSMul A I
  let eB := TensorProduct.quotTensorEquivQuotSMul B I
  have hmap : ∀ a : A,
      eB (LinearMap.lTensor (R ⧸ I) f (eA.symm (Submodule.Quotient.mk a))) =
      Submodule.Quotient.mk (f a) := by
    intro a
    simp [eA, eB, TensorProduct.quotTensorEquivQuotSMul_symm_mk,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  constructor
  · intro hinj a hfa
    have h0 : eB (LinearMap.lTensor (R ⧸ I) f (eA.symm (Submodule.Quotient.mk a))) = 0 := by
      rw [hmap, Submodule.Quotient.mk_eq_zero]
      exact hfa
    have h1 : LinearMap.lTensor (R ⧸ I) f (eA.symm (Submodule.Quotient.mk a)) = 0 :=
      eB.injective (by simpa using h0)
    have h2 : eA.symm (Submodule.Quotient.mk a) = 0 :=
      hinj (by simpa using h1)
    have h3 : (Submodule.Quotient.mk a : A ⧸ (I • ⊤ : Submodule R A)) = 0 :=
      eA.symm.injective (by simpa using h2)
    exact (Submodule.Quotient.mk_eq_zero _).mp h3
  · intro hcond
    rw [injective_iff_map_eq_zero]
    intro t ht
    have ht' : eB (LinearMap.lTensor (R ⧸ I) f (eA.symm (eA t))) = 0 := by
      simp [ht]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (I • ⊤ : Submodule R A) (eA t)
    rw [← ha, hmap, Submodule.Quotient.mk_eq_zero] at ht'
    have ha0 : (Submodule.Quotient.mk a : A ⧸ (I • ⊤ : Submodule R A)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (hcond a ht')
    rw [ha] at ha0
    exact eA.injective (by simpa using ha0)

lemma isSPure_iff {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} :
    IsSPure f g ↔
      IsShortExact f g ∧
      ∀ (I : Ideal R), I.IsMaximal →
        ∀ a : A, f a ∈ (I • ⊤ : Submodule R B) → a ∈ (I • ⊤ : Submodule R A) := by
  constructor
  · rintro ⟨hse, hsp⟩
    refine ⟨hse, fun I hI => ?_⟩
    haveI : IsSimpleModule R (R ⧸ I) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨I, hI, ⟨LinearEquiv.refl R (R ⧸ I)⟩⟩
    exact (lTensor_quotient_injective_iff f I).mp (hsp (R ⧸ I)).1
  · rintro ⟨hse, hcond⟩
    refine ⟨hse, fun S _ _ hS => ?_⟩
    rw [isShortExact_lTensor_iff_injective hse]
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
    rw [lTensor_injective_congr f e]
    exact (lTensor_quotient_injective_iff f I).mpr (hcond I hI)

lemma isPure_imp_quotient_cond {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hp : IsPure f g) (I : Ideal R) :
    ∀ a : A, f a ∈ (I • ⊤ : Submodule R B) → a ∈ (I • ⊤ : Submodule R A) :=
  (lTensor_quotient_injective_iff f I).mp (hp.2 (R ⧸ I)).1

lemma mem_span_singleton_smul_top_iff {R : Type} [CommRing R]
    {M : Type} [AddCommGroup M] [Module R M] (r : R) (y : M) :
    y ∈ (Ideal.span ({r} : Set R) • ⊤ : Submodule R M) ↔ ∃ z : M, r • z = y := by
  constructor
  · intro hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro s hs m _
      rw [Ideal.mem_span_singleton] at hs
      rcases hs with ⟨c, rfl⟩
      exact ⟨c • m, by rw [smul_smul]⟩
    · rintro x y ⟨zx, rfl⟩ ⟨zy, rfl⟩
      exact ⟨zx + zy, by rw [smul_add]⟩
  · rintro ⟨z, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

lemma isPure_of_retraction {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hse : IsShortExact f g)
    (r : B →ₗ[R] A) (hr : r.comp f = LinearMap.id) :
    IsPure f g := by
  refine ⟨hse, fun N _ _ => ?_⟩
  rw [isShortExact_lTensor_iff_injective hse]
  have hcomp : (LinearMap.lTensor N r).comp (LinearMap.lTensor N f) = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id]
  intro x y hxy
  have := congrArg (LinearMap.lTensor N r) hxy
  simpa [LinearMap.comp_apply] using
    (by
      have hx : LinearMap.lTensor N r (LinearMap.lTensor N f x) = x :=
        DFunLike.congr_fun hcomp x
      have hy : LinearMap.lTensor N r (LinearMap.lTensor N f y) = y :=
        DFunLike.congr_fun hcomp y
      rw [hx, hy] at this
      exact this)

lemma isFlatMod_of_flat {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Flat R M] :
    IsFlatMod R M := by
  intro K L _ _ _ _ f g hse
  refine ⟨hse, fun N _ _ => ?_⟩
  rw [isShortExact_lTensor_iff_injective hse]
  exact LinearMap.lTensor_injective_of_exact_of_flat g hse.2.1 f hse.1
    (LinearMap.exact_iff.mpr hse.2.2.symm) N

lemma isShortExact_ker_subtype {R : Type} [CommRing R] {B C : Type}
    [AddCommGroup B] [AddCommGroup C] [Module R B] [Module R C]
    (g : B →ₗ[R] C) (hg : Function.Surjective g) :
    IsShortExact (LinearMap.ker g).subtype g :=
  ⟨Submodule.injective_subtype _, hg, Submodule.range_subtype _⟩

lemma isSPure_ker_subtype {R : Type} [CommRing R] {B C : Type}
    [AddCommGroup B] [AddCommGroup C] [Module R B] [Module R C]
    (hC : IsSFlatMod R C) (g : B →ₗ[R] C) (hg : Function.Surjective g) :
    IsSPure (LinearMap.ker g).subtype g :=
  hC (LinearMap.ker g) B (LinearMap.ker g).subtype g (isShortExact_ker_subtype g hg)

lemma isPure_ker_subtype {R : Type} [CommRing R] {B C : Type}
    [AddCommGroup B] [AddCommGroup C] [Module R B] [Module R C]
    (hC : IsFlatMod R C) (g : B →ₗ[R] C) (hg : Function.Surjective g) :
    IsPure (LinearMap.ker g).subtype g :=
  hC (LinearMap.ker g) B (LinearMap.ker g).subtype g (isShortExact_ker_subtype g hg)

lemma isFlatMod_of_free_equiv {R : Type} [CommRing R]
    {M ι : Type} [AddCommGroup M] [Module R M] (e : (ι →₀ R) ≃ₗ[R] M) :
    IsFlatMod R M := by
  intro K L _ _ _ _ f g hse
  choose sec hsec using fun i : ι => hse.2.1 (e (Finsupp.single i 1))
  let s : M →ₗ[R] L := (Finsupp.linearCombination R sec).comp e.symm.toLinearMap
  have hgs : ∀ m : M, g (s m) = m := by
    intro m
    obtain ⟨v, rfl⟩ := e.surjective m
    change g (Finsupp.linearCombination R sec (e.symm (e v))) = e v
    rw [LinearEquiv.symm_apply_apply]
    refine Finsupp.induction_linear v ?_ ?_ ?_
    · simp
    · intro a b ha hb
      simp [map_add, ha, hb]
    · intro i c
      simp [Finsupp.linearCombination_single, hsec]
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  let eK : K ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hse.1
  let p : L →ₗ[R] LinearMap.range f :=
    { toFun := fun l => ⟨l - s (g l), by
        rw [hse.2.2, LinearMap.mem_ker, map_sub, hgs, sub_self]⟩
      map_add' := fun x y => by ext; simp [map_add]; abel
      map_smul' := fun c x => by ext; simp [map_smul, smul_sub] }
  let r : L →ₗ[R] K := eK.symm.toLinearMap.comp p
  have hrf : r.comp f = LinearMap.id := by
    ext k
    have hgk : g (f k) = 0 := by
      have : f k ∈ LinearMap.ker g := hse.2.2 ▸ LinearMap.mem_range_self f k
      exact LinearMap.mem_ker.mp this
    change eK.symm (p (f k)) = k
    apply eK.injective
    rw [LinearEquiv.apply_symm_apply]
    ext
    simp [p, eK, hgk]
  exact isPure_of_retraction hse r hrf

end GeneralHelpers

section Part1

lemma part1 : ∀ (R : Type) [CommRing R], EverySPureIsPure R → EverySFlatIsFlat R :=
  fun R _ hR M _ _ hM K L _ _ _ _ f g hse => hR K L M f g (hM K L f g hse)

end Part1

section Part2

lemma everySFlatIsFlat_int : EverySFlatIsFlat ℤ := by
  intro M _ instM hM
  obtain rfl : instM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have hprime : ∀ p : ℕ, p.Prime → ∀ m : M, (p : ℤ) • m = 0 → m = 0 := by
    intro p hp m hm
    let L := M →₀ ℤ
    let g : L →ₗ[ℤ] M := Finsupp.linearCombination ℤ id
    have hg : Function.Surjective g := fun x =>
      ⟨Finsupp.single x 1, by rw [show g = Finsupp.linearCombination ℤ id from rfl,
        Finsupp.linearCombination_single]; exact one_zsmul x⟩
    let K := LinearMap.ker g
    have hsp := isSPure_ker_subtype hM g hg
    let I : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
    have hI : I.IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    let x : L := Finsupp.single m 1
    have hgx : g x = m := by
      rw [show g = Finsupp.linearCombination ℤ id from rfl,
        Finsupp.linearCombination_single]; exact one_zsmul m
    have hpx_ker : (p : ℤ) • x ∈ K := by
      rw [LinearMap.mem_ker, g.map_smul, hgx]
      exact hm
    let k : K := ⟨(p : ℤ) • x, hpx_ker⟩
    have hfk : K.subtype k ∈ (I • ⊤ : Submodule ℤ L) := by
      rw [mem_span_singleton_smul_top_iff]
      exact ⟨x, rfl⟩
    have hk := (isSPure_iff.mp hsp).2 I hI k hfk
    have hk_ex : ∃ k' : K, (p : ℤ) • k' = k := by
      refine Submodule.smul_induction_on hk ?_ ?_
      · intro s hs z _
        rw [Ideal.mem_span_singleton] at hs
        rcases hs with ⟨c, rfl⟩
        exact ⟨c • z, by rw [smul_smul]⟩
      · rintro y1 y2 ⟨z1, rfl⟩ ⟨z2, rfl⟩
        exact ⟨z1 + z2, by rw [smul_add]⟩
    rcases hk_ex with ⟨k', hk'⟩
    have hval : (p : ℤ) • (k' : L) = (p : ℤ) • x := congrArg Subtype.val hk'
    have hkx : (k' : L) = x := by
      ext y
      have h1 : ((p : ℤ) • (k' : L)) y = ((p : ℤ) • x) y := congrArg (fun v : L => v y) hval
      rw [Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul] at h1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) h1
    have hxK : x ∈ K := hkx ▸ k'.2
    rw [← hgx]
    exact LinearMap.mem_ker.mp hxK
  have hnat : ∀ n : ℕ, n ≠ 0 → ∀ m : M, (n : ℤ) • m = 0 → m = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn0 m hm
      by_cases hn1 : n = 1
      · subst hn1; simpa using hm
      · have hp : n.minFac.Prime := Nat.minFac_prime hn1
        obtain ⟨q, hq⟩ := Nat.minFac_dvd n
        have hq0 : q ≠ 0 := by
          intro h0; subst h0; simp at hq; exact hn0 hq
        have hqlt : q < n := by
          have hp2 : 1 < n.minFac := hp.one_lt
          calc q = 1 * q := (one_mul q).symm
            _ < n.minFac * q := Nat.mul_lt_mul_of_pos_right hp2 (Nat.pos_of_ne_zero hq0)
            _ = n := hq.symm
        have hpm : (n.minFac : ℤ) • ((q : ℤ) • m) = 0 := by
          rw [smul_smul, ← Nat.cast_mul, ← hq]
          exact hm
        have hqm : (q : ℤ) • m = 0 := hprime n.minFac hp _ hpm
        exact ih q hqlt hq0 m hqm
  have htf : Module.IsTorsionFree ℤ M := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r m hrm
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have habs0 : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
      have hnatm : (r.natAbs : ℤ) • m = 0 := by
        rcases Int.natAbs_eq r with h1 | h1
        · rw [← h1]; exact hrm
        · have : (r.natAbs : ℤ) = -r := by omega
          rw [this, neg_smul, hrm, neg_zero]
      exact hnat r.natAbs habs0 m hnatm
  haveI : Module.IsTorsionFree ℤ M := htf
  exact isFlatMod_of_flat M

lemma not_everySPureIsPure_int : ¬ EverySPureIsPure ℤ := by
  intro hZ
  let f : ℤ →ₗ[ℤ] ℤ × ZMod 2 :=
    { toFun := fun n => (2 * n, (n : ZMod 2))
      map_add' := fun x y => by ext <;> simp [mul_add]
      map_smul' := fun r x => by ext <;> simp [mul_assoc, mul_left_comm] }
  let C := (ℤ × ZMod 2) ⧸ LinearMap.range f
  let g : (ℤ × ZMod 2) →ₗ[ℤ] C := (LinearMap.range f).mkQ
  have hse : IsShortExact f g := by
    refine ⟨?_, Submodule.mkQ_surjective _, (Submodule.ker_mkQ _).symm⟩
    intro x y hxy
    have h1 : 2 * x = 2 * y := congrArg Prod.fst hxy
    omega
  have hsp : IsSPure f g := by
    rw [isSPure_iff]
    refine ⟨hse, fun I hI a hfa => ?_⟩
    let d : ℤ := Submodule.IsPrincipal.generator I
    have hId : I = Ideal.span ({d} : Set ℤ) := (Submodule.IsPrincipal.span_singleton_generator I).symm
    rw [hId, mem_span_singleton_smul_top_iff] at hfa ⊢
    rcases hfa with ⟨⟨b1, b2⟩, hb⟩
    have h1 : d * b1 = 2 * a := congrArg Prod.fst hb
    have h2 : (d : ZMod 2) * b2 = (a : ZMod 2) := by
      simpa [f, zsmul_eq_mul] using congrArg Prod.snd hb
    by_cases h2I : (2 : ℤ) ∈ I
    · have hdvd2 : d ∣ 2 := by
        rw [hId, Ideal.mem_span_singleton] at h2I
        exact h2I
      have hd_not_unit : ¬ IsUnit d := by
        intro hu
        apply hI.ne_top
        rw [hId, Ideal.span_singleton_eq_top]
        exact hu
      have hd2 : d = 2 ∨ d = -2 := by
        have hdabs : d.natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr hdvd2
        rcases (Nat.dvd_prime Nat.prime_two).mp hdabs with h1 | h2
        · exact absurd (Int.isUnit_iff_natAbs_eq.mpr h1) hd_not_unit
        · rcases Int.natAbs_eq d with h | h <;> omega
      have hd0 : (d : ZMod 2) = 0 := by
        rcases hd2 with h | h <;> rw [h] <;> decide
      rw [hd0, zero_mul] at h2
      have ha2 : (2 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h2.symm
      rcases ha2 with ⟨q, rfl⟩
      rcases hd2 with h | h
      · exact ⟨q, by rw [h]; simp⟩
      · exact ⟨-q, by rw [h]; simp⟩
    · have h2aI : 2 * a ∈ I := by
        rw [← h1, hId, Ideal.mem_span_singleton]
        exact ⟨b1, rfl⟩
      have haI : a ∈ I := (hI.isPrime.mem_or_mem h2aI).resolve_left h2I
      rw [hId, Ideal.mem_span_singleton] at haI
      rcases haI with ⟨q, rfl⟩
      exact ⟨q, by simp⟩
  have hpure : IsPure f g := hZ ℤ (ℤ × ZMod 2) C f g hsp
  have h4 := isPure_imp_quotient_cond hpure (Ideal.span ({(4 : ℤ)} : Set ℤ)) 2
  have hf2 : f 2 ∈ (Ideal.span ({(4 : ℤ)} : Set ℤ) • ⊤ : Submodule ℤ (ℤ × ZMod 2)) := by
    rw [mem_span_singleton_smul_top_iff]
    refine ⟨(1, 0), ?_⟩
    ext
    · norm_num [f]
    · simp [f]
      decide
  have h24 := h4 hf2
  rw [mem_span_singleton_smul_top_iff] at h24
  rcases h24 with ⟨z, hz⟩
  simp at hz
  omega

end Part2

section Part3

lemma isSPure_local_iff {R : Type} [CommRing R] [IsLocalRing R]
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} :
    IsSPure f g ↔
      IsShortExact f g ∧
      ∀ a : A, f a ∈ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R B) →
        a ∈ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R A) := by
  rw [isSPure_iff]
  constructor
  · rintro ⟨hse, h⟩
    exact ⟨hse, h (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R)⟩
  · rintro ⟨hse, h⟩
    refine ⟨hse, fun I hI => ?_⟩
    rw [IsLocalRing.eq_maximalIdeal hI]
    exact h

lemma local_everySPureIsPure_sq_zero {R : Type} [CommRing R] [IsLocalRing R]
    (hR : EverySPureIsPure R) :
    ∀ a ∈ IsLocalRing.maximalIdeal R, ∀ b ∈ IsLocalRing.maximalIdeal R, a * b = 0 := by
  set m := IsLocalRing.maximalIdeal R
  intro a ha b hb
  by_contra hab
  let B := R × (R ⧸ m)
  let v : B := (a, 1)
  let A : Submodule R B := Submodule.span R {v}
  let f : A →ₗ[R] B := A.subtype
  let g : B →ₗ[R] B ⧸ A := A.mkQ
  have hse : IsShortExact f g :=
    ⟨Subtype.val_injective, Submodule.mkQ_surjective A,
      (Submodule.range_subtype A).trans (Submodule.ker_mkQ A).symm⟩
  have hsp : IsSPure f g := by
    rw [isSPure_local_iff]
    refine ⟨hse, fun y hy => ?_⟩
    have hyA : (y : B) ∈ A := y.2
    rw [Submodule.mem_span_singleton] at hyA
    rcases hyA with ⟨r, hr⟩
    have hsnd : (y : B).2 = 0 := by
      have hmem : (LinearMap.snd R R (R ⧸ m)) (y : B) ∈
          Submodule.map (LinearMap.snd R R (R ⧸ m)) (m • ⊤ : Submodule R B) :=
        Submodule.mem_map_of_mem hy
      rw [Submodule.map_smul''] at hmem
      exact Submodule.smul_induction_on (p := fun q => q = 0) hmem
        (fun s hs q _ => by
          obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk m (s * t) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact m.mul_mem_right t hs)
        (fun _ _ hx1 hx2 => by rw [hx1, hx2, add_zero])
    have hrm : r ∈ m := by
      have h2 : r • (1 : R ⧸ m) = 0 := (congrArg Prod.snd hr).trans hsnd
      change Ideal.Quotient.mk m (r * 1) = 0 at h2
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h2
      exact h2
    have hy_eq : y = r • ⟨v, Submodule.subset_span rfl⟩ := Subtype.ext hr.symm
    rw [hy_eq]
    exact Submodule.smul_mem_smul hrm Submodule.mem_top
  have hpure : IsPure f g := hR A B (B ⧸ A) f g hsp
  let y : A := ⟨b • v, Submodule.smul_mem A b (Submodule.subset_span rfl)⟩
  have hfy : f y ∈ (Ideal.span ({a * b} : Set R) • ⊤ : Submodule R B) := by
    rw [mem_span_singleton_smul_top_iff]
    refine ⟨(1, 0), Prod.ext ?_ ?_⟩
    · change (a * b) * 1 = b * a
      ring
    · change (a * b) • (0 : R ⧸ m) = b • (1 : R ⧸ m)
      rw [smul_zero]
      change (0 : R ⧸ m) = Ideal.Quotient.mk m (b * 1)
      rw [mul_one, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact hb
  have hyJ := isPure_imp_quotient_cond hpure (Ideal.span ({a * b} : Set R)) y hfy
  rw [mem_span_singleton_smul_top_iff] at hyJ
  rcases hyJ with ⟨z, hz⟩
  have hzA : (z : B) ∈ A := z.2
  rw [Submodule.mem_span_singleton] at hzA
  rcases hzA with ⟨c, hc⟩
  have hfst : (a * b) * (c * a) = b * a := by
    have h1 := congrArg (fun w : A => (w : B).1) hz
    have h2 := congrArg Prod.fst hc
    change (a * b) * (z : B).1 = b * a at h1
    change c * a = (z : B).1 at h2
    rw [← h2] at h1
    exact h1
  have hmul : (1 - c * a) * (a * b) = 0 := by
    calc (1 - c * a) * (a * b) = b * a - (a * b) * (c * a) := by ring
      _ = 0 := by rw [hfst, sub_self]
  have hu : IsUnit (1 - c * a) := by
    by_contra hnu
    have hmem : 1 - c * a ∈ m := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have h1 : (1 : R) ∈ m := by
      have hca : c * a ∈ m := m.mul_mem_left c ha
      simpa using m.add_mem hmem hca
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  rcases hu with ⟨u, hu⟩
  rw [← hu] at hmul
  have : a * b = 0 := by
    have := congrArg (fun t : R => ((u⁻¹ : Rˣ) : R) * t) hmul
    simpa [← mul_assoc] using this
  exact hab this

lemma local_everySPureIsPure_imp {R : Type} [CommRing R] [IsLocalRing R]
    (hR : EverySPureIsPure R) :
    ∃ x : R, IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R) ∧ x ^ 2 = 0 := by
  set m := IsLocalRing.maximalIdeal R
  have hsq : ∀ a ∈ m, ∀ b ∈ m, a * b = 0 := local_everySPureIsPure_sq_zero hR
  by_cases hm : m = ⊥
  · exact ⟨0, by simp [hm], by simp⟩
  · have hne : ∃ x ∈ m, x ≠ 0 := by
      by_contra h
      push Not at h
      apply hm
      ext r
      exact ⟨fun hr => by simp [h r hr], fun hr => by rw [Ideal.mem_bot.mp hr]; exact m.zero_mem⟩
    rcases hne with ⟨x, hxm, hx0⟩
    refine ⟨x, ?_, by simpa [sq] using hsq x hxm x hxm⟩
    apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem m).mpr hxm)
    intro y hym
    by_contra hyx
    have hy0 : y ≠ 0 := fun h0 => hyx (by simp [h0])
    let K0 : Submodule R (R × R) := Submodule.span R {(x, -y)}
    let B := (R × R) ⧸ K0
    let e1 : B := Submodule.Quotient.mk (1, 0)
    let e2 : B := Submodule.Quotient.mk (0, 1)
    let A : Submodule R B := Submodule.span R {e1}
    let f : A →ₗ[R] B := A.subtype
    let g : B →ₗ[R] B ⧸ A := A.mkQ
    have hse : IsShortExact f g :=
      ⟨Subtype.val_injective, Submodule.mkQ_surjective A,
        (Submodule.range_subtype A).trans (Submodule.ker_mkQ A).symm⟩
    have hsp : IsSPure f g := by
      rw [isSPure_local_iff]
      refine ⟨hse, fun z hz => ?_⟩
      have hzA : (z : B) ∈ A := z.2
      rw [Submodule.mem_span_singleton] at hzA
      rcases hzA with ⟨r, hr⟩
      have hmap_top : (m • ⊤ : Submodule R B) = Submodule.map K0.mkQ (m • ⊤ : Submodule R (R × R)) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective K0)]
      rw [hmap_top] at hz
      rcases hz with ⟨p, hp, hpz⟩
      have hdiff : (r, 0) - p ∈ K0 := by
        rw [← Submodule.Quotient.eq]
        have : Submodule.Quotient.mk (r, 0) = (z : B) := by
          rw [← hr]
          have hr0 : ((r, 0) : R × R) = r • ((1 : R), (0 : R)) := by ext <;> simp
          rw [hr0]
          exact Submodule.Quotient.mk_smul K0 r ((1 : R), (0 : R))
        rw [this]
        exact hpz.symm
      rw [Submodule.mem_span_singleton] at hdiff
      rcases hdiff with ⟨c, hc⟩
      have hp1 : p.1 ∈ m := by
        have hmem : (LinearMap.fst R R R) p ∈
            Submodule.map (LinearMap.fst R R R) (m • ⊤ : Submodule R (R × R)) :=
          Submodule.mem_map_of_mem hp
        rw [Submodule.map_smul''] at hmem
        exact Submodule.smul_induction_on (p := fun t => t ∈ m) hmem
          (fun s hs t _ => m.mul_mem_right t hs)
          (fun _ _ hu1 hu2 => m.add_mem hu1 hu2)
      have hr1 : r - p.1 = c * x := by
        have := congrArg Prod.fst hc
        simpa using this.symm
      have hrm : r ∈ m := by
        have : r = p.1 + c * x := by
          calc r = p.1 + (r - p.1) := by ring
            _ = p.1 + c * x := by rw [hr1]
        rw [this]
        exact m.add_mem hp1 (m.mul_mem_left c hxm)
      have hz_eq : z = r • ⟨e1, Submodule.subset_span rfl⟩ := by
        ext
        exact hr.symm
      rw [hz_eq]
      exact Submodule.smul_mem_smul hrm Submodule.mem_top
    have hpure : IsPure f g := hR A B (B ⧸ A) f g hsp
    let z : A := ⟨x • e1, Submodule.smul_mem A x (Submodule.subset_span rfl)⟩
    have hfz : f z ∈ (Ideal.span ({y} : Set R) • ⊤ : Submodule R B) := by
      rw [mem_span_singleton_smul_top_iff]
      refine ⟨e2, ?_⟩
      change y • (Submodule.Quotient.mk ((0 : R), (1 : R)) : B) =
        x • (Submodule.Quotient.mk ((1 : R), (0 : R)) : B)
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
      have hsub : x • ((1 : R), (0 : R)) - y • ((0 : R), (1 : R)) = (x, -y) := by
        ext <;> simp
      rw [hsub]
      exact Submodule.subset_span rfl
    have hzJ := isPure_imp_quotient_cond hpure (Ideal.span ({y} : Set R)) z hfz
    rw [mem_span_singleton_smul_top_iff] at hzJ
    rcases hzJ with ⟨w, hw⟩
    have hwA : (w : B) ∈ A := w.2
    rw [Submodule.mem_span_singleton] at hwA
    rcases hwA with ⟨r, hr⟩
    have hrel : (x - y * r, 0) ∈ K0 := by
      have hwB : y • (r • e1) = x • e1 := by
        have := congrArg Subtype.val hw
        simpa [z, hr] using this
      rw [← Submodule.Quotient.mk_eq_zero]
      have h1 : (Submodule.Quotient.mk (x - y * r, 0) : B) = x • e1 - y • (r • e1) := by
        rw [smul_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_sub]
        congr 1
        ext <;> simp
      rw [h1, hwB, sub_self]
    rw [Submodule.mem_span_singleton] at hrel
    rcases hrel with ⟨c, hc⟩
    have hc1 : c * x = x - y * r := by
      have := congrArg Prod.fst hc
      simpa using this
    have hc2 : -(c * y) = 0 := by
      have := congrArg Prod.snd hc
      simpa using this
    have hcy : c * y = 0 := neg_eq_zero.mp hc2
    have hcm : c ∈ m := by
      by_contra hnc
      have hu : IsUnit c := not_not.mp (by rwa [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal])
      rcases hu with ⟨u, rfl⟩
      have : y = 0 := by
        have := congrArg (fun t : R => ((u⁻¹ : Rˣ) : R) * t) hcy
        simpa [← mul_assoc] using this
      exact hy0 this
    have hcx : c * x = 0 := hsq c hcm x hxm
    have hxyr : x = y * r := by
      rw [hcx] at hc1
      exact (sub_eq_zero.mp hc1.symm)
    have hrm : r ∉ m := by
      intro hrm'
      have : y * r = 0 := hsq y hym r hrm'
      rw [this] at hxyr
      exact hx0 hxyr
    have hur : IsUnit r := not_not.mp (by rwa [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal])
    rcases hur with ⟨u, rfl⟩
    have hy_span : y ∈ Ideal.span ({x} : Set R) := by
      rw [Ideal.mem_span_singleton]
      refine ⟨(u⁻¹ : Rˣ), ?_⟩
      calc y = y * ((u : R) * (u⁻¹ : Rˣ)) := by simp
        _ = (y * (u : R)) * (u⁻¹ : Rˣ) := by ring
        _ = x * (u⁻¹ : Rˣ) := by rw [← hxyr]
    exact hyx hy_span

/-- Put an `(R ⧸ I)`-module structure on an `R`-module annihilated by `I`. -/
def quotientModuleOfAnnihilated {R : Type} [CommRing R] (I : Ideal R)
    (N : Type) [AddCommGroup N] [Module R N] (hann : ∀ r ∈ I, ∀ n : N, r • n = 0) :
    Module (R ⧸ I) N :=
  Module.compHom N
    (Ideal.Quotient.lift I
      { toFun := fun r => LinearMap.lsmul R N r
        map_one' := by ext n; simp
        map_mul' := fun a b => by
          ext n
          change (a * b) • n = a • (b • n)
          rw [mul_smul]
        map_zero' := by ext n; simp
        map_add' := fun a b => by ext n; simp }
      (fun r hr => by ext n; exact hann r hr n))

lemma quotientModuleOfAnnihilated_smul {R : Type} [CommRing R] (I : Ideal R)
    (N : Type) [AddCommGroup N] [Module R N] (hann : ∀ r ∈ I, ∀ n : N, r • n = 0)
    (r : R) (n : N) :
    @HSMul.hSMul (R ⧸ I) N N
      (@instHSMul (R ⧸ I) N (quotientModuleOfAnnihilated I N hann).toSMul)
      (Ideal.Quotient.mk I r) n = r • n := rfl

lemma local_sq_zero_principal_imp {R : Type} [CommRing R] [IsLocalRing R]
    (x : R) (hm : IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R)) (hx2 : x ^ 2 = 0) :
    EverySPureIsPure R := by
  intro A B C _ _ _ _ _ _ f g hsp
  have hse : IsShortExact f g := hsp.1
  have hcond := (isSPure_local_iff.mp hsp).2
  set m := IsLocalRing.maximalIdeal R
  let A0 : Submodule R B := LinearMap.range f
  have hA0_pure : ∀ b ∈ A0, (∃ b' : B, x • b' = b) → ∃ a ∈ A0, x • a = b := by
    rintro b ⟨a, rfl⟩ ⟨b', hb'⟩
    have hfa : f a ∈ (m • ⊤ : Submodule R B) := by
      rw [hm, mem_span_singleton_smul_top_iff]
      exact ⟨b', hb'⟩
    have ha : a ∈ (m • ⊤ : Submodule R A) := hcond a hfa
    rw [hm, mem_span_singleton_smul_top_iff] at ha
    rcases ha with ⟨a', ha'⟩
    exact ⟨f a', LinearMap.mem_range_self f a', by rw [← map_smul, ha']⟩
  have hx2' : x * x = 0 := by simpa [sq] using hx2
  let lmulx : B →ₗ[R] B := LinearMap.lsmul R B x
  let Bx : Submodule R B := LinearMap.ker lmulx
  have hBx_ann : ∀ r ∈ m, ∀ b : Bx, r • b = 0 := by
    intro r hr b
    rw [hm, Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    ext
    change (x * c) • (b : B) = 0
    rw [mul_comm, mul_smul]
    have hb : x • (b : B) = 0 := LinearMap.mem_ker.mp b.2
    rw [hb, smul_zero]
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let modBx : Module (R ⧸ m) Bx := quotientModuleOfAnnihilated m Bx hBx_ann
  have hmodBx_smul : ∀ (r : R) (y : Bx), (((Ideal.Quotient.mk m r) • y : Bx) : B) = r • (y : B) :=
    fun r y => congrArg Subtype.val (quotientModuleOfAnnihilated_smul m Bx hBx_ann r y)
  -- Helper to lift an R-submodule S ≤ Bx to an (R ⧸ m)-submodule of Bx
  let toKSub (S : Submodule R B) (hS : S ≤ Bx) : Submodule (R ⧸ m) Bx :=
    { carrier := {b : Bx | (b : B) ∈ S}
      add_mem' := fun ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      smul_mem' := fun q b hb => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change (((Ideal.Quotient.mk m r) • b : Bx) : B) ∈ S
        rw [hmodBx_smul]
        exact S.smul_mem r hb }
  let xB_R : Submodule R B := LinearMap.range lmulx
  let xA0_R : Submodule R B := Submodule.map lmulx A0
  let Ax_R : Submodule R B := A0 ⊓ Bx
  have hxB_le : xB_R ≤ Bx := by
    rintro _ ⟨b, rfl⟩
    change x • (x • b) = 0
    rw [smul_smul, hx2', zero_smul]
  have hxA0_le : xA0_R ≤ Bx := by
    rintro _ ⟨a, _, rfl⟩
    exact hxB_le ⟨a, rfl⟩
  have hAx_le : Ax_R ≤ Bx := inf_le_right
  let xB_k : Submodule (R ⧸ m) Bx := toKSub xB_R hxB_le
  let xA0_k : Submodule (R ⧸ m) Bx := toKSub xA0_R hxA0_le
  let Ax_k : Submodule (R ⧸ m) Bx := toKSub Ax_R hAx_le
  have hxA0_le_Ax : xA0_k ≤ Ax_k := by
    rintro b ⟨a, ha, hab⟩
    exact ⟨by rw [← hab]; exact A0.smul_mem x ha, b.2⟩
  have hxA0_le_xB : xA0_k ≤ xB_k := by
    rintro b ⟨a, _, hab⟩
    exact ⟨a, hab⟩
  -- Complement U_k of xA0_k inside Ax_k
  obtain ⟨U0, hU0⟩ := Submodule.exists_isCompl (xA0_k.comap Ax_k.subtype)
  let U_k : Submodule (R ⧸ m) Bx := U0.map Ax_k.subtype
  have hU_le_Ax : U_k ≤ Ax_k := Submodule.map_subtype_le Ax_k U0
  have hU_sup : xA0_k ⊔ U_k = Ax_k := by
    apply le_antisymm (sup_le hxA0_le_Ax hU_le_Ax)
    intro b hb
    have h1 : (⟨b, hb⟩ : Ax_k) ∈ (xA0_k.comap Ax_k.subtype) ⊔ U0 := by
      rw [hU0.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at h1
    rcases h1 with ⟨u1, hu1, u2, hu2, hsum⟩
    rw [Submodule.mem_sup]
    exact ⟨u1.1, hu1, u2.1, ⟨u2, hu2, rfl⟩, congrArg Subtype.val hsum⟩
  have hU_inf : xA0_k ⊓ U_k = ⊥ := by
    rw [eq_bot_iff]
    rintro b ⟨hb1, ⟨u, hu, rfl⟩⟩
    have hmem : u ∈ (xA0_k.comap Ax_k.subtype) ⊓ U0 := ⟨hb1, hu⟩
    rw [hU0.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]
  -- Complement V_k of (xB_k ⊔ U_k) inside Bx
  obtain ⟨V_k, hV_k⟩ := Submodule.exists_isCompl (xB_k ⊔ U_k)
  -- Complement Y_k of xA0_k inside xB_k
  obtain ⟨Y0, hY0⟩ := Submodule.exists_isCompl (xA0_k.comap xB_k.subtype)
  let Y_k : Submodule (R ⧸ m) Bx := Y0.map xB_k.subtype
  have hY_le_xB : Y_k ≤ xB_k := Submodule.map_subtype_le xB_k Y0
  have hY_sup : xA0_k ⊔ Y_k = xB_k := by
    apply le_antisymm (sup_le hxA0_le_xB hY_le_xB)
    intro b hb
    have h1 : (⟨b, hb⟩ : xB_k) ∈ (xA0_k.comap xB_k.subtype) ⊔ Y0 := by
      rw [hY0.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at h1
    rcases h1 with ⟨u1, hu1, u2, hu2, hsum⟩
    rw [Submodule.mem_sup]
    exact ⟨u1.1, hu1, u2.1, ⟨u2, hu2, rfl⟩, congrArg Subtype.val hsum⟩
  have hY_inf : xA0_k ⊓ Y_k = ⊥ := by
    rw [eq_bot_iff]
    rintro b ⟨hb1, ⟨u, hu, rfl⟩⟩
    have hmem : u ∈ (xA0_k.comap xB_k.subtype) ⊓ Y0 := ⟨hb1, hu⟩
    rw [hY0.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]
  -- Pick a k-basis of Y_k and lift each basis vector along lmulx
  let β := Module.Basis.ofVectorSpace (R ⧸ m) Y_k
  let ι := Module.Basis.ofVectorSpaceIndex (R ⧸ m) Y_k
  have hY_lift : ∀ i : ι, ∃ b : B, x • b = ((β i : Y_k) : Bx).1 := fun i => hY_le_xB (β i).2
  choose lift hlift using hY_lift
  -- Build R-submodule V_R and B' := span (range lift) ⊔ V_R
  let V_R : Submodule R B :=
    { carrier := {b : B | ∃ v : V_k, ((v : Bx) : B) = b}
      add_mem' := by rintro _ _ ⟨v1, rfl⟩ ⟨v2, rfl⟩; exact ⟨v1 + v2, rfl⟩
      zero_mem' := ⟨0, rfl⟩
      smul_mem' := by
        rintro r _ ⟨v, rfl⟩
        exact ⟨(Ideal.Quotient.mk m r) • v, hmodBx_smul r (v : Bx)⟩ }
  let B' : Submodule R B := Submodule.span R (Set.range lift) ⊔ V_R
  -- Prove IsCompl A0 B'
  have hcompl : IsCompl A0 B' := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · -- A0 ⊓ B' = ⊥
      rw [eq_bot_iff]
      rintro b ⟨hbA0, hbB'⟩
      rcases Submodule.mem_sup.mp hbB' with ⟨w, hw, v, hv, rfl⟩
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw
      rcases hw with ⟨c, rfl⟩
      rcases hv with ⟨v0, rfl⟩
      -- Apply x to both sides: x • (∑ c i • lift i + v0) ∈ xA0
      have hv0x : x • ((v0 : Bx) : B) = 0 := LinearMap.mem_ker.mp (v0 : Bx).2
      have hxb_eq : x • (Finsupp.sum c (fun i r => r • lift i) + ((v0 : Bx) : B)) =
          Finsupp.sum c (fun i r => r • ((β i : Y_k) : Bx).1) := by
        rw [smul_add, hv0x, add_zero, Finsupp.smul_sum]
        refine Finsupp.sum_congr fun i _ => ?_
        rw [smul_comm, hlift]
      -- View this element in Bx: it lies in xA0_k ⊓ Y_k = ⊥
      let sY : Y_k := Finsupp.sum c (fun i r => (Ideal.Quotient.mk m r) • β i)
      have hsY_val : ((sY : Bx) : B) = Finsupp.sum c (fun i r => r • ((β i : Y_k) : Bx).1) := by
        simp only [sY]
        refine Finsupp.induction_linear c ?_ ?_ ?_
        · simp
        · intro c1 c2 h1 h2
          rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]),
            Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])]
          change ((_ : Bx) : B) + ((_ : Bx) : B) = _
          rw [h1, h2]
        · intro i r
          simp only [Finsupp.sum_single_index, zero_smul, map_zero]
          exact hmodBx_smul r (β i : Bx)
      have hsY_in_xA0 : (sY : Bx) ∈ xA0_k := by
        change ((sY : Bx) : B) ∈ xA0_R
        rw [hsY_val, ← hxb_eq]
        exact ⟨_, hbA0, rfl⟩
      have hsY_zero : sY = 0 := by
        have hmem : (sY : Bx) ∈ xA0_k ⊓ Y_k := ⟨hsY_in_xA0, sY.2⟩
        rw [hY_inf] at hmem
        exact Subtype.ext hmem
      -- Since β is a k-basis of Y_k, every c i ∈ m
      have hcm : ∀ i, c i ∈ m := by
        intro i
        have hlin : Finsupp.linearCombination (R ⧸ m) β (c.mapRange (Ideal.Quotient.mk m) (map_zero _)) = 0 := by
          rw [Finsupp.linearCombination_apply]
          convert hsY_zero using 1
          rw [Finsupp.sum_mapRange_index (by simp)]
        have h0 : c.mapRange (Ideal.Quotient.mk m) (map_zero _) = 0 :=
          β.linearIndependent (by rw [hlin, map_zero])
        have hi := congrArg (fun f => f i) h0
        simpa [Ideal.Quotient.eq_zero_iff_mem] using hi
      -- Hence w = ∑ c i • lift i ∈ Y_k ≤ xB_k!
      have hw_in_Y : ∃ y0 : Y_k, ((y0 : Bx) : B) = Finsupp.sum c (fun i r => r • lift i) := by
        have hci : ∀ i, ∃ d : R, c i = d * x := fun i => by
          have h1 : c i ∈ Ideal.span ({x} : Set R) := hm ▸ hcm i
          rw [Ideal.mem_span_singleton] at h1
          rcases h1 with ⟨d, hd⟩
          exact ⟨d, hd.trans (mul_comm x d)⟩
        choose d hd using hci
        let y0 : Y_k := Finsupp.sum c (fun i _ => (Ideal.Quotient.mk m (d i)) • β i)
        refine ⟨y0, ?_⟩
        have hsum_eq : ((y0 : Bx) : B) = Finsupp.sum c (fun i _ => d i • ((β i : Y_k) : Bx).1) := by
          simp only [y0]
          rw [Finsupp.sum, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun i _ => hmodBx_smul (d i) (β i : Bx)
        rw [hsum_eq]
        refine Finsupp.sum_congr fun i _ => ?_
        rw [hd i, mul_smul, hlift]
      rcases hw_in_Y with ⟨y0, hy0⟩
      rw [← hy0] at hbA0 ⊢
      -- Now y0 + v0 ∈ A0 ⊓ Bx = Ax_k = xA0_k ⊔ U_k
      let bBx : Bx := (y0 : Bx) + (v0 : Bx)
      have hbAx : bBx ∈ Ax_k := ⟨hbA0, bBx.2⟩
      rw [← hU_sup, Submodule.mem_sup] at hbAx
      rcases hbAx with ⟨a1, ha1, u1, hu1, hsum⟩
      -- (a1 - y0) + u1 = v0, LHS ∈ xB_k ⊔ U_k, RHS ∈ V_k, so both 0!
      have hLHS : (a1 - (y0 : Bx)) + u1 ∈ xB_k ⊔ U_k :=
        Submodule.add_mem_sup (xB_k.sub_mem (hxA0_le_xB ha1) (hY_le_xB y0.2)) hu1
      have hEq : (a1 - (y0 : Bx)) + u1 = (v0 : Bx) := by
        have : a1 + u1 = (y0 : Bx) + (v0 : Bx) := hsum
        calc (a1 - (y0 : Bx)) + u1 = (a1 + u1) - (y0 : Bx) := by abel
          _ = ((y0 : Bx) + (v0 : Bx)) - (y0 : Bx) := by rw [this]
          _ = (v0 : Bx) := by abel
      have hv0_zero : (v0 : Bx) = 0 := by
        have hmem : (v0 : Bx) ∈ (xB_k ⊔ U_k) ⊓ V_k := ⟨hEq ▸ hLHS, v0.2⟩
        rw [hV_k.inf_eq_bot] at hmem
        exact hmem
      have h1 : a1 - (y0 : Bx) = -u1 := eq_neg_of_add_eq_zero_left (hEq.trans hv0_zero)
      -- u1 ∈ xB_k ⊓ U_k = (xB_k ⊓ Ax_k) ⊓ U_k = xA0_k ⊓ U_k = ⊥
      have hu1_xB : u1 ∈ xB_k := by
        have : -u1 ∈ xB_k := h1 ▸ xB_k.sub_mem (hxA0_le_xB ha1) (hY_le_xB y0.2)
        simpa using xB_k.neg_mem this
      have hu1_xA0 : u1 ∈ xA0_k := by
        change (u1 : B) ∈ xA0_R
        have hu1A : (u1 : B) ∈ A0 := (hU_le_Ax hu1).1
        exact hA0_pure (u1 : B) hu1A hu1_xB
      have hu1_zero : u1 = 0 := by
        have hmem : u1 ∈ xA0_k ⊓ U_k := ⟨hu1_xA0, hu1⟩
        rw [hU_inf] at hmem
        exact hmem
      have ha1_eq_y0 : a1 = (y0 : Bx) := sub_eq_zero.mp (by rw [h1, hu1_zero, neg_zero])
      have hy0_zero : (y0 : Bx) = 0 := by
        have hmem : (y0 : Bx) ∈ xA0_k ⊓ Y_k := ⟨ha1_eq_y0 ▸ ha1, y0.2⟩
        rw [hY_inf] at hmem
        exact hmem
      change ((y0 : Bx) : B) + ((v0 : Bx) : B) = 0
      rw [hy0_zero, hv0_zero]
      simp
    · -- A0 ⊔ B' = ⊤
      rw [eq_top_iff]
      intro b _
      have hxb : (⟨x • b, hxB_le ⟨b, rfl⟩⟩ : Bx) ∈ xB_k := ⟨b, rfl⟩
      rw [← hY_sup, Submodule.mem_sup] at hxb
      rcases hxb with ⟨xa, hxa, y, hy, hsum⟩
      rcases hxa with ⟨a, haA0, hxa_eq⟩
      -- Expand y in basis β of Y_k
      let yY : Y_k := ⟨y, hy⟩
      let coords := β.repr yY
      have hlift_c : ∀ i, ∃ r : R, Ideal.Quotient.mk m r = coords i := fun i =>
        Ideal.Quotient.mk_surjective (coords i)
      choose r hr using hlift_c
      let w : B := Finsupp.sum coords (fun i _ => r i • lift i)
      have hw_mem : w ∈ Submodule.span R (Set.range lift) := by
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hxw : x • w = (y : B) := by
        have h1 : x • w = Finsupp.sum coords (fun i _ => r i • ((β i : Y_k) : Bx).1) := by
          simp only [w, Finsupp.smul_sum]
          refine Finsupp.sum_congr fun i _ => ?_
          rw [smul_comm, hlift]
        rw [h1]
        have h2 : yY = Finsupp.sum coords (fun i q => q • β i) := by
          rw [← Finsupp.linearCombination_apply, β.linearCombination_repr]
        have h3 := congrArg (fun t : Y_k => ((t : Bx) : B)) h2
        rw [h3]
        simp only [Finsupp.sum]
        rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hr i]
        exact (hmodBx_smul (r i) (β i : Bx)).symm
      -- Now b - a - w ∈ Bx = (xB_k ⊔ U_k) ⊔ V_k = xA0_k ⊔ Y_k ⊔ U_k ⊔ V_k
      have hrem_ker : x • (b - a - w) = 0 := by
        rw [smul_sub, smul_sub, hxw]
        have hsumB := congrArg Subtype.val hsum
        change (xa : B) + (y : B) = x • b at hsumB
        change x • a = (xa : B) at hxa_eq
        rw [← hxa_eq] at hsumB
        rw [← hsumB]
        abel
      let rem : Bx := ⟨b - a - w, hrem_ker⟩
      have hrem_top : rem ∈ (xB_k ⊔ U_k) ⊔ V_k := by
        rw [hV_k.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hrem_top
      rcases hrem_top with ⟨z1, hz1, v1, hv1, hvsum⟩
      rw [Submodule.mem_sup] at hz1
      rcases hz1 with ⟨z2, hz2, u1, hu1, husum⟩
      rw [← hY_sup, Submodule.mem_sup] at hz2
      rcases hz2 with ⟨a2, ha2, y2, hy2, hysum⟩
      -- Each piece is in A0 or B':
      have ha2_A0 : (a2 : B) ∈ A0 := (hxA0_le_Ax ha2).1
      have hu1_A0 : (u1 : B) ∈ A0 := (hU_le_Ax hu1).1
      have hv1_B' : (v1 : B) ∈ B' := Submodule.mem_sup_right ⟨⟨v1, hv1⟩, rfl⟩
      have hy2_B' : (y2 : B) ∈ B' := by
        let y2Y : Y_k := ⟨y2, hy2⟩
        let c2 := β.repr y2Y
        choose r2 hr2 using fun i => Ideal.Quotient.mk_surjective (c2 i)
        have hy2_eq : (y2 : B) = Finsupp.sum c2 (fun i _ => (r2 i * x) • lift i) := by
          have h2 : y2Y = Finsupp.sum c2 (fun i q => q • β i) := by
            rw [← Finsupp.linearCombination_apply, β.linearCombination_repr]
          have h3 := congrArg (fun t : Y_k => ((t : Bx) : B)) h2
          rw [h3]
          simp only [Finsupp.sum]
          rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_smul, hlift, ← hr2 i]
          exact hmodBx_smul (r2 i) (β i : Bx)
        apply Submodule.mem_sup_left
        rw [hy2_eq]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hb_eq : b = (a + (a2 : B) + (u1 : B)) + (w + (y2 : B) + (v1 : B)) := by
        have hrem_eq : b - a - w = (a2 : B) + (y2 : B) + (u1 : B) + (v1 : B) := by
          have h1 := congrArg Subtype.val hvsum
          have h2 := congrArg Subtype.val husum
          have h3 := congrArg Subtype.val hysum
          change (z1 : B) + (v1 : B) = b - a - w at h1
          change (z2 : B) + (u1 : B) = (z1 : B) at h2
          change (a2 : B) + (y2 : B) = (z2 : B) at h3
          rw [← h1, ← h2, ← h3]
        calc b = (b - a - w) + a + w := by abel
          _ = ((a2 : B) + (y2 : B) + (u1 : B) + (v1 : B)) + a + w := by rw [hrem_eq]
          _ = (a + (a2 : B) + (u1 : B)) + (w + (y2 : B) + (v1 : B)) := by abel
      rw [hb_eq]
      exact Submodule.add_mem_sup (A0.add_mem (A0.add_mem haA0 ha2_A0) hu1_A0)
        (B'.add_mem (B'.add_mem (Submodule.mem_sup_left hw_mem) hy2_B') hv1_B')
  -- Retraction from IsCompl A0 B'
  let eA : A ≃ₗ[R] A0 := LinearEquiv.ofInjective f hse.1
  let r : B →ₗ[R] A := eA.symm.toLinearMap.comp (Submodule.projectionOnto A0 B' hcompl)
  have hrf : r.comp f = LinearMap.id := by
    ext a
    change eA.symm (Submodule.projectionOnto A0 B' hcompl (f a)) = a
    apply eA.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Submodule.projectionOnto_apply_left hcompl ⟨f a, LinearMap.mem_range_self f a⟩
  exact isPure_of_retraction hse r hrf

lemma part3 :
    ∀ (R : Type) [CommRing R] [IsLocalRing R],
      EverySPureIsPure R ↔
        ∃ x : R, IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R) ∧ x ^ 2 = 0 := by
  intro R _ _
  refine ⟨local_everySPureIsPure_imp, fun ⟨x, hm, hx2⟩ => local_sq_zero_principal_imp x hm hx2⟩

end Part3

section Part4

lemma part4 :
    ∀ (R : Type) [CommRing R] [IsLocalRing R],
      (∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n = ⊥) → EverySFlatIsFlat R := by
  intro R _ _ ⟨n, hmn⟩ M _ _ hM
  set m := IsLocalRing.maximalIdeal R
  let M0 := M ⧸ (m • ⊤ : Submodule R M)
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let β := Module.Basis.ofVectorSpace (R ⧸ m) M0
  let ι := Module.Basis.ofVectorSpaceIndex (R ⧸ m) M0
  choose lift hlift using fun i : ι => Submodule.Quotient.mk_surjective (m • ⊤ : Submodule R M) (β i)
  let F := ι →₀ R
  let g : F →ₗ[R] M := Finsupp.linearCombination R lift
  -- Show range g ⊔ (m • ⊤) = ⊤
  have hsup1 : (⊤ : Submodule R M) ≤ LinearMap.range g ⊔ (m • ⊤ : Submodule R M) := by
    intro x _
    let coords := β.repr (Submodule.Quotient.mk x)
    choose r hr using fun i => Ideal.Quotient.mk_surjective (coords i)
    let v : F := ∑ i ∈ coords.support, Finsupp.single i (r i)
    have hdiff : x - g v ∈ (m • ⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      have hrepr : (Submodule.Quotient.mk x : M0) = ∑ i ∈ coords.support, coords i • β i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (β.linearCombination_repr (Submodule.Quotient.mk x : M0)).symm
      rw [hrepr]
      have hgv : g v = ∑ i ∈ coords.support, r i • lift i := by
        rw [show v = ∑ i ∈ coords.support, Finsupp.single i (r i) from rfl, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Finsupp.linearCombination_single R (r i) i
      rw [hgv]
      change ∑ i ∈ coords.support, coords i • β i =
        (m • ⊤ : Submodule R M).mkQ (∑ i ∈ coords.support, r i • lift i)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change coords i • β i = Submodule.Quotient.mk (r i • lift i)
      rw [Submodule.Quotient.mk_smul, hlift i, ← hr i]
      exact IsScalarTower.algebraMap_smul (R ⧸ m) (r i) (β i)
    have hx_eq : x = g v + (x - g v) := by abel
    rw [hx_eq]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self g v) hdiff
  -- Induction: ⊤ ≤ range g ⊔ ((m ^ j) • ⊤)
  have hsupj : ∀ j : ℕ, (⊤ : Submodule R M) ≤ LinearMap.range g ⊔ ((m ^ j) • ⊤ : Submodule R M) := by
    intro j
    induction j with
    | zero =>
      simp [pow_zero]
    | succ j ih =>
      have h1 : (m • ⊤ : Submodule R M) ≤ LinearMap.range g ⊔ ((m ^ (j + 1)) • ⊤ : Submodule R M) := by
        calc (m • ⊤ : Submodule R M)
            ≤ m • (LinearMap.range g ⊔ ((m ^ j) • ⊤ : Submodule R M)) :=
              Submodule.smul_le.mpr fun r hr y hy => Submodule.smul_mem_smul hr (ih hy)
          _ = m • LinearMap.range g ⊔ m • ((m ^ j) • ⊤ : Submodule R M) := Submodule.smul_sup _ _ _
          _ ≤ LinearMap.range g ⊔ ((m ^ (j + 1)) • ⊤ : Submodule R M) := by
              apply sup_le_sup (Submodule.smul_le_right)
              rw [smul_smul, pow_succ']
      exact le_trans hsup1 (sup_le le_sup_left h1)
  have hg_surj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have h := hsupj n
    rw [hmn, Submodule.bot_smul, sup_bot_eq] at h
    exact h
  let K := LinearMap.ker g
  have hcond := (isSPure_local_iff.mp (isSPure_ker_subtype hM g hg_surj)).2
  -- Every z ∈ K has (z : F) ∈ m • ⊤
  have hK_le : (⊤ : Submodule R K) ≤ (m • ⊤ : Submodule R K) := by
    intro z _
    apply hcond z
    have hgz : g (z : F) = 0 := LinearMap.mem_ker.mp z.2
    have h0 : Finsupp.linearCombination (R ⧸ m) β ((z : F).mapRange (Ideal.Quotient.mk m) (map_zero _)) = 0 := by
      have hmk0 : (Submodule.Quotient.mk (g (z : F)) : M0) = 0 := by simp [hgz]
      rw [← hmk0]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      simp only [g, Finsupp.sum]
      change ∑ i ∈ (z : F).support, (Ideal.Quotient.mk m ((z : F) i)) • β i =
        (m • ⊤ : Submodule R M).mkQ (∑ i ∈ (z : F).support, (z : F) i • lift i)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (Ideal.Quotient.mk m ((z : F) i)) • β i = Submodule.Quotient.mk ((z : F) i • lift i)
      rw [Submodule.Quotient.mk_smul, hlift i]
      exact IsScalarTower.algebraMap_smul (R ⧸ m) ((z : F) i) (β i)
    have hcoeff : ∀ i, (z : F) i ∈ m := by
      intro i
      have hmap0 : (z : F).mapRange (Ideal.Quotient.mk m) (map_zero _) = 0 :=
        β.linearIndependent (by rw [h0, map_zero])
      have hi := congrArg (fun w => w i) hmap0
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hi
    have hz_eq : (z : F) = Finsupp.sum (z : F) (fun i r => r • Finsupp.single i (1 : R)) := by
      ext j
      simp
    rw [show K.subtype z = (z : F) from rfl, hz_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hcoeff i) Submodule.mem_top
  have hK_pow : ∀ j : ℕ, (⊤ : Submodule R K) ≤ ((m ^ j) • ⊤ : Submodule R K) := by
    intro j
    induction j with
    | zero => simp [pow_zero]
    | succ j ih =>
      calc (⊤ : Submodule R K) ≤ m • ⊤ := hK_le
        _ ≤ m • ((m ^ j) • ⊤) :=
          Submodule.smul_le.mpr fun r hr y hy => Submodule.smul_mem_smul hr (ih hy)
        _ = (m ^ (j + 1)) • ⊤ := by rw [smul_smul, pow_succ']
  have hK_bot : K = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hmem : (⟨v, hv⟩ : K) ∈ ((m ^ n) • ⊤ : Submodule R K) := hK_pow n trivial
    rw [hmn, Submodule.bot_smul] at hmem
    exact congrArg Subtype.val hmem
  have hg_inj : Function.Injective g := LinearMap.ker_eq_bot.mp hK_bot
  exact isFlatMod_of_free_equiv (LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩)

end Part4

section Part5

lemma part5 :
    ∀ (R : Type) [CommRing R] [IsDomain R],
      EverySFlatIsFlat R → ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p.IsMaximal := by
  intro R _ _ hR p hp hp0
  by_contra hp_not_max
  have : p.IsPrime := hp
  let M := FractionRing (R ⧸ p)
  let φ : R →+* M := (algebraMap (R ⧸ p) M).comp (Ideal.Quotient.mk p)
  have hsmul_def : ∀ (r : R) (x : M), r • x = φ r * x := by
    intro r x
    rw [← IsScalarTower.algebraMap_smul (R ⧸ p) r x, Algebra.smul_def]
    rfl
  have hφ_zero : ∀ r ∈ p, φ r = 0 := by
    intro r hr
    simp [φ, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  have hφ_ne_zero : ∀ r, r ∉ p → φ r ≠ 0 := by
    intro r hr h0
    have hmk : Ideal.Quotient.mk p r = 0 :=
      (IsFractionRing.injective (R ⧸ p) M) (by simpa [φ] using h0)
    exact hr (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
  -- Step 1: M is s-flat
  have hMsflat : IsSFlatMod R M := by
    intro K L _ _ _ _ f g hse
    rw [isSPure_iff]
    refine ⟨hse, fun m hm k hfk => ?_⟩
    by_cases hpm : p ≤ m
    · -- Case 2: p ⊊ m, pick a ∈ m \ p
      have hex : ∃ a ∈ m, a ∉ p := by
        by_contra h
        push Not at h
        exact hp_not_max (le_antisymm hpm h ▸ hm)
      rcases hex with ⟨a, ham, hap⟩
      have ha0 : φ a ≠ 0 := hφ_ne_zero a hap
      have hdecomp : ∀ y ∈ (m • ⊤ : Submodule R L),
          ∃ k' ∈ (m • ⊤ : Submodule R K), ∃ x : L, y = f k' + a • x := by
        intro y hy
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro r hr l _
          obtain ⟨l', hl'⟩ := hse.2.1 ((φ a)⁻¹ * g l)
          have hgal' : g (a • l') = g l := by
            rw [map_smul, hsmul_def, hl', ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
          have hdiff : l - a • l' ∈ LinearMap.range f := by
            rw [hse.2.2, LinearMap.mem_ker, map_sub, hgal', sub_self]
          rcases hdiff with ⟨k0, hk0⟩
          refine ⟨r • k0, Submodule.smul_mem_smul hr Submodule.mem_top, r • l', ?_⟩
          rw [map_smul, hk0, smul_sub, smul_comm r a l', sub_add_cancel]
        · rintro y1 y2 ⟨k1, hk1, x1, rfl⟩ ⟨k2, hk2, x2, rfl⟩
          exact ⟨k1 + k2, Submodule.add_mem _ hk1 hk2, x1 + x2, by rw [map_add, smul_add]; abel⟩
      obtain ⟨k', hk', x, hfx⟩ := hdecomp (f k) hfk
      have hgx : g x = 0 := by
        have h1 : φ a * g x = 0 := by
          rw [← hsmul_def, ← map_smul]
          have hax : a • x = f (k - k') := by
            rw [map_sub, hfx]
            abel
          rw [hax]
          exact LinearMap.mem_ker.mp (hse.2.2 ▸ LinearMap.mem_range_self f (k - k'))
        exact (mul_eq_zero.mp h1).resolve_left ha0
      have hx_range : x ∈ LinearMap.range f := hse.2.2.symm ▸ LinearMap.mem_ker.mpr hgx
      rcases hx_range with ⟨k'', hk''⟩
      have hk_eq : k = k' + a • k'' := by
        apply hse.1
        rw [map_add, map_smul, hk'', hfx]
      rw [hk_eq]
      exact Submodule.add_mem _ hk' (Submodule.smul_mem_smul ham Submodule.mem_top)
    · -- Case 1: p ⊈ m, pick a ∈ p \ m
      have hex : ∃ a ∈ p, a ∉ m := Set.not_subset.mp hpm
      rcases hex with ⟨a, hap, ham⟩
      have htop : m ⊔ Ideal.span ({a} : Set R) = ⊤ := by
        by_contra hne
        exact ham ((hm.eq_of_le hne le_sup_left) ▸ Submodule.mem_sup_right (Ideal.subset_span rfl))
      have h1mem : (1 : R) ∈ m ⊔ Ideal.span ({a} : Set R) := htop ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1mem
      rcases h1mem with ⟨u, hum, v, hv, huv⟩
      rw [Ideal.mem_span_singleton] at hv
      rcases hv with ⟨r, rfl⟩
      have hafk : a • f k ∈ Submodule.map f (m • ⊤ : Submodule R K) := by
        refine Submodule.smul_induction_on hfk ?_ ?_
        · intro s hs l _
          have hal_ker : a • l ∈ LinearMap.range f := by
            rw [hse.2.2, LinearMap.mem_ker, map_smul, hsmul_def, hφ_zero a hap, zero_mul]
          rcases hal_ker with ⟨k0, hk0⟩
          refine ⟨s • k0, Submodule.smul_mem_smul hs Submodule.mem_top, ?_⟩
          rw [map_smul, hk0, smul_comm]
        · intro y1 y2 hy1 hy2
          rw [smul_add]
          exact Submodule.add_mem _ hy1 hy2
      rcases hafk with ⟨k1, hk1, hk1eq⟩
      have hak : a • k = k1 := hse.1 (by rw [map_smul, hk1eq])
      have hk_eq : k = u • k + r • (a • k) := by
        calc k = (1 : R) • k := (one_smul R k).symm
          _ = (u + a * r) • k := by rw [← huv]
          _ = u • k + (r * a) • k := by rw [add_smul, mul_comm a r]
          _ = u • k + r • (a • k) := by rw [mul_smul]
      rw [hk_eq, hak]
      exact Submodule.add_mem _ (Submodule.smul_mem_smul hum Submodule.mem_top)
        (Submodule.smul_mem _ r hk1)
  -- Step 2: M is flat by hR, derive contradiction from p ≠ ⊥
  have hMflat : IsFlatMod R M := hR M hMsflat
  have hex0 : ∃ a ∈ p, a ≠ 0 := by
    by_contra h
    push Not at h
    apply hp0
    ext r
    exact ⟨fun hr => by simp [h r hr], fun hr => by rw [Ideal.mem_bot.mp hr]; exact p.zero_mem⟩
  rcases hex0 with ⟨a, hap, ha0⟩
  let L := M →₀ R
  let g : L →ₗ[R] M := Finsupp.linearCombination R id
  have hg : Function.Surjective g := fun x =>
    ⟨Finsupp.single x 1, by rw [show g = Finsupp.linearCombination R id from rfl,
      Finsupp.linearCombination_single, one_smul]; rfl⟩
  let K := LinearMap.ker g
  have hpure := isPure_ker_subtype hMflat g hg
  let x : L := Finsupp.single (1 : M) (1 : R)
  have hgx : g x = 1 := by
    rw [show g = Finsupp.linearCombination R id from rfl,
      Finsupp.linearCombination_single, one_smul]; rfl
  have hax_ker : a • x ∈ K := by
    simp [K, LinearMap.mem_ker, map_smul, hgx, hsmul_def, hφ_zero a hap]
  let k : K := ⟨a • x, hax_ker⟩
  have hfk : K.subtype k ∈ (Ideal.span ({a} : Set R) • ⊤ : Submodule R L) := by
    rw [mem_span_singleton_smul_top_iff]
    exact ⟨x, rfl⟩
  have hk := isPure_imp_quotient_cond hpure (Ideal.span ({a} : Set R)) k hfk
  have hk_ex : ∃ k' : K, a • k' = k := by
    refine Submodule.smul_induction_on hk ?_ ?_
    · intro s hs z _
      rw [Ideal.mem_span_singleton] at hs
      rcases hs with ⟨c, rfl⟩
      exact ⟨c • z, by rw [smul_smul]⟩
    · rintro y1 y2 ⟨z1, rfl⟩ ⟨z2, rfl⟩
      exact ⟨z1 + z2, by rw [smul_add]⟩
  rcases hk_ex with ⟨k', hk'⟩
  have hval : a • (k' : L) = a • x := congrArg Subtype.val hk'
  have hkx : (k' : L) = x := by
    ext m
    have h1 : (a • (k' : L)) m = (a • x) m := congrArg (fun v : L => v m) hval
    rw [Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul] at h1
    exact mul_left_cancel₀ ha0 h1
  have hxK : x ∈ K := hkx ▸ k'.2
  have h10 : (1 : M) = 0 := by
    rw [← hgx]
    exact LinearMap.mem_ker.mp hxK
  exact one_ne_zero h10

end Part5

end OMA.P_mo_492706

theorem OMA.solution : type_of% @OMA.S_mo_492706.main :=
  ⟨OMA.P_mo_492706.part1,
   ⟨OMA.P_mo_492706.everySFlatIsFlat_int, OMA.P_mo_492706.not_everySPureIsPure_int⟩,
   OMA.P_mo_492706.part3,
   OMA.P_mo_492706.part4,
   OMA.P_mo_492706.part5⟩
