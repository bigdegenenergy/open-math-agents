import OMAStatements.S_mo_378108
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Algebra.TransferInstance

open OMA.S_mo_378108

namespace OMA.P_mo_378108

open CategoryTheory

universe u

theorem isSepClosure_of_algEquiv {K : Type u} {A : Type*} {B : Type*} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B] (f : A ≃ₐ[K] B) [h : IsSepClosure K B] : IsSepClosure K A := by
  haveI := h.sep_closed
  haveI := h.separable
  refine ⟨?_, Algebra.IsSeparable.of_algHom K B (f : A →ₐ[K] B)⟩
  refine IsSepClosed.of_exists_root A fun p _ hirr hsep => ?_
  obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero_of_injective (f : A →+* B) f.injective p
    (Polynomial.degree_pos_of_irreducible hirr).ne' hsep
  refine ⟨f.symm x, ?_⟩
  apply f.injective
  have h1 := Polynomial.eval₂_at_apply (p := p) (f : A →+* B) (f.symm x)
  have h2 : (f : A →+* B) (f.symm x) = x := f.apply_symm_apply x
  rw [h2, hx] at h1
  rw [map_zero]
  exact h1.symm

theorem isAlgClosure_of_algEquiv {K : Type u} {A : Type*} {B : Type*} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B] (f : A ≃ₐ[K] B) [h : IsAlgClosure K B] : IsAlgClosure K A := by
  haveI := h.isAlgClosed
  haveI := h.isAlgebraic
  refine ⟨?_, f.symm.isAlgebraic⟩
  refine IsAlgClosed.of_exists_root A fun p _ hirr => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (f : A →+* B) f.injective p
    (Polynomial.degree_pos_of_irreducible hirr).ne'
  refine ⟨f.symm x, ?_⟩
  apply f.injective
  have h1 := Polynomial.eval₂_at_apply (p := p) (f : A →+* B) (f.symm x)
  have h2 : (f : A →+* B) (f.symm x) = x := f.apply_symm_apply x
  rw [h2, hx] at h1
  rw [map_zero]
  exact h1.symm

theorem not_small_zfset : ¬ Small.{u} ZFSet.{u} := by
  intro h
  exact ZFSet.mem_irrefl _ (ZFSet.mem_range_self (f := (id : ZFSet.{u} → ZFSet.{u})) (ZFSet.range id))

noncomputable def emb (α : Type u) (y : ZFSet.{u}) (a : α) : ZFSet.{u} :=
  ZFSet.pair y (Ordinal.typein (WellOrderingRel (α := α)) a).toZFSet

theorem emb_inj {α : Type u} {y y' : ZFSet.{u}} {a a' : α} (h : emb α y a = emb α y' a') :
    y = y' ∧ a = a' := by
  unfold emb at h
  rw [ZFSet.pair_inj] at h
  exact ⟨h.1, Ordinal.typein_injective _ (Ordinal.toZFSet_injective h.2)⟩

noncomputable def carrier (α : Type u) (y : ZFSet.{u}) : ZFSet.{u} := ZFSet.range (emb α y)

noncomputable def carrierEquiv (α : Type u) (y : ZFSet.{u}) : α ≃ (carrier α y) :=
  Equiv.ofBijective (fun a => ⟨emb α y a, ZFSet.mem_range_self a⟩)
    ⟨fun a b h => (emb_inj (Subtype.ext_iff.1 h)).2, by
      rintro ⟨x, hx⟩
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hx
      exact ⟨i, rfl⟩⟩

theorem carrier_inj {α : Type u} [Nonempty α] {y y' : ZFSet.{u}} (h : carrier α y = carrier α y') :
    y = y' := by
  obtain ⟨a⟩ := ‹Nonempty α›
  have : emb α y a ∈ carrier α y' := h ▸ ZFSet.mem_range_self a
  obtain ⟨b, hb⟩ := ZFSet.mem_range.1 this
  exact (emb_inj hb).1.symm

noncomputable def sepObj (K : Type u) [Field K] (y : ZFSet.{u}) : SepClosureObj K :=
  let e := (carrierEquiv (SeparableClosure K) y).symm
  letI : Field (carrier (SeparableClosure K) y) := e.field
  letI : Algebra K (carrier (SeparableClosure K) y) := e.algebra K
  ⟨⟨carrier (SeparableClosure K) y, e.field, e.algebra K⟩,
    isSepClosure_of_algEquiv (e.algEquiv K)⟩

noncomputable def algObj (K : Type u) [Field K] (y : ZFSet.{u}) : AlgClosureObj K :=
  let e := (carrierEquiv (AlgebraicClosure K) y).symm
  letI : Field (carrier (AlgebraicClosure K) y) := e.field
  letI : Algebra K (carrier (AlgebraicClosure K) y) := e.algebra K
  ⟨⟨carrier (AlgebraicClosure K) y, e.field, e.algebra K⟩,
    isAlgClosure_of_algEquiv (e.algEquiv K)⟩

theorem sep_part (K : Type u) [Field K] :
      (¬ ∃ S : ZFSet.{u}, ∀ s : ZFSet.{u}, sepClosureCarriers K s ↔ s ∈ S) ∧
      (¬ Small.{u} (SepClosureObj K)) ∧
      Nonempty (SepClosureObj K) ∧
      (∀ A B : SepClosureObj K, Nonempty (A ⟶ B)) ∧
      CategoryTheory.EssentiallySmall.{u} (SepClosureObj K) ∧
      (∀ L : SepClosureObj K,
        letI : Field L.1.1 := L.1.2.1
        letI : Algebra K L.1.1 := L.1.2.2
        Nonempty (CategoryTheory.Equivalence (SepClosureObj K)
          (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1)))) ∧
      (∀ (A B : SepClosureObj K) (φ ψ : A ⟶ B),
        letI : Field A.1.1 := A.1.2.1
        letI : Field B.1.1 := B.1.2.1
        letI : Algebra K A.1.1 := A.1.2.2
        letI : Algebra K B.1.1 := B.1.2.2
        ∃ g : B.1.1 ≃ₐ[K] B.1.1, ∀ σ : A.1.1 ≃ₐ[K] A.1.1,
          conjAut ψ σ = g * conjAut φ σ * g⁻¹) := by
  have conn : ∀ A B : SepClosureObj K, Nonempty (A ⟶ B) := by
    intro A B
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    haveI : IsSepClosure K A.1.1 := A.2
    haveI : IsSepClosure K B.1.1 := B.2
    exact ⟨IsSepClosure.equiv K A.1.1 B.1.1⟩
  have objinj : Function.Injective (sepObj K) := by
    intro y y' h
    exact carrier_inj (α := SeparableClosure K) (congrArg (fun p : SepClosureObj K => p.1.1) h)
  refine ⟨?_, ?_, ⟨sepObj K ∅⟩, conn, ?_, ?_, ?_⟩
  · rintro ⟨S, hS⟩
    have hmem : ∀ y, (sepObj K y).1.1 ∈ S := fun y => (hS _).1 ⟨_, _, (sepObj K y).2⟩
    have : Small.{u} ZFSet.{u} := small_of_injective
      (f := fun y => (⟨(sepObj K y).1.1, hmem y⟩ : S))
      (fun y y' h => objinj (by
        have h' := Subtype.ext_iff.1 h
        exact carrier_inj (α := SeparableClosure K) h' ▸ rfl))
    exact not_small_zfset this
  · intro h
    exact not_small_zfset (small_of_injective objinj)
  · rw [essentiallySmall_iff]
    refine ⟨?_, ⟨fun A B => ?_⟩⟩
    · haveI : Subsingleton (Skeleton (SepClosureObj K)) := ⟨fun X Y => by
        rw [← toSkeleton_fromSkeleton_obj X, ← toSkeleton_fromSkeleton_obj Y,
          toSkeleton_eq_toSkeleton_iff]
        obtain ⟨f⟩ := conn ((fromSkeleton _).obj X) ((fromSkeleton _).obj Y)
        exact ⟨asIso f⟩⟩
      infer_instance
    · letI : Field A.1.1 := A.1.2.1
      letI : Field B.1.1 := B.1.2.1
      letI : Algebra K A.1.1 := A.1.2.2
      letI : Algebra K B.1.1 := B.1.2.2
      show Small.{u} (A.1.1 ≃ₐ[K] B.1.1)
      exact small_of_injective (f := fun e : A.1.1 ≃ₐ[K] B.1.1 => (e : A.1.1 → B.1.1))
        DFunLike.coe_injective
  · intro L
    letI : Field L.1.1 := L.1.2.1
    letI : Algebra K L.1.1 := L.1.2.2
    let F : SingleObj (L.1.1 ≃ₐ[K] L.1.1) ⥤ SepClosureObj K :=
      { obj := fun _ => L
        map := fun g => (g : L.1.1 ≃ₐ[K] L.1.1)
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    haveI : F.Full := ⟨fun g => ⟨g, rfl⟩⟩
    haveI : F.Faithful := ⟨fun h => h⟩
    haveI : F.EssSurj := ⟨fun B => by
      obtain ⟨f⟩ := conn L B
      exact ⟨SingleObj.star _, ⟨asIso f⟩⟩⟩
    haveI : F.IsEquivalence := { }
    exact ⟨F.asEquivalence.symm⟩
  · intro A B φ ψ
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    let φ' : A.1.1 ≃ₐ[K] B.1.1 := φ
    let ψ' : A.1.1 ≃ₐ[K] B.1.1 := ψ
    refine ⟨φ'.symm.trans ψ', fun σ => AlgEquiv.ext fun x => ?_⟩
    change ψ' (σ (ψ'.symm x)) = ψ' (φ'.symm (φ' (σ (φ'.symm (φ' (ψ'.symm x))))))
    simp

theorem alg_part (K : Type u) [Field K] :
      (¬ ∃ S : ZFSet.{u}, ∀ s : ZFSet.{u}, algClosureCarriers K s ↔ s ∈ S) ∧
      (¬ Small.{u} (AlgClosureObj K)) ∧
      Nonempty (AlgClosureObj K) ∧
      (∀ A B : AlgClosureObj K, Nonempty (A ⟶ B)) ∧
      CategoryTheory.EssentiallySmall.{u} (AlgClosureObj K) ∧
      (∀ L : AlgClosureObj K,
        letI : Field L.1.1 := L.1.2.1
        letI : Algebra K L.1.1 := L.1.2.2
        Nonempty (CategoryTheory.Equivalence (AlgClosureObj K)
          (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1)))) := by
  have conn : ∀ A B : AlgClosureObj K, Nonempty (A ⟶ B) := by
    intro A B
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    haveI : IsAlgClosure K A.1.1 := A.2
    haveI : IsAlgClosure K B.1.1 := B.2
    exact ⟨IsAlgClosure.equiv K A.1.1 B.1.1⟩
  have objinj : Function.Injective (algObj K) := by
    intro y y' h
    exact carrier_inj (α := AlgebraicClosure K) (congrArg (fun p : AlgClosureObj K => p.1.1) h)
  refine ⟨?_, ?_, ⟨algObj K ∅⟩, conn, ?_, ?_⟩
  · rintro ⟨S, hS⟩
    have hmem : ∀ y, (algObj K y).1.1 ∈ S := fun y => (hS _).1 ⟨_, _, (algObj K y).2⟩
    have : Small.{u} ZFSet.{u} := small_of_injective
      (f := fun y => (⟨(algObj K y).1.1, hmem y⟩ : S))
      (fun y y' h => objinj (by
        have h' := Subtype.ext_iff.1 h
        exact carrier_inj (α := AlgebraicClosure K) h' ▸ rfl))
    exact not_small_zfset this
  · intro h
    exact not_small_zfset (small_of_injective objinj)
  · rw [essentiallySmall_iff]
    refine ⟨?_, ⟨fun A B => ?_⟩⟩
    · haveI : Subsingleton (Skeleton (AlgClosureObj K)) := ⟨fun X Y => by
        rw [← toSkeleton_fromSkeleton_obj X, ← toSkeleton_fromSkeleton_obj Y,
          toSkeleton_eq_toSkeleton_iff]
        obtain ⟨f⟩ := conn ((fromSkeleton _).obj X) ((fromSkeleton _).obj Y)
        exact ⟨asIso f⟩⟩
      infer_instance
    · letI : Field A.1.1 := A.1.2.1
      letI : Field B.1.1 := B.1.2.1
      letI : Algebra K A.1.1 := A.1.2.2
      letI : Algebra K B.1.1 := B.1.2.2
      show Small.{u} (A.1.1 ≃ₐ[K] B.1.1)
      exact small_of_injective (f := fun e : A.1.1 ≃ₐ[K] B.1.1 => (e : A.1.1 → B.1.1))
        DFunLike.coe_injective
  · intro L
    letI : Field L.1.1 := L.1.2.1
    letI : Algebra K L.1.1 := L.1.2.2
    let F : SingleObj (L.1.1 ≃ₐ[K] L.1.1) ⥤ AlgClosureObj K :=
      { obj := fun _ => L
        map := fun g => (g : L.1.1 ≃ₐ[K] L.1.1)
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    haveI : F.Full := ⟨fun g => ⟨g, rfl⟩⟩
    haveI : F.Faithful := ⟨fun h => h⟩
    haveI : F.EssSurj := ⟨fun B => by
      obtain ⟨f⟩ := conn L B
      exact ⟨SingleObj.star _, ⟨asIso f⟩⟩⟩
    haveI : F.IsEquivalence := { }
    exact ⟨F.asEquivalence.symm⟩

end OMA.P_mo_378108

theorem OMA.solution : type_of% @OMA.S_mo_378108.main :=
  ⟨fun K _ => OMA.P_mo_378108.sep_part K, fun K _ => OMA.P_mo_378108.alg_part K⟩
