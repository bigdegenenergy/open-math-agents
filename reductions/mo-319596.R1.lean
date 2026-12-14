import OMAStatements.S_mo_319596
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.R_mo_319596_R1

-- Credit: @bigdegenenergy.
open OMA.S_mo_319596
open scoped TensorProduct

/-- The two middle maps of the long exact sequence induce the indicated short exact sequence. -/
def H1 : Prop :=
  ∀ (A B I : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup I]
    (h : AndersonDualLES A B I),
    ∃ (ι : Ext1Z B →+ I) (π : I →+ (A →+ ℤ)),
      (∀ f, ι (QuotientAddGroup.mk f) = h.delta f) ∧
      (∀ x a, ((π x a : ℤ) : ℚ) = h.alpha x a) ∧ IsShortExact ι π

/-- The quotient of the character group defining Ext admits a section. -/
def H2 : Prop :=
  ∀ (B : Type) [AddCommGroup B], ∃ j : Ext1Z B →+ (B →+ QModZ),
    ∀ e, (QuotientAddGroup.mk (j e) : Ext1Z B) = e

/-- Characters extend across an inclusion with flat quotient (even in families). -/
def H3 : Prop :=
  ∀ (B E M F : Type) [AddCommGroup B] [AddCommGroup E] [AddCommGroup M] [AddCommGroup F]
    [Module.Flat ℤ F] (i : E →+ M) (p : M →+ F), IsShortExact i p →
    ∀ g : E →+ (B →+ QModZ), ∃ v : M →+ (B →+ QModZ), v.comp i = g

/-- The identity character on `ℚ/ℤ` cannot be lifted to a rational-valued homomorphism. -/
def H4 : Prop :=
  (QuotientAddGroup.mk (AddMonoidHom.id QModZ) : Ext1Z QModZ) ≠ 0

lemma split_of_retract {E M F : Type} [AddCommGroup E] [AddCommGroup M]
    [AddCommGroup F] (i : E →+ M) (p : M →+ F) (h : IsShortExact i p)
    (r : M →+ E) (hr : ∀ e, r (i e) = e) :
    ∃ s : F →+ M, ∀ x, p (s x) = x := by
  classical
  let t : F → M := fun x => (h.2.1 x).choose - i (r ((h.2.1 x).choose))
  have ht (x : F) : p (t x) = x := by
    have hz : p (i (r ((h.2.1 x).choose))) = 0 :=
      (h.2.2 _).2 ⟨_, rfl⟩
    change p ((h.2.1 x).choose - i (r ((h.2.1 x).choose))) = x
    rw [map_sub, (h.2.1 x).choose_spec, hz, sub_zero]
  have rt (x : F) : r (t x) = 0 := by
    change r ((h.2.1 x).choose - i (r ((h.2.1 x).choose))) = 0
    rw [map_sub, hr, sub_self]
  have hu (a b : M) (hp : p a = p b) (he : r a = r b) : a = b := by
    have hz : p (a - b) = 0 := by rw [map_sub, hp, sub_self]
    obtain ⟨e, heq⟩ := (h.2.2 _).1 hz
    have ez : e = 0 := by
      rw [← hr e, heq, map_sub, he, sub_self]
    exact sub_eq_zero.mp (by rw [← heq, ez, map_zero])
  exact ⟨{ toFun := t
           map_zero' := hu _ _ (by rw [ht, map_zero]) (by rw [rt, map_zero])
           map_add' := fun x y => hu _ _ (by rw [ht, map_add, ht, ht])
             (by rw [rt, map_add, rt, rt, add_zero]) }, ht⟩

private lemma integer_lift {A : Type} [AddCommGroup A] (g : A →+ ℚ)
    (hg : pushQModZ A g = 0) : ∃ f : A →+ ℤ, ∀ a, (f a : ℚ) = g a := by
  classical
  have hex (a : A) : ∃ z : ℤ, (z : ℚ) = g a := by
    have hz : (QuotientAddGroup.mk (g a) : QModZ) = 0 := DFunLike.congr_fun hg a
    exact (QuotientAddGroup.eq_zero_iff (g a)).mp hz
  choose f hf using hex
  refine ⟨{ toFun := f, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · exact Rat.intCast_injective (by simp only [hf, Int.cast_zero, map_zero])
  · intro x y
    exact Rat.intCast_injective (by simp only [Int.cast_add, hf, map_add])

lemma canonical_exact : H1 := by
  classical
  intro A B I _ _ _ h
  let S := (pushQModZ B).range
  have hs : S = h.delta.ker := by
    ext f
    exact (h.exact_delta f).symm
  let i := QuotientAddGroup.lift S h.delta hs.le
  have hi (f) : i (QuotientAddGroup.mk f) = h.delta f := rfl
  have hex (x : I) : ∃ f : A →+ ℤ, ∀ a, (f a : ℚ) = h.alpha x a :=
    integer_lift (h.alpha x) ((h.exact_push _).2 ⟨x, rfl⟩)
  choose p hp using hex
  let π : I →+ (A →+ ℤ) :=
    { toFun := p
      map_zero' := by
        ext a
        apply Rat.intCast_injective
        change (p 0 a : ℚ) = (0 : ℚ)
        rw [hp, map_zero, AddMonoidHom.zero_apply]
      map_add' := by
        intro x y
        ext a
        apply Rat.intCast_injective
        change (p (x + y) a : ℚ) = ((p x a + p y a : ℤ) : ℚ)
        rw [Int.cast_add, hp, hp, hp, map_add, AddMonoidHom.add_apply] }
  refine ⟨i, π, hi, hp, (QuotientAddGroup.injective_lift_iff S h.delta hs.le).2 hs, ?_, ?_⟩
  · intro φ
    let g := (Int.castAddHom ℚ).comp φ
    have hz : pushQModZ A g = 0 := by
      ext a
      change (QuotientAddGroup.mk (g a) : QModZ) = 0
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨φ a, rfl⟩
    obtain ⟨x, hx⟩ := (h.exact_push g).1 hz
    refine ⟨x, ?_⟩
    ext a
    exact Rat.intCast_injective ((hp x a).trans (DFunLike.congr_fun hx a))
  · intro x
    have hker : π x = 0 ↔ h.alpha x = 0 := by
      constructor
      · intro hx
        ext a
        rw [← hp x a]
        change (π x a : ℚ) = 0
        rw [hx, AddMonoidHom.zero_apply, Int.cast_zero]
      · intro hx
        ext a
        apply Rat.intCast_injective
        change (p x a : ℚ) = 0
        rw [hp, hx, AddMonoidHom.zero_apply]
    rw [hker, h.exact_alpha]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨QuotientAddGroup.mk f, hi f⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨f, (hi f).symm⟩

lemma character_quotient_section : H2 := by
  intro B _
  let J := (pushQModZ B).range
  have hd : DivisibleBy J ℤ := divisibleByOfSMulRightSurj J ℤ (by
    intro n hn y
    obtain ⟨f, hf⟩ := y.property
    let u : B →+ ℚ := (n : ℚ)⁻¹ • f
    have hn' : (n : ℚ) ≠ 0 := fun hz => hn (Rat.intCast_injective (by simpa using hz))
    have hu : n • u = f := by
      ext b
      change n • ((n : ℚ)⁻¹ * f b) = f b
      rw [zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]
    refine ⟨⟨pushQModZ B u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
    change n • pushQModZ B u = (y : B →+ QModZ)
    rw [← map_zsmul, hu, hf])
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible (A := J)).extension_property_addMonoidHom
    J.subtype Subtype.val_injective (AddMonoidHom.id J)
  let p := QuotientAddGroup.mk' J
  have he : IsShortExact J.subtype p := by
    refine ⟨Subtype.val_injective, QuotientAddGroup.mk'_surjective J, fun x => ?_⟩
    exact (QuotientAddGroup.eq_zero_iff x).trans ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩,
      fun ⟨y, hy⟩ => hy ▸ y.property⟩
  exact split_of_retract J.subtype p he r (fun e => DFunLike.congr_fun hr e)

lemma extend_character_family : H3 := by
  intro B E M F _ _ _ _ _ i p h g
  have he : Function.Exact i.toIntLinearMap p.toIntLinearMap := fun x => h.2.2 x
  let t := i.toIntLinearMap.lTensor B
  have ht : Function.Injective t :=
    p.toIntLinearMap.lTensor_injective_of_exact_of_flat h.2.1 i.toIntLinearMap h.1 he B
  have hdiv : DivisibleBy ℚ ℤ := divisibleByIntOfCharZero
  have hq : DivisibleBy QModZ ℤ :=
    (QuotientAddGroup.mk'_surjective (Int.castAddHom ℚ).range).divisibleBy
      qToQModZ (fun a n => qToQModZ.map_zsmul n a)
  have hb (r : ℤ) (b : B) (e : E) : g.flip (r • b) e = g.flip b (r • e) := by
    change g e (r • b) = g (r • e) b
    rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply]
  let a := TensorProduct.liftAddHom g.flip hb
  obtain ⟨v, hv⟩ := (Module.Baer.of_divisible (A := QModZ)).extension_property_addMonoidHom
    t.toAddMonoidHom ht a
  let w := (TensorProduct.curry v.toIntLinearMap).flip
  refine ⟨{ toFun := fun m => (w m).toAddMonoidHom
            map_zero' := by rw [map_zero]; rfl
            map_add' := by intro x y; rw [map_add]; rfl }, ?_⟩
  ext e b
  change v (b ⊗ₜ[ℤ] i e) = g e b
  have hv' := DFunLike.congr_fun hv (b ⊗ₜ[ℤ] e)
  change v (i.toIntLinearMap.lTensor B (b ⊗ₜ[ℤ] e)) = a (b ⊗ₜ[ℤ] e) at hv'
  rw [LinearMap.lTensor_tmul] at hv'
  exact hv'.trans (TensorProduct.liftAddHom_tmul g.flip hb b e)

lemma identity_character_nonzero : H4 := by
  intro hz
  obtain ⟨f, hf⟩ := (QuotientAddGroup.eq_zero_iff _).1 hz
  let x := qToQModZ (1 / 2 : ℚ)
  have hx : x ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff (1 / 2 : ℚ)).1 h
    change (z : ℚ) = 1 / 2 at hz
    have hh : (((1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ)).den = 1 := by
      simpa using (congrArg Rat.den hz).symm
    exact (by decide : ¬ (2 : ℤ) ∣ 1)
      ((Rat.den_div_intCast_eq_one_iff 1 2 (by decide)).1 hh)
  have hxx : x + x = 0 := by
    dsimp only [x]
    rw [← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
    exact (QuotientAddGroup.eq_zero_iff (1 : ℚ)).2 ⟨1, rfl⟩
  have hfx : f x = 0 := by
    have hh := congrArg f hxx
    simp only [map_add, map_zero] at hh
    linarith
  have heq : qToQModZ (f x) = x := DFunLike.congr_fun hf x
  exact hx (by rw [hfx, map_zero] at heq; exact heq.symm)

private lemma hom_from_zero {C : Type} [AddCommGroup C] (f : PUnit →+ C) : f = 0 := by
  apply AddMonoidHom.ext
  intro x
  have hx : x = 0 := Subsingleton.elim _ _
  rw [hx, map_zero, map_zero]

private lemma ext_from_zero (e : Ext1Z PUnit) : e = 0 := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective e
  rw [hom_from_zero f]
  exact map_zero (QuotientAddGroup.mk' (pushQModZ PUnit).range)

private lemma abstract_split (h₂ : H2) (h₃ : H3) (A B M : Type)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (i : Ext1Z B →+ M) (p : M →+ (A →+ ℤ)) (h : IsShortExact i p) :
    ∃ s : (A →+ ℤ) →+ M, ∀ φ, p (s φ) = φ := by
  have htf : Module.IsTorsionFree ℤ (A →+ ℤ) :=
    Function.Injective.moduleIsTorsionFree (fun f : A →+ ℤ => (f : A → ℤ))
      DFunLike.coe_injective (fun _ _ => rfl)
  have hflat : Module.Flat ℤ (A →+ ℤ) := inferInstance
  obtain ⟨j, hj⟩ := h₂ B
  obtain ⟨v, hv⟩ := h₃ B (Ext1Z B) M (A →+ ℤ) i p h j
  apply split_of_retract i p h ((QuotientAddGroup.mk' (pushQModZ B).range).comp v)
  intro e
  have hv' : v (i e) = j e := DFunLike.congr_fun hv e
  change (QuotientAddGroup.mk (v (i e)) : Ext1Z B) = e
  rw [hv', hj]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_319596.main := by
  intro h₁ h₂ h₃ h₄
  refine ⟨?_, abstract_split h₂ h₃, ?_⟩
  · intro A B I _ _ _ h
    obtain ⟨i, p, hi, hp, he⟩ := h₁ A B I h
    exact ⟨i, p, hi, hp, he, abstract_split h₂ h₃ A B I i p he⟩
  · let E := Ext1Z QModZ
    let e : E := QuotientAddGroup.mk (AddMonoidHom.id QModZ)
    let u : (ℤ →+ ℤ) →+ E := (zmultiplesAddHom E e).comp
      { toFun := fun f => f 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨ℤ, PUnit, (ℤ →+ ℤ), PUnit, QModZ, E,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      0, AddMonoidHom.id _, AddMonoidHom.id _, 0, 0, 0, u, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun x y _ => (ext_from_zero x).trans (ext_from_zero y).symm,
        fun x => ⟨x, rfl⟩, fun x => ?_⟩
      change x = 0 ↔ x ∈ (0 : Ext1Z PUnit →+ (ℤ →+ ℤ)).range
      constructor
      · rintro rfl
        exact ⟨0, rfl⟩
      · rintro ⟨y, hy⟩
        exact hy.symm
    · exact ⟨fun _ _ h => h, fun x => ⟨0, (hom_from_zero x).symm⟩,
        fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩⟩
    · intro f
      rw [hom_from_zero f]
      simp
    · intro x
      exact (hom_from_zero _).symm
    · intro s₁ s₂ hs₁ _
      refine ⟨AddMonoidHom.id ℤ, ?_⟩
      change u (s₁ (AddMonoidHom.id ℤ)) ≠ s₂ ((AddMonoidHom.id ℤ).comp 0)
      have hleft : s₁ (AddMonoidHom.id ℤ) = AddMonoidHom.id ℤ := hs₁ _
      rw [hleft, hom_from_zero ((AddMonoidHom.id ℤ).comp (0 : PUnit →+ ℤ)), map_zero]
      change zmultiplesAddHom E e 1 ≠ 0
      simpa only [zmultiplesAddHom_apply, one_zsmul] using (show e ≠ 0 from h₄)

end OMA.R_mo_319596_R1
