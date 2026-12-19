import OMAStatements.S_mo_283741
import Mathlib.Algebra.Category.Grp.Injective

open OMA.S_mo_283741
open CategoryTheory

namespace OMA.P_mo_283741

lemma extendCircle {G : Type} [AddCommGroup G] (S : AddSubgroup G) (f : S →+ T) :
    ∃ g : G →+ T, ∀ x : S, g x.val = f x := by
  let i : AddCommGrpCat.of S ⟶ AddCommGrpCat.of G := AddCommGrpCat.ofHom S.subtype
  let j : AddCommGrpCat.of S ⟶ AddCommGrpCat.of T := AddCommGrpCat.ofHom f
  letI : Mono i := ConcreteCategory.mono_of_injective i Subtype.val_injective
  let q : ℝ →+ T := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective _
  letI : DivisibleBy T ℤ := Function.Surjective.divisibleBy q hq (fun x (n : ℤ) => map_zsmul q n x)
  letI : Injective (AddCommGrpCat.of T) := AddCommGrpCat.injective_of_divisible T
  obtain ⟨g, hg⟩ := Injective.factors j i
  exact ⟨g.hom, fun x => CategoryTheory.congr_fun hg x⟩

end OMA.P_mo_283741

open OMA.P_mo_283741

theorem OMA.solution : type_of% @OMA.S_mo_283741.main := by
  intro ι C3 C4 _ _ Z b u I hbu hIu hperiod
  classical
  let q : ℝ →+ T := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have hq (t : ℝ) : q t = 0 ↔ ∃ n : ℤ, (n : ℝ) = t := by
    change (t : T) = 0 ↔ _
    simpa only [zsmul_one] using (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := t))
  have hker : b.rangeRestrict.ker ≤ (q.comp I).ker := by
    intro x hx
    rw [AddMonoidHom.ker_rangeRestrict, AddMonoidHom.mem_ker] at hx
    exact (hq _).2 (hperiod x hx)
  let f := b.rangeRestrict.liftOfSurjective b.rangeRestrict_surjective ⟨q.comp I, hker⟩
  have hf (x : C3) : f (b.rangeRestrict x) = q (I x) := by
    exact b.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ x
  obtain ⟨h, hh⟩ := extendCircle b.range f
  have hb (x : C3) : h (b x) = q (I x) := (hh (b.rangeRestrict x)).trans (hf x)
  obtain ⟨g, hg⟩ := extendCircle Z h
  have hsurj : Function.Surjective q := QuotientAddGroup.mk'_surjective _
  choose v hv using fun i : ι => hsurj (g (Finsupp.single i (1 : ℤ)))
  let r : (ι →₀ ℤ) →+ ℝ := Finsupp.liftAddHom (fun i => zmultiplesHom ℝ (v i))
  have hr : q.comp r = g := by
    apply Finsupp.liftAddHom.symm.injective
    funext i
    apply AddMonoidHom.ext_int
    simp only [Finsupp.liftAddHom_symm_apply_apply, AddMonoidHom.comp_apply, r,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
    exact hv i
  have hrq (z : Z) : h z = q (r z.val) :=
    (hg z).symm.trans (DFunLike.congr_fun hr z.val).symm
  let d : C3 →+ ℝ := I - r.comp (Z.subtype.comp b)
  have hd (x : C3) : q (d x) = 0 := by
    change q (I x - r (b x).val) = 0
    rw [map_sub, ← hrq, hb, sub_self]
  choose w hw using fun x => (hq (d x)).1 (hd x)
  let W : C3 →+ ℤ :=
    { toFun := w
      map_zero' := Int.cast_injective (α := ℝ) (by rw [hw 0, map_zero, Int.cast_zero])
      map_add' := fun x y => Int.cast_injective (α := ℝ) (by simp only [Int.cast_add, hw, map_add]) }
  have hW (x : C3) : (W x : ℝ) + r (b x).val = I x := by
    change (w x : ℝ) + r (b x).val = I x
    rw [hw]
    exact sub_add_cancel _ _
  refine ⟨h, r, W, hb, hrq, hW, ?_, ?_, ?_⟩
  · intro y
    apply Int.cast_injective (α := ℝ)
    simpa [hbu y, hIu y] using hW (u y)
  · intro x hx
    simpa [hx] using hW x
  · intro k
    constructor
    · intro hk
      let e : Z →+ T := k - h
      have he : b.range ≤ e.ker := by
        rintro z ⟨x, rfl⟩
        change k (b x) - h (b x) = 0
        change ∀ x, k (b x) = q (I x) at hk
        rw [hk, hb, sub_self]
      let a := QuotientAddGroup.lift b.range e he
      have ha (z : Z) : k z = h z + a (QuotientAddGroup.mk' b.range z) := by
        change k z = h z + (k z - h z)
        rw [add_comm, sub_add_cancel]
      refine ⟨a, ha, fun a' ha' => ?_⟩
      apply AddMonoidHom.ext
      intro z
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective b.range z
      exact add_left_cancel ((ha' z).symm.trans (ha z))
    · rintro ⟨a, ha, _⟩ x
      have hz : QuotientAddGroup.mk' b.range (b x) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
      rw [ha, hz, map_zero, add_zero]
      exact hb x
