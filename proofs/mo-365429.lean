import OMAStatements.S_mo_365429
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Ext

open OMA.S_mo_365429

namespace OMA.P_mo_365429

theorem freeWhitehead (I : Type) : IsWhitehead (I →₀ ℤ) := by
  classical
  intro E _ _ p _ hp _
  choose lift hlift using fun x : I => hp (Finsupp.single x 1)
  refine ⟨Finsupp.liftAddHom (fun x => zmultiplesHom E (lift x)), ?_⟩
  apply Finsupp.addHom_ext'
  intro x
  apply AddMonoidHom.ext_int
  simpa [Finsupp.liftAddHom_apply_single] using hlift x

theorem liftCast (A : Type) [AddCommGroup A] (h : IsWhitehead A)
    (n : ℕ) (hn : 0 < n) (f : A →+ ZMod n) :
    ∃ g : A →+ ℤ, ∀ a : A, (g a : ZMod n) = f a := by
  let c : ℤ →+ ZMod n := Int.castAddHom (ZMod n)
  let P : AddSubgroup (A × ℤ) :=
    (c.comp (AddMonoidHom.snd A ℤ)).eqLocus (f.comp (AddMonoidHom.fst A ℤ))
  let p : P →+ A := (AddMonoidHom.fst A ℤ).comp P.subtype
  let q : P →+ ℤ := (AddMonoidHom.snd A ℤ).comp P.subtype
  let i : ℤ →+ P :=
    { toFun := fun k => ⟨(0, (n : ℤ) * k), by
        change (((n : ℤ) * k : ℤ) : ZMod n) = f 0
        simp [Int.cast_mul, ZMod.natCast_self]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp [mul_add]) }
  have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hi : Function.Injective i := by
    intro a b hab
    have he : (n : ℤ) * a = (n : ℤ) * b := congrArg q hab
    exact mul_left_cancel₀ hnz he
  have hp : Function.Surjective p := by
    intro a
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (f a)
    exact ⟨⟨(a, z), hz⟩, rfl⟩
  have he : i.range = p.ker := by
    apply SetLike.ext
    intro x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := AddMonoidHom.mem_range.mp hx
      exact AddMonoidHom.mem_ker.mpr rfl
    · intro hx
      obtain ⟨⟨a, z⟩, hz⟩ := x
      have ha : a = 0 := AddMonoidHom.mem_ker.mp hx
      subst a
      change (z : ZMod n) = f 0 at hz
      rw [map_zero] at hz
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z n).mp hz
      exact AddMonoidHom.mem_range.mpr ⟨k, Subtype.ext (by simp [i, hk])⟩
  obtain ⟨s, hs⟩ := h P i p hi hp he
  refine ⟨q.comp s, fun a => ?_⟩
  have ha : p (s a) = a := DFunLike.congr_fun hs a
  have hz : ((q (s a) : ℤ) : ZMod n) = f (p (s a)) := (s a).property
  simpa only [AddMonoidHom.comp_apply, ha] using hz

theorem zmodWhitehead (n : ℕ) (hn : 0 < n) :
    IsWhitehead (ZMod n) ↔ n = 1 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := liftCast (ZMod n) h n hn (AddMonoidHom.id _)
    apply ZMod.subsingleton_iff.mp
    refine ⟨fun a b => ?_⟩
    have eqZero (x : ZMod n) : x = 0 := by
      have hnsmul : n • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hz : (n : ℤ) * g x = 0 := by
        rw [← nsmul_eq_mul, ← map_nsmul, hnsmul, map_zero]
      have hgx : g x = 0 :=
        (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn))
      simpa [hgx] using (hg x).symm
    rw [eqZero a, eqZero b]
  · rintro rfl E _ i p hi hp he
    exact ⟨0, Subsingleton.elim _ _⟩

end OMA.P_mo_365429

theorem OMA.solution : type_of% @OMA.S_mo_365429.main :=
  ⟨OMA.P_mo_365429.freeWhitehead, OMA.P_mo_365429.liftCast, OMA.P_mo_365429.zmodWhitehead⟩
