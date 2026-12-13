import OMAStatements.S_mo_385417
import Mathlib.Algebra.Ring.PUnit
import Mathlib.Data.Int.Basic

open OMA.S_mo_385417

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385417.main) := by
  intro h
  let f : ℤ →+* PUnit :=
    { toFun := fun _ => PUnit.unit
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hlocal : ∀ (p : Ideal PUnit) [p.IsPrime],
      Function.Bijective (Localization.localRingHom (p.comap f) p f rfl) := by
    intro p hp
    have hone : (1 : PUnit) ∈ p := p.zero_mem
    exact (hp.ne_top (p.eq_top_iff_one.mpr hone)).elim
  obtain ⟨e⟩ := h ℤ PUnit f hlocal
  exact zero_ne_one (e.injective (Subsingleton.elim (e 0) (e 1)))
