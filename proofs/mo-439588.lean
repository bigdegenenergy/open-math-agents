import OMAStatements.S_mo_439588
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Rank

-- Credit: @bigdegenenergy

theorem OMA.solution : type_of% @OMA.S_mo_439588.main := by
  intro I _
  constructor
  · intro h
    letI : WellFoundedLT I := ⟨h⟩
    refine ⟨fun i => (Cardinal.aleph (IsWellFounded.rank (· < ·) i)).out, ?_⟩
    intro i j hij
    simpa only [Cardinal.mk_out, Cardinal.aleph_lt_aleph] using
      (WellFoundedLT.rank_strictMono hij)
  · rintro ⟨X, hX⟩
    have hm : StrictMono (fun i => Cardinal.mk (X i)) := fun _ _ hij => hX _ _ hij
    exact hm.wellFoundedLT.wf
