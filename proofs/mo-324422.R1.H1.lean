import OMAReductions.R_mo_324422_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_324422 (TotalColoring)

theorem OMA.solution : OMA.R_mo_324422_R1.H1 := by
  classical
  intro V _ hodd
  let n := Fintype.card V
  have hn : Odd n := hodd
  haveI : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
  let palette : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  let label : V ≃ ZMod n := (Fintype.equivFin V).trans palette
  let edgeSum : Sym2 V → ZMod n :=
    Sym2.lift ⟨fun x y => label x + label y, fun x y => add_comm (label x) (label y)⟩
  have edgeSum_mk (x y : V) : edgeSum s(x, y) = label x + label y := rfl
  have htwo : IsUnit (2 : ZMod n) := by
    rw [← Nat.cast_two]
    exact (ZMod.isUnit_iff_coprime 2 n).2 hn.coprime_two_left
  refine ⟨{
    vertexColor := fun v => palette.symm (2 * label v)
    edgeColor := fun e => palette.symm (edgeSum e)
    vertex_ne := ?_
    edge_ne := ?_
    incident_ne := ?_ }⟩
  · intro u v huv h
    exact huv.ne (label.injective (htwo.mul_right_injective (palette.symm.injective h)))
  · rintro e f _ _ hef ⟨v, hve, hvf⟩ h
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hvf
    have hs := palette.symm.injective h
    rw [edgeSum_mk, edgeSum_mk] at hs
    have hxy := label.injective (add_left_cancel hs)
    exact hef (congrArg (fun z => s(v, z)) hxy)
  · intro e he v hv h
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    have hvw : v ≠ w := (⊤ : SimpleGraph V).ne_of_adj ((⊤ : SimpleGraph V).mem_edgeSet.mp he)
    have hs := palette.symm.injective h
    rw [edgeSum_mk, two_mul] at hs
    exact hvw (label.injective (add_left_cancel hs).symm)
