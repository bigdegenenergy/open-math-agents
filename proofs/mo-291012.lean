import OMAStatements.S_mo_291012

open OMA.S_mo_291012

namespace OMA.P_mo_291012

abbrev Grid := Fin 2 → Fin 3 → Fin 2

def gridDecidable : DecidableRel (gridSetoid 2 3 2).r := by
  intro f g
  change Decidable (∃ (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)),
    ∀ i j, g (σ i) (τ j) = f i j)
  letI : Fintype (Equiv.Perm (Fin 2)) := fintypePerm
  letI : Fintype (Equiv.Perm (Fin 3)) := fintypePerm
  infer_instance

def gridFintype : Fintype (Quotient (gridSetoid 2 3 2)) := by
  letI : Setoid Grid := gridSetoid 2 3 2
  letI : DecidableRel ((· ≈ ·) : Grid → Grid → Prop) := gridDecidable
  exact Quotient.fintype (gridSetoid 2 3 2)

set_option maxHeartbeats 4000000 in
theorem orbit_count : @Fintype.card _ gridFintype = 13 := by
  decide +kernel

end OMA.P_mo_291012

theorem OMA.solution : type_of% @OMA.S_mo_291012.main := by
  constructor
  · letI := OMA.P_mo_291012.gridFintype
    exact Nat.card_eq_fintype_card.trans OMA.P_mo_291012.orbit_count
  · norm_num
