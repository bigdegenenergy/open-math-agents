import OMAStatements.S_mo_485648
import Mathlib.Data.Fintype.Card

open OMA.S_mo_485648

theorem OMA.solution : type_of% @OMA.S_mo_485648.main := by
  constructor
  · intro P _ C A hC hA
    exact inter_subsingleton_of_isChain_of_isAntichain hC hA
  · intro P _ k C hC cover A hA
    classical
    let chainIndex (x : A) : Fin k := (cover x.val).choose
    have memChain (x : A) : x.val ∈ C (chainIndex x) :=
      (cover x.val).choose_spec
    have injective : Function.Injective chainIndex := by
      intro x y hxy
      apply Subtype.ext
      apply inter_subsingleton_of_isChain_of_isAntichain (hC (chainIndex x)) hA
      · exact ⟨memChain x, x.property⟩
      · exact ⟨hxy.symm ▸ memChain y, y.property⟩
    simpa only [Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_injective chainIndex injective
