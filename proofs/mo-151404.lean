import OMAStatements.S_mo_151404

open OMA.S_mo_151404

namespace OMA.P_mo_151404

lemma commutator_of_simple (G : Type) [Group G] [IsSimpleGroup G]
    (h : ¬ IsMulCommutative G) : commutator G = ⊤ :=
  (Subgroup.Normal.eq_bot_or_eq_top (inferInstance : (commutator G).Normal)).resolve_left
    (fun heq => h ((commutator_eq_bot_iff G).mp heq))

lemma commutator_of_index_two {G : Type} [Group G] (H : Subgroup G)
    (hindex : H.index = 2) [IsSimpleGroup H] (h : ¬ IsMulCommutative H) :
    commutator G = H := by
  letI : H.Normal := H.normal_of_index_eq_two hindex
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (G ⧸ H) = 2 := H.index_eq_card.symm.trans hindex
  apply le_antisymm
  · exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
      (isCyclic_of_prime_card hcard).isMulCommutative
  · have hmap := H.map_subtype_commutator
    rw [commutator_of_simple H h, ← MonoidHom.range_eq_map, H.range_subtype] at hmap
    rw [hmap, commutator_def]
    exact Subgroup.commutator_mono le_top le_top

lemma two_pow_dvd_reeOrder (n : ℕ) : (2 : ℕ) ^ 12 ∣ reeOrder n := by
  unfold reeOrder
  dsimp only
  iterate 4 apply dvd_mul_of_dvd_left
  rw [← pow_mul]
  exact pow_dvd_pow 2 (by omega)

end OMA.P_mo_151404

open OMA.P_mo_151404

theorem OMA.solution : type_of% @OMA.S_mo_151404.main := by
  intro Ree _ T horder hindex hsimple hnonabelian hree
  letI : IsSimpleGroup T := hsimple
  refine ⟨commutator_of_index_two T hindex hnonabelian, ?_, ?_⟩
  · intro n
    letI : IsSimpleGroup (Ree (n + 1)) := (hree n).1
    exact commutator_of_simple _ (hree n).2
  · have hcard : Nat.card T = 17971200 := by
      have h := T.index_mul_card
      rw [hindex, horder] at h
      norm_num [reeOrder] at h
      omega
    intro n
    refine ⟨fun e => ?_⟩
    have heq := Nat.card_congr e.toEquiv
    rw [hcard, horder] at heq
    have hdvd := two_pow_dvd_reeOrder n
    rw [← heq] at hdvd
    norm_num at hdvd
