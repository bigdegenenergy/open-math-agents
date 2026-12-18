import OMAStatements.S_mse_69325

open OMA.S_mse_69325

namespace OMA.P_mse_69325

def group : Option (ZMod 5) → Golfer → ZMod 5
  | none, p => p.1
  | some m, p => p.2 - m * p.1

lemma group_card (d : Option (ZMod 5)) (b : ZMod 5) :
    (Finset.univ.filter fun p => group d p = b).card = 5 := by
  have hcard : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
  refine Eq.trans ?_ hcard
  cases d with
  | none =>
    apply Finset.card_bij' (fun p _ => p.2) (fun y _ => (b, y))
    case hi => intro p hp; exact Finset.mem_univ _
    case hj =>
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    case left_inv =>
      rintro ⟨x, y⟩ hp
      have hx : x = b := (Finset.mem_filter.mp hp).2
      exact Prod.ext hx.symm rfl
    case right_inv => intros; rfl
  | some m =>
    apply Finset.card_bij' (fun p _ => p.1) (fun x _ => (x, b + m * x))
    case hi => intro p hp; exact Finset.mem_univ _
    case hj =>
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change b + m * x - m * x = b
      ring
    case left_inv =>
      rintro ⟨x, y⟩ hp
      have hy : y - m * x = b := (Finset.mem_filter.mp hp).2
      have hy' : b + m * x = y := by linear_combination -hy
      exact Prod.ext rfl hy'
    case right_inv => intros; rfl

lemma group_unique {d e : Option (ZMod 5)} (hde : d ≠ e) (p q : Golfer)
    (hd : group d p = group d q) (he : group e p = group e q) : p = q := by
  cases d with
  | none =>
    cases e with
    | none => exact (hde rfl).elim
    | some n =>
      have hx : p.1 = q.1 := hd
      change p.2 - n * p.1 = q.2 - n * q.1 at he
      rw [hx] at he
      exact Prod.ext hx (by linear_combination he)
  | some m =>
    cases e with
    | none =>
      have hx : p.1 = q.1 := he
      change p.2 - m * p.1 = q.2 - m * q.1 at hd
      rw [hx] at hd
      exact Prod.ext hx (by linear_combination hd)
    | some n =>
      letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      have hmn : m ≠ n := fun h => hde (congrArg some h)
      change p.2 - m * p.1 = q.2 - m * q.1 at hd
      change p.2 - n * p.1 = q.2 - n * q.1 at he
      have hz : (m - n) * (p.1 - q.1) = 0 := by linear_combination he - hd
      have hx := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hmn))
      rw [hx] at hd
      exact Prod.ext hx (by linear_combination hd)

end OMA.P_mse_69325

open OMA.P_mse_69325

theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  constructor
  · exact ⟨group, group_card, fun _ _ => group_unique⟩
  · intro D _ g hg
    let p : Golfer := (0, 0)
    let partners (d : D) := (Finset.univ.filter fun q => g d q = g d p).erase p
    have hsize (d : D) : (partners d).card = 4 := by
      dsimp [partners]
      rw [Finset.card_erase_of_mem (by simp), hg.1]
    have hdisjoint : ((Finset.univ : Finset D) : Set D).PairwiseDisjoint partners := by
      intro d _ e _ hde
      apply Finset.disjoint_left.mpr
      intro q hqd hqe
      obtain ⟨hqp, hqd⟩ := Finset.mem_erase.mp hqd
      have hqe' := (Finset.mem_erase.mp hqe).2
      exact hqp (hg.2 d e hde q p (Finset.mem_filter.mp hqd).2 (Finset.mem_filter.mp hqe').2)
    have hsub : Finset.univ.biUnion partners ⊆ Finset.univ.erase p := by
      intro q hq
      obtain ⟨d, _, hqd⟩ := Finset.mem_biUnion.mp hq
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hqd).1, Finset.mem_univ _⟩
    have htotal : (Finset.univ.erase p).card = 24 := by decide
    have hb := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisjoint, htotal] at hb
    simp [hsize] at hb
    omega
