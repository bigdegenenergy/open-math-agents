import OMAStatements.S_mo_82224

open OMA.S_mo_82224

namespace OMA.P_mo_82224

theorem card_graph (K : Type) [Field K] (a : K) :
    Nat.card {q : K × K // q.1 = a * q.2 ^ 2} = Nat.card K :=
  Nat.card_congr {
    toFun := fun q => q.val.2
    invFun := fun z => ⟨(a * z ^ 2, z), rfl⟩
    left_inv := fun q => Subtype.ext (Prod.ext q.property.symm rfl)
    right_inv := fun _ => rfl
  }

theorem card_points_one (K : Type) [Field K] [Finite K] :
    Nat.card (points K 1) = Nat.card K + 1 := by
  have hz : Nat.card {z : K // (1 : K) * z ^ 2 = 0} = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, by simp⟩, fun z => Subtype.ext ?_⟩
    exact sq_eq_zero_iff.mp (by simpa only [one_mul] using z.property)
  have he : Nat.card {_pt : Unit // (1 : K) = 0} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun pt => one_ne_zero pt.property⟩)
  simp only [points, Nat.card_sum, card_graph, hz, he, add_zero]

theorem card_points_zero (K : Type) [Field K] [Finite K] :
    Nat.card (points K 0) = Nat.card K + Nat.card K + 1 := by
  have hz : Nat.card {z : K // (0 : K) * z ^ 2 = 0} = Nat.card K :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => zero_mul _))
  have hu : Nat.card {_pt : Unit // True} = 1 :=
    Nat.card_of_subsingleton ⟨(), trivial⟩
  simp only [points, Nat.card_sum, card_graph, hz, hu, add_assoc]

end OMA.P_mo_82224

open OMA.P_mo_82224

theorem OMA.solution : type_of% @OMA.S_mo_82224.main := by
  intro p hp
  have hc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨⟨hc, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z
    rw [← mul_assoc, mul_comm x (p : ℂ), mul_assoc]
    exact ⟨fun h => congrArg (fun w : ℂ => (p : ℂ) * w) h, mul_left_cancel₀ hc⟩
  · rintro ⟨x, y, z, hn, _, hy, hx, hd⟩
    have hz : z = 0 :=
      (mul_eq_zero.mp hd).resolve_left (mul_ne_zero (by norm_num) hc)
    simp [hx, hy, hz] at hn
  · exact ⟨0, 0, 1, by simp⟩
  · intro r _ K _ _ _ hcard
    have hcast : (p : K) = 0 := CharP.cast_eq_zero K p
    have hpow : 0 < p ^ r := pow_pos hp.pos _
    refine ⟨?_, ?_, ?_, congrArg (points K) hcast⟩
    · rw [card_points_one, hcard]
      simp [poleSum, add_comm]
    · rw [hcast, card_points_zero, hcard]
      simp only [poleSum, one_pow]
      omega
    · simp only [poleSum, one_pow, one_mul]
      omega
