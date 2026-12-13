import OMAStatements.S_mo_74049
import Mathlib.Algebra.Group.Units.Equiv

open OMA.S_mo_74049

theorem OMA.solution : type_of% @OMA.S_mo_74049.main := by
  intro H k V _ _ _ _ _ _ _ hcard
  have hleft (h : H) (v : V) : h • avgMap H k V v = avgMap H k V v := by
    change h • ((Fintype.card H : k)⁻¹ • ∑ g : H, g • v) =
      (Fintype.card H : k)⁻¹ • ∑ g : H, g • v
    rw [← smul_comm (Fintype.card H : k)⁻¹ h]
    congr 1
    calc
      h • (∑ g : H, g • v) = ∑ g : H, (h * g) • v := by
        simp_rw [mul_smul]
        exact
          map_sum (DistribSMul.toAddMonoidHom V h) (fun g : H => g • v) Finset.univ
      _ = ∑ g : H, g • v := Equiv.sum_comp (Equiv.mulLeft h) (fun g : H => g • v)
  have hright (h : H) (v : V) : avgMap H k V (h • v) = avgMap H k V v := by
    change (Fintype.card H : k)⁻¹ • (∑ g : H, g • (h • v)) =
      (Fintype.card H : k)⁻¹ • ∑ g : H, g • v
    simp_rw [← mul_smul]
    rw [show (∑ g : H, (g * h) • v) = ∑ g : H, g • v from
      Equiv.sum_comp (Equiv.mulRight h) (fun g : H => g • v)]
  have hfix (v : V) (hv : ∀ h : H, h • v = v) : avgMap H k V v = v := by
    change (Fintype.card H : k)⁻¹ • (∑ h : H, h • v) = v
    simp_rw [hv]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, inv_mul_cancel₀ hcard, one_smul]
  refine ⟨fun v => hfix _ (fun h => hleft h v), ?_, fun h v => ⟨hleft h v, hright h v⟩⟩
  intro v
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩ h
    exact hleft h w
  · intro hv
    exact ⟨v, hfix v hv⟩
