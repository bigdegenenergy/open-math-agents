import OMAStatements.S_mo_510493
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt

open OMA.S_mo_510493
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_510493.main := by
  intro G k A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g
    hunit hf hg hfinj hgsurj hexact
  refine ⟨?_, ?_, ?_⟩
  · intro a ha h
    rw [← hf, ha h]
  · intro b hb
    constructor
    · intro hz
      obtain ⟨a, rfl⟩ := (hexact b).mp hz
      refine ⟨a, fun h => hfinj ?_, rfl⟩
      rw [hf]
      exact hb h
    · rintro ⟨a, _, ha⟩
      exact (hexact b).mpr ⟨a, ha⟩
  · intro c hc
    obtain ⟨b, rfl⟩ := hgsurj c
    obtain ⟨u, hu⟩ := hunit
    let r : k := ↑(u⁻¹ : kˣ)
    refine ⟨r • (∑ h : G, h • b), ?_, ?_⟩
    · intro h
      rw [smul_comm h r]
      congr 1
      simp only [Finset.smul_sum, smul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun x : G => x • b)
    · rw [g.map_smul, map_sum]
      simp_rw [hg, hc]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
        ← mul_smul, ← hu]
      exact (u.inv_mul ▸ one_smul k (g b))
