import OMAStatements.S_mo_468034
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card

open OMA.S_mo_468034
open scoped BigOperators

namespace OMA.P_mo_468034

theorem update_eq {R : Type} {d : ℕ} [DecidableEq (Fin d)] (m : Fin d → Fin d → R) (i : Fin d)
    (v : Fin d → R) : Function.update m i v = updateSlot m i v := by
  ext j k
  by_cases h : j = i
  · subst j
    simp [updateSlot]
  · simp [Function.update_of_ne h, updateSlot, h]

theorem blowup {R : Type} [CommRing R] (d : ℕ) (hd : 1 ≤ d)
    (ω : (Fin d → Fin d → R) → R) (u : Fin d → R)
    (h : IsAltMultilinear d ω) :
    ω (blowupPullback u) = (u ⟨0, by omega⟩) ^ (d - 1) * ω (stdBasis d) := by
  let f : AlternatingMap R (Fin d → R) R (Fin d) :=
    { toFun := ω
      map_update_add' := by
        intro _ m i x y
        simp only [update_eq]
        exact h.1 m i x y
      map_update_smul' := by
        intro _ m i r x
        simp only [update_eq]
        exact h.2.1 m i r x
      map_eq_zero_of_eq' := fun m i j heq hne => h.2.2 m i j hne heq }
  let z : Fin d := ⟨0, by omega⟩
  let c : Fin d → R := fun i => if i = z then 1 else u z
  let b : Fin d → Fin d → R := fun i => c i • stdBasis d i
  let m : Finset (Fin d) → Fin d → Fin d → R := fun s i =>
    if i ∈ s then u i • stdBasis d z + b i else b i
  have bz : b z = stdBasis d z := by simp [b, c]
  have remove : ∀ s, z ∉ s → f (m s) = f b := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [m]
    | @insert i s hi ih =>
      intro hz
      have hiz : i ≠ z := by
        intro e
        subst i
        exact hz (Finset.mem_insert_self _ _)
      have hzs : z ∉ s := fun hm => hz (Finset.mem_insert_of_mem hm)
      have hzval : m s z = stdBasis d z := by simp [m, hzs, bz]
      have ha : m (insert i s) = Function.update (m s) i (u i • stdBasis d z + b i) := by
        funext j
        by_cases e : j = i
        · subst j
          simp [m]
        · simp [m, Function.update_of_ne e, Finset.mem_insert, e]
      have hb : Function.update (m s) i (b i) = m s := by
        funext j
        by_cases e : j = i
        · subst j
          simp [m, hi]
        · simp [Function.update_of_ne e]
      rw [ha, f.map_update_add, f.map_update_smul, ← hzval,
        f.map_update_self (m s) hiz, smul_zero, zero_add, hb, ih hzs]
  have hm : blowupPullback u = m (Finset.univ.erase z) := by
    funext i
    by_cases e : i = z
    · subst i
      simp [blowupPullback, m, bz, z]
    · have hn : i.val ≠ 0 := fun he => e (Fin.ext he)
      simp [blowupPullback, hn, m, b, c, e, z, vecAdd, vecSmul]
      rfl
  have hc : (∏ i, c i) = (u z) ^ (d - 1) := by
    have hz : z ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    rw [← Finset.prod_erase_mul _ _ hz]
    have hprod : (∏ i ∈ Finset.univ.erase z, c i) =
        ∏ _i ∈ Finset.univ.erase z, u z := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [c, (Finset.mem_erase.mp hi).1]
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem hz]
    simp [c]
  change f (blowupPullback u) = (u z) ^ (d - 1) * f (stdBasis d)
  rw [hm, remove _ (Finset.notMem_erase _ _)]
  change f (fun i => c i • stdBasis d i) = _
  rw [f.map_smul_univ, hc]
  rfl

end OMA.P_mo_468034

theorem OMA.solution : type_of% @OMA.S_mo_468034.main := by
  refine ⟨?_, OMA.P_mo_468034.blowup, ?_⟩
  · intro PrimeX PrimeY G _ strict ordX ordY KX hStarKX KY hval hstrict hunit hpull hform
    have hzero (D : PrimeY) : ordY D 1 = 0 := by
      have hh := hval D 1 1
      rw [one_mul] at hh
      omega
    have hinv (D : PrimeY) (g : G) : ordY D g⁻¹ = -ordY D g := by
      have hh := hval D g g⁻¹
      simpa [hzero, eq_neg_iff_add_eq_zero, add_comm] using hh.symm
    have hsub (D : PrimeY) (g k : G) :
        ordY D (g * k⁻¹) = ordY D g - ordY D k := by
      rw [hval, hinv, sub_eq_add_neg]
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      refine ⟨v * u⁻¹, fun D => ?_⟩
      simp only [hsub]
      omega
    · obtain ⟨ωY, ⟨g, hg⟩, hω⟩ := hform
      refine ⟨fun D => ωY D - hStarKX D, ?_, g, fun D => ?_⟩
      · rintro D ⟨P, rfl⟩
        simp only [hω, hpull, sub_self]
      · have he := hg D
        dsimp only
        omega
    · rintro E₁ E₂ h₁ h₂ ⟨g, hg⟩ ⟨k, hk⟩
      have hx (P : PrimeX) : ordX P (g * k⁻¹) = 0 := by
        rw [← hstrict, hsub, ← hg, ← hk, h₁ _ ⟨P, rfl⟩, h₂ _ ⟨P, rfl⟩, sub_self]
      funext D
      have he := hunit _ hx D
      rw [hsub, ← hg, ← hk] at he
      omega
  · rintro R M N _ _ act actN η hz ⟨h₁, h₂, hdiag⟩ ⟨g, hg⟩ x y
    obtain ⟨r, rfl⟩ := hg x
    obtain ⟨s, rfl⟩ := hg y
    rw [h₁, h₂, hdiag, hz, hz]
