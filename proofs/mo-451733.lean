import OMAStatements.S_mo_451733

open OMA.S_mo_451733
open Polynomial IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_451733.main := by
  classical
  intro K L _ _ _ f hf hs hsplit
  letI : IsSplittingField K L f := hsplit
  letI : Normal K L := Normal.of_isSplittingField f
  letI : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  let roots : Finset L := (f.map (algebraMap K L)).roots.toFinset
  let field (x : L) := adjoin K ({x} : Set L)
  have root_iff (x : L) : x ∈ roots ↔ aeval x f = 0 := by
    change x ∈ (f.aroots L).toFinset ↔ _
    rw [Multiset.mem_toFinset, mem_aroots]
    exact and_iff_right hf.ne_zero
  have algebraic (x : L) (hx : x ∈ roots) : IsAlgebraic K x :=
    ⟨f, hf.ne_zero, (root_iff x).mp hx⟩
  have minpoly_eq (x : L) (hx : x ∈ roots) :
      minpoly K x = f * C f.leadingCoeff⁻¹ :=
    (minpoly.eq_of_irreducible hf ((root_iff x).mp hx)).symm
  have count (x : L) : rootQuantum K L f x = (roots.filter (· ∈ field x)).card := by
    unfold rootQuantum
    rfl
  have same (a b : L) (ha : a ∈ roots) (hb : b ∈ roots) :
      rootQuantum K L f a = rootQuantum K L f b := by
    have heval : aeval a (minpoly K b) = 0 := by
      rw [minpoly_eq b hb, ← minpoly_eq a ha]
      exact minpoly.aeval K a
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (algebraic b hb) heval
    have hmap : (field a).map σ.toAlgHom = field b := by
      simp [field, adjoin_map, hσ]
    rw [count, count]
    apply Finset.card_equiv σ.toEquiv
    intro x
    simp only [Finset.mem_filter, root_iff]
    change aeval x f = 0 ∧ x ∈ field a ↔ aeval (σ x) f = 0 ∧ σ x ∈ field b
    have hz : σ (aeval x f) = 0 ↔ aeval x f = 0 := σ.toRingEquiv.map_eq_zero_iff
    rw [aeval_algHom_apply σ x f, hz, ← hmap]
    exact and_congr_right fun _ => (map_mem_map (field a) σ.toAlgHom).symm
  constructor
  · intro a b ha hb
    exact same a b (Multiset.mem_toFinset.mpr ha) (Multiset.mem_toFinset.mpr hb)
  · intro a ha
    have ha' : a ∈ roots := Multiset.mem_toFinset.mpr ha
    have fiber (b : L) (hb : b ∈ roots) :
        (roots.filter (fun x => field x = field b)).card = rootQuantum K L f b := by
      rw [count]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      refine and_congr_right fun hx => ⟨fun h => ?_, fun h => ?_⟩
      · rw [← h]
        exact mem_adjoin_simple_self K x
      · apply IntermediateField.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr h)
        change Module.finrank K (adjoin K ({x} : Set L)) =
          Module.finrank K (adjoin K ({b} : Set L))
        rw [adjoin.finrank (algebraic x hx).isIntegral, adjoin.finrank (algebraic b hb).isIntegral,
          minpoly_eq x hx, minpoly_eq b hb]
    have total : roots.card = f.natDegree := by
      change (f.map (algebraMap K L)).roots.toFinset.card = _
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hs.map),
        ← (IsSplittingField.splits L f).natDegree_eq_card_roots, natDegree_map]
    have constant : ∀ B ∈ roots.image field,
        (roots.filter (fun x => field x = B)).card = rootQuantum K L f a := by
      intro B hB
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
      exact (fiber b hb).trans (same b a hb ha')
    have h := (Finset.card_eq_sum_card_image field roots).trans (Finset.sum_const_nat constant)
    exact ⟨(roots.image field).card, by rw [← total, h, Nat.mul_comm]⟩
