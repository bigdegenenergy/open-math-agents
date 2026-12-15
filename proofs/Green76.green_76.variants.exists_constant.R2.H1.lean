import OMAReductions.R_Green76_green_76_variants_exists_constant_R2
import Mathlib.Data.Finset.Sort

-- Credit: @bigdegenenergy

/-- Choose the points at odd zero-based indices in increasing order of first coordinate. -/
theorem OMA.solution : OMA.R_Green76_green_76_variants_exists_constant_R2.H1 := by
  classical
  intro A y hA
  let X := A.image Prod.fst
  let e : Fin X.card ≃o X := X.orderIsoOfFin rfl
  let f : Fin X.card → ℝ × ℝ := fun i => (↑(e i), y)
  have hf : ∀ i, f i ∈ A := by
    intro i
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (e i).property
    have hpf : p = f i := Prod.ext heq (hA p hp)
    exact hpf ▸ hp
  have hsurj : ∀ p ∈ A, ∃ i, f i = p := by
    intro p hp
    let x : X := ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    refine ⟨e.symm x, Prod.ext ?_ (hA p hp).symm⟩
    exact congrArg Subtype.val (e.apply_symm_apply x)
  have hfmono : Monotone f := by
    intro i j hij
    exact ⟨e.monotone hij, le_rfl⟩
  let g (t : Fin (X.card / 2)) : Fin X.card := ⟨2 * t.val + 1, by
    have ht := t.isLt
    omega⟩
  let T : Finset (Fin (X.card / 2)) := Finset.univ
  let B := T.image (fun t => f (g t))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
    exact hf (g t)
  · calc
      B.card ≤ T.card := Finset.card_image_le
      _ = X.card / 2 := by simp [T]
      _ ≤ A.card / 2 := Nat.div_le_div_right Finset.card_image_le
  · intro a b hab
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hab
    obtain ⟨hpA, hpR⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqA, hqR⟩ := Finset.mem_filter.mp hq
    obtain ⟨i, rfl⟩ := hsurj p hpA
    obtain ⟨j, rfl⟩ := hsurj q hqA
    have hit {u v : Fin X.card} (huv : u < v)
        (hu : f u ∈ Set.Icc a b) (hv : f v ∈ Set.Icc a b) :
        ∃ p ∈ B, p ∈ Set.Icc a b := by
      have huv' : u.val < v.val := huv
      have hv' := v.isLt
      let t : Fin (X.card / 2) := ⟨u.val / 2, by omega⟩
      have hut : u ≤ g t := by
        change u.val ≤ 2 * (u.val / 2) + 1
        omega
      have htv : g t ≤ v := by
        change 2 * (u.val / 2) + 1 ≤ v.val
        omega
      exact ⟨f (g t), Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩,
        hu.1.trans (hfmono hut), (hfmono htv).trans hv.2⟩
    rcases lt_or_gt_of_ne (fun h : i = j => hpq (congrArg f h)) with hij | hji
    · exact hit hij hpR hqR
    · exact hit hji hqR hpR
