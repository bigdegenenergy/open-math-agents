import OMAStatements.S_mo_385762

open OMA.S_mo_385762

theorem OMA.solution : type_of% @OMA.S_mo_385762.main := by
  intro X H _ _ _ feature _ R κ δ η hR hκ S hS Q hQ
  classical
  let qz : ℝ → ℝ := fun z => if h : ∃ q ∈ Q, |z - q| ≤ η then Classical.choose h else 0
  have hqz : ∀ z : ℝ, |z| ≤ κ * R → qz z ∈ Q ∧ |z - qz z| ≤ η := by
    intro z hz
    have h := hQ z hz
    simp only [qz, dif_pos h]
    exact Classical.choose_spec h
  have hval : ∀ (x : X) (f : H), ‖f‖ ≤ R → |value feature f x| ≤ κ * R := by
    intro x f hf
    unfold value
    calc |inner ℝ (feature x) f| ≤ ‖feature x‖ * ‖f‖ := abs_real_inner_le_norm _ _
      _ ≤ κ * R := mul_le_mul (hκ x) hf (norm_nonneg _) ((norm_nonneg _).trans (hκ x))
  let sec : (S → Q) → H := fun p =>
    if h : ∃ f : H, ‖f‖ ≤ R ∧ ∀ s : S, qz (value feature f s) = (p s : ℝ) then
      Classical.choose h else 0
  refine ⟨Finset.univ.image sec, ?_, ?_, ?_⟩
  · calc (Finset.univ.image sec).card ≤ (Finset.univ : Finset (S → Q)).card :=
          Finset.card_image_le
      _ = Q.card ^ S.card := by simp [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
  · intro g hg
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hg
    by_cases h : ∃ f : H, ‖f‖ ≤ R ∧ ∀ s : S, qz (value feature f s) = (p s : ℝ)
    · simp only [sec, dif_pos h]
      exact (Classical.choose_spec h).1
    · simp only [sec, dif_neg h, norm_zero]
      exact hR
  · intro f hf
    let p : S → Q := fun s => ⟨qz (value feature f s), (hqz _ (hval _ f hf)).1⟩
    have h : ∃ f' : H, ‖f'‖ ≤ R ∧ ∀ s : S, qz (value feature f' s) = (p s : ℝ) :=
      ⟨f, hf, fun s => rfl⟩
    refine ⟨sec p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩, ?_⟩
    have hsec : sec p = Classical.choose h := by simp only [sec, dif_pos h]
    obtain ⟨hgR, hgp⟩ := Classical.choose_spec h
    rw [hsec]
    set g := Classical.choose h
    intro x
    obtain ⟨s, hsS, hxs⟩ := hS x
    have e1 := (hqz _ (hval s f hf)).2
    have e2 := (hqz _ (hval s g hgR)).2
    have heq : qz (value feature g s) = qz (value feature f s) := hgp ⟨s, hsS⟩
    have hfg : ‖f - g‖ ≤ 2 * R := by
      calc ‖f - g‖ ≤ ‖f‖ + ‖g‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    have key : value feature f x - value feature g x
        = inner ℝ (feature x - feature s) (f - g)
          + (value feature f s - value feature g s) := by
      simp only [value, inner_sub_left, inner_sub_right]
      ring
    have hin : |inner ℝ (feature x - feature s) (f - g)| ≤ 2 * R * δ := by
      calc _ ≤ ‖feature x - feature s‖ * ‖f - g‖ := abs_real_inner_le_norm _ _
        _ ≤ δ * (2 * R) := mul_le_mul hxs hfg (norm_nonneg _) ((norm_nonneg _).trans hxs)
        _ = 2 * R * δ := by ring
    have hs2 : |value feature f s - value feature g s| ≤ 2 * η := by
      have : value feature f s - value feature g s
          = (value feature f s - qz (value feature f s))
            - (value feature g s - qz (value feature g s)) := by
        rw [heq]
        ring
      rw [this]
      calc _ ≤ |value feature f s - qz (value feature f s)|
            + |value feature g s - qz (value feature g s)| := abs_sub _ _
        _ ≤ 2 * η := by linarith
    rw [key]
    calc _ ≤ |inner ℝ (feature x - feature s) (f - g)|
          + |value feature f s - value feature g s| := abs_add_le _ _
      _ ≤ 2 * η + 2 * R * δ := by linarith
