import OMAReductions.R_mo_355481_R1

/-! Credit: @bigdegenenergy. -/

open OMA.S_mo_355481 (ArcSet HasCycleOfLength)

private def cycleArcs {n t : ℕ} (v : Fin (t + 1) ↪ Fin n) : ArcSet n :=
  Finset.univ.image (fun i => (v i, v (i + 1)))

private theorem cycleArcs_subset {n t : ℕ} (v : Fin (t + 1) ↪ Fin n) (B : ArcSet n) :
    cycleArcs v ⊆ B ↔ ∀ i : Fin (t + 1), (v i, v (i + 1)) ∈ B := by
  constructor
  · intro h i
    exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · intro h e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact h i

private theorem cycleArcs_card {n t : ℕ} (v : Fin (t + 1) ↪ Fin n) :
    (cycleArcs v).card = t + 1 := by
  have hinj : Function.Injective (fun i : Fin (t + 1) => (v i, v (i + 1))) := by
    intro i j hij
    exact v.injective (congrArg Prod.fst hij)
  unfold cycleArcs
  rw [Finset.card_image_of_injective _ hinj]
  simp

private theorem disjoint_cost {n : ℕ} (w : ℝ) (c : ℕ) (B : ArcSet n) (hc : B.card = c)
    (hd : Set.Pairwise {D : ArcSet n | D ⊆ B ∧
      ∃ (t : ℕ) (v : Fin (t + 1) ↪ Fin n), D = cycleArcs v} Disjoint)
    (hw : ∀ l : ℕ, HasCycleOfLength B l → w ≤ (l : ℝ)) :
    ∃ X : ArcSet n, X ⊆ B ∧ (∀ l : ℕ, ¬ HasCycleOfLength (B \ X) l) ∧
      (X.card : ℝ) * w ≤ (B.card : ℝ) := by
  induction c using Nat.strong_induction_on generalizing B with
  | h c ih =>
    by_cases hcycle : ∃ l, HasCycleOfLength B l
    · rcases hcycle with ⟨_, t, rfl, v, hv⟩
      let D := cycleArcs v
      have hDB : D ⊆ B := (cycleArcs_subset v B).2 hv
      have hDcard : D.card = t + 1 := cycleArcs_card v
      let a := (v 0, v (0 + 1))
      have haD : a ∈ D := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have hcards : (B \ D).card + D.card = B.card :=
        Finset.card_sdiff_add_card_eq_card hDB
      have hlt : (B \ D).card < c := by omega
      have hd' : Set.Pairwise {E : ArcSet n | E ⊆ B \ D ∧
          ∃ (s : ℕ) (u : Fin (s + 1) ↪ Fin n), E = cycleArcs u} Disjoint := by
        intro E hE F hF hEF
        exact hd ⟨hE.1.trans Finset.sdiff_subset, hE.2⟩
          ⟨hF.1.trans Finset.sdiff_subset, hF.2⟩ hEF
      have hw' : ∀ l : ℕ, HasCycleOfLength (B \ D) l → w ≤ (l : ℝ) := by
        rintro l ⟨s, rfl, u, hu⟩
        exact hw _ ⟨s, rfl, u, fun i => Finset.sdiff_subset (hu i)⟩
      obtain ⟨Y, hY, hacyc, hcost⟩ := ih _ hlt (B \ D) rfl hd' hw'
      refine ⟨insert a Y, ?_, ?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨hDB haD, hY.trans Finset.sdiff_subset⟩
      · rintro l ⟨s, rfl, u, hu⟩
        let E := cycleArcs u
        have hE : E ⊆ B \ insert a Y := (cycleArcs_subset u _).2 hu
        have hED : E ≠ D := by
          intro heq
          have h := Finset.mem_sdiff.mp (hE (heq ▸ haD))
          exact h.2 (Finset.mem_insert_self _ _)
        have hdisj : Disjoint E D := hd
          ⟨hE.trans Finset.sdiff_subset, s, u, rfl⟩ ⟨hDB, t, v, rfl⟩ hED
        apply hacyc (s + 1)
        refine ⟨s, rfl, u, (cycleArcs_subset u _).1 ?_⟩
        intro e he
        have hs := Finset.mem_sdiff.mp (hE he)
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hs.1, fun heD => Finset.disjoint_left.mp hdisj he heD⟩,
            fun heY => hs.2 (Finset.mem_insert_of_mem heY)⟩
      · have haY : a ∉ Y := fun ha => (Finset.mem_sdiff.mp (hY ha)).2 haD
        have hwD : w ≤ (D.card : ℝ) := by
          rw [hDcard]
          exact hw _ ⟨t, rfl, v, hv⟩
        have hcardsR : ((B \ D).card : ℝ) + (D.card : ℝ) = (B.card : ℝ) := by
          exact_mod_cast hcards
        rw [Finset.card_insert_of_notMem haY, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        calc
          (Y.card : ℝ) * w + w ≤ ((B \ D).card : ℝ) + (D.card : ℝ) :=
            add_le_add hcost hwD
          _ = (B.card : ℝ) := hcardsR
    · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
      · simpa using fun l h => hcycle ⟨l, h⟩
      · simp

theorem OMA.solution : OMA.R_mo_355481_R1.H1 := by
  classical
  intro n A k hk hg hd
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hw : ∀ l : ℕ, HasCycleOfLength A l → (A.card : ℝ) / k ≤ (l : ℝ) := by
    intro l hl
    exact (div_le_iff₀ hkpos).2 (by simpa [mul_comm] using hg l hl)
  obtain ⟨X, hX, hacyc, hcost⟩ := disjoint_cost ((A.card : ℝ) / k) A.card A rfl hd hw
  refine ⟨X, hX, hacyc, ?_⟩
  by_cases hA : A.card = 0
  · have hzero : X.card = 0 := Nat.eq_zero_of_le_zero (hA ▸ Finset.card_le_card hX)
    simpa [hzero] using le_trans (zero_le_one : (0 : ℝ) ≤ 1) hk
  · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hA)
    have hpos : 0 < (A.card : ℝ) / k := div_pos hApos hkpos
    apply le_of_mul_le_mul_right _ hpos
    calc
      (X.card : ℝ) * ((A.card : ℝ) / k) ≤ (A.card : ℝ) := hcost
      _ = k * ((A.card : ℝ) / k) := by rw [mul_comm, div_mul_cancel₀ _ hkpos.ne']
