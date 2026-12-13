import OMAStatements.S_mo_368381

open OMA.S_mo_368381 Filter

theorem OMA.solution : type_of% @OMA.S_mo_368381.main := by
  intro U hU
  let embed : ℝ →+* Germ (U : Filter ℕ) ℝ :=
    { toFun := Germ.const
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let f : ℕ → ℝ := fun n => (n : ℝ) + 1
  have grow (r : ℝ) : ∀ᶠ n in (U : Filter ℕ), r < f n := by
    obtain ⟨N, hN⟩ := exists_nat_gt r
    have hAtTop : (U : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hU
    have hTail : ∀ᶠ n in (U : Filter ℕ), N ≤ n :=
      hAtTop (eventually_ge_atTop N)
    exact hTail.mono fun n hn =>
      hN.trans_le ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  have hω (r : ℝ) : embed r < (f : Germ (U : Filter ℕ) ℝ) :=
    Germ.coe_lt.mpr (grow r)
  refine ⟨embed, fun _ _ h => Germ.const_lt h, ?_, ?_, ⟨f, hω⟩⟩
  · intro hs
    obtain ⟨r, hr⟩ := hs (f : Germ (U : Filter ℕ) ℝ)
    exact (ne_of_lt (hω r)) hr
  · let g : ℕ → ℝ := fun n => (f n)⁻¹
    have hf (n : ℕ) : 0 < f n := Nat.cast_add_one_pos n
    refine ⟨g, Germ.coe_pos.mpr (Eventually.of_forall fun n => inv_pos.mpr (hf n)), ?_⟩
    intro r hr
    exact Germ.coe_lt.mpr ((grow r⁻¹).mono fun n hn => (inv_lt_comm₀ (hf n) hr).mpr hn)
