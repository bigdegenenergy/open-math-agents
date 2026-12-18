import OMAReductions.R_mo_459901_R1

open Filter OMA.S_mo_459901
open scoped Topology

-- Credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_459901_R1.H1 := by
  classical
  rintro X _ _ ⟨ι, f, hunc, hne, hpoint⟩ ⟨d, hd⟩
  let δ (i : ι) := @dist (Dual X) d.toDist (f i) 0
  have hpos (i : ι) : 0 < δ i := by
    letI : MetricSpace (Dual X) := d
    exact dist_pos.mpr (hne i)
  -- Each set of indices whose distances exceed a positive threshold is finite.
  have hfinite (ε : ℝ) (hε : 0 < ε) : {i : ι | ε ≤ δ i}.Finite := by
    by_contra hinf
    let e : ℕ ↪ {i : ι | ε ≤ δ i} := Set.Infinite.natEmbedding _ hinf
    let g : ℕ → ι := fun n => (e n).val
    have hg : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
    have ht : Tendsto g atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]
      exact hg.tendsto_cofinite
    have hlim : Tendsto (fun n => δ (g n)) atTop (𝓝 0) :=
      hd (fun n => f (g n)) (fun x => (hpoint x).comp ht)
    have hev : ∀ᶠ n in atTop, δ (g n) < ε :=
      hlim.eventually_lt_const hε
    obtain ⟨n, hn⟩ := hev.exists
    exact (not_lt_of_ge (e n).property) hn
  let S (n : ℕ) : Set ι := {i | 1 / ((n : ℝ) + 1) ≤ δ i}
  have hcover : (⋃ n, S n) = Set.univ := by
    apply Set.iUnion_eq_univ_iff.mpr
    intro i
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos i)
    exact ⟨n, le_of_lt hn⟩
  have hcount : (⋃ n, S n).Countable :=
    Set.countable_iUnion fun n => (hfinite _ (by positivity)).countable
  rw [hcover] at hcount
  exact hunc (Set.countable_univ_iff.mp hcount)
