import OMAStatements.S_mo_474604
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Credit: @bigdegenenergy

Maps supported in the first coordinate block admit a graph perturbation: add a
small copy of the domain in the second block. The only remaining case is when
some coordinate of that second block, other than the last coordinate, is used.
-/

namespace OMA.R_mo_474604_R1

/-- The coordinate `n`-plane case, in every positive dimension. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    let D := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    let E := EuclideanSpace ℝ (Fin (2 * n))
    ∀ f : D → E, Continuous f →
      (∀ (x : D) (i : Fin (2 * n)), n ≤ i.val → f x i = 0) →
      ∀ ε : ℝ, 0 < ε →
        ∃ g : D → E, Topology.IsEmbedding g ∧ ∀ x, dist (g x) (f x) < ε

/-- The remaining hyperplane maps use at least one coordinate past the first block. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
    let D := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    let E := EuclideanSpace ℝ (Fin (2 * n))
    ∀ f : D → E, Continuous f →
      (∀ x, f x ⟨2 * n - 1, by omega⟩ = 0) →
      (∃ (x : D) (i : Fin (2 * n)), n ≤ i.val ∧ f x i ≠ 0) →
      ∀ ε : ℝ, 0 < ε →
        ∃ g : D → E, Topology.IsEmbedding g ∧ ∀ x, dist (g x) (f x) < ε

/-- A small copy of the input, in the unused coordinate block, separates points. -/
theorem graph_case : H1 := by
  classical
  intro n _ D E f hf hz ε hε
  let p : D → E := fun x => WithLp.toLp 2 (fun i : Fin (2 * n) =>
    if hi : n ≤ i.val then x.val ⟨i.val - n, by omega⟩ else 0)
  have hp : Continuous p := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    by_cases hi : n ≤ i.val
    · simp only [dif_pos hi]
      exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨i.val - n, by omega⟩).comp
        (continuous_subtype_val : Continuous (fun x : D => x.val))
    · simp only [dif_neg hi]
      exact continuous_const
  have hcompact : CompactSpace D :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  obtain ⟨M, hM⟩ := (isCompact_univ.image (hp.norm)).bddAbove
  let B : ℝ := max M 0 + 1
  have hB : 0 < B := by
    dsimp [B]
    linarith [le_max_right M (0 : ℝ)]
  let δ := ε / B
  have hδ : 0 < δ := div_pos hε hB
  let g : D → E := fun x => f x + δ • p x
  have hscaled : Continuous (fun x : D => δ • p x) := hp.const_smul δ
  have hg : Continuous g := hf.add hscaled
  have hginj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply PiLp.ext
    intro j
    let i : Fin (2 * n) := ⟨n + j.val, by omega⟩
    have hi : n ≤ i.val := by dsimp [i]; omega
    have hj : (⟨i.val - n, by omega⟩ : Fin n) = j := by
      apply Fin.ext
      dsimp [i]
      omega
    have he := congrArg (fun w : E => w i) hxy
    change f x i + δ * (if h : n ≤ i.val then x.val ⟨i.val - n, by omega⟩ else 0) =
        f y i + δ * (if h : n ≤ i.val then y.val ⟨i.val - n, by omega⟩ else 0) at he
    simp only [hz x i hi, hz y i hi, dif_pos hi, hj, zero_add] at he
    exact mul_left_cancel₀ hδ.ne' he
  refine ⟨g, (hg.isClosedEmbedding hginj).isEmbedding, ?_⟩
  intro x
  have hx : ‖p x‖ ≤ M := hM ⟨x, Set.mem_univ x, rfl⟩
  have hxB : ‖p x‖ < B := by
    dsimp [B]
    linarith [le_max_left M (0 : ℝ)]
  change dist (f x + δ • p x) (f x) < ε
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  calc
    δ * ‖p x‖ < δ * B := mul_lt_mul_of_pos_left hxB hδ
    _ = ε := div_mul_cancel₀ ε hB.ne'

theorem main : H1 → H2 → type_of% @OMA.S_mo_474604.main := by
  intro h1 h2 n hn D E f hf hh ε hε
  by_cases hz : ∀ (x : D) (i : Fin (2 * n)), n ≤ i.val → f x i = 0
  · exact h1 n hn f hf hz ε hε
  · push Not at hz
    obtain ⟨x, i, hi, hxi⟩ := hz
    have hlast : i ≠ (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) := by
      intro he
      apply hxi
      rw [he]
      exact hh x
    have hval : i.val ≠ 2 * n - 1 := fun he => hlast (Fin.ext he)
    have hn₂ : 2 ≤ n := by omega
    exact h2 n hn₂ f hf hh ⟨x, i, hi, hxi⟩ ε hε

end OMA.R_mo_474604_R1
