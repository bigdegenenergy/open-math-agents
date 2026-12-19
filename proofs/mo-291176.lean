import OMAStatements.S_mo_291176

/-!
Proof of the construction for mo-291176.
Credit: @bigdegenenergy
-/

open MeasureTheory
open scoped ENNReal

namespace MoAux291176
open OMA.S_mo_291176

lemma norm_l1 {α : Type} (f : Abs α) : ‖f‖ = ∑' k, ‖f k‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp) f]
  simp

lemma besov_of_le {p q : ℝ≥0∞} {s : ℝ} {a x : Idx → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ i, |x i| ≤ C * a i) (ha : besov p q s a) : besov p q s x := by
  obtain ⟨r, hr, hb⟩ := ha
  refine ⟨C • r, hr.const_smul C, fun j => ?_⟩
  have hrow : 0 < row p s j := Real.rpow_pos_of_pos (by norm_num) _
  calc eLpNorm (fun k : ℤ => row p s j * x (j,k)) p Measure.count
      ≤ eLpNorm (C • fun k : ℤ => row p s j * a (j,k)) p Measure.count := by
        apply eLpNorm_mono_real
        intro k
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hrow]
        nlinarith [hx (j,k)]
    _ ≤ ‖C‖ₑ * eLpNorm (fun k : ℤ => row p s j * a (j,k)) p Measure.count :=
        eLpNorm_const_smul_le
    _ ≤ ‖C‖ₑ * ENNReal.ofReal (r j) := by gcongr; exact hb j
    _ = ENNReal.ofReal ((C • r) j) := by
        rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hC, Real.enorm_eq_ofReal hC]

lemma hBK : ∀ _ : Idx × Idx, ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ ((1 : NNReal) : ℝ) :=
  fun _ => by simpa using ContinuousLinearMap.opNorm_mul_le ℝ ℝ

noncomputable def P0 : Coeff →L[ℝ] Abs (Idx × Idx) →L[ℝ] ℝ :=
  lp.dualPairing (p := ⊤) (q := 1) (fun _ : Idx × Idx => ContinuousLinearMap.mul ℝ ℝ) hBK

lemma P0_norm : ‖P0‖ ≤ 1 := by
  unfold P0
  exact (lp.norm_dualPairing (p := ⊤) (q := 1)
    (fun _ : Idx × Idx => ContinuousLinearMap.mul ℝ ℝ) hBK).trans (by simp)

lemma P0_apply (z : Coeff) (w : Abs (Idx × Idx)) : P0 z w = ∑' k, z k * w k := by
  simp [P0, lp.dualPairing_apply]

lemma P0_bound (z : Coeff) (w : Abs (Idx × Idx)) : |P0 z w| ≤ ‖z‖ * ‖w‖ := by
  have h1 := P0_norm
  calc |P0 z w| = ‖P0 z w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖P0 z‖ * ‖w‖ := (P0 z).le_opNorm w
    _ ≤ (‖P0‖ * ‖z‖) * ‖w‖ := by gcongr; exact P0.le_opNorm z
    _ ≤ (1 * ‖z‖) * ‖w‖ := by gcongr
    _ = ‖z‖ * ‖w‖ := by ring

end MoAux291176

open MoAux291176 in
theorem OMA.solution : type_of% @OMA.S_mo_291176.main := by
  intro p q P Q s t hp hq hP hQ a b ha hb hbs hbt ψ l r hl hlr hdense A B T hA hB' hT
  have hT1 : ∀ i j z, P0 z (T (l (ψ i) (ψ j))) = z (i,j) * (a i * b j) := by
    intro i j z
    rw [P0_apply, tsum_eq_single (i,j)]
    · rw [hT, hA, hB']; simp
    · rintro ⟨i', j'⟩ hne
      rw [hT, hA, hB']
      by_cases h1 : i' = i
      · subst h1
        have : j' ≠ j := fun h => hne (by rw [h])
        simp [this]
      · simp [h1]
  let L : OMA.S_mo_291176.Coeff →ₗ[ℝ] StrongDual ℝ OMA.S_mo_291176.S₂ :=
    { toFun := fun z => (P0 z).comp T
      map_add' := fun z w => by ext F; simp
      map_smul' := fun c z => by ext F; simp }
  have hL : ∀ z F, L z F = P0 z (T F) := fun z F => rfl
  have hLt : ∀ z i j, L z (l (ψ i) (ψ j)) = z (i,j) * (a i * b j) := fun z i j => hT1 i j z
  have hrowN : ∀ i φ, ‖T (l (ψ i) φ)‖ = a i * ‖B φ‖ := by
    intro i φ
    rw [norm_l1, norm_l1, ← tsum_mul_left]
    have hinj : Function.Injective (fun j : OMA.S_mo_291176.Idx => (i, j)) :=
      fun j₁ j₂ h => (Prod.mk.inj h).2
    have key := Function.Injective.tsum_eq (f := fun k => ‖T (l (ψ i) φ) k‖) hinj (by
      intro k hk
      obtain ⟨i', j'⟩ := k
      by_cases h : i' = i
      · subst h; exact ⟨j', rfl⟩
      · exfalso; apply hk; simp only []; rw [hT, hA]; simp [h])
    rw [← key]
    congr 1; funext j
    simp only []
    rw [hT, hA]; simp [abs_of_pos (ha i)]
  have hcolN : ∀ j φ, ‖T (l φ (ψ j))‖ = ‖A φ‖ * b j := by
    intro j φ
    rw [norm_l1, norm_l1, ← tsum_mul_right]
    have hinj : Function.Injective (fun i : OMA.S_mo_291176.Idx => (i, j)) :=
      fun j₁ j₂ h => (Prod.mk.inj h).1
    have key := Function.Injective.tsum_eq (f := fun k => ‖T (l φ (ψ j)) k‖) hinj (by
      intro k hk
      obtain ⟨i', j'⟩ := k
      by_cases h : j' = j
      · subst h; exact ⟨i', rfl⟩
      · exfalso; apply hk; simp only []; rw [hT, hB']; simp [h])
    rw [← key]
    congr 1; funext i
    simp only []
    rw [hT, hB']; simp [abs_of_pos (hb j)]
  refine ⟨L, ?_, hLt, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero L).mpr ?_
    intro z hz
    ext k
    obtain ⟨i, j⟩ := k
    have h0 : z (i,j) * (a i * b j) = 0 := by rw [← hLt, hz]; rfl
    have hab : a i * b j ≠ 0 := (mul_pos (ha i) (hb j)).ne'
    rcases mul_eq_zero.mp h0 with h | h
    · simpa using h
    · exact absurd h hab
  · intro F
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨‖z‖, norm_nonneg _, fun i j => ?_⟩
      rw [hLt, norm_mul, Real.norm_of_nonneg (mul_pos (ha i) (hb j)).le]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero z (i,j))
        (mul_pos (ha i) (hb j)).le
    · rintro ⟨M, hM0, hM⟩
      have hmem : Memℓp (fun k : OMA.S_mo_291176.Idx × OMA.S_mo_291176.Idx =>
          F (l (ψ k.1) (ψ k.2)) / (a k.1 * b k.2)) ⊤ := by
        apply memℓp_infty
        refine ⟨M, ?_⟩
        rintro _ ⟨k, rfl⟩
        have hab := mul_pos (ha k.1) (hb k.2)
        simp only [norm_div, Real.norm_of_nonneg hab.le]
        rw [div_le_iff₀ hab]
        exact hM k.1 k.2
      refine ⟨⟨_, hmem⟩, ?_⟩
      apply ContinuousLinearMap.ext_on hdense
      rintro _ ⟨⟨i, j⟩, rfl⟩
      show L _ (l (ψ i) (ψ j)) = F (l (ψ i) (ψ j))
      rw [hLt]
      have hab := (mul_pos (ha i) (hb j)).ne'
      show F (l (ψ i) (ψ j)) / (a i * b j) * (a i * b j) = _
      rw [div_mul_cancel₀ _ hab]
  · intro z φ
    constructor
    · apply besov_of_le (C := ‖z‖ * ‖B φ‖) (by positivity) _ hbs
      intro i
      show |L z (r φ (ψ i))| ≤ _
      rw [← hlr, hL]
      refine (P0_bound z _).trans ?_
      rw [hrowN]
      apply le_of_eq; ring
    · apply besov_of_le (C := ‖z‖ * ‖A φ‖) (by positivity) _ hbt
      intro j
      show |L z (l φ (ψ j))| ≤ _
      rw [hL]
      refine (P0_bound z _).trans ?_
      rw [hcolN]
      apply le_of_eq; ring
