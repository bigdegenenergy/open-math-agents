import OMAStatements.S_mo_409443
import Mathlib.Tactic

open OMA.S_mo_409443
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_409443.main := by
  intro r R lam Lam a c u u' η η' hr hrR hlam hlamLam ha hcut hder
    hac hcc huc huc' hηc hηc' hweak
  have hleft : -R ≤ -r := by linarith
  have hmid : -r ≤ r := by linarith
  have hright : r ≤ R := hrR.le
  have hgap : 0 < R - r := sub_pos.mpr hrR
  have hLam : 0 ≤ Lam := hlam.le.trans hlamLam
  let f := fun x : ℝ =>
    a x * u' x * (2 * η x * η' x * u x + (η x) ^ 2 * u' x) +
      c x * u x * ((η x) ^ 2 * u x)
  let K := Lam * (1 / (R - r)) ^ 2
  have hf : ContinuousOn f (Set.Icc (-R) R) :=
    ((hac.mul huc').mul
      ((((continuousOn_const.mul hηc).mul hηc').mul huc).add
        ((hηc.pow 2).mul huc'))).add
      ((hcc.mul huc).mul ((hηc.pow 2).mul huc))
  change (∫ x in (-R)..R, f x) = 0 at hweak
  have hsLeft : Set.Icc (-R) (-r) ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc le_rfl (hmid.trans hright)
  have hsMid : Set.Icc (-r) r ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc hleft hright
  have hsRight : Set.Icc r R ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc (hleft.trans hmid) le_rfl
  have hfLeft : IntervalIntegrable f volume (-R) (-r) :=
    (hf.mono hsLeft).intervalIntegrable_of_Icc hleft
  have hfMid : IntervalIntegrable f volume (-r) r :=
    (hf.mono hsMid).intervalIntegrable_of_Icc hmid
  have hfRight : IntervalIntegrable f volume r R :=
    (hf.mono hsRight).intervalIntegrable_of_Icc hright
  have hshell (x : ℝ) (hx : x ∈ Set.Icc (-R) R) : -K * (u x)^2 ≤ f x := by
    obtain ⟨hax, haLam, hcx⟩ := ha x hx
    have ha0 := hlam.le.trans hax
    have hηsq : (η' x)^2 ≤ (1 / (R - r))^2 := by
      rw [← sq_abs (η' x)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hder x hx)
    have habound : a x * (η' x)^2 ≤ K :=
      mul_le_mul haLam hηsq (sq_nonneg _) hLam
    have hbound := mul_le_mul_of_nonneg_right habound (sq_nonneg (u x))
    have hsq := mul_nonneg ha0 (sq_nonneg (η x * u' x + η' x * u x))
    have hc0 := mul_nonneg hcx (sq_nonneg (η x * u x))
    dsimp [f]
    nlinarith only [hbound, hsq, hc0]
  have hcore (x : ℝ) (hx : x ∈ Set.Icc (-r) r) : lam * (u' x)^2 ≤ f x := by
    obtain ⟨hax, _, hcx⟩ := ha x (hsMid hx)
    obtain ⟨h1, h0⟩ := hcut x hx
    have hbound := mul_le_mul_of_nonneg_right hax (sq_nonneg (u' x))
    have hc0 := mul_nonneg hcx (sq_nonneg (u x))
    simp only [f, h1, h0]
    nlinarith only [hbound, hc0]
  have hshellc : ContinuousOn (fun x => -K * (u x)^2) (Set.Icc (-R) R) :=
    continuousOn_const.mul (huc.pow 2)
  have hleftInt := intervalIntegral.integral_mono_on hleft
    ((hshellc.mono hsLeft).intervalIntegrable_of_Icc hleft) hfLeft
    (fun x hx => hshell x (hsLeft hx))
  have hrightInt := intervalIntegral.integral_mono_on hright
    ((hshellc.mono hsRight).intervalIntegrable_of_Icc hright) hfRight
    (fun x hx => hshell x (hsRight hx))
  have hcorec : ContinuousOn (fun x => lam * (u' x)^2) (Set.Icc (-r) r) :=
    continuousOn_const.mul ((huc'.mono hsMid).pow 2)
  have hmidInt := intervalIntegral.integral_mono_on hmid
    (hcorec.intervalIntegrable_of_Icc hmid) hfMid hcore
  simp only [intervalIntegral.integral_const_mul] at hleftInt hrightInt hmidInt
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hfLeft.trans hfMid) hfRight
  rw [← intervalIntegral.integral_add_adjacent_intervals hfLeft hfMid, hweak] at hsum
  let A := (∫ x in (-R)..(-r), (u x)^2) + ∫ x in r..R, (u x)^2
  have hA : 0 ≤ A := add_nonneg
    (intervalIntegral.integral_nonneg hleft fun x _ => sq_nonneg (u x))
    (intervalIntegral.integral_nonneg hright fun x _ => sq_nonneg (u x))
  have henergy : lam * (∫ x in (-r)..r, (u' x)^2) ≤ K * A := by
    dsimp [A]
    linarith only [hleftInt, hrightInt, hmidInt, hsum]
  have hcoef : K / lam ≤ 4 * Lam^2 / (lam^2 * (R - r)^2) := by
    apply (le_div_iff₀ (by positivity)).2
    have heq : K / lam * (lam^2 * (R - r)^2) = Lam * lam := by
      dsimp [K]
      field_simp [hlam.ne', hgap.ne'] <;> ring
    rw [heq]
    have hprod := mul_le_mul_of_nonneg_left hlamLam hLam
    nlinarith only [hprod, sq_nonneg Lam]
  change (∫ x in (-r)..r, (u' x)^2) ≤ _ * A
  calc
    (∫ x in (-r)..r, (u' x)^2) ≤ (K * A) / lam :=
      (le_div_iff₀ hlam).2 (by simpa only [mul_comm lam] using henergy)
    _ = (K / lam) * A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hA
