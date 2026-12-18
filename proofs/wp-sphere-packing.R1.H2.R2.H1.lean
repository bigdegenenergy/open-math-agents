import OMAReductions.R_wp_sphere_packing_R1_H2_R2
import Mathlib

namespace OMA.P_wp_sphere_packing_R1_H2_R2_H1

open MeasureTheory

/-- Coordinates of the `D₅` basis vectors `e₀-e₁, e₁-e₂, e₂-e₃, e₃-e₄, e₃+e₄`. -/
def u : Fin 5 → Fin 5 → ℤ :=
  ![![1, -1, 0, 0, 0], ![0, 1, -1, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 0, 1, -1],
    ![0, 0, 0, 1, 1]]

/-- The scaled basis vectors `√2 • u j`. -/
noncomputable def v (j : Fin 5) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun i => Real.sqrt 2 * (u j i : ℝ))

lemma v_apply (j i : Fin 5) : v j i = Real.sqrt 2 * (u j i : ℝ) := rfl

/-- The coordinate matrix (columns are the basis vectors). -/
lemma det_coord :
    (Matrix.of fun i j : Fin 5 => Real.sqrt 2 * (u j i : ℝ)).det = 8 * Real.sqrt 2 := by
  have hM : (Matrix.of fun i j : Fin 5 => Real.sqrt 2 * (u j i : ℝ)) =
      Real.sqrt 2 • !![(1 : ℝ), 0, 0, 0, 0; -1, 1, 0, 0, 0; 0, -1, 1, 0, 0;
        0, 0, -1, 1, 1; 0, 0, 0, -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u]
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  have hd : (!![(1 : ℝ), 0, 0, 0, 0; -1, 1, 0, 0, 0; 0, -1, 1, 0, 0;
        0, 0, -1, 1, 1; 0, 0, 0, -1, 1]).det = 2 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    all_goals norm_num
  rw [hd]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 5 = (Real.sqrt 2 ^ 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 4 * Real.sqrt 2 := by rw [h2]; norm_num
  rw [this]
  ring

/-- The standard orthonormal basis. -/
noncomputable abbrev e0 : Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
  (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis

lemma det_v : e0.det v = 8 * Real.sqrt 2 := by
  rw [Module.Basis.det_apply, ← det_coord]
  congr 1

lemma v_basis : LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = ⊤ := by
  rw [e0.is_basis_iff_det, det_v]
  exact isUnit_iff_ne_zero.mpr (by positivity)

/-- The basis of `√2 D₅`. -/
noncomputable def b : Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
  Module.Basis.mk v_basis.1 v_basis.2.ge

lemma coe_b : ⇑b = v := Module.Basis.coe_mk _ _

/-- Squared distance to a scaled integer point. -/
lemma dist_lt (x : EuclideanSpace ℝ (Fin 5)) (z : Fin 5 → ℤ)
    (h : ∑ i, (x i / Real.sqrt 2 - (z i : ℝ)) ^ 2 < 2) :
    dist x (WithLp.toLp 2 (fun i => Real.sqrt 2 * (z i : ℝ)) : EuclideanSpace ℝ (Fin 5)) < 2 := by
  rw [EuclideanSpace.dist_eq]
  apply (Real.sqrt_lt' (by norm_num)).2
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hterm : ∀ i, dist (x i) ((WithLp.toLp 2 (fun i => Real.sqrt 2 * (z i : ℝ)) :
      EuclideanSpace ℝ (Fin 5)) i) ^ 2 = 2 * (x i / Real.sqrt 2 - (z i : ℝ)) ^ 2 := by
    intro i
    rw [Real.dist_eq, sq_abs]
    change (x i - Real.sqrt 2 * (z i : ℝ)) ^ 2 = _
    field_simp
    rw [h2]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
  linarith

end OMA.P_wp_sphere_packing_R1_H2_R2_H1

open OMA.P_wp_sphere_packing_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_wp_sphere_packing_R1_H2_R2.H1 := by
  unfold OMA.R_wp_sphere_packing_R1_H2_R2.H1
  dsimp only
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  refine ⟨b, ?_, ?_, ?_⟩
  · -- the ℤ-span is the lattice
    rw [coe_b]
    ext x
    constructor
    · intro hx
      change x ∈ Submodule.span ℤ (Set.range v) at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        refine ⟨u j, ?_, fun i => v_apply j i⟩
        fin_cases j <;> decide
      | zero => exact ⟨0, by simp, fun i => by simp⟩
      | add y w _ _ hy hw =>
        obtain ⟨zy, ey, hy⟩ := hy
        obtain ⟨zw, ew, hw⟩ := hw
        refine ⟨zy + zw, ?_, fun i => ?_⟩
        · simpa [Finset.sum_add_distrib] using ey.add ew
        · simp only [PiLp.add_apply, hy i, hw i, Pi.add_apply, Int.cast_add]
          ring
      | smul a y _ hy =>
        obtain ⟨zy, ey, hy⟩ := hy
        refine ⟨a • zy, ?_, fun i => ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          exact ey.mul_left a
        · simp only [PiLp.smul_apply, hy i, Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]
          ring
    · rintro ⟨z, hz, hx⟩
      obtain ⟨k, hk⟩ := hz
      have hsum : z 0 + z 1 + z 2 + z 3 + z 4 = k + k := by
        rw [← hk, Fin.sum_univ_five]
      let c : Fin 5 → ℤ := ![z 0, z 0 + z 1, z 0 + z 1 + z 2, k - z 4, k]
      have hxe : x = ∑ j, c j • v j := by
        ext i
        rw [hx i]
        have hsumR : (z 0 : ℝ) + z 1 + z 2 + z 3 + z 4 = k + k := by exact_mod_cast hsum
        fin_cases i
        all_goals simp [c, u, Fin.sum_univ_five, v_apply]
        all_goals first
          | ring1
          | linear_combination (Real.sqrt 2) * hsumR
      rw [hxe]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · -- covolume
    rw [ZSpan.measure_fundamentalDomain b MeasureTheory.volume e0,
      MeasureTheory.measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e0 MeasureTheory.volume),
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped, mul_one, coe_b,
      det_v, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
  · -- covering radius below two
    intro x
    let y : Fin 5 → ℝ := fun i => x i / Real.sqrt 2
    let r : Fin 5 → ℤ := fun i => round (y i)
    let e : Fin 5 → ℝ := fun i => y i - r i
    have he : ∀ i, |e i| ≤ 1 / 2 := fun i => abs_sub_round (y i)
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |e i|) Finset.univ_nonempty
    have hle : ∀ i, e i ^ 2 ≤ e k ^ 2 := fun i => sq_le_sq.mpr (hk i (Finset.mem_univ _))
    by_cases hpar : Even (∑ i, r i)
    · refine ⟨WithLp.toLp 2 (fun i => Real.sqrt 2 * (r i : ℝ)), ⟨r, hpar, fun i => rfl⟩, ?_⟩
      apply dist_lt
      have : ∀ i, (x i / Real.sqrt 2 - (r i : ℝ)) ^ 2 ≤ 1 / 4 := by
        intro i
        have h := he i
        have : (x i / Real.sqrt 2 - (r i : ℝ)) ^ 2 = |e i| ^ 2 := by rw [sq_abs]
        rw [this]
        nlinarith [abs_nonneg (e i)]
      calc ∑ i, (x i / Real.sqrt 2 - (r i : ℝ)) ^ 2 ≤ ∑ _i : Fin 5, (1 / 4 : ℝ) :=
            Finset.sum_le_sum fun i _ => this i
        _ < 2 := by norm_num
    · let δ : ℤ := if 0 ≤ e k then 1 else -1
      let z : Fin 5 → ℤ := fun i => r i + if i = k then δ else 0
      have hδ1 : (δ : ℝ) ^ 2 = 1 := by
        simp only [δ]; split_ifs <;> norm_num
      have hδe : (δ : ℝ) * e k = |e k| := by
        simp only [δ]
        split_ifs with h
        · simp [abs_of_nonneg h]
        · push_cast; rw [abs_of_neg (not_le.mp h)]; ring
      have hzsum : ∑ i, z i = ∑ i, r i + δ := by
        simp [z, Finset.sum_add_distrib]
      have hodd : Odd (∑ i, r i) := Int.not_even_iff_odd.mp hpar
      have hδodd : Odd δ := by simp only [δ]; split_ifs <;> decide
      refine ⟨WithLp.toLp 2 (fun i => Real.sqrt 2 * (z i : ℝ)), ⟨z, ?_, fun i => rfl⟩, ?_⟩
      · rw [hzsum]; exact hodd.add_odd hδodd
      apply dist_lt
      have hterm : ∀ i, (x i / Real.sqrt 2 - (z i : ℝ)) ^ 2 =
          e i ^ 2 + (if i = k then (δ : ℝ) ^ 2 - 2 * δ * e k else 0) := by
        intro i
        simp only [z, e, y]
        split_ifs with h
        · subst h; push_cast; ring
        · push_cast; ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hbig : ∑ i, e i ^ 2 ≤ 5 * e k ^ 2 := by
        calc ∑ i, e i ^ 2 ≤ ∑ _i : Fin 5, e k ^ 2 := Finset.sum_le_sum fun i _ => hle i
          _ = 5 * e k ^ 2 := by simp
      have ha := he k
      have hsq : e k ^ 2 = |e k| ^ 2 := (sq_abs _).symm
      rw [hδ1, mul_assoc, hδe]
      nlinarith [abs_nonneg (e k)]
