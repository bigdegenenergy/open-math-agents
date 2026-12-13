import OMAStatements.S_mo_271750
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic

open OMA.S_mo_271750

namespace OMA.P_mo_271750

lemma form_coords (u v : Fin 4 → ℂ) :
    sympForm u v = u 0 * v 3 + u 1 * v 2 - u 2 * v 1 - u 3 * v 0 := by
  simp [sympForm, sympJ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma separates (u : Fin 4 → ℂ) (h : ∀ v, sympForm u v = 0) : u = 0 := by
  have h0 := h ![0, 0, 0, 1]
  have h1 := h ![0, 0, 1, 0]
  have h2 := h ![0, 1, 0, 0]
  have h3 := h ![1, 0, 0, 0]
  simp [form_coords] at h0 h1 h2 h3
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

lemma orth_eq (V : Submodule ℂ (Fin 4 → ℂ)) :
    sympOrth V = sympJ.toBilin'.orthogonal V := by
  ext v
  change (∀ u ∈ V, sympForm u v = 0) ↔ (∀ u ∈ V, sympJ.toBilin' u v = 0)
  simp only [sympForm, Matrix.toBilin'_apply']

lemma span_coords (v : Fin 4 → ℂ) :
    v ∈ Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set (Fin 4 → ℂ)) ↔
      v 2 = 0 ∧ v 3 = 0 := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    norm_num [Pi.single_apply, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide]
  · rintro ⟨h2, h3⟩
    refine ⟨v 0, v 1, funext fun i => ?_⟩
    change v 0 * (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) i +
      v 1 * (Pi.single 1 (1 : ℂ) : Fin 4 → ℂ) i = v i
    fin_cases i <;> simp [Pi.single_apply, h2, h3]

lemma fixed :
    sympOrth (Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set (Fin 4 → ℂ))) =
      Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set (Fin 4 → ℂ)) := by
  let W := Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set (Fin 4 → ℂ))
  ext v
  change (∀ u ∈ W, sympForm u v = 0) ↔ v ∈ W
  constructor
  · intro h
    have h0 : Pi.single 0 (1 : ℂ) ∈ W := Submodule.subset_span (by simp)
    have h1 : Pi.single 1 (1 : ℂ) ∈ W := Submodule.subset_span (by simp)
    exact (span_coords v).2 ⟨by simpa [form_coords, Pi.single_apply] using h _ h1,
      by simpa [form_coords, Pi.single_apply] using h _ h0⟩
  · intro hv u hu
    obtain ⟨hv2, hv3⟩ := (span_coords v).1 hv
    obtain ⟨hu2, hu3⟩ := (span_coords u).1 hu
    simp [form_coords, hv2, hv3, hu2, hu3]

end OMA.P_mo_271750

open OMA.P_mo_271750

theorem OMA.solution : type_of% @OMA.S_mo_271750.main := by
  have halt (u : Fin 4 → ℂ) : sympForm u u = 0 := by rw [form_coords]; ring
  have hbalt : sympJ.toBilin'.IsAlt := by
    intro u
    simpa only [Matrix.toBilin'_apply', sympForm] using halt u
  have hnd : sympJ.toBilin'.Nondegenerate := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro u hu
    exact separates u fun v => by simpa only [Matrix.toBilin'_apply', sympForm] using hu v
  refine ⟨?_, ?_, halt, separates, ?_, fixed⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply, Matrix.neg_apply, sympJ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, sympJ, Fin.sum_univ_succ]
  · intro V
    simp only [orth_eq]
    refine ⟨?_, LinearMap.BilinForm.orthogonal_orthogonal hnd hbalt.isRefl V⟩
    have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := sympJ.toBilin') V
    rw [hnd.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at h
    rw [orth_eq]
    simpa [Module.finrank_fintype_fun_eq_card] using h
