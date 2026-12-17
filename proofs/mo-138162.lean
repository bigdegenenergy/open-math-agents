import OMAStatements.S_mo_138162

open OMA.S_mo_138162
open Matrix

namespace OMA.P_mo_138162

theorem key (n m : ℕ) (A₀ P : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin m))
    (hli : LinearIndependent ℝ (fun i : S => A i)) (c : S → ℝ)
    (hc : ∑ i, c i • A i = P - A₀) :
    ∃ (x : Fin m → ℝ),
      let B : Matrix (Fin n × Fin n) S ℝ := fun p i => A i p.1 p.2
      IsUnit (Bᵀ * B).det ∧
      (∀ i : S, x i = (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ (fun p => (P - A₀) p.1 p.2)) i) ∧
      (∀ i ∉ S, x i = 0) ∧ A₀ + ∑ i, x i • A i = P := by
  classical
  set B : Matrix (Fin n × Fin n) S ℝ := fun p i => A i p.1 p.2 with hB
  have hw : (fun p : Fin n × Fin n => (P - A₀) p.1 p.2) = B *ᵥ c := by
    funext p
    rw [← hc]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, hB]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hdet : IsUnit (Bᵀ * B).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨y, hy0, hy⟩ := (exists_mulVec_eq_zero_iff).mpr h0
    have h1 : (B *ᵥ y) ⬝ᵥ (B *ᵥ y) = 0 := by
      have : y ⬝ᵥ ((Bᵀ * B) *ᵥ y) = 0 := by rw [hy]; simp
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
      exact this
    have h2 : B *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    have h3 : ∑ i, y i • A i = 0 := by
      ext a b
      have := congrFun h2 (a, b)
      simp only [mulVec, dotProduct, hB, Pi.zero_apply] at this
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    apply hy0
    funext i
    exact Fintype.linearIndependent_iff.mp hli y h3 i
  have hsol : ((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ (B *ᵥ c) = c := by
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hdet, one_mulVec]
  refine ⟨fun i => if h : i ∈ S then c ⟨i, h⟩ else 0, hdet, ?_, ?_, ?_⟩
  · intro i
    rw [hw, hsol]
    simp
  · intro i hi
    simp [hi]
  · have : ∑ i, (fun i => if h : i ∈ S then c ⟨i, h⟩ else 0) i • A i = ∑ i, c i • A i := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])]
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl (fun i _ => by simp)
    rw [this, hc]
    abel

end OMA.P_mo_138162

theorem OMA.solution : type_of% @OMA.S_mo_138162.main := by
  classical
  intro n m A₀ P A _ ⟨x0, hx0⟩
  obtain ⟨b, -, -, hspan, hli⟩ :=
    exists_linearIndepOn_extension (K := ℝ) (v := A) (linearIndepOn_empty ℝ A)
      (Set.empty_subset (Set.univ : Set (Fin m)))
  set S : Finset (Fin m) := (Set.toFinite b).toFinset with hS
  have hSb : (S : Set (Fin m)) = b := Set.Finite.coe_toFinset _
  have hmem : P - A₀ ∈ Submodule.span ℝ (A '' (S : Set (Fin m))) := by
    rw [hSb, ← hx0, add_sub_cancel_left]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    exact hspan ⟨i, Set.mem_univ _, rfl⟩
  rw [Set.image_eq_range] at hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hli' : LinearIndependent ℝ (fun i : S => A i) := by
    rw [← hSb] at hli
    exact hli.linearIndependent
  obtain ⟨x, hx⟩ := OMA.P_mo_138162.key n m A₀ P A S hli' c hc
  exact ⟨S, x, hx⟩
