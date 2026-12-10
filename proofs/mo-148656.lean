import OMAStatements.S_mo_148656

open OMA.S_mo_148656

namespace OMA.P_mo_148656

def signs (K : Type) [Field K] : Index → K :=
  Sum.elim (fun i => if i = 0 then -1 else 1) (fun i => if i = 0 then -1 else 1)

lemma sym_signs (K : Type) [Field K] :
    Matrix.diagonal (signs K) ∈ Matrix.symplecticGroup (Fin 3) K := by
  rw [SymplecticGroup.mem_iff, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [signs, Matrix.J, Matrix.one_apply]

def gsign (K : Type) [Field K] : Matrix.symplecticGroup (Fin 3) K :=
  ⟨Matrix.diagonal (signs K), sym_signs K⟩

lemma sign_highest (K : Type) [Field K] :
    cong (gsign K) (highest K) = -highest K := by
  unfold cong gsign
  rw [Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [signs, highest, Matrix.single_apply, Sum.inl_ne_inr, Sum.inr_ne_inl]

lemma inj_brauer (K : Type) [Field K] :
    Function.Injective (brauerAction (K := K)) := by
  intro d e h
  have h0 : d 0 = e 0 := by
    have hh := congrArg (fun f => f (Matrix.single (Sum.inl 0) (Sum.inl 1) 1)
      (Sum.inl 0) (Sum.inl 1)) h
    simpa [brauerAction, form, Matrix.J, Matrix.single_apply, Matrix.smul_apply] using hh
  have h1 : d 1 = e 1 := by
    have hh := congrArg (fun f => f (Matrix.single (Sum.inl 0) (Sum.inl 1) 1)
      (Sum.inl 1) (Sum.inl 0)) h
    simpa [brauerAction, form, Matrix.J, Matrix.single_apply, Matrix.smul_apply] using hh
  have hs : (∑ i : Index, ∑ j : Index, form K i j *
      Matrix.single (Sum.inl 0) (Sum.inr 0) (1 : K) i j) = -1 := by
    simp [Matrix.single_apply, ite_and, mul_ite, form, Matrix.J, Matrix.one_apply]
  have h2 : d 2 = e 2 := by
    have hh := congrArg (fun f => f (Matrix.single (Sum.inl 0) (Sum.inr 0) 1)
      (Sum.inl 0) (Sum.inr 0)) h
    simp only [brauerAction, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      hs, h0] at hh
    simp [form, Matrix.J, Matrix.single_apply, Matrix.one_apply] at hh
    exact hh
  funext i
  fin_cases i <;> assumption

end OMA.P_mo_148656

open OMA.P_mo_148656

theorem OMA.solution : type_of% @OMA.S_mo_148656.main := by
  intro K _ _ _
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  refine ⟨inj_brauer K, ?_, ?_⟩
  · refine ⟨LinearMap.id, ?_, ?_⟩
    · intro h
      have hh := congrArg (fun f : K →ₗ[K] K => f 1) h
      simpa using hh
    · intro d x
      have h6 : (-6 : K) = 0 := by linear_combination -2 * h3
      simp [columnCell, emptyCell, h6]
  · intro f hf
    have hm : highest K ∈ weyl K := by
      apply Submodule.subset_span
      exact ⟨1, by simp [cong]⟩
    let v : weyl K := ⟨highest K, hm⟩
    have hv : f v = 0 := by
      have hh := hf (gsign K) v (-v) (by
        change -highest K = cong (gsign K) (highest K)
        exact (sign_highest K).symm)
      rw [map_neg] at hh
      linear_combination hh + f v * h3
    have hz : ∀ (x : Tensor K) (hx : x ∈ weyl K), f ⟨x,hx⟩ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        exact (hf g v _ rfl).trans hv
      | zero => exact map_zero f
      | add x y hx hy ihx ihy =>
        change f (⟨x,hx⟩ + ⟨y,hy⟩) = 0
        simp [ihx, ihy]
      | smul a x hx ih =>
        change f (a • ⟨x,hx⟩) = 0
        simp [ih]
    ext x
    exact hz x.val x.property
