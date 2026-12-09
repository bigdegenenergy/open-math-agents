import OMAStatements.S_mo_447450

open OMA.S_mo_447450

theorem OMA.solution : type_of% @OMA.S_mo_447450.main := by
  classical
  intro k _ n m S h
  let M := Matrix (Fin n) (Fin n) k
  let val : GL (Fin n) k → M := fun x => x.val
  let C : Fin (m + 1) → Set (GL (Fin n) k) := fun i => Subgroup.centralizer (S i)
  let V : Fin (m + 1) → Submodule k M := fun i => Submodule.span k (val '' C i)
  have hm (i : Fin (m + 1)) (x : GL (Fin n) k) :
      val x ∈ V i ↔ x ∈ C i := by
    constructor
    · intro hx
      have hh : V i ≤ (Subalgebra.centralizer k (val '' S i)).toSubmodule := by
        apply Submodule.span_le.mpr
        rintro _ ⟨y, hy, rfl⟩
        apply (Subalgebra.mem_centralizer_iff k).mpr
        rintro _ ⟨z, hz, rfl⟩
        exact congrArg val (Subgroup.mem_centralizer_iff.mp hy z hz)
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      apply Units.ext
      exact (Subalgebra.mem_centralizer_iff k).mp (hh hx) (val z) ⟨z, hz, rfl⟩
    · intro hx
      exact Submodule.subset_span ⟨x, hx, rfl⟩
  have hv : StrictAnti V := by
    intro i j hij
    have hlt := h hij
    apply lt_of_le_not_ge
    · apply Submodule.span_mono
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hlt.le hx, rfl⟩
    · intro hle
      apply hlt.not_ge
      intro x hx
      exact (hm j x).mp (hle ((hm i x).mpr hx))
  have hd : Module.finrank k M = n ^ 2 := by
    dsimp [M]
    rw [Module.finrank_matrix]
    simp [pow_two]
  let f : Fin (m + 1) → Fin (n ^ 2 + 1) := fun i =>
    ⟨Module.finrank k (V i), by
      have hb := Submodule.finrank_le (V i)
      omega⟩
  have hf : StrictAnti f := by
    intro i j hij
    exact Submodule.finrank_lt_finrank_of_lt (hv hij)
  have hc := Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin] at hc
  omega
