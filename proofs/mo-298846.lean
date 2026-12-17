import OMAStatements.S_mo_298846

open OMA.S_mo_298846

theorem OMA.solution : type_of% @OMA.S_mo_298846.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D z w hz
    refine ⟨?_, ?_⟩
    · unfold inCongruenceKernel snakeMap
      rw [D.comm, D.pCover_right_inv]
      exact hz
    · unfold snakeMap
      rw [D.pCoverInv.map_mul, D.piHat.map_mul]
  · intro D z
    unfold snakeMap
    constructor
    · intro h
      exact ⟨D.pCoverInv.toFun z, h, D.pCover_right_inv z⟩
    · rintro ⟨x, hx, rfl⟩
      rw [D.pCover_left_inv]
      exact hx
  · intro D hsurj
    constructor
    · intro hcsp z hz
      refine ⟨D.pCoverInv.toFun z, ?_, D.pCover_right_inv z⟩
      apply hcsp
      unfold inCongruenceKernel
      rw [D.comm, D.pCover_right_inv]
      exact hz
    · intro h g hg
      obtain ⟨x, rfl⟩ := hsurj g
      unfold inCongruenceKernel at hg
      rw [D.comm] at hg
      obtain ⟨x', hx', hxx⟩ := h (D.pCover.toFun x) hg
      have : x' = x := by
        have := congrArg D.pCoverInv.toFun hxx
        rwa [D.pCover_left_inv, D.pCover_left_inv] at this
      rw [← this]
      exact hx'
  · intro n hn
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    intro x hx
    unfold diagRoots at hx
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    simp only at h1 h2
    have : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := h1.symm.trans h2
    simp [Fin.ext_iff] at this
