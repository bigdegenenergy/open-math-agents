import OMAStatements.S_mo_272171

open OMA.S_mo_272171

namespace OMA.P_mo_272171

private theorem mem_square (v : Plane) :
    v ∈ squareLattice ↔ (∃ m : ℤ, (m : ℝ) = v.1) ∧ (∃ n : ℤ, (n : ℝ) = v.2) := by
  simp [squareLattice, AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]

private theorem dual_square : dualLattice squareLattice = squareLattice := by
  ext v
  change (∀ u ∈ squareLattice, ∃ k : ℤ, dot u v = (k : ℝ)) ↔ v ∈ squareLattice
  rw [mem_square]
  constructor
  · intro hv
    have h₁ : ((1, 0) : Plane) ∈ squareLattice :=
      (mem_square _).2 ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩
    have h₂ : ((0, 1) : Plane) ∈ squareLattice :=
      (mem_square _).2 ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
    obtain ⟨m, hm⟩ := hv (1, 0) h₁
    obtain ⟨n, hn⟩ := hv (0, 1) h₂
    exact ⟨⟨m, by simpa [dot] using hm.symm⟩, ⟨n, by simpa [dot] using hn.symm⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ u hu
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := (mem_square u).1 hu
    exact ⟨r * m + s * n, by simp only [dot, ← hr, ← hs, ← hm, ← hn, Int.cast_add, Int.cast_mul]⟩

private theorem square_discrete : IsDiscrete (squareLattice : Set Plane) := by
  have hr : (squareLattice : Set Plane) =
      Set.range (Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ)) := by
    ext v
    change v ∈ squareLattice ↔ _
    rw [mem_square]
    constructor
    · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      exact ⟨(m, n), Prod.ext hm hn⟩
    · rintro ⟨⟨m, n⟩, rfl⟩
      exact ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
  rw [hr]
  have hi := Int.isClosedEmbedding_coe_real.isEmbedding.isInducing
  exact (hi.prodMap hi).isDiscrete_range

private theorem square_local : IsLocalHomeomorph (q squareLattice) :=
  (squareLattice.isAddQuotientCoveringMap_of_comm square_discrete).isCoveringMap.isLocalHomeomorph

private theorem prod_local {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {f : A → B} {g : C → D}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  intro x
  obtain ⟨e, he, rfl⟩ := hf x.1
  obtain ⟨e', he', rfl⟩ := hg x.2
  exact ⟨e.prod e', ⟨he, he'⟩, rfl⟩

private def firstComplex : Cover →ₗ[ℝ] Cover where
  toFun v := (-v.2, v.1)
  map_add' u v := by simp [add_comm]
  map_smul' c v := by simp

private def secondComplex : Cover →ₗ[ℝ] Cover where
  toFun v := ((-v.1.2, v.1.1), (v.2.2, -v.2.1))
  map_add' u v := by simp [add_comm]
  map_smul' c v := by simp

private def thirdComplex : Cover →ₗ[ℝ] Cover := firstComplex.comp secondComplex

private theorem first_apply (v : Cover) : firstComplex v = (-v.2, v.1) := rfl

private theorem second_apply (v : Cover) :
    secondComplex v = ((-v.1.2, v.1.1), (v.2.2, -v.2.1)) := rfl

private theorem third_apply (v : Cover) :
    thirdComplex v = ((-v.2.2, v.2.1), (-v.1.2, v.1.1)) :=
  show ((-v.2.2, -(-v.2.1)), (-v.1.2, v.1.1)) = _ by simp

private theorem metric_pos (v : Cover) (hv : v ≠ 0) : 0 < metric v v := by
  have h : v.1.1 ≠ 0 ∨ v.1.2 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
    by_contra! h
    exact hv (Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2))
  unfold metric dot
  rcases h with h | h | h | h <;>
    nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2, sq_nonneg v.2.1, sq_nonneg v.2.2,
      mul_self_pos.mpr h]

private theorem flat_structure : ∃ I J K : Cover →ₗ[ℝ] Cover, FlatHyperkahler I J K := by
  refine ⟨firstComplex, secondComplex, thirdComplex, metric_pos, ?_, ?_, ?_, ?_⟩
  · intro v
    let w : Cover := ((-v.1.1, -v.1.2), (-v.2.1, -v.2.2))
    change firstComplex (firstComplex v) = w ∧ secondComplex (secondComplex v) = w ∧
      thirdComplex (thirdComplex v) = w
    simp [first_apply, second_apply, third_apply, w]
    exact ⟨rfl, rfl⟩
  · intro v
    constructor
    · rfl
    · simp [first_apply, second_apply, third_apply]
  · intro u v
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [metric, dot, first_apply, second_apply, third_apply] <;> ring
  · intro u v
    simp [metric, omega, dot, first_apply] <;> ring

private theorem flat_fibers : SpecialFibers := by
  intro u v
  simp [omega, dot, volume, Complex.mul_im, Complex.mul_re, sub_eq_add_neg, add_comm]

private def switchCover : Cover ≃ₗ[ℝ] Cover where
  toFun v := (v.2, -v.1)
  invFun v := (-v.2, v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by simp [add_comm]
  map_smul' c v := by simp

private def switchQuotient (L : AddSubgroup Plane) : FibredSpace L ≃ₜ CotangentTotal L where
  toFun v := (v.2, -v.1)
  invFun v := (-v.2, v.1)
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := continuous_snd.prodMk continuous_fst.neg
  continuous_invFun := continuous_snd.neg.prodMk continuous_fst

theorem example_pair : type_of% @OMA.S_mo_272171.main := by
  dsimp only
  rw [dual_square]
  refine ⟨rfl, square_local, ?_, ?_, ?_, ?_, flat_structure, flat_fibers, ?_⟩
  · exact prod_local (Homeomorph.refl Plane).isLocalHomeomorph square_local
  · exact prod_local (Homeomorph.refl Plane).isLocalHomeomorph square_local
  · exact prod_local square_local (Homeomorph.refl Plane).isLocalHomeomorph
  · intro ℓ a
    exact (hasFDerivAt_id a).add_const ℓ
  · refine ⟨switchQuotient squareLattice, switchCover, fun _ => rfl, ?_⟩
    intro u v
    change dot u.2 (-v.1) - dot (-u.1) v.2 = omega u v
    simp [omega, dot]
    ring

end OMA.P_mo_272171

theorem OMA.solution : type_of% @OMA.S_mo_272171.main :=
  OMA.P_mo_272171.example_pair
