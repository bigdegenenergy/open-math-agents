import OMAStatements.S_mo_511336
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Reduction of the algebraic dimension gap. Credit: @bigdegenenergy. -/

namespace OMA.R_mo_511336_R1

/-- The complex trace kernel, considered as a real vector space, has dimension six. -/
def H1 : Prop :=
  Module.finrank ℝ (LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)) = 6

/-- A real hyperplane in a complex vector space has a transverse vector of the
form `I • e` with `e` in the hyperplane. This vector spans the real quotient. -/
def H2 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℝ V]
    (S : Submodule ℝ V),
    Module.finrank ℝ S + 1 = Module.finrank ℝ V →
    ∃ e ∈ S, Complex.I • e ∉ S ∧ ∀ x : V, ∃ r : ℝ, x - r • (Complex.I • e) ∈ S

/-- Every traceless matrix is a sum of two commutators of traceless matrices. -/
def H3 : Prop :=
  ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace = 0 →
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℂ,
      A.trace = 0 ∧ B.trace = 0 ∧ C.trace = 0 ∧ D.trace = 0 ∧
      M = (A * B - B * A) + (C * D - D * C)

section Verification

private theorem trace_kernel_dimension : H1 := by
  let t := Matrix.traceLinearMap (Fin 2) ℂ ℂ
  change Module.finrank ℝ t.ker = 6
  have hsurj : Function.Surjective t := by
    intro z
    refine ⟨!![z, 0; 0, 0], ?_⟩
    change (!![z, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).trace = z
    simp [Matrix.trace_fin_two_of]
  have h := t.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_matrix, Module.finrank_self] at h
  simp only [Fintype.card_fin] at h
  rw [finrank_real_of_complex]
  omega

private theorem real_hyperplane : H2 := by
  intro V _ _ _ S hS
  have hq : Module.finrank ℝ (V ⧸ S) = 1 := by
    have h := S.finrank_quotient_add_finrank
    omega
  have hex : ∃ v : V ⧸ S, v ≠ 0 := by
    obtain ⟨v, hv, _⟩ := finrank_eq_one_iff'.mp hq
    exact ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex
  obtain ⟨x, rfl⟩ := S.mkQ_surjective v
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hq hv (S.mkQ (Complex.I • x))
  let e := Complex.I • x - r • x
  have he : e ∈ S := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    dsimp only [e]
    rw [map_sub, map_smul S.mkQ r x, hr, sub_self]
  have hj : Complex.I • e ∉ S := by
    intro hmem
    have hz : S.mkQ (Complex.I • e) = 0 := (Submodule.Quotient.mk_eq_zero (p := S)).mpr hmem
    change S.mkQ (Complex.I • (Complex.I • x - r • x)) = 0 at hz
    rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
      smul_comm Complex.I r x, map_sub, map_neg, map_smul, ← hr, smul_smul,
      ← neg_one_smul ℝ (S.mkQ x), ← sub_smul] at hz
    rcases smul_eq_zero.mp hz with hn | hn
    · nlinarith [sq_nonneg r]
    · exact hv hn
  refine ⟨e, he, hj, ?_⟩
  have hj' : S.mkQ (Complex.I • e) ≠ 0 :=
    fun heq => hj ((Submodule.Quotient.mk_eq_zero (p := S)).mp heq)
  intro y
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hq hj' (S.mkQ y)
  refine ⟨a, ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, ha, sub_self]

private theorem sum_of_commutators : H3 := by
  intro M hM
  have hd : M 1 1 = -M 0 0 := by
    rw [Matrix.trace_fin_two] at hM
    exact eq_neg_of_add_eq_zero_right hM
  refine ⟨!![0, M 0 0; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, -1],
    !![0, M 0 1 / 2; -(M 1 0 / 2), 0], ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace_fin_two_of]
  · simp [Matrix.trace_fin_two_of]
  · simp [Matrix.trace_fin_two_of]
  · simp [Matrix.trace_fin_two_of]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, hd]

end Verification

/-- A bracket-closed hyperplane contains all commutators in the larger space.
We only need this for matrices, and only for matrices admitting the real decomposition
along `I • e`. -/
private theorem commutator_mem_of_decomposition
    {H : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hclosed : ∀ A ∈ H, ∀ B ∈ H, A * B - B * A ∈ H)
    {e : Matrix (Fin 2) (Fin 2) ℂ} (he : e ∈ H)
    (hi : ∀ X ∈ H, ∃ r : ℝ, Complex.I • X - r • (Complex.I • e) ∈ H)
    {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : ∃ r : ℝ, A - r • (Complex.I • e) ∈ H)
    (hb : ∃ r : ℝ, B - r • (Complex.I • e) ∈ H) : A * B - B * A ∈ H := by
  let c := fun X Y : Matrix (Fin 2) (Fin 2) ℂ => X * Y - Y * X
  change c A B ∈ H
  have cadd₁ (X Y Z) : c (X + Y) Z = c X Z + c Y Z := by
    dsimp [c]
    rw [add_mul, mul_add]
    abel
  have cadd₂ (X Y Z) : c X (Y + Z) = c X Y + c X Z := by
    dsimp [c]
    rw [add_mul, mul_add]
    abel
  have csub₂ (X Y Z) : c X (Y - Z) = c X Y - c X Z := by
    dsimp [c]
    rw [sub_mul, mul_sub]
    abel
  have cr₁ (r : ℝ) (X Y) : c (r • X) Y = r • c X Y := by
    simp only [c, smul_mul_assoc, mul_smul_comm, smul_sub]
  have cr₂ (r : ℝ) (X Y) : c X (r • Y) = r • c X Y := by
    simp only [c, smul_mul_assoc, mul_smul_comm, smul_sub]
  have ci₁ (X Y) : c (Complex.I • X) Y = Complex.I • c X Y := by
    simp only [c, smul_mul_assoc, mul_smul_comm, smul_sub]
  have ci₂ (X Y) : c X (Complex.I • Y) = Complex.I • c X Y := by
    simp only [c, smul_mul_assoc, mul_smul_comm, smul_sub]
  have cdiag (X) : c X X = 0 := sub_self _
  have hleft (X) (hx : X ∈ H) : c (Complex.I • e) X ∈ H := by
    obtain ⟨r, hr⟩ := hi X hx
    have h := hclosed e he _ hr
    change c e (Complex.I • X - r • (Complex.I • e)) ∈ H at h
    simp only [csub₂, cr₂, ci₂, cdiag, smul_zero, sub_zero] at h
    rwa [ci₁]
  have hright (X) (hx : X ∈ H) : c X (Complex.I • e) ∈ H := by
    simpa only [c, neg_sub] using H.neg_mem (hleft X hx)
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  let X := A - r • (Complex.I • e)
  let Y := B - s • (Complex.I • e)
  have hx : X ∈ H := hr
  have hy : Y ∈ H := hs
  have hA : A = X + r • (Complex.I • e) := (sub_add_cancel _ _).symm
  have hB : B = Y + s • (Complex.I • e) := (sub_add_cancel _ _).symm
  rw [hA, hB]
  simp only [cadd₁, cadd₂, cr₁, cr₂, cdiag, smul_zero, add_zero]
  exact H.add_mem (H.add_mem (hclosed X hx Y hy) (H.smul_mem s (hright X hx)))
    (H.smul_mem r (hleft Y hy))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_511336.main := by
  intro hdim hplane hperfect hex
  obtain ⟨H, ht, hclosed, hfive⟩ := hex
  let T := LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
  have hHT : H ≤ T.restrictScalars ℝ := fun _ hx => LinearMap.mem_ker.mpr (ht _ hx)
  let j : T →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := T.subtype.restrictScalars ℝ
  let S := H.comap j
  have hS : Module.finrank ℝ S = 5 :=
    (Submodule.comapSubtypeEquivOfLe hHT).finrank_eq.trans hfive
  have hdim' : Module.finrank ℝ T = 6 := hdim
  obtain ⟨e, he, hje, hspan⟩ := hplane T S (by rw [hS, hdim'])
  have he' : (e : Matrix (Fin 2) (Fin 2) ℂ) ∈ H := he
  have hj' : Complex.I • (e : Matrix (Fin 2) (Fin 2) ℂ) ∉ H := hje
  have span' (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.trace = 0) :
      ∃ r : ℝ, M - r • (Complex.I • (e : Matrix (Fin 2) (Fin 2) ℂ)) ∈ H := by
    obtain ⟨r, hr⟩ := hspan (⟨M, LinearMap.mem_ker.mpr hM⟩ : T)
    exact ⟨r, hr⟩
  have hi (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ H) :=
    span' (Complex.I • M) (by rw [Matrix.trace_smul, ht M hM, smul_zero])
  have hcomm (A B : Matrix (Fin 2) (Fin 2) ℂ) (ha : A.trace = 0) (hb : B.trace = 0) :
      A * B - B * A ∈ H :=
    commutator_mem_of_decomposition hclosed he' hi (span' A ha) (span' B hb)
  have htrace : (Complex.I • (e : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
    rw [Matrix.trace_smul, ht _ he', smul_zero]
  obtain ⟨A, B, C, D, ha, hb, hc, hd, heq⟩ := hperfect _ htrace
  exact hj' (heq ▸ H.add_mem (hcomm A B ha hb) (hcomm C D hc hd))

end OMA.R_mo_511336_R1
