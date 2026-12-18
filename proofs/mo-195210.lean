import OMAStatements.S_mo_195210

namespace OMA.P_mo_195210

open OMA.S_mo_195210

private abbrev G := FreeGroup Bool
private abbrev A := MonoidAlgebra ℚ G

private def a : G := FreeGroup.of false
private def b : G := FreeGroup.of true

private noncomputable def y : A :=
  MonoidAlgebra.of ℚ G a + MonoidAlgebra.of ℚ G b

private noncomputable def x : A := y ^ 2

private lemma square_expansion :
    x = MonoidAlgebra.single (a * a) 1 + MonoidAlgebra.single (b * a) 1 +
      (MonoidAlgebra.single (a * b) 1 + MonoidAlgebra.single (b * b) 1) := by
  simp [x, y, pow_two, add_mul, mul_add, MonoidAlgebra.of_apply]

private lemma coeff_aa : x.coeff (a * a) = 1 := by
  rw [square_expansion]
  simp [show b * a ≠ a * a by decide,
    show a * b ≠ a * a by decide,
    show b * b ≠ a * a by decide]

private lemma coeff_bb : x.coeff (b * b) = 1 := by
  rw [square_expansion]
  simp [show a * a ≠ b * b by decide,
    show b * a ≠ b * b by decide,
    show a * b ≠ b * b by decide]

private lemma nonscalar : x ∉ Set.range (algebraMap ℚ A) := by
  rintro ⟨q, hq⟩
  have h := congrArg (fun f : A => f.coeff (a * a)) hq
  simp [coeff_aa, show (1 : G) ≠ a * a by decide] at h

private lemma noncyclic : ¬ ∃ g, SupportedInZPowers x g := by
  rintro ⟨g, hg⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (a * a) (by simp [coeff_aa]))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (b * b) (by simp [coeff_bb]))
  have hcomm : Commute (a * a) (b * b) := by
    rw [← hm, ← hn]
    exact Commute.zpow_zpow_self g m n
  exact (show (a * a) * (b * b) ≠ (b * b) * (a * a) by decide) hcomm.eq

private noncomputable def evaluate (u : ℚˣ) : A →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ G ((Units.coeHom ℚ).comp (FreeGroup.lift fun _ : Bool => u))

private lemma evaluate_y (u : ℚˣ) : evaluate u y = (u : ℚ) + (u : ℚ) := by
  simp only [evaluate, y, map_add, MonoidAlgebra.lift_of, MonoidHom.comp_apply,
    Units.coeHom_apply, a, b, FreeGroup.lift_apply_of]

private lemma not_in_adjoin : y ∉ Algebra.adjoin ℚ ({x} : Set A) := by
  intro hy
  have hagree : Set.EqOn (evaluate 1) (evaluate (-1)) ({x} : Set A) := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, x, map_pow, map_pow, evaluate_y, evaluate_y]
    norm_num [Units.val_neg]
  have h := (AlgHom.mem_equalizer (evaluate 1) (evaluate (-1)) y).mp
    (AlgHom.adjoin_le_equalizer (evaluate 1) (evaluate (-1)) hagree hy)
  rw [evaluate_y, evaluate_y] at h
  norm_num [Units.val_neg] at h

private lemma in_centralizer : y ∈ Subalgebra.centralizer ℚ ({x} : Set A) := by
  change ∀ z ∈ ({x} : Set A), z * y = y * z
  intro z hz
  rw [Set.mem_singleton_iff.mp hz]
  simp [x, pow_two, mul_assoc]

end OMA.P_mo_195210

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195210.main) := by
  intro h
  have heq := (h ℚ Bool OMA.P_mo_195210.x OMA.P_mo_195210.nonscalar).2
    OMA.P_mo_195210.noncyclic
  have hy := OMA.P_mo_195210.in_centralizer
  rw [heq] at hy
  exact OMA.P_mo_195210.not_in_adjoin hy
