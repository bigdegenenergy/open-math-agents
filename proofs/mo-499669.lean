import OMAStatements.S_mo_499669

open OMA.S_mo_499669 CategoryTheory Abelian

namespace OMA.P_mo_499669

lemma smooth (x y z : ℂ) (_ : cubic x y z = 0)
    (hx : -3*x^2 + z^2 = 0) (hy : 2*y*z = 0) (hz : y^2 + 2*x*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  by_cases h : z = 0
  · have hx' : x^2 = 0 := by
      rw [h] at hx
      linear_combination (-1/3 : ℂ) * hx
    have hy' : y^2 = 0 := by simpa [h] using hz
    exact ⟨(pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hx', (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hy', h⟩
  · have hy' : y = 0 := by
      rcases mul_eq_zero.mp hy with h' | h'
      · simpa using h'
      · exact (h h').elim
    have hx' : x = 0 := by
      simpa [hy', mul_eq_zero, h] using hz
    have hz' : z^2 = 0 := by simpa [hx'] using hx
    exact (h ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz')).elim

lemma secant_points : intersections secant = {some (0 : ℂ), some 1, some (-1)} := by
  ext p
  cases p with
  | none => simp [intersections, secant, cubic, linePoint, Set.mem_setOf_eq]
  | some t =>
    have h : secant t 1 = -(t * (t - 1) * (t + 1)) := by
      unfold secant cubic
      ring
    change secant t 1 = 0 ↔ _
    simp [h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

lemma flex_points : intersections flex = {some (0 : ℂ)} := by
  ext p
  cases p with
  | none => simp [intersections, flex, cubic, linePoint, Set.mem_setOf_eq]
  | some t =>
    change flex t 1 = 0 ↔ _
    simp [flex, cubic, pow_eq_zero_iff]

lemma rank_of_euler (s : Set (Option ℂ)) (r : ℕ)
    (he : coverEuler s = 2 + (r : ℤ)) : PicardRank s r := by
  intro C instCat J instSheaf instExt O units i exp z hS hExp hO₁ hO₂
  dsimp only
  intro b₀ b₄ b₃ euler
  let d₀ : Sheaf.H units 0 →+ Sheaf.H (Zsheaf J) 1 :=
    hS.extClass.postcomp (Zsheaf J) (show 0 + 1 = 1 from rfl)
  let d₁ : Sheaf.H units 1 →+ Sheaf.H (Zsheaf J) 2 :=
    hS.extClass.postcomp (Zsheaf J) (show 1 + 1 = 2 from rfl)
  have h₀ : Function.Exact (Sheaf.H.map exp 0) d₀ := by
    have h := Ext.covariant_sequence_exact₃' (Zsheaf J) hS 0 1 rfl
    rwa [ShortComplex.ab_exact_iff_function_exact] at h
  have h₁ : Function.Exact (Sheaf.H.map exp 1) d₁ := by
    have h := Ext.covariant_sequence_exact₃' (Zsheaf J) hS 1 2 rfl
    rwa [ShortComplex.ab_exact_iff_function_exact] at h
  have d₀_zero (x : Sheaf.H units 0) : d₀ x = 0 :=
    (h₀ x).mpr (hExp x)
  have hZ₁ : Subsingleton (Sheaf.H (Zsheaf J) 1) := by
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (Zsheaf J) hS x
      (Subsingleton.elim _ _) (show 0 + 1 = 1 from rfl)
    exact hy.symm.trans (d₀_zero y)
  have d₁_inj : Function.Injective d₁ := by
    apply (LinearMap.injective_iff_eq_zero_of_exact
      (f := (Sheaf.H.map exp 1).toIntLinearMap) (g := d₁.toIntLinearMap) h₁).2
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  have d₁_surj : Function.Surjective d₁ := by
    intro x
    exact Ext.covariant_sequence_exact₁ (Zsheaf J) hS x
      (Subsingleton.elim _ _) (show 1 + 1 = 2 from rfl)
  have hr := LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective d₁.toIntLinearMap ⟨d₁_inj, d₁_surj⟩)
  have hz₁ : Module.finrank ℤ (Sheaf.H (Zsheaf J) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hr]
  simp only [hz₁, Nat.cast_zero] at b₃ euler
  rw [b₀, b₄, b₃, he] at euler
  omega

end OMA.P_mo_499669

open OMA.P_mo_499669

theorem OMA.solution : type_of% @OMA.S_mo_499669.main := by
  refine ⟨smooth, secant_points, flex_points, rank_of_euler _ _ ?_, rank_of_euler _ _ ?_⟩
  · rw [secant_points]
    have h₀ : some (0 : ℂ) ∉ ({some 1, some (-1)} : Set (Option ℂ)) := by
      norm_num [Set.mem_insert_iff]
    have h₁ : some (1 : ℂ) ∉ ({some (-1)} : Set (Option ℂ)) := by
      norm_num
    norm_num [coverEuler, Set.ncard_insert_of_notMem h₀, Set.ncard_insert_of_notMem h₁]
  · norm_num [flex_points, coverEuler]
