import OMAStatements.S_mo_467392

open OMA.S_mo_467392
open scoped ComplexConjugate

namespace OMA.P_mo_467392

theorem single_mem (a : ℤ → ℂ) (k : ℤ) :
    ((lp.single 2 k 1 : H), (lp.single 2 k (a k) : H)) ∈ diagonal a := by
  change ∀ j, (lp.single 2 k (a k) : H) j = a j * (lp.single 2 k 1 : H) j
  intro j
  by_cases h : j = k
  · subst j
    simp only [lp.single_apply_self, mul_one]
  · simp only [lp.single_apply_ne _ _ _ h, mul_zero]

theorem single_inner (k : ℤ) (z : ℂ) :
    inner ℂ (lp.single 2 k 1 : H) (lp.single 2 k z : H) = z := by
  rw [lp.inner_single_left, lp.single_apply_self, RCLike.inner_apply]
  simp

theorem diagonal_adjoint (a : ℤ → ℂ) :
    (diagonal a).adjoint = diagonal (fun k => conj (a k)) := by
  ext ⟨x, y⟩
  rw [Submodule.mem_adjoint_iff]
  change (∀ u v : H, (u, v) ∈ diagonal a →
    inner ℂ v x - inner ℂ u y = 0) ↔ ∀ k, y k = conj (a k) * x k
  constructor
  · intro h k
    have he := sub_eq_zero.mp (h _ _ (single_mem a k))
    rw [lp.inner_single_left, lp.inner_single_left, RCLike.inner_apply,
      RCLike.inner_apply] at he
    simpa [mul_comm] using he.symm
  · intro h u v huv
    change ∀ k, v k = a k * u k at huv
    apply sub_eq_zero.mpr
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    funext k
    simp only [RCLike.inner_apply, huv k, h k, map_mul]
    ring

theorem spatial_re (c : ℝ) (k : ℤ) :
    (spatial c k).re = (k : ℝ) ^ 4 - 2 * (k : ℝ) ^ 2 := by
  change (drift c k + spinodal k).re = _
  rw [Complex.add_re]
  simp only [drift, spinodal, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
    Complex.ofReal_re, zero_add]

theorem spatial_im (c : ℝ) (k : ℤ) :
    (spatial c k).im = c * (k : ℝ) := by
  change (drift c k + spinodal k).im = _
  rw [Complex.add_im]
  simp only [drift, spinodal, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]

theorem spatial_split (c : ℝ) (x y : H) :
    (x, y) ∈ diagonal (spatial c) ↔
      ∃ v w : H, (x, v) ∈ diagonal (drift c) ∧ (x, w) ∈ diagonal spinodal ∧ y = v + w := by
  constructor
  · intro hy
    change ∀ k, y k = spatial c k * x k at hy
    have hd : Memℓp (fun k => drift c k * x k) 2 := by
      apply (lp.memℓp y).mono'
      intro k
      rw [hy k, norm_mul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa [drift, norm_mul, Complex.norm_real, Real.norm_eq_abs, spatial_im] using
        Complex.abs_im_le_norm (spatial c k)
    have hs : Memℓp (fun k => spinodal k * x k) 2 := by
      apply (lp.memℓp y).mono'
      intro k
      rw [hy k, norm_mul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [spinodal, Complex.norm_real, Real.norm_eq_abs, spatial_re] using
        Complex.abs_re_le_norm (spatial c k)
    let v : H := ⟨_, hd⟩
    let w : H := ⟨_, hs⟩
    refine ⟨v, w, ?_, ?_, lp.ext (funext fun k => ?_)⟩
    · exact fun _ => rfl
    · exact fun _ => rfl
    · change y k = drift c k * x k + spinodal k * x k
      rw [hy k]
      exact add_mul _ _ _
  · rintro ⟨v, w, hv, hw, rfl⟩
    change ∀ k, v k + w k = spatial c k * x k
    change ∀ k, v k = drift c k * x k at hv
    change ∀ k, w k = spinodal k * x k at hw
    intro k
    rw [hv k, hw k]
    exact (add_mul _ _ _).symm

end OMA.P_mo_467392

open OMA.P_mo_467392

theorem OMA.solution : type_of% @OMA.S_mo_467392.main := by
  intro c hc
  refine ⟨?_, ?_, ?_, spatial_split c, ?_, ?_, ?_⟩
  · rw [diagonal_adjoint]
    congr 1
    funext k
    change conj (drift c k) = -drift c k
    simp [drift]
  · rw [diagonal_adjoint]
    congr 1
    funext k
    unfold spinodal
    exact Complex.conj_ofReal _
  · intro h
    rw [diagonal_adjoint] at h
    have hm := single_mem (spatial c) 1
    rw [← h] at hm
    change ∀ k, (lp.single 2 (1 : ℤ) (spatial c 1) : H) k =
      conj (spatial c k) * (lp.single 2 (1 : ℤ) 1 : H) k at hm
    have hi := congrArg Complex.im (hm 1)
    simp only [lp.single_apply_self, mul_one, Complex.conj_im, spatial_im, Int.cast_one,
      mul_one] at hi
    exact hc (by linarith)
  · refine ⟨_, _, single_mem spinodal 1, ?_⟩
    rw [single_inner]
    norm_num [spinodal]
  · refine ⟨_, _, single_mem spinodal 2, ?_⟩
    rw [single_inner]
    norm_num [spinodal]
  · refine ⟨_, _, single_mem (spatial c) 1, ?_⟩
    rintro ⟨v, w, he, hv, hw⟩
    have hn : (inner ℂ (lp.single 2 (1 : ℤ) 1 : H)
        (lp.single 2 (1 : ℤ) (spatial c 1) : H)).re < 0 := by
      rw [single_inner, spatial_re]
      norm_num
    rw [he, inner_add_right, Complex.add_re, hv, zero_add] at hn
    exact (not_lt_of_ge hw) hn
