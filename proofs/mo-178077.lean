import OMAStatements.S_mo_178077
import Mathlib.Tactic.Linarith

open OMA.S_mo_178077

theorem OMA.solution : type_of% @OMA.S_mo_178077.main := by
  let r (p : ℝ × ℝ) := Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)
  have radicand_pos (p : ℝ × ℝ) : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by
    positivity
  have r_pos (p : ℝ × ℝ) : 0 < r p :=
    Real.sqrt_pos.2 (radicand_pos p)
  have r_ne (p : ℝ × ℝ) : r p ≠ 0 := (r_pos p).ne'
  have r_sq (p : ℝ × ℝ) : r p ^ 2 = 1 + p.1 ^ 2 + p.2 ^ 2 :=
    Real.sq_sqrt (radicand_pos p).le
  let f (p : ℝ × ℝ) : UpperHemisphere :=
    ⟨(p.1 / r p, p.2 / r p, 1 / r p), by
      refine ⟨?_, one_div_pos.2 (r_pos p)⟩
      change (p.1 / r p) ^ 2 + (p.2 / r p) ^ 2 + (1 / r p) ^ 2 = 1
      rw [div_pow, div_pow, div_pow, one_pow, ← add_div, ← add_div]
      exact (div_eq_one_iff_eq (pow_ne_zero 2 (r_ne p))).2 (by linarith [r_sq p])⟩
  let g (q : UpperHemisphere) : ℝ × ℝ :=
    (q.1.1 / q.1.2.2, q.1.2.1 / q.1.2.2)
  have z_ne (q : UpperHemisphere) : q.1.2.2 ≠ 0 := q.2.2.ne'
  have r_g (q : UpperHemisphere) : r (g q) = 1 / q.1.2.2 := by
    have hunit := q.2.1
    have h : 1 + (q.1.1 / q.1.2.2) ^ 2 + (q.1.2.1 / q.1.2.2) ^ 2 =
        (1 / q.1.2.2) ^ 2 := by
      rw [div_pow, div_pow, div_pow, one_pow, add_assoc, ← add_div]
      have hz2 := pow_ne_zero 2 (z_ne q)
      calc
        1 + (q.1.1 ^ 2 + q.1.2.1 ^ 2) / q.1.2.2 ^ 2 =
            (q.1.2.2 ^ 2 + (q.1.1 ^ 2 + q.1.2.1 ^ 2)) / q.1.2.2 ^ 2 := by
              conv_rhs => rw [add_div, div_self hz2]
        _ = 1 / q.1.2.2 ^ 2 := by
          rw [show q.1.2.2 ^ 2 + (q.1.1 ^ 2 + q.1.2.1 ^ 2) = 1 by linarith]
    change Real.sqrt _ = _
    rw [h, Real.sqrt_sq (one_div_pos.2 q.2.2).le]
  have hc_r : Continuous r :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hc_z : Continuous (fun q : UpperHemisphere => q.1.2.2) := by fun_prop
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_
  }, fun _ => rfl, fun _ => rfl⟩
  · intro p
    apply Prod.ext
    · change p.1 / r p / (1 / r p) = p.1
      field_simp [r_ne p]
    · change p.2 / r p / (1 / r p) = p.2
      field_simp [r_ne p]
  · intro q
    apply Subtype.ext
    change ((q.1.1 / q.1.2.2) / r (g q), (q.1.2.1 / q.1.2.2) / r (g q),
      1 / r (g q)) = q.1
    rw [r_g q]
    apply Prod.ext
    · change q.1.1 / q.1.2.2 / (1 / q.1.2.2) = q.1.1
      field_simp [z_ne q]
    · apply Prod.ext
      · change q.1.2.1 / q.1.2.2 / (1 / q.1.2.2) = q.1.2.1
        field_simp [z_ne q]
      · change 1 / (1 / q.1.2.2) = q.1.2.2
        simp
  · exact ((continuous_fst.div hc_r r_ne).prodMk
      ((continuous_snd.div hc_r r_ne).prodMk (continuous_const.div hc_r r_ne))).subtype_mk _
  · exact ((by fun_prop : Continuous fun q : UpperHemisphere => q.1.1).div hc_z z_ne).prodMk
      ((by fun_prop : Continuous fun q : UpperHemisphere => q.1.2.1).div hc_z z_ne)
