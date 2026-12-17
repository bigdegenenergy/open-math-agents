import OMAStatements.S_mo_290277

open OMA.S_mo_290277

namespace OMA.P_mo_290277

theorem planar_dependent (x y p q : ℝ)
    (h : omega ((x,y),(0,0)) ((p,q),(0,0)) = 0) :
    ¬ independent ((x,y),(0,0)) ((p,q),(0,0)) := by
  have hdet : x*q - y*p = 0 := by simpa [omega] using h
  intro hind
  have h₁ : p • (((x,y),(0,0)) : Phase) + (-x) • ((p,q),(0,0)) = 0 := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change p*x + (-x)*p = 0
      ring
    · change p*y + (-x)*q = 0
      linear_combination -hdet
    · change p*0 + (-x)*0 = 0
      ring
    · change p*0 + (-x)*0 = 0
      ring
  have h₂ : q • (((x,y),(0,0)) : Phase) + (-y) • ((p,q),(0,0)) = 0 := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change q*x + (-y)*p = 0
      linear_combination hdet
    · change q*y + (-y)*q = 0
      ring
    · change q*0 + (-y)*0 = 0
      ring
    · change q*0 + (-y)*0 = 0
      ring
  have hx : x = 0 := neg_eq_zero.mp (hind p (-x) h₁).2
  have hy : y = 0 := neg_eq_zero.mp (hind q (-y) h₂).2
  exact one_ne_zero (hind 1 0 (by simp [hx, hy])).1

theorem moment_gradient (F : ℝ × ℝ → ℝ) (z : Phase) :
    gradient (F ∘ J) z = ((deriv (fun t => F (t*z.1.2,z.1.2)) z.1.1,
      deriv (fun t => F (z.1.1*t,t)) z.1.2),(0,0)) := by
  simp [gradient, Function.comp_def, J, deriv_const]

end OMA.P_mo_290277

open OMA.P_mo_290277

theorem OMA.solution : type_of% @OMA.S_mo_290277.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c d hc z
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · change a*(c*z.1.1+d)+b = (a*c)*z.1.1+(a*d+b)
        ring
      · change z.1.2/c/a = z.1.2/(a*c)
        field_simp [ha, hc]
        <;> ring
    · intro z
      refine ⟨?_, ?_⟩
      · rcases z with ⟨⟨x,y⟩,w⟩
        simp [act]
      · refine Prod.ext (Prod.ext ?_ ?_) rfl
        · change a⁻¹*(a*z.1.1+b)+ -b/a = z.1.1
          field_simp [ha]
          <;> ring
        · change z.1.2/a/a⁻¹ = z.1.2
          field_simp [ha]
    · intro h
      have hb : b = 0 := by
        simpa [act] using congrArg (fun z : Phase => z.1.1) (h ((0,0),(0,0)))
      have ha' : a = 1 := by
        simpa [act, hb] using congrArg (fun z : Phase => z.1.1) (h ((1,0),(0,0)))
      exact ⟨ha', hb⟩
    · intro u v
      simp only [omega, act, add_zero]
      field_simp [ha]
      <;> ring
    · intro z
      refine Prod.ext ?_ rfl
      change (a*z.1.1+b)*(z.1.2/a) = z.1.1*z.1.2+(b/a)*z.1.2
      field_simp [ha]
      <;> ring
  · intro r s z u
    constructor
    · have hA : HasDerivAt (fun t : ℝ => 1+t*r) r 0 :=
        (hasDerivAt_mul_const (x := (0 : ℝ)) r).const_add 1
      have h₁ : HasDerivAt (fun t : ℝ => (1+t*r)*z.1.1+t*s) (r*z.1.1+s) 0 :=
        (hA.mul_const z.1.1).add (hasDerivAt_mul_const s)
      have h₂ : HasDerivAt (fun t : ℝ => z.1.2/(1+t*r)) (-r*z.1.2) 0 := by
        simpa [mul_comm] using
          (hasDerivAt_const (0 : ℝ) z.1.2).fun_div hA (by simp)
      exact (h₁.prodMk h₂).prodMk (hasDerivAt_const (0 : ℝ) z.2)
    · have h₁ : HasDerivAt (fun t : ℝ => z.1.1+t*u.1.1) u.1.1 0 :=
        (hasDerivAt_mul_const (x := (0 : ℝ)) u.1.1).const_add z.1.1
      have h₂ : HasDerivAt (fun t : ℝ => z.1.2+t*u.1.2) u.1.2 0 :=
        (hasDerivAt_mul_const (x := (0 : ℝ)) u.1.2).const_add z.1.2
      have h := ((h₁.mul h₂).const_mul r).add (h₂.const_mul s)
      convert h using 1 <;> first | rfl | (simp [omega] <;> ring)
  · intro z hz
    have h₁ : gradient (fun p => (J p).1) z = ((z.1.2,z.1.1),(0,0)) := by
      simp [gradient, J, deriv_mul_const_field, deriv_const_mul_field, deriv_id'']
    have h₂ : gradient (fun p => (J p).2) z = ((0,1),(0,0)) := by
      simp [gradient, J, deriv_id'']
    dsimp only
    rw [h₁, h₂]
    refine ⟨?_, by simp [omega]⟩
    intro r s h
    have hq := congrArg (fun v : Phase => v.1.1) h
    change r*z.1.2 + s*0 = 0 at hq
    have hr : r = 0 := (mul_eq_zero.mp (by simpa using hq)).resolve_right hz
    have hp := congrArg (fun v : Phase => v.1.2) h
    change r*z.1.1 + s*1 = 0 at hp
    exact ⟨hr, by simpa [hr] using hp⟩
  · intro F G z
    dsimp only
    rw [moment_gradient F z, moment_gradient G z]
    exact planar_dependent _ _ _ _
