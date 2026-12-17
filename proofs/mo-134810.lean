import OMAStatements.S_mo_134810

open OMA.S_mo_134810 Complex

namespace OMA.P_mo_134810

theorem eq_of_exp_eq (g h : C(ℂ, ℂ)) (h0 : g 0 = h 0)
    (he : ∀ z, exp (g z) = exp (h z)) : g = h := by
  let f : C(ℂ, ℂ) := ⟨fun z => exp (h z), continuous_exp.comp h.continuous⟩
  obtain ⟨k, _, hk⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (a₀ := 0) (e₀ := h 0) rfl (fun z => exp_ne_zero (h z))
  exact (hk g ⟨h0, funext he⟩).trans (hk h ⟨rfl, rfl⟩).symm

end OMA.P_mo_134810

open OMA.P_mo_134810

theorem OMA.solution : type_of% @OMA.S_mo_134810.main := by
  intro E _ hE _ _ a ha0 ha
  obtain ⟨e₀⟩ := hE
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      have h := hp ((Real.pi : ℂ) * I)
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change exp ((Real.pi : ℂ) * I) * p.1 = p.1 at h₁
      change exp (-((Real.pi : ℂ) * I)) * p.2 = p.2 at h₂
      rw [exp_pi_mul_I] at h₁
      rw [exp_neg_pi_mul_I] at h₂
      apply Prod.ext
      · change p.1 = 0
        linear_combination -h₁ / 2
      · change p.2 = 0
        linear_combination -h₂ / 2
    · rintro rfl z
      exact Prod.ext (mul_zero _) (mul_zero _)
  · intro f hf hn hinv
    let f' : C(E × Plane, ℂ) := ⟨f, hf⟩
    let x₀ : E × Plane := (e₀, 0)
    obtain ⟨L, ⟨_, hL⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      f' (a₀ := x₀) (e₀ := log (f x₀)) (exp_log (hn x₀)) (fun x => hn x)
    have hL' (x : E × Plane) : exp (L x) = f x := congrFun hL x
    refine ⟨L, L.continuous, ?_, hL'⟩
    intro z e p
    have hm : Continuous fun w : ℂ => movePt w p := by
      unfold movePt
      fun_prop
    let g : C(ℂ, ℂ) :=
      ⟨fun w => L (a w e, movePt w p), L.continuous.comp ((ha e).prodMk hm)⟩
    let h : C(ℂ, ℂ) := ⟨fun _ => L (e, p), continuous_const⟩
    have h0 : g 0 = h 0 := by
      change L (a 0 e, movePt 0 p) = L (e, p)
      simp [ha0, movePt]
    have he (w : ℂ) : exp (g w) = exp (h w) := by
      change exp (L (a w e, movePt w p)) = exp (L (e, p))
      rw [hL', hL']
      exact hinv w e p
    exact DFunLike.congr_fun (eq_of_exp_eq g h h0 he) z
  · let F : E × Plane → ℂ := fun x => 1 - x.2.1 * x.2.2
    refine ⟨F, by dsimp [F]; fun_prop, ?_, ?_, fun e p => p.property, ?_⟩
    · intro z e p
      change 1 - (exp z * p.1) * (exp (-z) * p.2) = 1 - p.1 * p.2
      have hex : exp z * exp (-z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      rw [mul_mul_mul_comm, hex, one_mul]
    · intro e
      change 1 - (0 : ℂ) * 0 = 1
      simp
    · rintro ⟨L, hL, he⟩
      let c (z : ℂ) : Cut := ⟨(1, 1 - exp z), by simpa using exp_ne_zero z⟩
      have hc : Continuous c := by
        apply Continuous.subtype_mk
        fun_prop
      let g : C(ℂ, ℂ) := ⟨fun z => L (e₀, c z), hL.comp (continuous_const.prodMk hc)⟩
      have hg (z : ℂ) : exp (g z) = exp z := by
        change exp (L (e₀, c z)) = exp z
        simpa [F, c] using he e₀ (c z)
      let h : C(ℂ, ℂ) := ⟨fun z => z + g 0, continuous_id.add continuous_const⟩
      have h0 : g 0 = h 0 := (zero_add (g 0)).symm
      have hex (z : ℂ) : exp (g z) = exp (h z) := by
        change exp (g z) = exp (z + g 0)
        rw [exp_add, hg, hg, exp_zero, mul_one]
      have hgh := eq_of_exp_eq g h h0 hex
      let w : ℂ := 2 * (Real.pi : ℂ) * I
      have hw : exp w = 1 := exp_two_pi_mul_I
      have hcw : c w = c 0 := Subtype.ext (by simp [c, hw])
      have hgw : g w = g 0 := congrArg (fun p : Cut => L (e₀, p)) hcw
      have hw0 : w = 0 := add_right_cancel (show w + g 0 = 0 + g 0 by
        have hEq : w + g 0 = g w := (DFunLike.congr_fun hgh w).symm
        simpa only [hgw, zero_add] using hEq)
      have him := congrArg Complex.im hw0
      simp [w, Complex.mul_im] at him
