import OMAStatements.S_mo_332979

open OMA.S_mo_332979

namespace OMA.P_mo_332979

open Complex
noncomputable def e (a t : ℝ) : ℂ := exp (↑(a*t) * I)
noncomputable def rot (a : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (↑a * I * q.1, 0)
noncomputable def move (a b t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (e a t * p.1, e b t * p.2)
noncomputable def lift (w : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (↑(1+w*square p.2) * I * p.1, ↑(1-w*square p.1) * I * p.2)
noncomputable def flow (w t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  move (1+w*square p.2) (1-w*square p.1) t p

@[simp] theorem e_zero (a : ℝ) : e a 0 = 1 := by simp [e]
@[simp] theorem square_e (a t : ℝ) : square (e a t) = 1 := by
  rw [square, e, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
  norm_num
@[simp] theorem square_emul (a t : ℝ) (z : ℂ) : square (e a t * z) = square z := by
  change normSq (e a t * z) = normSq z
  rw [normSq_mul]
  change square (e a t) * square z = square z
  simp
theorem e_add (a s t : ℝ) : e a (s+t) = e a s * e a t := by
  simp [e, mul_add, add_mul, exp_add]
theorem e_sub (a b t : ℝ) : e (a-b) t = e a t * star (e b t) := by
  simp [e, star_def, ← exp_conj, sub_mul, sub_eq_add_neg, add_mul, exp_add]

theorem d_e (a t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => e a s * z) (↑a * I * (e a t * z)) t := by
  have h := (((hasDerivAt_id t).const_mul a).ofReal_comp.mul_const I).cexp.mul_const z
  simpa only [e, id_eq, mul_one, mul_assoc, mul_left_comm, mul_comm] using h

theorem d_move (a b t : ℝ) (p : ℂ × ℂ) :
    HasDerivAt (fun s => move a b s p)
      (↑a * I * (move a b t p).1, ↑b * I * (move a b t p).2) t :=
  (d_e a t p.1).prodMk (d_e b t p.2)

theorem hopf_move (a b t : ℝ) (p : ℂ × ℂ) :
    hopf (move a b t p) = (e (a-b) t * (hopf p).1, (hopf p).2) := by
  apply Prod.ext
  · simp [hopf, move, e_sub, mul_comm, mul_left_comm, mul_assoc]
  · simp [hopf, move]

theorem central_move (a t : ℝ) (z : ℂ) :
    central (e a t * z) = (e a t * (central z).1, (central z).2) := by
  simp [central, mul_div_assoc]

theorem diff_central (z : ℂ) : DifferentiableAt ℝ central z := by
  have h : DifferentiableAt ℝ (fun z : ℂ => 1 + square z) z := by
    unfold square
    simp only [normSq_apply]
    fun_prop
  have hn : 0 < 1 + square z := by
    have := normSq_nonneg z
    unfold square
    linarith
  have hs : DifferentiableAt ℝ (fun z : ℂ => Real.sqrt (1 + square z)) z :=
    (Real.contDiffAt_sqrt (ne_of_gt hn) : ContDiffAt ℝ 1 Real.sqrt _).differentiableAt (by norm_num) |>.comp z h
  have hne : Real.sqrt (1 + square z) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn)
  unfold central
  apply DifferentiableAt.prodMk
  · have hi : DifferentiableAt ℝ (fun z : ℂ => z) z := differentiableAt_id
    have he : (fun u : ℂ => u / (Real.sqrt (1 + square u) : ℂ)) =
        (fun u : ℂ => (Real.sqrt (1 + square u))⁻¹ • u) := by
      funext u
      rw [real_smul, ofReal_inv, div_eq_inv_mul]
    rw [he]
    exact (hs.inv hne).smul hi
  · exact hs.inv hne

theorem central_deriv (a : ℝ) (z : ℂ) :
    fderiv ℝ central z (↑a * I * z) = rot a (central z) := by
  have h := (diff_central z).hasFDerivAt.comp_hasDerivAt_of_eq 0 (d_e a 0 z)
    (by simp : z = e a 0 * z)
  have h' : HasDerivAt (fun s => central (e a s * z)) (rot a (central z)) 0 := by
    simp_rw [central_move]
    simpa [rot] using (d_e a 0 (central z).1).prodMk (hasDerivAt_const 0 (central z).2)
  simpa using h.deriv.symm.trans h'.deriv

theorem diff_hopf (p : ℂ × ℂ) : DifferentiableAt ℝ hopf p := by
  unfold hopf square
  simp only [star_def, normSq_apply]
  fun_prop

theorem hopf_deriv (w : ℝ) (p : ℂ × ℂ) (hp : p ∈ sphere3) :
    fderiv ℝ hopf p (lift w p - vertical p) = rot w (hopf p) := by
  let a := w*square p.2
  let b := -w*square p.1
  have hab : a-b=w := by
    change square p.1 + square p.2 = 1 at hp
    dsimp [a,b]
    linear_combination w * hp
  have hd := (diff_hopf p).hasFDerivAt.comp_hasDerivAt_of_eq 0 (d_move a b 0 p)
    (by simp [move] : p = move a b 0 p)
  have hd' : HasDerivAt (fun s => hopf (move a b s p)) (rot w (hopf p)) 0 := by
    simp_rw [hopf_move, hab]
    simpa [rot] using (d_e w 0 (hopf p).1).prodMk (hasDerivAt_const 0 (hopf p).2)
  have he : (↑a * I * (move a b 0 p).1, ↑b * I * (move a b 0 p).2) =
      lift w p - vertical p := by
    simp [a,b,move,lift,vertical,Prod.sub_def] <;> constructor <;> ring
  rw [he] at hd
  exact hd.deriv.symm.trans hd'.deriv

theorem period_int (a t : ℝ) (h : e a t = 1) : ∃ n : ℤ, a*t = n*(2*Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have hh := congrArg Complex.im hn
  simpa [mul_im, mul_re] using hh

end OMA.P_mo_332979

open OMA.P_mo_332979

theorem OMA.solution : type_of% @OMA.S_mo_332979.main := by
  let w : ℝ := 2*Real.sqrt 2
  have hw : 0 < w := by dsimp [w]; positivity
  refine ⟨w, ne_of_gt hw, rot w, lift w, (fun t => (e w t, 0)), flow w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rot
    fun_prop
  · have hre : ContDiff ℝ ⊤ Complex.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ⊤ Complex.im := Complex.imCLM.contDiff
    have hs : ContDiff ℝ ⊤ square := by
      unfold square
      simp only [Complex.normSq_apply]
      exact (hre.mul hre).add (him.mul him)
    have hc : ContDiff ℝ ⊤ Complex.ofReal := Complex.ofRealCLM.contDiff
    have hfst : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => square p.1) := hs.comp contDiff_fst
    have hsnd : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => square p.2) := hs.comp contDiff_snd
    have h1 : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => ((1+w*square p.2 : ℝ) : ℂ)) :=
      hc.comp (contDiff_const.add (contDiff_const.mul hsnd))
    have h2 : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => ((1-w*square p.1 : ℝ) : ℂ)) :=
      hc.comp (contDiff_const.sub (contDiff_const.mul hfst))
    exact ((h1.mul contDiff_const).mul contDiff_fst).prodMk ((h2.mul contDiff_const).mul contDiff_snd)
  · intro z
    rw [central_deriv]
    constructor
    · rfl
    · simp [rot] <;> rfl
  · intro q _
    simp [dot2, rot, Complex.star_def, Complex.mul_re, Complex.mul_im]
    ring
  · intro p hp
    refine ⟨?_, ?_, ?_, hopf_deriv w p hp⟩
    · change square p.1 + square p.2 = 1 at hp
      change square (2*p.1*star p.2) + (square p.1-square p.2)^2 = 1
      simp [square, Complex.normSq_mul, Complex.star_def] at *
      nlinarith
    · simp [dot3, lift, Complex.star_def, Complex.mul_re, Complex.mul_im]
      ring
    · simp [dot3, vertical, lift, Prod.sub_def, square, Complex.normSq_apply, Complex.star_def,
        Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
      ring
  · intro t
    exact ⟨by simp [sphere2], by simpa [rot] using (d_e w t 1).prodMk (hasDerivAt_const t (0:ℝ))⟩
  · refine ⟨2*Real.pi/w, div_pos (by positivity) hw, ?_⟩
    intro t
    have h : e w (2*Real.pi/w) = 1 := by
      unfold e
      rw [show w * (2*Real.pi/w) = 2*Real.pi by field_simp]
      push_cast
      exact Complex.exp_two_pi_mul_I
    simp [e_add, h]
  · refine ⟨Real.pi/w, ?_⟩
    have h : e w (Real.pi/w) = -1 := by
      unfold e
      rw [show w*(Real.pi/w) = Real.pi by field_simp]
      exact Complex.exp_pi_mul_I
    simp [h]
    norm_num
  · intro p hp
    refine ⟨by simp [flow, move], ?_, ?_⟩
    · intro s t
      simp [flow, move, e_add, mul_assoc]
    · intro t
      refine ⟨?_, ?_⟩
      · simpa [flow, move, sphere3] using hp
      · simpa [flow, move, lift] using d_move (1+w*square p.2) (1-w*square p.1) t p
  · intro p hp h
    obtain ⟨s, hs⟩ := h
    have h1 : square p.1 = 1/2 := by
      change square p.1 + square p.2 = 1 at hp
      have := congrArg Prod.snd hs
      change 0 = square p.1 - square p.2 at this
      linarith
    have h2 : square p.2 = 1/2 := by
      change square p.1 + square p.2 = 1 at hp
      linarith
    refine ⟨?_, ?_⟩
    · intro t
      refine ⟨t+s, ?_⟩
      unfold flow
      rw [hopf_move, ← hs]
      rw [show (1+w*square p.2)-(1-w*square p.1)=w by rw [h1,h2]; ring]
      simp [e_add]
    · intro T hT he
      have hn1 : p.1 ≠ 0 := by intro h; simp [h,square] at h1
      have hn2 : p.2 ≠ 0 := by intro h; simp [h,square] at h2
      have he1 := congrArg Prod.fst he
      have he2 := congrArg Prod.snd he
      change e (1+w*square p.2) T * p.1 = p.1 at he1
      change e (1-w*square p.1) T * p.2 = p.2 at he2
      rw [h2, show w*(1/2)=Real.sqrt 2 by dsimp [w]; ring] at he1
      rw [h1, show w*(1/2)=Real.sqrt 2 by dsimp [w]; ring] at he2
      obtain ⟨n, hn⟩ := period_int _ _ (mul_right_cancel₀ hn1 (he1.trans (one_mul _).symm))
      obtain ⟨m, hm⟩ := period_int _ _ (mul_right_cancel₀ hn2 (he2.trans (one_mul _).symm))
      have hsum : 2*T = ((n:ℝ)+m)*(2*Real.pi) := by linarith
      have hsub : 2*Real.sqrt 2*T = ((n:ℝ)-m)*(2*Real.pi) := by linarith
      have hnm : n+m ≠ 0 := by
        intro hh
        have hh' : (n:ℝ)+m=0 := by exact_mod_cast hh
        rw [hh', zero_mul] at hsum
        exact hT (by linarith)
      apply irrational_sqrt_two.ne_rational (n-m) (n+m)
      push_cast
      apply (eq_div_iff (by exact_mod_cast hnm)).2
      apply mul_right_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
      linear_combination hsub - Real.sqrt 2 * hsum
