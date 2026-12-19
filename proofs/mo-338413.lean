import OMAStatements.S_mo_338413

open OMA.S_mo_338413

namespace OMA.P_mo_338413
open Filter Topology

def bl (m u v : Fin 3 → ℝ) : ℝ := m 0 * (u 0 * v 0) + m 1 * (u 1 * v 1) + m 2 * (u 2 * v 2)

lemma hd_dot (k : Fin 3 → ℝ) {v : ℝ → Fin 3 → ℝ} {v' : Fin 3 → ℝ} {s : ℝ} (h : HasDerivAt v v' s) :
    HasDerivAt (fun s => k ⬝ᵥ v s) (k ⬝ᵥ v') s := by
  have h0 := hasDerivAt_pi.1 h 0
  have h1 := hasDerivAt_pi.1 h 1
  have h2 := hasDerivAt_pi.1 h 2
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((h0.const_mul (k 0)).add (h1.const_mul (k 1))).add (h2.const_mul (k 2))

lemma hd_bl (m : Fin 3 → ℝ) {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun s => bl m (u s) (v s)) (bl m u' (v s) + bl m (u s) v') s := by
  have hu0 := hasDerivAt_pi.1 hu 0
  have hu1 := hasDerivAt_pi.1 hu 1
  have hu2 := hasDerivAt_pi.1 hu 2
  have hv0 := hasDerivAt_pi.1 hv 0
  have hv1 := hasDerivAt_pi.1 hv 1
  have hv2 := hasDerivAt_pi.1 hv 2
  have := (((hu0.mul hv0).const_mul (m 0)).add ((hu1.mul hv1).const_mul (m 1))).add
    ((hu2.mul hv2).const_mul (m 2))
  exact this.congr_deriv (by unfold bl; ring)

lemma tang (m : Fin 3 → ℝ) (α : ℝ → Fin 3 → ℝ) (hα1 : Differentiable ℝ α)
    (hα2 : Differentiable ℝ (deriv α)) (C : ℝ) (hC : ∀ s, bl m (α s) (α s) = C) (t : ℝ) :
    bl m (α t) (deriv α t) = 0 ∧
      bl m (deriv α t) (deriv α t) + bl m (α t) (deriv (deriv α) t) = 0 := by
  have h1 : ∀ s, bl m (α s) (deriv α s) = 0 := by
    intro s
    have hd := hd_bl m (hα1 s).hasDerivAt (hα1 s).hasDerivAt
    have hc : (fun s => bl m (α s) (α s)) = fun _ => C := funext hC
    rw [hc] at hd
    have := hd.unique (hasDerivAt_const s C)
    have e : bl m (deriv α s) (α s) = bl m (α s) (deriv α s) := by simp only [bl]; ring
    linarith
  refine ⟨h1 t, ?_⟩
  have hd := hd_bl m (hα1 t).hasDerivAt (hα2 t).hasDerivAt
  have hc : (fun s => bl m (α s) (deriv α s)) = fun _ => 0 := funext h1
  rw [hc] at hd
  exact (hd.unique (hasDerivAt_const t (0:ℝ)))

lemma key (α : ℝ → Fin 3 → ℝ) (hα1 : Differentiable ℝ α) (hα2 : Differentiable ℝ (deriv α))
    (k x : Fin 3 → ℝ) (H H1 H2 : ℝ → ℝ) (c : ℝ → Fin 3 → ℝ) (N : Set ℝ) (t : ℝ)
    (hN : IsOpen N) (htN : t ∈ N)
    (hc : ∀ s ∈ N, c s = H (k ⬝ᵥ α s) • (α s - (k ⬝ᵥ α s) • x))
    (hH : ∀ s ∈ N, HasDerivAt H (H1 (k ⬝ᵥ α s)) (k ⬝ᵥ α s))
    (hH1 : HasDerivAt H1 (H2 (k ⬝ᵥ α t)) (k ⬝ᵥ α t)) :
    deriv c t = H (k ⬝ᵥ α t) • (deriv α t - (k ⬝ᵥ deriv α t) • x)
        + (H1 (k ⬝ᵥ α t) * (k ⬝ᵥ deriv α t)) • (α t - (k ⬝ᵥ α t) • x) ∧
    deriv (deriv c) t =
      H (k ⬝ᵥ α t) • (deriv (deriv α) t - (k ⬝ᵥ deriv (deriv α) t) • x)
        + (H1 (k ⬝ᵥ α t) * (k ⬝ᵥ deriv α t)) • (deriv α t - (k ⬝ᵥ deriv α t) • x)
        + ((H1 (k ⬝ᵥ α t) * (k ⬝ᵥ deriv α t)) • (deriv α t - (k ⬝ᵥ deriv α t) • x)
          + (H2 (k ⬝ᵥ α t) * (k ⬝ᵥ deriv α t) * (k ⬝ᵥ deriv α t)
              + H1 (k ⬝ᵥ α t) * (k ⬝ᵥ deriv (deriv α) t)) • (α t - (k ⬝ᵥ α t) • x)) := by
  have hq : ∀ s, HasDerivAt (fun s => k ⬝ᵥ α s) (k ⬝ᵥ deriv α s) s :=
    fun s => hd_dot k (hα1 s).hasDerivAt
  have hq1 : ∀ s, HasDerivAt (fun s => k ⬝ᵥ deriv α s) (k ⬝ᵥ deriv (deriv α) s) s :=
    fun s => hd_dot k (hα2 s).hasDerivAt
  set F : ℝ → Fin 3 → ℝ := fun s => H (k ⬝ᵥ α s) • (deriv α s - (k ⬝ᵥ deriv α s) • x)
        + (H1 (k ⬝ᵥ α s) * (k ⬝ᵥ deriv α s)) • (α s - (k ⬝ᵥ α s) • x) with hFdef
  have hF : ∀ s ∈ N, HasDerivAt c (F s) s := by
    intro s hs
    have hg : HasDerivAt (fun s => H (k ⬝ᵥ α s) • (α s - (k ⬝ᵥ α s) • x)) (F s) s :=
      ((hH s hs).comp s (hq s)).smul ((hα1 s).hasDerivAt.sub ((hq s).smul_const x))
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [hN.mem_nhds hs] with y hy using hc y hy
  refine ⟨(hF t htN).deriv, ?_⟩
  have hev : deriv c =ᶠ[𝓝 t] F := by
    filter_upwards [hN.mem_nhds htN] with y hy using (hF y hy).deriv
  rw [hev.deriv_eq]
  have h1 := ((hH t htN).comp t (hq t)).smul ((hα2 t).hasDerivAt.sub ((hq1 t).smul_const x))
  have h2 := ((hH1.comp t (hq t)).mul (hq1 t)).smul ((hα1 t).hasDerivAt.sub ((hq t).smul_const x))
  exact (h1.add h2).deriv

lemma dotc (m A V X : Fin 3 → ℝ) (a1 h q q1 : ℝ) :
    bl m (h • (V - q1 • X) + a1 • (A - q • X)) (h • (V - q1 • X) + a1 • (A - q • X)) =
      a1^2*(bl m A A - 2*q*bl m X A + q^2*bl m X X)
      + 2*a1*h*(bl m A V - q1*bl m X A - q*bl m X V + q*q1*bl m X X)
      + h^2*(bl m V V - 2*q1*bl m X V + q1^2*bl m X X) := by
  simp only [bl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma detc (A V W X : Fin 3 → ℝ) (R a1 a2 h q q1 q2 : ℝ) :
    det3 ((1/R) • X) (h • (V - q1 • X) + a1 • (A - q • X))
      (h • (W - q2 • X) + a1 • (V - q1 • X) + (a1 • (V - q1 • X) + a2 • (A - q • X))) =
      ((a1*(2*a1) - h*a2) * det3 A V X + a1*h*det3 X A W + h^2 * det3 X V W)/R := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma cram (m A V W X Y : Fin 3 → ℝ) :
    det3 A V W * bl m X Y = det3 X V W * bl m A Y - det3 X A W * bl m V Y + det3 A V X * bl m W Y := by
  simp only [bl, det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma gram (m A V W X : Fin 3 → ℝ) :
    det3 A V X * det3 A V W * (m 0 * m 1 * m 2) =
      bl m A A * (bl m V V * bl m X W - bl m V W * bl m X V)
      - bl m A V * (bl m A V * bl m X W - bl m V W * bl m X A)
      + bl m A W * (bl m A V * bl m X V - bl m V V * bl m X A) := by
  simp only [bl, det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma det_smul1 (A V W : Fin 3 → ℝ) (r : ℝ) : det3 (r • A) V W = r * det3 A V W := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
  ring

noncomputable def Hs (u : ℝ) : ℝ := Real.arccos u / √(1 - u^2)
noncomputable def H1s (u : ℝ) : ℝ := (u * Hs u - 1) / (1 - u^2)
noncomputable def H2s (u : ℝ) : ℝ := (Hs u + 3 * u * H1s u) / (1 - u^2)

lemma hp1 (u : ℝ) : HasDerivAt (fun u : ℝ => 1 - u^2) (-(2*u)) u := by
  exact ((hasDerivAt_pow 2 u).const_sub 1).congr_deriv (by norm_num)

lemma hp2 (u : ℝ) : HasDerivAt (fun u : ℝ => u^2 - 1) (2*u) u := by
  exact ((hasDerivAt_pow 2 u).sub_const 1).congr_deriv (by norm_num)

lemma hHs (u : ℝ) (h1 : -1 < u) (h2 : u < 1) : HasDerivAt Hs (H1s u) u := by
  have hpos : 0 < 1 - u^2 := by nlinarith
  have hsq := (hp1 u).sqrt hpos.ne'
  have ha := Real.hasDerivAt_arccos h1.ne' h2.ne
  have := ha.div hsq (Real.sqrt_pos.2 hpos).ne'
  refine this.congr_deriv ?_
  unfold H1s Hs
  have e := Real.sq_sqrt hpos.le
  have hS := (Real.sqrt_pos.2 hpos).ne'
  set S := √(1 - u^2)
  rw [← e]
  field_simp
  try ring

lemma hH1s (u : ℝ) (h1 : -1 < u) (h2 : u < 1) : HasDerivAt H1s (H2s u) u := by
  have hpos : 0 < 1 - u^2 := by nlinarith
  have := (((hasDerivAt_id u).mul (hHs u h1 h2)).sub_const 1).div (hp1 u) hpos.ne'
  refine this.congr_deriv ?_
  unfold H2s H1s
  simp only [Pi.mul_apply, id]
  field_simp
  try ring

noncomputable def Hh (u : ℝ) : ℝ := Real.arcosh u / √(u^2 - 1)
noncomputable def H1h (u : ℝ) : ℝ := (1 - u * Hh u) / (u^2 - 1)
noncomputable def H2h (u : ℝ) : ℝ := -(Hh u + 3 * u * H1h u) / (u^2 - 1)

lemma hHh (u : ℝ) (h1 : 1 < u) : HasDerivAt Hh (H1h u) u := by
  have hpos : 0 < u^2 - 1 := by nlinarith
  have hsq := (hp2 u).sqrt hpos.ne'
  have ha := Real.hasDerivAt_arcosh (Set.mem_Ioi.2 h1)
  have := ha.div hsq (Real.sqrt_pos.2 hpos).ne'
  refine this.congr_deriv ?_
  unfold H1h Hh
  have e := Real.sq_sqrt hpos.le
  have hS := (Real.sqrt_pos.2 hpos).ne'
  set S := √(u^2 - 1)
  rw [← e]
  field_simp
  try ring

lemma hH1h (u : ℝ) (h1 : 1 < u) : HasDerivAt H1h (H2h u) u := by
  have hpos : 0 < u^2 - 1 := by nlinarith
  have := (((hasDerivAt_id u).mul (hHh u h1)).const_sub 1).div (hp2 u) hpos.ne'
  refine this.congr_deriv ?_
  unfold H2h H1h
  simp only [Pi.mul_apply, id]
  field_simp
  try ring

lemma algS1 (R q q1 nV H H1 s θ cb sb d1 : ℝ) (hR : 0 < R) (hs : 0 < s) (hnV : 0 < nV)
    (hs2 : s^2 = 1 - q^2) (hH : H = θ / s) (hH1 : H1 = (q*H - 1)/s^2)
    (hcb : cb = R * q1 / (s * nV)) (hsb : sb = d1 / (R^2 * s * nV))
    (hd : d1^2 = R^4 * (s^2 * nV^2 - R^2 * q1^2)) :
    (H1*q1)^2 * (R^2*(1-q^2)) + 2*(H1*q1)*H*(-R^2*q*q1) + H^2*(nV^2 - R^2*q1^2)
      = nV^2 * (cb^2 + (R*θ/(R*s))^2 * sb^2) := by
  subst hH hH1 hcb hsb
  field_simp
  linear_combination (-R^6*q^2*q1^2*θ^2 + 2*R^6*q*q1^2*s*θ - R^6*q1^2*s^2*θ^2 - R^6*q1^2*s^2 - R^6*q1^2*θ^2 + R^4*nV^2*s^2*θ^2 - d1^2*θ^2) * hs2 + (θ^2*(q - 1)*(q + 1)) * hd

lemma algS2 (R q q1 q2 nV H H1 H2 s θ cb sb d0 d1 e2 e3 VW : ℝ) (hR : 0 < R) (hs : 0 < s) (hnV : 0 < nV)
    (hθ : 0 < θ)
    (hs2 : s^2 = 1 - q^2) (hH : H = θ / s) (hH1 : H1 = (q*H - 1)/s^2) (hH2 : H2 = (H + 3*q*H1)/s^2)
    (hcb : cb = R * q1 / (s * nV)) (hsb : sb = d1 / (R^2 * s * nV))
    (hd : d1^2 = R^4 * (s^2 * nV^2 - R^2 * q1^2))
    (he3 : e3 = (d0*q*R^2 + d1*nV^2) / R^2) (he2 : e2 = (d1*VW - d0*R^2*q1) / nV^2)
    (hq2 : q2 = (d1*d0 - nV^4*R^2*q + R^4*VW*q1) / (R^4 * nV^2)) :
    ((H1*q1*(2*H1*q1) - H*(H2*q1^2 + H1*q2))*d1 + H1*q1*H*e2 + H^2*e3)/R
      = nV^3 * (R*θ/(R*s)) * (1/R*d0/nV^3 + sb*(2*cb^2/(R*θ) - q/(R*s)*(1+cb^2)
          + R*θ*sb^2/(R*s)^2)) := by
  subst hH hH1 hH2 hcb hsb he3 he2 hq2
  field_simp
  linear_combination (-R^2*θ*(R^6*d0*q*q1^2*θ - R^6*d0*q1^2*s - R^4*d0*nV^2*q*s^2*θ + R^4*d0*nV^2*s^3 + R^4*d1*nV^2*q1^2*θ - R^2*d1*nV^4*s^2*θ + d0*d1^2*q*θ - d0*d1^2*s)) * hs2 + (θ*(R^2*d0*q^3*θ - R^2*d0*q^2*s - R^2*d0*q*θ + R^2*d0*s - d1*nV^2*θ)) * hd

lemma algH1 (R q q1 nV H H1 s θ cb sb d1 : ℝ) (hR : 0 < R) (hs : 0 < s) (hnV : 0 < nV)
    (hs2 : s^2 = q^2 - 1) (hH : H = θ / s) (hH1 : H1 = (1 - q*H)/s^2)
    (hcb : cb = -(R * q1) / (s * nV)) (hsb : sb = d1 / (R^2 * s * nV))
    (hd : d1^2 = R^4 * (s^2 * nV^2 - R^2 * q1^2)) :
    (H1*q1)^2 * (R^2*(q^2-1)) + 2*(H1*q1)*H*(R^2*q*q1) + H^2*(nV^2 + R^2*q1^2)
      = nV^2 * (cb^2 + (R*θ/(R*s))^2 * sb^2) := by
  subst hH hH1 hcb hsb
  field_simp
  linear_combination (-R^6*q^2*q1^2*θ^2 + 2*R^6*q*q1^2*s*θ + R^6*q1^2*s^2*θ^2 - R^6*q1^2*s^2 - R^6*q1^2*θ^2 + R^4*nV^2*s^2*θ^2 - d1^2*θ^2) * hs2 + (-θ^2*(q - 1)*(q + 1)) * hd

lemma algH2 (R q q1 q2 nV H H1 H2 s θ cb sb d0 d1 e2 e3 VW : ℝ) (hR : 0 < R) (hs : 0 < s) (hnV : 0 < nV)
    (hθ : 0 < θ)
    (hs2 : s^2 = q^2 - 1) (hH : H = θ / s) (hH1 : H1 = (1 - q*H)/s^2) (hH2 : H2 = -(H + 3*q*H1)/s^2)
    (hcb : cb = -(R * q1) / (s * nV)) (hsb : sb = d1 / (R^2 * s * nV))
    (hd : d1^2 = R^4 * (s^2 * nV^2 - R^2 * q1^2))
    (he3 : e3 = (d0*q*R^2 - d1*nV^2) / R^2) (he2 : e2 = (d1*VW + d0*R^2*q1) / nV^2)
    (hq2 : q2 = (-d1*d0 + nV^4*R^2*q + R^4*VW*q1) / (R^4 * nV^2)) :
    ((H1*q1*(2*H1*q1) - H*(H2*q1^2 + H1*q2))*d1 + H1*q1*H*e2 + H^2*e3)/R
      = nV^3 * (R*θ/(R*s)) * (1/R*d0/nV^3 + sb*(2*cb^2/(R*θ) - q/(R*s)*(1+cb^2)
          + R*θ*sb^2/(R*s)^2)) := by
  subst hH hH1 hH2 hcb hsb he3 he2 hq2
  field_simp
  linear_combination (-R^2*θ*(R^6*d0*q*q1^2*θ - R^6*d0*q1^2*s - R^4*d0*nV^2*q*s^2*θ + R^4*d0*nV^2*s^3 - R^4*d1*nV^2*q1^2*θ + R^2*d1*nV^4*s^2*θ + d0*d1^2*q*θ - d0*d1^2*s)) * hs2 + (-θ*(R^2*d0*q^3*θ - R^2*d0*q^2*s - R^2*d0*q*θ + R^2*d0*s + d1*nV^2*θ)) * hd

lemma blc (m u v : Fin 3 → ℝ) : bl m u v = bl m v u := by simp only [bl]; ring

lemma det_lin3 (A V X : Fin 3 → ℝ) (c q : ℝ) : det3 A V (c • (X - q • A)) = c * det3 A V X := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

lemma diff2 (α : ℝ → Fin 3 → ℝ) (hα : ContDiff ℝ 2 α) :
    Differentiable ℝ α ∧ Differentiable ℝ (deriv α) := by
  refine ⟨hα.differentiable (by norm_num), ?_⟩
  have h := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) α from hα)
  exact h.2.2.differentiable (by norm_num)

lemma final_asm (nV g K D : ℝ) (hnV : 0 < nV) (hD : 0 < D) :
    nV^3 * g * K / (nV * √D)^3 = g * K / (D * √D) := by
  have hs := Real.sqrt_pos.2 hD
  have hD2 := Real.sq_sqrt hD.le
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [show (nV*√D)^3 = nV^3 * (√D^2 * √D) by ring, hD2]
  ring

lemma Dpos (g c sn : ℝ) (hg : 0 < g) (h : c^2 + sn^2 = 1) : 0 < c^2 + g^2 * sn^2 := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    have : sn^2 = 1 := by linarith
    rw [this]; positivity
  · have := pow_pos (abs_pos.2 hc) 2
    rw [sq_abs] at this
    positivity

lemma sph_case (R : ℝ) (α : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t β : ℝ)
    (hR : 0 < R) (hα : ContDiff ℝ 2 α) (hS : ∀ s, α s ∈ sphere R) (hx : x ∈ sphere R)
    (hV0 : deriv α t ≠ 0)
    (hd0 : 0 < sphDist R x (α t)) (hdπ : sphDist R x (α t) < Real.pi * R)
    (hcosβ : Real.cos β = sphLog R (α t) x ⬝ᵥ deriv α t / (sphDist R x (α t) * len3 (deriv α t)))
    (hsinβ : Real.sin β = det3 ((1 / R) • α t) (deriv α t) (sphLog R (α t) x) /
        (sphDist R x (α t) * len3 (deriv α t))) :
    curv ((1 / R) • x) len3 (fun s => sphLog R x (α s)) t =
      newCurv (fun r => R * Real.sin (r / R)) (fun r => Real.cos (r / R))
        (sphDist R x (α t)) β (curv ((1 / R) • α t) len3 α t) := by
  obtain ⟨hα1, hα2⟩ := diff2 α hα
  set m : Fin 3 → ℝ := ![1, 1, 1] with hm
  have hb : ∀ u v : Fin 3 → ℝ, u ⬝ᵥ v = bl m u v := by
    intro u v; simp [bl, m, dotProduct, Fin.sum_univ_three]
  have hm3 : m 0 * m 1 * m 2 = 1 := by simp [m]
  set k : Fin 3 → ℝ := (1 / R^2) • x with hkdef
  have hk : ∀ v, x ⬝ᵥ v / R^2 = k ⬝ᵥ v := by
    intro v; simp only [k, smul_dotProduct, smul_eq_mul]; ring
  have hqc : Continuous (fun s => k ⬝ᵥ α s) :=
    continuous_iff_continuousAt.2 fun s => (hd_dot k (hα1 s).hasDerivAt).continuousAt
  set N := {s | k ⬝ᵥ α s ∈ Set.Ioo (-1 : ℝ) 1} with hNdef
  have hNo : IsOpen N := isOpen_Ioo.preimage hqc
  have hdist : sphDist R x (α t) = R * Real.arccos (k ⬝ᵥ α t) := by
    unfold sphDist; rw [hk]
  have hdist' : sphDist R (α t) x = R * Real.arccos (k ⬝ᵥ α t) := by
    unfold sphDist; rw [dotProduct_comm, hk]
  set q := k ⬝ᵥ α t with hqdef
  set θ := Real.arccos q with hθdef
  have hθpos : 0 < θ := by
    rw [hdist] at hd0; exact pos_of_mul_pos_right hd0 hR.le
  have hq1 : q < 1 := Real.arccos_pos.1 hθpos
  have hq0 : -1 < q := by
    rw [hdist, mul_comm Real.pi R] at hdπ
    exact Real.arccos_lt_pi.1 (lt_of_mul_lt_mul_left hdπ hR.le)
  have htN : t ∈ N := ⟨hq0, hq1⟩
  have hc : ∀ s ∈ N, sphLog R x (α s) = Hs (k ⬝ᵥ α s) • (α s - (k ⬝ᵥ α s) • x) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hs
    unfold sphLog sphDist
    rw [hk, mul_div_cancel_left₀ _ hR.ne', Real.cos_arccos h1.le h2.le, Real.sin_arccos]
    unfold Hs
    rw [mul_div_mul_left _ _ hR.ne']
  obtain ⟨hc1, hc2⟩ := key α hα1 hα2 k x Hs H1s H2s (fun s => sphLog R x (α s)) N t hNo htN hc
    (fun s hs => hHs _ hs.1 hs.2) (hH1s q hq0 hq1)
  set A := α t with hA
  set V := deriv α t with hV
  set W := deriv (deriv α) t with hW
  set q1 := k ⬝ᵥ V with hq1def
  set q2 := k ⬝ᵥ W with hq2def
  set s := √(1 - q^2) with hsdef
  have hspos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs2 : s^2 = 1 - q^2 := Real.sq_sqrt (by nlinarith)
  set nV := len3 V with hnVdef
  have hVVpos : 0 < V ⬝ᵥ V := lt_of_le_of_ne (by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [mul_self_nonneg (V 0), mul_self_nonneg (V 1), mul_self_nonneg (V 2)])
    (fun h => hV0 (dotProduct_self_eq_zero.1 h.symm))
  have hnV : 0 < nV := Real.sqrt_pos.2 hVVpos
  have hVV : bl m V V = nV^2 := by rw [← hb]; exact (Real.sq_sqrt hVVpos.le).symm
  have hAA : bl m A A = R^2 := by rw [← hb]; exact hS t
  have hXX : bl m x x = R^2 := by rw [← hb]; exact hx
  obtain ⟨hAV', hVAW'⟩ := tang m α hα1 hα2 (R^2) (fun s => by rw [← hb]; exact hS s) t
  have hAV : bl m A V = 0 := hAV'
  have hVAW : bl m V V + bl m A W = 0 := hVAW'
  have hAW : bl m A W = -nV^2 := by rw [← hVV]; linarith
  have hXA : bl m x A = R^2 * q := by
    rw [← hb, hqdef, ← hk]; field_simp
  have hXV : bl m x V = R^2 * q1 := by
    rw [← hb, hq1def, ← hk]; field_simp
  have hXW : bl m x W = R^2 * q2 := by
    rw [← hb, hq2def, ← hk]; field_simp
  set d0 := det3 A V W with hd0def
  set d1 := det3 A V x with hd1def
  set e2 := det3 x A W with he2def
  set e3 := det3 x V W with he3def
  set VW := bl m V W with hVWdef
  have cA := cram m A V W x A
  have cV := cram m A V W x V
  have gr := gram m A V W x
  rw [hXA, hAA, blc m V A, hAV, blc m W A, hAW] at cA
  rw [hXV, hAV, hVV, blc m W V] at cV
  rw [hm3, hAA, hVV, hXW, hXV, hAV, hXA, hAW] at gr
  have he3 : e3 = (d0*q*R^2 + d1*nV^2) / R^2 := by
    rw [eq_div_iff (by positivity)]; linear_combination -cA
  have he2 : e2 = (d1*VW - d0*R^2*q1) / nV^2 := by
    rw [eq_div_iff (by positivity)]; linear_combination cV
  have hq2 : q2 = (d1*d0 - nV^4*R^2*q + R^4*VW*q1) / (R^4 * nV^2) := by
    rw [eq_div_iff (by positivity)]; linear_combination -gr
  have hsinθ : Real.sin θ = s := Real.sin_arccos q
  have hcosθ : Real.cos θ = q := Real.cos_arccos hq0.le hq1.le
  have hlog : sphLog R A x = (R * θ / (R * s)) • (x - q • A) := by
    unfold sphLog; rw [hdist', mul_div_cancel_left₀ _ hR.ne', hsinθ, hcosθ]
  have hcb : Real.cos β = R * q1 / (s * nV) := by
    rw [hcosβ, hlog, hdist]
    simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul]
    simp only [hb]
    rw [hXV, hAV, mul_zero, sub_zero]
    field_simp
    try ring
  have hsb : Real.sin β = d1 / (R^2 * s * nV) := by
    rw [hsinβ, hlog, hdist, det_smul1, det_lin3]
    field_simp
    try rfl
  have hd : d1^2 = R^4 * (s^2 * nV^2 - R^2 * q1^2) := by
    have h := Real.cos_sq_add_sin_sq β
    rw [hcb, hsb, div_pow, div_pow, div_add_div _ _ (by positivity) (by positivity),
      div_eq_one_iff_eq (by positivity)] at h
    have h' : (s*nV)^2 * (d1^2 - R^4 * (s^2 * nV^2 - R^2 * q1^2)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by positivity)
    · linarith
  have hH : Hs q = θ / s := rfl
  have hH1 : H1s q = (q * Hs q - 1) / s^2 := by rw [hs2]; rfl
  have hH2 : H2s q = (Hs q + 3 * q * H1s q) / s^2 := by rw [hs2]; rfl
  have E1 := algS1 R q q1 nV (Hs q) (H1s q) s θ (Real.cos β) (Real.sin β) d1 hR hspos hnV hs2 hH hH1
    hcb hsb hd
  have E2 := algS2 R q q1 q2 nV (Hs q) (H1s q) (H2s q) s θ (Real.cos β) (Real.sin β) d0 d1 e2 e3 VW
    hR hspos hnV hθpos hs2 hH hH1 hH2 hcb hsb hd he3 he2 hq2
  have hDpos := Dpos (R * θ / (R * s)) (Real.cos β) (Real.sin β) (by positivity)
    (Real.cos_sq_add_sin_sq β)
  unfold curv
  rw [hc1, hc2, detc]
  have hlen : len3 (Hs q • (V - q1 • x) + (H1s q * q1) • (A - q • x)) =
      nV * √(Real.cos β ^ 2 + (R * θ / (R * s)) ^ 2 * Real.sin β ^ 2) := by
    unfold len3
    rw [hb, dotc, hAA, hXA, hXX, hAV, hXV, hVV]
    rw [show (H1s q * q1)^2*(R^2 - 2*q*(R^2*q) + q^2*R^2) + 2*(H1s q * q1)*Hs q*(0 - q1*(R^2*q)
      - q*(R^2*q1) + q*q1*R^2) + Hs q^2*(nV^2 - 2*q1*(R^2*q1) + q1^2*R^2)
      = nV^2 * (Real.cos β ^ 2 + (R * θ / (R * s)) ^ 2 * Real.sin β ^ 2) by linear_combination E1]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hnV.le]
  rw [hlen]
  have hκ : det3 ((1 / R) • A) V W / len3 V ^ 3 = 1 / R * d0 / nV ^ 3 := by rw [det_smul1]
  simp only [newCurv]
  rw [hκ, hdist, mul_div_cancel_left₀ _ hR.ne', hsinθ, hcosθ]
  rw [show ((H1s q * q1) * (2 * (H1s q * q1)) - Hs q * (H2s q * q1 * q1 + H1s q * q2)) * d1
      + H1s q * q1 * Hs q * e2 + Hs q ^ 2 * e3 =
      (H1s q*q1*(2*H1s q*q1) - Hs q*(H2s q*q1^2 + H1s q*q2))*d1 + H1s q*q1*Hs q*e2 + Hs q^2*e3 by ring]
  rw [E2]
  exact final_asm nV _ _ _ hnV hDpos

lemma tang_pos (R : ℝ) (A V : Fin 3 → ℝ) (hR : 0 < R) (hA : A ∈ hypPlane R)
    (hAV0 : A 0 * V 0 + A 1 * V 1 - A 2 * V 2 = 0) (hV0 : V ≠ 0) : 0 < mink V V := by
  obtain ⟨hAA0, hA2⟩ := hA
  have hAA1 : A 0 ^ 2 + A 1 ^ 2 - A 2 ^ 2 = -R^2 := by unfold mink at hAA0; linarith
  have key : A 2 ^ 2 * mink V V = R^2 * (V 0 ^ 2 + V 1 ^ 2) + (A 0 * V 1 - A 1 * V 0)^2 := by
    unfold mink
    linear_combination (A 0 * V 0 + A 1 * V 1 + A 2 * V 2) * hAV0 - (V 0 ^ 2 + V 1 ^ 2) * hAA1
  have hpos : 0 < V 0 ^ 2 + V 1 ^ 2 := by
    by_contra hneg
    have hle : V 0 ^ 2 + V 1 ^ 2 ≤ 0 := not_lt.1 hneg
    have h0 : V 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm (by linarith [sq_nonneg (V 1)]) (sq_nonneg _))
    have h1 : V 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm (by linarith [sq_nonneg (V 0)]) (sq_nonneg _))
    have h2 : V 2 = 0 := by
      rw [h0, h1] at hAV0
      have : A 2 * V 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    apply hV0
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have : 0 < A 2 ^ 2 * mink V V := by
    rw [key]; exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos hR 2) hpos) (sq_nonneg _)
  exact pos_of_mul_pos_right this (by positivity)

lemma mink_comm (u v : Fin 3 → ℝ) : mink u v = mink v u := by unfold mink; ring

lemma mink_lin (X A V : Fin 3 → ℝ) (c q : ℝ) :
    mink (c • (X - q • A)) V = c * (mink X V - q * mink A V) := by
  unfold mink; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma rcs (R : ℝ) (x A : Fin 3 → ℝ) (hx : x ∈ hypPlane R) (hA : A ∈ hypPlane R) :
    R^2 ≤ -mink x A := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hA1, hA2⟩ := hA
  unfold mink at *
  have h1 : (x 2 * A 2)^2 - (R^2 + x 0 * A 0 + x 1 * A 1)^2 = (R*A 0 - R*x 0)^2 + (R*A 1 - R*x 1)^2
      + (x 0 * A 1 - x 1 * A 0)^2 := by
    linear_combination (-(A 2)^2) * hx1 + (-(R^2 + x 0^2 + x 1^2)) * hA1
  nlinarith [h1, mul_pos hx2 hA2, sq_nonneg (R*A 0 - R*x 0), sq_nonneg (R*A 1 - R*x 1),
    sq_nonneg (x 0 * A 1 - x 1 * A 0)]

lemma hyp_case (R : ℝ) (α : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t β : ℝ)
    (hR : 0 < R) (hα : ContDiff ℝ 2 α) (hS : ∀ s, α s ∈ hypPlane R) (hx : x ∈ hypPlane R)
    (hV0 : deriv α t ≠ 0)
    (hd0 : 0 < hypDist R x (α t))
    (hcosβ : Real.cos β = mink (hypLog R (α t) x) (deriv α t) / (hypDist R x (α t) * lenMink (deriv α t)))
    (hsinβ : Real.sin β = det3 ((1 / R) • α t) (deriv α t) (hypLog R (α t) x) /
        (hypDist R x (α t) * lenMink (deriv α t))) :
    curv ((1 / R) • x) lenMink (fun s => hypLog R x (α s)) t =
      newCurv (fun r => R * Real.sinh (r / R)) (fun r => Real.cosh (r / R))
        (hypDist R x (α t)) β (curv ((1 / R) • α t) lenMink α t) := by
  obtain ⟨hα1, hα2⟩ := diff2 α hα
  set m : Fin 3 → ℝ := ![1, 1, -1] with hm
  have hb : ∀ u v : Fin 3 → ℝ, mink u v = bl m u v := by
    intro u v; simp [bl, m, mink]; ring
  have hm3 : m 0 * m 1 * m 2 = -1 := by simp [m]
  set k : Fin 3 → ℝ := ![-x 0 / R^2, -x 1 / R^2, x 2 / R^2] with hkdef
  have hk : ∀ v, -mink x v / R^2 = k ⬝ᵥ v := by
    intro v; simp only [k, mink, dotProduct, Fin.sum_univ_three]; simp; ring
  have hqc : Continuous (fun s => k ⬝ᵥ α s) :=
    continuous_iff_continuousAt.2 fun s => (hd_dot k (hα1 s).hasDerivAt).continuousAt
  set N := {s | k ⬝ᵥ α s ∈ Set.Ioi (1 : ℝ)} with hNdef
  have hNo : IsOpen N := isOpen_Ioi.preimage hqc
  have hdist : hypDist R x (α t) = R * Real.arcosh (k ⬝ᵥ α t) := by
    unfold hypDist; rw [hk]
  have hdist' : hypDist R (α t) x = R * Real.arcosh (k ⬝ᵥ α t) := by
    unfold hypDist; rw [mink_comm, hk]
  have hqge : 1 ≤ k ⬝ᵥ α t := by
    rw [← hk, le_div_iff₀ (by positivity)]; linarith [rcs R x (α t) hx (hS t)]
  set q := k ⬝ᵥ α t with hqdef
  set θ := Real.arcosh q with hθdef
  have hθpos : 0 < θ := by
    rw [hdist] at hd0; exact pos_of_mul_pos_right hd0 hR.le
  have hq1 : 1 < q := lt_of_le_of_ne hqge (fun h => by
    rw [hθdef, ← h, Real.arcosh_zero] at hθpos; exact lt_irrefl _ hθpos)
  have htN : t ∈ N := hq1
  have hc : ∀ s ∈ N, hypLog R x (α s) = Hh (k ⬝ᵥ α s) • (α s - (k ⬝ᵥ α s) • x) := by
    intro s hs
    have h1 : 1 < k ⬝ᵥ α s := hs
    unfold hypLog hypDist
    rw [hk, mul_div_cancel_left₀ _ hR.ne', Real.cosh_arcosh h1.le, Real.sinh_arcosh h1.le]
    unfold Hh
    rw [mul_div_mul_left _ _ hR.ne']
  obtain ⟨hc1, hc2⟩ := key α hα1 hα2 k x Hh H1h H2h (fun s => hypLog R x (α s)) N t hNo htN hc
    (fun s hs => hHh _ hs) (hH1h q hq1)
  set A := α t with hA
  set V := deriv α t with hV
  set W := deriv (deriv α) t with hW
  set q1 := k ⬝ᵥ V with hq1def
  set q2 := k ⬝ᵥ W with hq2def
  set s := √(q^2 - 1) with hsdef
  have hspos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs2 : s^2 = q^2 - 1 := Real.sq_sqrt (by nlinarith)
  set nV := lenMink V with hnVdef
  have hAA0 : mink A A = -R^2 := (hS t).1
  have hA2 : 0 < A 2 := (hS t).2
  have hXX : bl m x x = -R^2 := by rw [← hb]; exact hx.1
  have hAA : bl m A A = -R^2 := by rw [← hb]; exact hAA0
  obtain ⟨hAV', hVAW'⟩ := tang m α hα1 hα2 (-R^2) (fun s => by rw [← hb]; exact (hS s).1) t
  have hAV : bl m A V = 0 := hAV'
  have hVAW : bl m V V + bl m A W = 0 := hVAW'
  have hVVpos : 0 < mink V V := by
    have hAV0 : A 0 * V 0 + A 1 * V 1 - A 2 * V 2 = 0 := by
      have := hAV; simp only [bl, m] at this; simp at this; linarith
    exact tang_pos R A V hR (hS t) hAV0 hV0
  have hnV : 0 < nV := Real.sqrt_pos.2 hVVpos
  have hVV : bl m V V = nV^2 := by rw [← hb]; exact (Real.sq_sqrt hVVpos.le).symm
  have hAW : bl m A W = -nV^2 := by rw [← hVV]; linarith
  have hXA : bl m x A = -(R^2 * q) := by
    rw [← hb, hqdef, ← hk]; field_simp
  have hXV : bl m x V = -(R^2 * q1) := by
    rw [← hb, hq1def, ← hk]; field_simp
  have hXW : bl m x W = -(R^2 * q2) := by
    rw [← hb, hq2def, ← hk]; field_simp
  set d0 := det3 A V W with hd0def
  set d1 := det3 A V x with hd1def
  set e2 := det3 x A W with he2def
  set e3 := det3 x V W with he3def
  set VW := bl m V W with hVWdef
  have cA := cram m A V W x A
  have cV := cram m A V W x V
  have gr := gram m A V W x
  rw [hXA, hAA, blc m V A, hAV, blc m W A, hAW] at cA
  rw [hXV, hAV, hVV, blc m W V] at cV
  rw [hm3, hAA, hVV, hXW, hXV, hAV, hXA, hAW] at gr
  have he3 : e3 = (d0*q*R^2 - d1*nV^2) / R^2 := by
    rw [eq_div_iff (by positivity)]; linear_combination cA
  have he2 : e2 = (d1*VW + d0*R^2*q1) / nV^2 := by
    rw [eq_div_iff (by positivity)]; linear_combination cV
  have hq2 : q2 = (-d1*d0 + nV^4*R^2*q + R^4*VW*q1) / (R^4 * nV^2) := by
    rw [eq_div_iff (by positivity)]; linear_combination -gr
  have hsinhθ : Real.sinh θ = s := Real.sinh_arcosh hq1.le
  have hcoshθ : Real.cosh θ = q := Real.cosh_arcosh hq1.le
  have hlog : hypLog R A x = (R * θ / (R * s)) • (x - q • A) := by
    unfold hypLog; rw [hdist', mul_div_cancel_left₀ _ hR.ne', hsinhθ, hcoshθ]
  have hcb : Real.cos β = -(R * q1) / (s * nV) := by
    rw [hcosβ, hlog, hdist, mink_lin, hb x V, hb A V, hXV, hAV, mul_zero, sub_zero]
    field_simp
    try ring
  have hsb : Real.sin β = d1 / (R^2 * s * nV) := by
    rw [hsinβ, hlog, hdist, det_smul1, det_lin3]
    field_simp
    try rfl
  have hd : d1^2 = R^4 * (s^2 * nV^2 - R^2 * q1^2) := by
    have h := Real.cos_sq_add_sin_sq β
    rw [hcb, hsb, div_pow, div_pow, div_add_div _ _ (by positivity) (by positivity),
      div_eq_one_iff_eq (by positivity)] at h
    have h' : (s*nV)^2 * (d1^2 - R^4 * (s^2 * nV^2 - R^2 * q1^2)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by positivity)
    · linarith
  have hH : Hh q = θ / s := rfl
  have hH1 : H1h q = (1 - q * Hh q) / s^2 := by rw [hs2]; rfl
  have hH2 : H2h q = -(Hh q + 3 * q * H1h q) / s^2 := by rw [hs2]; rfl
  have E1 := algH1 R q q1 nV (Hh q) (H1h q) s θ (Real.cos β) (Real.sin β) d1 hR hspos hnV hs2 hH hH1
    hcb hsb hd
  have E2 := algH2 R q q1 q2 nV (Hh q) (H1h q) (H2h q) s θ (Real.cos β) (Real.sin β) d0 d1 e2 e3 VW
    hR hspos hnV hθpos hs2 hH hH1 hH2 hcb hsb hd he3 he2 hq2
  have hDpos := Dpos (R * θ / (R * s)) (Real.cos β) (Real.sin β) (by positivity)
    (Real.cos_sq_add_sin_sq β)
  unfold curv
  rw [hc1, hc2, detc]
  have hbb : bl m (Hh q • (V - q1 • x) + (H1h q * q1) • (A - q • x))
      (Hh q • (V - q1 • x) + (H1h q * q1) • (A - q • x)) =
      nV^2 * (Real.cos β ^ 2 + (R * θ / (R * s)) ^ 2 * Real.sin β ^ 2) := by
    rw [dotc, hAA, hXA, hXX, hAV, hXV, hVV]
    linear_combination E1
  have hlen : lenMink (Hh q • (V - q1 • x) + (H1h q * q1) • (A - q • x)) =
      nV * √(Real.cos β ^ 2 + (R * θ / (R * s)) ^ 2 * Real.sin β ^ 2) := by
    unfold lenMink
    rw [hb, hbb, Real.sqrt_mul (by positivity), Real.sqrt_sq hnV.le]
  rw [hlen]
  have hκ : det3 ((1 / R) • A) V W / lenMink V ^ 3 = 1 / R * d0 / nV ^ 3 := by rw [det_smul1]
  simp only [newCurv]
  rw [hκ, hdist, mul_div_cancel_left₀ _ hR.ne', hsinhθ, hcoshθ]
  rw [show ((H1h q * q1) * (2 * (H1h q * q1)) - Hh q * (H2h q * q1 * q1 + H1h q * q2)) * d1
      + H1h q * q1 * Hh q * e2 + Hh q ^ 2 * e3 =
      (H1h q*q1*(2*H1h q*q1) - Hh q*(H2h q*q1^2 + H1h q*q2))*d1 + H1h q*q1*Hh q*e2 + Hh q^2*e3 by ring]
  rw [E2]
  exact final_asm nV _ _ _ hnV hDpos

lemma euc_case (α : ℝ → Fin 2 → ℝ) (x : Fin 2 → ℝ) (t β : ℝ) (ha : 0 < len2 (x - α t)) :
    curv2 (fun s => α s - x) t =
      newCurv (fun r => r) (fun _ => 1) (len2 (x - α t)) β (curv2 α t) := by
  have hd : deriv (fun s => α s - x) = deriv α := deriv_sub_const_fun x
  unfold curv2
  rw [hd]
  set κ := det2 (deriv α t) (deriv (deriv α) t) / len2 (deriv α t) ^ 3
  set a := len2 (x - α t)
  have hcs := Real.cos_sq_add_sin_sq β
  have h0 : 2 * Real.cos β ^ 2 / a - 1 / a * (1 + Real.cos β ^ 2) + a * Real.sin β ^ 2 / a ^ 2 = 0 := by
    field_simp
    linear_combination hcs
  simp only [newCurv]
  rw [div_self ha.ne', h0]
  simp only [one_pow, one_mul, hcs, Real.sqrt_one, mul_zero, add_zero, mul_one, div_one]

end OMA.P_mo_338413


theorem OMA.solution : type_of% @OMA.S_mo_338413.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R α x t β hR hα hS hx hV hd0 hdπ hc hs
    exact OMA.P_mo_338413.sph_case R α x t β hR hα hS hx hV hd0 hdπ hc hs
  · intro α x t β _ _ ha _ _
    exact OMA.P_mo_338413.euc_case α x t β ha
  · intro R α x t β hR hα hS hx hV hd0 hc hs
    exact OMA.P_mo_338413.hyp_case R α x t β hR hα hS hx hV hd0 hc hs
