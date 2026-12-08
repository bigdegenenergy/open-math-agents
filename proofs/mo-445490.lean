import OMAStatements.S_mo_445490

open OMA.S_mo_445490
open Filter Set

namespace OMA.P_mo_445490

lemma recip (a x : ℝ) (h : x - a ≠ 0) :
    HasDerivAt (fun u : ℝ => 1 / (u-a)) (-1 / (x-a)^2) x := by
  convert (hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id x).sub_const a) h using 1 <;> (first | rfl | simp [id_eq])

lemma gauge (a d p x : ℝ) (ha : a < x) (hd : d < x) :
    HasDerivAt (fun u : ℝ => ((u-a)/(u-d))^p)
      (((x-a)/(x-d))^p * (p*(1/(x-a)-1/(x-d)))) x := by
  have hax : x-a ≠ 0 := by linarith
  have hdx : x-d ≠ 0 := by linarith
  have hpos : 0 < (x-a)/(x-d) := div_pos (by linarith) (by linarith)
  have h := (((hasDerivAt_id x).sub_const a).fun_div ((hasDerivAt_id x).sub_const d) hdx).rpow_const (p := p) (Or.inl hpos.ne')
  convert h using 1 <;> try rfl
  simp only [id_eq]
  rw [Real.rpow_sub hpos, Real.rpow_one]
  try dsimp
  field_simp
  <;> ring

end OMA.P_mo_445490

open OMA.P_mo_445490

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_445490.main := by
  intro α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ hab hbc hcd hs y hy z hz
  dsimp only
  let t : ℝ → ℝ := fun x => (x-α)/(β-α)*((β-δ)/(x-δ))
  let g : ℝ → ℝ := fun x => ((x-α)/(x-δ))^a₁ * ((x-β)/(x-δ))^b₁ * ((x-γ)/(x-δ))^c₁
  let L : ℝ → ℝ := fun x => a₁*(1/(x-α)-1/(x-δ)) + b₁*(1/(x-β)-1/(x-δ)) + c₁*(1/(x-γ)-1/(x-δ))
  let L' : ℝ → ℝ := fun x => a₁*(-1/(x-α)^2+1/(x-δ)^2) + b₁*(-1/(x-β)^2+1/(x-δ)^2) + c₁*(-1/(x-γ)^2+1/(x-δ)^2)
  let K : ℝ := (β-δ)*(α-δ)/(β-α)
  let T : ℝ → ℝ := fun x => K/(x-δ)^2
  have hba : β-α ≠ 0 := by linarith
  have hT (x : ℝ) (hx : δ < x) : HasDerivAt t (T x) x := by
    have hxd : x-δ ≠ 0 := by linarith
    have h := (((hasDerivAt_id x).sub_const α).div_const (β-α)).mul
      ((hasDerivAt_const x (β-δ)).fun_div ((hasDerivAt_id x).sub_const δ) hxd)
    convert h using 1 <;> try rfl
    try dsimp [T,K]
    field_simp
    <;> ring
  have hG (x : ℝ) (hx : δ < x) : HasDerivAt g (g x * L x) x := by
    have h := ((gauge α δ a₁ x (by linarith) hx).mul (gauge β δ b₁ x (by linarith) hx)).mul (gauge γ δ c₁ x (by linarith) hx)
    convert h using 1 <;> try rfl
    try dsimp [g,L]
    ring
  have hL : HasDerivAt L (L' z) z := by
    have h := (((recip α z (by linarith)).sub (recip δ z (by linarith))).const_mul a₁).add
      ((((recip β z (by linarith)).sub (recip δ z (by linarith))).const_mul b₁).add
        (((recip γ z (by linarith)).sub (recip δ z (by linarith))).const_mul c₁))
    convert h using 1 <;> (try rfl)
    · funext x
      simp only [L, Pi.add_apply, Pi.sub_apply]
      ring
    · dsimp [L']
      ring
  have hzd : z-δ ≠ 0 := by linarith
  have ht' : HasDerivAt T (-2*K/(z-δ)^3) z := by
    have h := (hasDerivAt_const z K).fun_div (((hasDerivAt_id z).sub_const δ).pow 2) (pow_ne_zero _ hzd)
    convert h using 1 <;> try rfl
    try dsimp
    field_simp
    <;> ring
  have hy₁ : Differentiable ℝ y := hy.differentiable (by norm_num)
  have hy₂ : Differentiable ℝ (deriv y) := hy.differentiable_deriv_two
  have hW (x : ℝ) (hx : δ < x) :
      HasDerivAt (fun u => g u * y (t u))
        (g x * L x * y (t x) + g x * (deriv y (t x) * T x)) x :=
    (hG x hx).mul ((hy₁ (t x)).hasDerivAt.comp x (hT x hx))
  have hEq : (deriv (fun u => g u * y (t u))) =ᶠ[nhds z]
      (fun x => g x * L x * y (t x) + g x * (deriv y (t x) * T x)) := by
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact (hW x hx).deriv
  have hW₂ : deriv (deriv (fun u => g u * y (t u))) z =
      g z * ((L z^2 + L' z) * y (t z) +
        (2 * L z * T z - 2*K/(z-δ)^3) * deriv y (t z) +
        T z^2 * deriv (deriv y) (t z)) := by
    rw [hEq.deriv_eq]
    have h := (((hG z hz).mul hL).mul ((hy₁ (t z)).hasDerivAt.comp z (hT z hz))).add
      ((hG z hz).mul (((hy₂ (t z)).hasDerivAt.comp z (hT z hz)).mul ht'))
    change deriv (g * L * (y ∘ t) + g * ((deriv y ∘ t) * T)) z = _
    rw [h.deriv]
    simp only [Pi.mul_apply, Function.comp_apply]
    ring
  change fuchsOp α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ (fun x => g x * y (t x)) z =
    g z * (deriv t z)^2 * heunOp _ _ _ _ _ _ _ y (t z)
  unfold fuchsOp heunOp
  rw [hW₂, (hW z hz).deriv, (hT z hz).deriv]
  have hza : z-α ≠ 0 := by linarith
  have hzb : z-β ≠ 0 := by linarith
  have hzc : z-γ ≠ 0 := by linarith
  have hab' : α-β ≠ 0 := by linarith
  have hcd' : γ-δ ≠ 0 := by linarith
  have hbd' : β-δ ≠ 0 := by linarith
  have had' : α-δ ≠ 0 := by linarith
  have hT0 : t z = (z-α)*(β-δ)/((β-α)*(z-δ)) := by
    dsimp [t]; field_simp <;> ring
  have hT1 : t z - 1 = (α-δ)*(z-β)/((β-α)*(z-δ)) := by
    dsimp [t]; field_simp <;> ring
  have hTa : t z - t γ = K*(z-γ)/((z-δ)*(γ-δ)) := by
    dsimp [t,K]; field_simp; ring

  dsimp only
  set P := (1-a₁-a₂)/(z-α) + (1-b₁-b₂)/(z-β) + (1-c₁-c₂)/(z-γ) + (1-d₁-d₂)/(z-δ)
  set Q := (a₁*a₂*((α-β)*(α-γ)*(α-δ))/(z-α) + b₁*b₂*((β-α)*(β-γ)*(β-δ))/(z-β) +
      c₁*c₂*((γ-α)*(γ-β)*(γ-δ))/(z-γ) + d₁*d₂*((δ-α)*(δ-β)*(δ-γ))/(z-δ)) /
      ((z-α)*(z-β)*(z-γ)*(z-δ))
  set H := (1+a₁-a₂)/t z + (1+b₁-b₂)/(t z-1) + (1+c₁-c₂)/(t z-t γ)
  set q := -(a₁+b₁)*(a₂+b₂-1)*(β-δ)^2/((α-β)*(γ-δ)) +
    (a₁*a₂*(γ-α)+(β-δ)*(-a₁*a₂-a₁*b₂+a₁-a₂*b₁+b₁))/(γ-δ) +
    (β-δ)*(a₁*a₂+a₁*b₂-a₁+a₂*b₁+b₁*b₂-b₁+c₁*c₂-d₁*d₂)/(α-β) -
    a₁*a₂-a₁*c₂+a₁-a₂*c₁-c₁*c₂*(γ-δ)/(α-β)+c₁
  set N := (a₁+b₁+c₁+d₁)*(a₁+b₁+c₁+d₂)*t z-q
  have hd₂ : d₂ = 2-a₁-a₂-b₁-b₂-c₁-c₂-d₁ := by linarith
  have h1 : 2*L z*T z - 2*K/(z-δ)^3 + P*T z = T z^2*H := by
    dsimp only [P,H]
    rw [hT1,hTa,hT0]
    dsimp only [L,T,K]
    rw [hd₂]
    field_simp
    <;> ring
  have hFactor : T z^2/(t z*(t z-1)*(t z-t γ)) =
      (β-α)*(γ-δ)/((z-α)*(z-β)*(z-γ)*(z-δ)) := by
    rw [hT1,hTa,hT0]
    dsimp only [T,K]
    field_simp
    <;> ring
  have h0 : L z^2 + L' z + P*L z + Q = T z^2*(N/(t z*(t z-1)*(t z-t γ))) := by
    calc
      _ = ((β-α)*(γ-δ)/((z-α)*(z-β)*(z-γ)*(z-δ)))*N := by
        dsimp only [L,L',P,Q,N,q]
        rw [hT0,hd₂]
        field_simp
        <;> ring
      _ = _ := by rw [← hFactor]; ring
  linear_combination (g z * y (t z))*h0 + (g z * deriv y (t z))*h1
