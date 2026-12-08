import OMAStatements.S_mo_319605

open OMA.S_mo_319605 Polynomial

namespace OMA.P_mo_319605

abbrev Loc {R : Type*} [CommRing R] (f s : R[X]) :=
  Localization.Away (AdjoinRoot.mk f s)

noncomputable abbrev incl {R : Type*} [CommRing R] (f s : R[X]) :=
  algebraMap (AdjoinRoot f) (Loc f s)

noncomputable abbrev base {R : Type*} [CommRing R] (f s : R[X]) :=
  (incl f s).comp (AdjoinRoot.of f)

noncomputable abbrev rx {R : Type*} [CommRing R] (f s : R[X]) :=
  incl f s (AdjoinRoot.root f)

lemma eval_loc {R : Type*} [CommRing R] (f s p : R[X]) :
    p.eval₂ (base f s) (rx f s) = incl f s (AdjoinRoot.mk f p) := by
  rw [← hom_eval₂]
  congr 1
  exact AdjoinRoot.aeval_eq p

lemma root_rel {R : Type*} [CommRing R] (f s : R[X]) :
    f.eval₂ (base f s) (rx f s) = 0 := by
  rw [eval_loc, AdjoinRoot.mk_self, map_zero]

lemma unit_loc {R : Type*} [CommRing R] (f s : R[X]) :
    IsUnit (incl f s (AdjoinRoot.mk f s)) :=
  IsLocalization.Away.algebraMap_isUnit _

lemma makeChart {R : Type*} [CommRing R] (f s h g p q : R[X])
    (z : Loc h g)
    (hm : h.Monic)
    (hh : h.eval₂ (base f s) (incl f s (AdjoinRoot.mk f p)) = 0)
    (hg : g.eval₂ (base f s) (incl f s (AdjoinRoot.mk f p)) = incl f s (AdjoinRoot.mk f s))
    (hf : f.eval₂ (base h g) z = 0)
    (hs : IsUnit (s.eval₂ (base h g) z))
    (hp : p.eval₂ (base h g) z = rx h g)
    (hq : z * incl h g (AdjoinRoot.mk h g) = incl h g (AdjoinRoot.mk h q))
    (hq' : q.eval₂ (base f s) (incl f s (AdjoinRoot.mk f p)) =
      rx f s * incl f s (AdjoinRoot.mk f s))
    (hd : IsUnit (h.derivative.eval₂ (base f s) (incl f s (AdjoinRoot.mk f p)))) :
    Chart f (AdjoinRoot.mk f s) h g p q := by
  let F := AdjoinRoot.lift (base f s) _ hh
  let G := AdjoinRoot.lift (base h g) z hf
  have Fu : IsUnit (F (AdjoinRoot.mk h g)) := by
    simpa only [F, AdjoinRoot.lift_mk, hg] using unit_loc f s
  have Gu : IsUnit (G (AdjoinRoot.mk f s)) := by
    simpa only [G, AdjoinRoot.lift_mk] using hs
  let E : Loc h g →+* Loc f s := IsLocalization.Away.lift _ Fu
  let D : Loc f s →+* Loc h g := IsLocalization.Away.lift _ Gu
  have e_mk (r : R[X]) : E (incl h g (AdjoinRoot.mk h r)) =
      r.eval₂ (base f s) (incl f s (AdjoinRoot.mk f p)) := by
    simp [E, F]
  have d_mk (r : R[X]) : D (incl f s (AdjoinRoot.mk f r)) =
      r.eval₂ (base h g) z := by
    simp [D, G]
  have ez : E z = rx f s := by
    apply (unit_loc f s).mul_right_cancel
    have H := congrArg E hq
    simpa only [map_mul, e_mk, hg, hq'] using H
  have L : D.comp E = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (AdjoinRoot.mk h g))
    apply AdjoinRoot.ringHom_ext
    · ext r
      change D (E (incl h g (AdjoinRoot.mk h (C r)))) = incl h g (AdjoinRoot.mk h (C r))
      rw [e_mk, eval₂_C]
      change D (incl f s (AdjoinRoot.mk f (C r))) = _
      rw [d_mk, eval₂_C]
      rfl
    · change D (E (incl h g (AdjoinRoot.mk h X))) = rx h g
      rw [e_mk, eval₂_X, d_mk, hp]
  have K : E.comp D = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (AdjoinRoot.mk f s))
    apply AdjoinRoot.ringHom_ext
    · ext r
      change E (D (incl f s (AdjoinRoot.mk f (C r)))) = incl f s (AdjoinRoot.mk f (C r))
      rw [d_mk, eval₂_C]
      change E (incl h g (AdjoinRoot.mk h (C r))) = _
      rw [e_mk, eval₂_C]
      rfl
    · change E (D (incl f s (AdjoinRoot.mk f X))) = rx f s
      rw [d_mk, eval₂_X, ez]
  let e : Loc h g ≃+* Loc f s := RingEquiv.ofRingHom E D K L
  refine ⟨hm, ?_, e, ?_, ?_, ?_⟩
  · have H := hd.map D
    rw [← e_mk] at H
    exact (DFunLike.congr_fun L _ ▸ H)
  · intro r
    change E (incl h g (AdjoinRoot.mk h (C r))) = _
    rw [e_mk, eval₂_C]
    rfl
  · change E (incl h g (AdjoinRoot.mk h X)) = _
    rw [e_mk, eval₂_X]
  · change D (incl f s (AdjoinRoot.mk f X)) * _ = _
    rw [d_mk, eval₂_X, hq]

lemma monic_cubic {R : Type*} [CommRing R] (b c d : R) :
    (X ^ 3 + C b * X ^ 2 + C c * X + C d).Monic := by
  apply monic_of_degree_le 3
  · apply degree_add_le_of_degree_le
    · apply degree_add_le_of_degree_le
      · apply degree_add_le_of_degree_le
        · exact degree_X_pow_le 3
        · exact (degree_C_mul_X_pow_le 2 b).trans (by decide)
      · exact (degree_C_mul_X_le c).trans (by decide)
    · exact degree_C_le.trans (by decide)
  · simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

lemma firstChart {R : Type*} [CommRing R] (a b c d : R)
    (f : R[X]) (hf : f = C a * X ^ 3 + C b * X ^ 2 + C c * X + C d)
    (hu : IsUnit (AdjoinRoot.mk f f.derivative)) :
    Chart f (AdjoinRoot.mk f (C a))
      (X ^ 3 + C b * X ^ 2 + C (a * c) * X + C (a ^ 2 * d))
      (C a) (C a * X) X := by
  let h : R[X] := X ^ 3 + C b * X ^ 2 + C (a * c) * X + C (a ^ 2 * d)
  let i := base f (C a)
  let j := base h (C a)
  let x := rx f (C a)
  let y := rx h (C a)
  let v : Loc h (C a) := IsLocalization.Away.invSelf (AdjoinRoot.mk h (C a))
  have hv : j a * v = 1 := IsLocalization.Away.mul_invSelf (AdjoinRoot.mk h (C a))
  have Hf : i a * x ^ 3 + i b * x ^ 2 + i c * x + i d = 0 := by
    simpa only [hf, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X] using root_rel f (C a)
  have Hh : y ^ 3 + j b * y ^ 2 + j a * j c * y + j a ^ 2 * j d = 0 := by
    have H := root_rel h (C a)
    change (X ^ 3 + C b * X ^ 2 + C (a * c) * X + C (a ^ 2 * d)).eval₂ j y = 0 at H
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X] at H
    simpa only [map_mul, map_pow] using H
  have ep : incl f (C a) (AdjoinRoot.mk f (C a * X)) = i a * x := by
    rw [← eval_loc, eval₂_mul, eval₂_C, eval₂_X]
  apply makeChart f (C a) h (C a) (C a * X) X (y * v)
  · exact monic_cubic _ _ _
  · rw [ep]
    simp only [h, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X]
    simp only [map_mul, map_pow]
    change (i a * x)^3 + i b * (i a * x)^2 + i a * i c * (i a * x) + i a^2 * i d = 0
    linear_combination (i a)^2 * Hf
  · rw [eval₂_C]
    rfl
  · simp only [hf, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X]
    change j a * (y * v)^3 + j b * (y * v)^2 + j c * (y * v) + j d = 0
    linear_combination v^2 * Hh + (y^3*v^2 - j c*y*v - j d*(j a*v+1)) * hv
  · rw [eval₂_C]
    exact unit_loc h (C a)
  · simp only [eval₂_mul, eval₂_C, eval₂_X]
    change j a * (y * v) = y
    linear_combination y * hv
  · change y * v * j a = y
    linear_combination y * hv
  · rw [ep, eval₂_X]
    change i a * x = x * i a
    ring
  · rw [ep]
    have H := hu.map (incl f (C a))
    have U := (unit_loc f (C a)).mul H
    have eq : h.derivative.eval₂ i (i a * x) = i a * incl f (C a) (AdjoinRoot.mk f f.derivative) := by
      rw [← eval_loc f (C a) f.derivative]
      simp only [h, hf, derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X,
        derivative_X_pow, derivative_C, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow,
        eval₂_X, eval₂_zero, eval₂_natCast, zero_add, add_zero]
      simp only [map_mul, map_natCast, Nat.reduceSub, pow_one]
      change 3 * (i a * x)^2 + i b * 2 * (i a * x) + i a * i c =
        i a * (i a * 3 * x^2 + i b * 2 * x + i c)
      ring
    rw [eq]
    exact U

lemma cover {R : Type*} [CommRing R] (a b c d : R)
    (f : R[X]) (hf : f = C a * X ^ 3 + C b * X ^ 2 + C c * X + C d)
    (hu : IsUnit (AdjoinRoot.mk f f.derivative)) :
    Ideal.span ({AdjoinRoot.mk f (C a), AdjoinRoot.mk f (chartCoordinate a b c 0),
      AdjoinRoot.mk f (chartCoordinate a b c 1)} : Set (AdjoinRoot f)) = ⊤ := by
  let I := Ideal.span ({AdjoinRoot.mk f (C a), AdjoinRoot.mk f (chartCoordinate a b c 0),
      AdjoinRoot.mk f (chartCoordinate a b c 1)} : Set (AdjoinRoot f))
  let k := (Ideal.Quotient.mk I).comp (AdjoinRoot.mk f)
  have Ha : k (C a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have H0 : k (chartCoordinate a b c 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have H1 : k (chartCoordinate a b c 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have Hb : k (C b) = 0 := by
    simp only [chartCoordinate, mul_zero, add_zero, pow_two, C_0, sub_zero, map_add, map_mul, Ha, zero_mul, zero_add] at H0
    simp only [chartCoordinate, mul_one, map_add, map_mul, map_pow, map_sub, map_one, map_ofNat, Ha, mul_zero, zero_mul, add_zero, zero_add] at H1
    linear_combination H1 - H0
  have Hc : k (C c) = 0 := by
    simpa [chartCoordinate, Ha, Hb] using H0
  apply I.eq_top_of_isUnit_mem _ hu
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change k f.derivative = 0
  simp [hf, derivative_add, derivative_C, Ha, Hb, Hc]

lemma shiftedEval {R S : Type*} [CommRing R] [CommRing S] (a b c d t : R)
    (f : R[X]) (hf : f = C a * X ^ 3 + C b * X ^ 2 + C c * X + C d)
    (k : R →+* S) (w : S) :
    f.eval₂ k w = (w - k t) * (chartCoordinate a b c t).eval₂ k w +
      k (a*t^3 + b*t^2 + c*t + d) := by
  simp only [hf, chartCoordinate, eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_pow, eval₂_X]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma secondChart {R : Type*} [CommRing R] (a b c d t : R)
    (f : R[X]) (hf : f = C a * X ^ 3 + C b * X ^ 2 + C c * X + C d)
    (hu : IsUnit (AdjoinRoot.mk f f.derivative)) :
    let bt := b + 3 * a * t
    let ct := c + 2 * b * t + 3 * a * t ^ 2
    let dt := a * t ^ 3 + b * t ^ 2 + c * t + d
    let p := chartCoordinate a b c t
    Chart f (AdjoinRoot.mk f p)
      (X ^ 3 - C ct * X ^ 2 + C (bt * dt) * X - C (a * dt ^ 2))
      X p (C t * X - C dt) := by
  intro bt ct dt p
  let h : R[X] := X ^ 3 - C ct * X ^ 2 + C (bt * dt) * X - C (a * dt ^ 2)
  let i := base f p
  let j := base h X
  let x := rx f p
  let y := rx h X
  let P := incl f p (AdjoinRoot.mk f p)
  let v : Loc h X := IsLocalization.Away.invSelf (AdjoinRoot.mk h X)
  let z := j t - j dt * v
  have hv : y * v = 1 := IsLocalization.Away.mul_invSelf (AdjoinRoot.mk h X)
  have ep : P = i a * (x - i t)^2 + i bt * (x - i t) + i ct := by
    change incl f p (AdjoinRoot.mk f p) = _
    rw [← eval_loc f p p]
    change (chartCoordinate a b c t).eval₂ i x = _
    simp only [chartCoordinate, eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X] <;> rfl
  have shift (k : R →+* Loc f p) (w : Loc f p) :
      f.eval₂ k w = (w-k t)*p.eval₂ k w + k dt := shiftedEval a b c d t f hf k w
  have rel : (x - i t) * P + i dt = 0 := by
    have H := root_rel f p
    rw [shift, eval_loc] at H
    exact H
  have Hh : y^3 - j ct * y^2 + j bt * j dt * y - j a * j dt^2 = 0 := by
    have H := root_rel h X
    change h.eval₂ j y = 0 at H
    simp only [h, eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X] at H
    simpa only [map_mul, map_pow] using H
  have hp : p.eval₂ j z = y := by
    simp only [p, chartCoordinate, eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    change j a * (z - j t)^2 + j bt * (z - j t) + j ct = y
    dsimp only [z]
    linear_combination -v^2 * Hh + ((y-j ct)*(y*v+1)+j bt*j dt*v) * hv
  apply makeChart f p h X p (C t * X - C dt) z
  · change (X ^ 3 - C ct * X ^ 2 + C (bt * dt) * X - C (a * dt ^ 2)).Monic
    simpa only [map_neg, sub_eq_add_neg, neg_mul] using monic_cubic (-ct) (bt * dt) (-(a * dt^2))
  · change h.eval₂ i P = 0
    simp only [h, eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X]
    simp only [map_mul, map_pow]
    change P^3 - i ct * P^2 + i bt * i dt * P - i a * i dt^2 = 0
    linear_combination P^2 * ep + (i a*((x-i t)*P-i dt)+i bt*P) * rel
  · rw [eval₂_X]
  · change f.eval₂ j z = 0
    rw [shiftedEval a b c d t f hf]
    change (z - j t) * p.eval₂ j z + j dt = 0
    rw [hp]
    dsimp only [z]
    linear_combination -(j dt) * hv
  · rw [hp]
    exact unit_loc h X
  · exact hp
  · rw [← eval_loc h X (C t * X - C dt)]
    simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X]
    change z * y = j t * y - j dt
    dsimp only [z]
    linear_combination -(j dt) * hv
  · simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X]
    change i t * P - i dt = x * P
    linear_combination -rel
  · change IsUnit (h.derivative.eval₂ i P)
    have H := hu.map (incl f p)
    have U := (unit_loc f p).mul H
    have eq : h.derivative.eval₂ i P = P * incl f p (AdjoinRoot.mk f f.derivative) := by
      rw [← eval_loc f p f.derivative]
      change (X ^ 3 - C ct * X ^ 2 + C (bt * dt) * X - C (a * dt ^ 2)).derivative.eval₂ i P =
        P * f.derivative.eval₂ i x
      simp only [hf, derivative_add, derivative_sub, derivative_C_mul_X_pow,
        derivative_C_mul_X, derivative_X_pow, derivative_C, eval₂_add, eval₂_sub,
        eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, eval₂_zero, eval₂_natCast, zero_add, add_zero, sub_zero]
      simp only [map_mul, map_natCast, Nat.reduceSub, pow_one]
      change 3 * P^2 - i ct * 2 * P + i bt * i dt =
        P * (i a * 3 * x^2 + i b * 2 * x + i c)
      have der : i a * 3 * x^2 + i b * 2 * x + i c =
          3 * i a * (x-i t)^2 + 2 * i bt * (x-i t) + i ct := by
        simp only [bt, ct, map_add, map_mul, map_pow, map_ofNat]
        ring
      rw [der]
      linear_combination 3*P*ep + i bt*rel
    rw [eq]
    exact U

end OMA.P_mo_319605

open OMA.P_mo_319605

theorem OMA.solution : type_of% @OMA.S_mo_319605.main := by
  intro R inst a b c d ha ha1 f hu
  dsimp only
  constructor
  · exact cover a b c d f rfl hu
  constructor
  · exact firstChart a b c d f rfl hu
  · intro t ht
    exact secondChart a b c d t f rfl hu
