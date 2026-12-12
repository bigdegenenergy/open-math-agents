import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

noncomputable section
open Polynomial Complex Finset Metric Set
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (z : ℂ) : Prop := p.derivative.eval z = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {z | IsCriticalPoint p z}
theorem root_radius_of_coefficient_sum (P : ℂ[X]) (d : ℕ) (hdeg : P.natDegree ≤ d)
    (B : ℕ → ℝ) (hb : ∀ i<d, ‖P.coeff i‖ ≤ B i) (r : ℝ) (hr : 0<r)
    (hdom : (∑ i∈range d, B i*r^i)<‖P.coeff d‖*r^d)
    (z : ℂ) (hz : P.eval z=0) : ‖z‖<r := by
  by_contra! hout
  let t := ‖z‖/r
  have ht : 1 ≤ t := (one_le_div hr).mpr hout
  have hrt : r*t=‖z‖ := by dsimp [t]; field_simp
  have hsum := Polynomial.eval_eq_sum_range' (p:=P) (hdeg.trans_lt (Nat.lt_succ_self d)) z
  rw [hz,sum_range_succ] at hsum
  have htop : P.coeff d*z^d= -(∑ i∈range d, P.coeff i*z^i) := by
    linear_combination -hsum
  have he := congrArg norm htop
  simp only [norm_mul,norm_pow,norm_neg] at he
  have hh (i : ℕ) (hi : i∈range d) :
      ‖P.coeff i*z^i‖  ≤  B i*r^i*t^d := by
    have hi' := mem_range.mp hi
    rw [norm_mul,norm_pow,←hrt,mul_pow,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hb i hi') (pow_nonneg hr.le i))
      (pow_le_pow_right₀ ht hi'.le) (pow_nonneg (zero_le_one.trans ht) i)
      (mul_nonneg ((norm_nonneg _).trans (hb i hi')) (pow_nonneg hr.le i))
  have hle := (norm_sum_le (range d) (fun i => P.coeff i*z^i)).trans (sum_le_sum hh)
  rw [←sum_mul,←he,←hrt,mul_pow,←mul_assoc] at hle
  exact hdom.not_ge ((mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le ht) d)).mp hle)


end EHP

noncomputable section

open Polynomial Finset Metric

namespace EHP

/-- The coefficients multiplying the derivative and the value difference
at a pair of critical points z and tz. Both auxiliary parameters are free. -/
def criticalPairDerivativeWeight (n j : ℕ) (t b : ℂ) : ℂ :=
  1+b*(t^j-t^(n-1))

def criticalPairValueWeight (n j : ℕ) (t b : ℂ) : ℂ :=
  n*(1-t^(j+1))-(j+1:ℕ)*(1-t^n+b*(t^j-t^(n-1)))

private def pairDerivative (p : ℂ[X]) (n : ℕ) (t b : ℂ) : ℂ[X] :=
  C (1-b*t^(n-1))*p.derivative + C b*p.derivative.comp (C t*X)

private theorem pairDerivative_coeff (p : ℂ[X]) (n j : ℕ) (t b : ℂ) :
    (pairDerivative p n t b).coeff j =
      (j+1:ℕ)*p.coeff (j+1)*criticalPairDerivativeWeight n j t b := by
  simp only [pairDerivative, criticalPairDerivativeWeight, coeff_add, coeff_C_mul,
    comp_C_mul_X_coeff, coeff_derivative, Nat.cast_succ]
  ring

private def pairDifference (p : ℂ[X]) (n : ℕ) (t b : ℂ) : ℂ[X] :=
  C (n:ℂ)*(p-p.comp (C t*X)) -
    X*(C (1-t^n-b*t^(n-1))*p.derivative + C b*p.derivative.comp (C t*X))

private theorem pairDifference_coeff (p : ℂ[X]) (n j : ℕ) (t b : ℂ) :
    (pairDifference p n t b).coeff (j+1) =
      p.coeff (j+1)*criticalPairValueWeight n j t b := by
  simp only [pairDifference, criticalPairValueWeight, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_add, comp_C_mul_X_coeff, coeff_derivative, Nat.cast_succ]
  ring

/-- Two critical equations bound the radius and the value difference
simultaneously. The derivative weight is normalized to one at the top
degree, whereas the top coefficient of the difference vanishes. -/
theorem critical_chord_le_of_weight_bounds (p : ℂ[X]) (hp : p.Monic)
    (n : ℕ) (hn : 0<n) (hd : p.natDegree=n) (M : ℕ→ℝ)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ M j)
    (z t b a : ℂ) (hz : IsCriticalPoint p z) (hw : IsCriticalPoint p (t*z))
    (R K : ℝ) (hR : 0<R)
    (radius : (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*M (j+1)*
      ‖criticalPairDerivativeWeight n j t b‖*R^j) < n*R^(n-1))
    (chord : (∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1))
       ≤  n*K) :
    ‖p.eval z-p.eval (t*z)‖  ≤  K := by
  change p.derivative.eval z=0 at hz
  change p.derivative.eval (t*z)=0 at hw
  have last : n-1+1=n := by omega
  have pn : p.coeff n=1 := hd ▸ hp.coeff_natDegree
  let P := pairDerivative p n t b
  have pdeg : P.natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [pairDerivative_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+1)]
    simp
  have ptop : P.coeff (n-1)=(n:ℂ) := by
    rw [pairDerivative_coeff,last,pn]
    simp [criticalPairDerivativeWeight]
  have pzero : P.eval z=0 := by
    simp only [P,pairDerivative,eval_add,eval_mul,eval_C,eval_comp,eval_X,hz,hw,mul_zero,add_zero]
  have rz : ‖z‖<R := by
    apply root_radius_of_coefficient_sum P (n-1) pdeg
      (fun j => ((j+1:ℕ):ℝ)*M (j+1)*‖criticalPairDerivativeWeight n j t b‖) _ R hR _ z pzero
    · intro j hj
      rw [pairDerivative_coeff,norm_mul,norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cap _ (by omega) (by omega)) (Nat.cast_nonneg _)) (norm_nonneg _)
    · simpa only [ptop,Complex.norm_natCast] using radius
  let G := pairDifference p n t a
  have gdeg : G.natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pairDifference_coeff]
    rcases eq_or_lt_of_le (by omega : n ≤ j+1) with h|h
    · have hj : j=n-1 := by omega
      simp only [criticalPairValueWeight,hj,last,sub_self,mul_zero,add_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hd ▸ h),zero_mul]
  have gzero : G.coeff 0=0 := by
    simp [G,pairDifference,coeff_sub,coeff_C_mul,comp_C_mul_X_coeff]
  have gv : G.eval z=(n:ℂ)*(p.eval z-p.eval (t*z)) := by
    simp only [G,pairDifference,eval_sub,eval_mul,eval_C,eval_comp,eval_X,eval_add,
      hz,hw,mul_zero,add_zero,sub_zero]
  have es := Polynomial.eval_eq_sum_range' (p:=G) (gdeg.trans_lt (Nat.lt_succ_self _)) z
  rw [sum_range_succ',gzero,zero_mul,add_zero] at es
  have vals : (n:ℝ)*‖p.eval z-p.eval (t*z)‖  ≤ 
      ∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1) := by
    rw [←Complex.norm_natCast n,←norm_mul,←gv,es]
    apply (norm_sum_le ..).trans (sum_le_sum ?_)
    intro j hj
    have hj' := mem_range.mp hj
    rw [pairDifference_coeff,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (cap _ (by omega) (by omega)) (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) rz.le _) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg ((norm_nonneg _).trans (cap _ (by omega) (by omega))) (norm_nonneg _))
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : 0<(n:ℝ))).mp (vals.trans chord)

/-- A cover of the closed unit disk of ratios gives a uniform bound on
the entire set of critical values. Coincident critical points are included. -/
theorem critical_diameter_le_of_ratio_cover (p : ℂ[X]) (hp : p.Monic)
    (n : ℕ) (hn : 0<n) (hd : p.natDegree=n) (M : ℕ→ℝ)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ M j) (K : ℝ) (hK : 0 ≤ K)
    (cover : ∀ t : ℂ, ‖t‖ ≤ 1 → ∃ (R : ℝ) (b a : ℂ), 0<R ∧
      (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*M (j+1)*‖criticalPairDerivativeWeight n j t b‖*R^j)
        < n*R^(n-1) ∧
      (∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1))  ≤  n*K) :
    diam (criticalValues p)  ≤  K := by
  have ordered (z w : ℂ) (hz : IsCriticalPoint p z) (hw : IsCriticalPoint p w)
      (hle : ‖w‖ ≤ ‖z‖) : ‖p.eval z-p.eval w‖ ≤ K := by
    by_cases h : z=0
    · subst z
      have hw₀ : w=0 := norm_le_zero_iff.mp (by simpa only [norm_zero] using hle)
      simpa only [hw₀,sub_self,norm_zero] using hK
    let t := w/z
    have htz : t*z=w := div_mul_cancel₀ _ h
    have ht : ‖t‖ ≤ 1 := by
      rw [show ‖t‖=‖w‖/‖z‖ from norm_div ..]
      exact (div_le_one (norm_pos_iff.mpr h)).mpr hle
    obtain ⟨R,b,a,hR,r,c⟩ := cover t ht
    rw [←htz] at hw ⊢
    exact critical_chord_le_of_weight_bounds p hp n hn hd M cap z t b a hz hw R K hR r c
  apply diam_le_of_forall_dist_le hK
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
  rw [dist_eq_norm]
  rcases le_total ‖w‖ ‖z‖ with h|h
  · exact ordered z w hz hw h
  · rw [norm_sub_rev]; exact ordered w z hw hz h

end EHP


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates

open Finset
namespace EHP.Certificates.CriticalPair

def base : ℕ := 4096

structure Witness where
  radius : ℕ
  bRe : ℤ
  bIm : ℤ
  aRe : ℤ
  aIm : ℤ

def point (x y : ℤ) : IntRectangle := ⟨.point x,.point y⟩

def boxPow (I : IntRectangle) : ℕ → IntRectangle
  | 0 => .realPoint 1
  | k+1 => (boxPow I k).mul I

/-- All powers are enclosed at the same integer scale, including the constant. -/
def commonPower (I : IntRectangle) (n j : ℕ) : IntRectangle :=
  (boxPow I j).scale (base^(n-j))

def upperNorm (I : IntRectangle) : ℕ := I.normSq.hi.toNat.sqrt+1

def derivativeBox (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  (IntRectangle.realPoint (base^(n+1):ℕ)).add ((point w.bRe w.bIm).mul
    ((commonPower I n j).sub (commonPower I n (n-1))))

def valueBox (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  let P := commonPower I n
  ((P 0).sub (P (j+1)) |>.scale (n*base)).sub
    ((((P 0).sub (P n)).scale base |>.add ((point w.aRe w.aIm).mul
      ((P j).sub (P (n-1))))).scale (j+1))

def normBound (n : ℕ) (I : IntRectangle) : ℚ := (upperNorm I:ℚ)/(base:ℚ)^(n+1)

def Valid (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) (w : Witness) : Prop :=
  let R := (w.radius:ℚ)/(base:ℚ)
  0<R ∧
  (∑ j ∈ range (n-1), ((j+1:ℕ):ℚ)*M (j+1)*normBound n (derivativeBox n j I w)*R^j)
    < n*R^(n-1) ∧
  (∑ j ∈ range (n-1), M (j+1)*normBound n (valueBox n j I w)*R^(j+1))  ≤  n*K

instance (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) (w : Witness) :
    Decidable (Valid n M K I w) := by unfold Valid; infer_instance

noncomputable section
private def decode (x y : ℤ) : ℂ := (⟨(x:ℝ),(y:ℝ)⟩ : ℂ)/(base:ℂ)

private theorem point_correct (x y : ℤ) : (point x y).Contains ((base:ℂ)*decode x y) := by
  have hb : (base:ℂ) ≠ 0 := by norm_num [base]
  rw [decode,mul_comm,div_mul_cancel₀ _ hb]
  exact ⟨IntSpan.point_mem _,IntSpan.point_mem _⟩

private theorem boxPow_correct (I : IntRectangle) (z : ℂ) (h : I.Contains z) (j : ℕ) :
    (boxPow I j).Contains (z^j) := by
  induction j with
  | zero => simpa only [boxPow,pow_zero,Int.cast_one] using IntRectangle.realPoint_mem 1
  | succ k ih => simpa only [boxPow,pow_succ] using IntRectangle.mul_mem ih h

private theorem commonPower_correct (I : IntRectangle) (n j : ℕ) (hj : j ≤ n)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    (commonPower I n j).Contains ((base:ℂ)^n*t^j) := by
  have e : ((base^(n-j):ℕ):ℂ)*((base:ℂ)*t)^j=(base:ℂ)^n*t^j := by
    rw [Nat.cast_pow,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
  rw [←e]
  exact IntRectangle.scale_mem _ (boxPow_correct I ((base:ℂ)*t) h j)

private theorem normBound_correct (n : ℕ) (I : IntRectangle) (z : ℂ)
    (h : I.Contains ((base:ℂ)^(n+1)*z)) : ‖z‖ ≤ (normBound n I:ℝ) := by
  have hsq := (IntRectangle.normSq_mem h).2
  have a : (I.normSq.hi:ℝ) ≤ (I.normSq.hi.toNat:ℝ) := by exact_mod_cast Int.self_le_toNat _
  have b : (I.normSq.hi.toNat:ℝ) ≤ (upperNorm I:ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' I.normSq.hi.toNat).le
  have hab := (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg (upperNorm I))).mp (hsq.trans (a.trans b))
  rw [norm_mul,norm_pow,Complex.norm_natCast] at hab
  simp only [normBound,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow]
  apply (le_div_iff₀ (by norm_num [base] : 0<(base:ℝ)^(n+1))).mpr
  simpa only [mul_comm ‖z‖] using hab

private theorem derivativeBox_correct (n j : ℕ) (hj : j ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    ‖criticalPairDerivativeWeight n j t (decode w.bRe w.bIm)‖ ≤ (normBound n (derivativeBox n j I w):ℝ) := by
  apply normBound_correct
  have u := IntRectangle.add_mem (IntRectangle.realPoint_mem ((base^(n+1):ℕ):ℤ))
    (IntRectangle.mul_mem (point_correct w.bRe w.bIm)
      (IntRectangle.sub_mem (commonPower_correct I n j hj t h) (commonPower_correct I n (n-1) (Nat.sub_le ..) t h)))
  convert u using 1
  · rfl
  unfold criticalPairDerivativeWeight
  push_cast
  rw [pow_succ (base:ℂ) n]
  ring

private theorem valueBox_correct (n j : ℕ) (hj : j+1 ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    ‖criticalPairValueWeight n j t (decode w.aRe w.aIm)‖ ≤ (normBound n (valueBox n j I w):ℝ) := by
  apply normBound_correct
  have u := IntRectangle.sub_mem
    (IntRectangle.scale_mem (n*base) (IntRectangle.sub_mem (commonPower_correct I n 0 (by omega) t h)
      (commonPower_correct I n (j+1) hj t h)))
    (IntRectangle.scale_mem (j+1) (IntRectangle.add_mem
      (IntRectangle.scale_mem base (IntRectangle.sub_mem (commonPower_correct I n 0 (by omega) t h)
        (commonPower_correct I n n le_rfl t h)))
      (IntRectangle.mul_mem (point_correct w.aRe w.aIm) (IntRectangle.sub_mem
        (commonPower_correct I n j (by omega) t h) (commonPower_correct I n (n-1) (Nat.sub_le ..) t h)))))
  convert u using 1
  · rfl
  unfold criticalPairValueWeight
  push_cast
  rw [pow_succ (base:ℂ) n]
  ring

def BoundsAt (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (t : ℂ) : Prop :=
  ∃ (R : ℝ) (b a : ℂ), 0<R ∧
    (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*(M (j+1):ℝ)*‖criticalPairDerivativeWeight n j t b‖*R^j)
      < n*R^(n-1) ∧
    (∑ j ∈ range (n-1), (M (j+1):ℝ)*‖criticalPairValueWeight n j t a‖*R^(j+1))  ≤  n*(K:ℝ)

theorem valid_sound {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {I : IntRectangle} {w : Witness}
    (positive : ∀ j, 0 ≤ M j) (ok : Valid n M K I w) (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    BoundsAt n M K t := by
  let R := (w.radius:ℚ)/(base:ℚ)
  obtain ⟨rp,rad,val⟩ := ok
  have hr : 0<(R:ℝ) := by exact_mod_cast rp
  refine ⟨(R:ℝ),decode w.bRe w.bIm,decode w.aRe w.aIm,hr,?_,?_⟩
  · refine lt_of_le_of_lt (sum_le_sum (g:=fun j => ((j+1:ℕ):ℝ)*(M (j+1):ℝ)*
        (normBound n (derivativeBox n j I w):ℝ)*(R:ℝ)^j) ?_) ?_
    · intro j hj
      have hM : 0 ≤ (M (j+1):ℝ) := by exact_mod_cast positive (j+1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (derivativeBox_correct n j (by have := mem_range.mp hj; omega) I w t h)
        (mul_nonneg (Nat.cast_nonneg _) hM)) (pow_nonneg hr.le _)
    · exact_mod_cast rad
  · refine le_trans (sum_le_sum (g:=fun j => (M (j+1):ℝ)*(normBound n (valueBox n j I w):ℝ)*
        (R:ℝ)^(j+1)) ?_) ?_
    · intro j hj
      have hM : 0 ≤ (M (j+1):ℝ) := by exact_mod_cast positive (j+1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (valueBox_correct n j (by have := mem_range.mp hj; omega) I w t h) hM) (pow_nonneg hr.le _)
    · exact_mod_cast val

end
end EHP.Certificates.CriticalPair

open Polynomial Metric Finset

namespace EHP.Certificates.CriticalPair

def root : IntRectangle := ⟨⟨-(base:ℤ),base⟩,⟨0,base⟩⟩

def half (I : IntSpan) (right : Bool) : IntSpan :=
  let m := (I.lo+I.hi)/2
  if right then ⟨m,I.hi⟩ else ⟨I.lo,m⟩

def quadrant (I : IntRectangle) (right upper : Bool) : IntRectangle :=
  ⟨half I.re right,half I.im upper⟩

inductive Tree where
  | outside
  | leaf (w : Witness)
  | branch (sw se nw ne : Tree)

def Tree.check (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) : Tree → Bool
  | .outside => decide ((base:ℤ)^2<I.normSq.lo)
  | .leaf w => decide (Valid n M K I w)
  | .branch sw se nw ne => sw.check n M K (quadrant I false false) &&
      se.check n M K (quadrant I true false) && nw.check n M K (quadrant I false true) &&
      ne.check n M K (quadrant I true true)

def Covered (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) : Prop :=
  ∃ tree : Tree, tree.check n M K I = true

theorem covered_branch {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {I : IntRectangle}
    (sw : Covered n M K (quadrant I false false)) (se : Covered n M K (quadrant I true false))
    (nw : Covered n M K (quadrant I false true)) (ne : Covered n M K (quadrant I true true)) :
    Covered n M K I := by
  obtain ⟨a,ha⟩ := sw
  obtain ⟨b,hb⟩ := se
  obtain ⟨c,hc⟩ := nw
  obtain ⟨d,hd⟩ := ne
  exact ⟨.branch a b c d,by simp only [Tree.check,ha,hb,hc,hd,Bool.and_self]⟩

noncomputable section

private theorem half_contains {I : IntSpan} {x : ℝ} (h : I.Contains x) :
    (half I false).Contains x ∨ (half I true).Contains x := by
  rcases le_total x (((I.lo+I.hi)/2:ℤ):ℝ) with hl|hr
  · exact Or.inl ⟨h.1,hl⟩
  · exact Or.inr ⟨hr,h.2⟩

private theorem root_contains {t : ℂ} (ht : ‖t‖ ≤ 1) (hp : 0 ≤ t.im) :
    root.Contains ((base:ℂ)*t) := by
  have r := abs_le.mp ((Complex.abs_re_le_norm t).trans ht)
  have i := (le_abs_self t.im).trans ((Complex.abs_im_le_norm t).trans ht)
  change root.re.Contains (((base:ℂ)*t).re) ∧ root.im.Contains (((base:ℂ)*t).im)
  simp only [root,IntSpan.Contains,Int.cast_natCast,Int.cast_neg,Int.cast_zero,
    Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero]
  have hb : 0 ≤ (base:ℝ) := Nat.cast_nonneg _
  constructor <;> constructor
  · simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left r.1 hb
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left r.2 hb
  · exact mul_nonneg hb hp
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left i hb

private theorem boundsAt_conj {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {t : ℂ} (h : BoundsAt n M K (star t)) :
    BoundsAt n M K t := by
  obtain ⟨R,b,a,hr,rad,diff⟩ := h
  have ew (j : ℕ) : criticalPairDerivativeWeight n j t (star b) =
      star (criticalPairDerivativeWeight n j (star t) b) := by
    simp [criticalPairDerivativeWeight]
  have ev (j : ℕ) : criticalPairValueWeight n j t (star a) =
      star (criticalPairValueWeight n j (star t) a) := by
    simp [criticalPairValueWeight]
  refine ⟨R,star b,star a,hr,?_,?_⟩
  · simpa only [ew,norm_star] using! rad
  · simpa only [ev,norm_star] using! diff

theorem Tree.sound {n : ℕ} {M : ℕ→ℚ} {K : ℚ} (positive : ∀ j, 0 ≤ M j)
    (tree : Tree) {I : IntRectangle} (ok : tree.check n M K I=true)
    (t : ℂ) (ht : ‖t‖ ≤ 1) (h : I.Contains ((base:ℂ)*t)) : BoundsAt n M K t := by
  induction tree generalizing I with
  | outside =>
    have out : (base:ℤ)^2<I.normSq.lo := of_decide_eq_true ok
    have out' : (base:ℝ)^2<(I.normSq.lo:ℝ) := by exact_mod_cast out
    have hm := (IntRectangle.normSq_mem h).1
    rw [norm_mul,Complex.norm_natCast] at hm
    have small : (base:ℝ)*‖t‖  ≤  base := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg base : 0 ≤ (base:ℝ))
    exact (out'.not_ge (hm.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) small 2))).elim
  | leaf w => exact valid_sound positive (of_decide_eq_true ok) t h
  | branch a b c d ia ib ic id =>
    obtain ⟨ha,hb,hc,hd⟩ := (by simpa only [Tree.check,Bool.and_eq_true,and_assoc] using ok :
      a.check n M K (quadrant I false false)=true ∧ b.check n M K (quadrant I true false)=true ∧
      c.check n M K (quadrant I false true)=true ∧ d.check n M K (quadrant I true true)=true)
    rcases half_contains h.1 with hl|hr <;> rcases half_contains h.2 with hbot|htop
    · exact ia ha ⟨hl,hbot⟩
    · exact ic hc ⟨hl,htop⟩
    · exact ib hb ⟨hr,hbot⟩
    · exact id hd ⟨hr,htop⟩

theorem diameter_of_cover {n : ℕ} {M : ℕ→ℚ} {K : ℚ} (pos : ∀ j,0 ≤ M j)
    (cert : Covered n M K root) (p : ℂ[X]) (hp : p.Monic) (hn : 0<n) (hd : p.natDegree=n)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ (M j:ℝ)) (hK : 0 ≤ K) :
    diam (criticalValues p) ≤ (K:ℝ) := by
  obtain ⟨tree,ok⟩ := cert
  apply critical_diameter_le_of_ratio_cover p hp n hn hd _ cap _ (by exact_mod_cast hK)
  intro t ht
  by_cases h : 0 ≤ t.im
  · exact tree.sound pos ok t ht (root_contains ht h)
  · apply boundsAt_conj
    have hc : ‖star t‖ ≤ 1 := by simpa only [norm_star] using ht
    exact tree.sound pos ok (star t) hc (root_contains hc (by
      simpa only [Complex.star_def,Complex.conj_im,neg_nonneg] using (le_of_not_ge h)))

end
end EHP.Certificates.CriticalPair

namespace EHP.Certificates.SepticCriticalPairs.SmallTop
open CriticalPair





def caps : ℕ → ℚ
  | 1 => 470/1000
  | 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | _ => 0

abbrev Limit : ℚ := 1999/1000

abbrev BoxCovered (box : IntRectangle) := Covered 7 caps Limit box

end EHP.Certificates.SepticCriticalPairs.SmallTop

namespace EHP.Certificates.SepticCriticalPairs.SmallTop
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001310 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.leaf ⟨4155,-1759,-2125,7182,-2478⟩) (.leaf ⟨4164,-1748,-2212,7107,-2416⟩) (.leaf ⟨4150,-1716,-2120,7132,-2413⟩) (.leaf ⟨4159,-1704,-2206,7056,-2355⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001311 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4115,-1750,-2280,7107,-2398⟩) (.leaf ⟨4120,-1743,-2325,7063,-2363⟩) (.leaf ⟨4113,-1727,-2277,7078,-2364⟩) (.leaf ⟨4118,-1720,-2321,7035,-2331⟩)) (.branch (.leaf ⟨4125,-1735,-2370,7017,-2329⟩) (.leaf ⟨4130,-1727,-2416,6968,-2295⟩) (.leaf ⟨4122,-1712,-2366,6990,-2299⟩) (.leaf ⟨4127,-1704,-2412,6942,-2266⟩)) (.branch (.leaf ⟨4110,-1705,-2273,7052,-2333⟩) (.leaf ⟨4115,-1698,-2318,7009,-2301⟩) (.leaf ⟨4108,-1683,-2270,7025,-2303⟩) (.leaf ⟨4113,-1676,-2314,6982,-2273⟩)) (.branch (.leaf ⟨4120,-1690,-2362,6963,-2270⟩) (.leaf ⟨4125,-1681,-2407,6915,-2239⟩) (.leaf ⟨4117,-1668,-2358,6938,-2243⟩) (.leaf ⟨4122,-1659,-2403,6890,-2213⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001312 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.leaf ⟨4145,-1673,-2115,7085,-2353⟩) (.branch (.leaf ⟨4095,-1675,-2180,7079,-2331⟩) (.leaf ⟨4100,-1668,-2223,7041,-2303⟩) (.leaf ⟨4093,-1654,-2177,7054,-2302⟩) (.leaf ⟨4098,-1647,-2219,7016,-2275⟩)) (.leaf ⟨4140,-1631,-2109,7039,-2298⟩) (.branch (.leaf ⟨4090,-1632,-2173,7030,-2274⟩) (.leaf ⟨4095,-1625,-2216,6992,-2248⟩) (.leaf ⟨4088,-1611,-2170,7006,-2247⟩) (.leaf ⟨4093,-1604,-2212,6968,-2222⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001313 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4105,-1661,-2266,7000,-2275⟩) (.leaf ⟨4110,-1654,-2310,6958,-2246⟩) (.leaf ⟨4103,-1640,-2262,6975,-2247⟩) (.leaf ⟨4108,-1632,-2306,6932,-2220⟩)) (.branch (.leaf ⟨4115,-1645,-2354,6912,-2217⟩) (.leaf ⟨4120,-1637,-2399,6864,-2188⟩) (.leaf ⟨4112,-1623,-2350,6887,-2192⟩) (.leaf ⟨4117,-1614,-2394,6839,-2164⟩)) (.branch (.leaf ⟨4100,-1618,-2259,6951,-2221⟩) (.leaf ⟨4105,-1610,-2302,6908,-2195⟩) (.leaf ⟨4098,-1597,-2255,6927,-2196⟩) (.leaf ⟨4103,-1588,-2298,6884,-2171⟩)) (.branch (.leaf ⟨4110,-1601,-2345,6862,-2168⟩) (.leaf ⟨4115,-1592,-2389,6814,-2141⟩) (.leaf ⟨4108,-1580,-2341,6838,-2145⟩) (.leaf ⟨4112,-1570,-2384,6789,-2119⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001330 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4075,-1603,-2084,7050,-2268⟩) (.leaf ⟨4080,-1597,-2125,7018,-2244⟩) (.leaf ⟨4073,-1583,-2081,7027,-2241⟩) (.leaf ⟨4078,-1576,-2122,6994,-2218⟩)) (.branch (.leaf ⟨4085,-1590,-2167,6982,-2221⟩) (.leaf ⟨4090,-1583,-2208,6944,-2196⟩) (.leaf ⟨4083,-1570,-2163,6959,-2196⟩) (.leaf ⟨4088,-1562,-2205,6921,-2172⟩)) (.branch (.leaf ⟨4070,-1562,-2078,7004,-2215⟩) (.leaf ⟨4075,-1556,-2118,6972,-2193⟩) (.leaf ⟨4067,-1542,-2074,6982,-2190⟩) (.leaf ⟨4073,-1536,-2115,6949,-2169⟩)) (.branch (.leaf ⟨4080,-1549,-2159,6936,-2171⟩) (.leaf ⟨4085,-1541,-2201,6898,-2149⟩) (.leaf ⟨4078,-1528,-2156,6914,-2148⟩) (.leaf ⟨4083,-1521,-2197,6876,-2127⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001331 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4095,-1575,-2251,6904,-2172⟩) (.leaf ⟨4100,-1567,-2293,6860,-2148⟩) (.leaf ⟨4093,-1554,-2247,6880,-2149⟩) (.leaf ⟨4098,-1546,-2289,6836,-2125⟩)) (.branch (.leaf ⟨4105,-1558,-2336,6814,-2123⟩) (.leaf ⟨4110,-1548,-2380,6765,-2098⟩) (.leaf ⟨4103,-1536,-2332,6790,-2102⟩) (.leaf ⟨4108,-1527,-2375,6740,-2078⟩)) (.branch (.leaf ⟨4090,-1533,-2242,6858,-2127⟩) (.leaf ⟨4095,-1524,-2285,6814,-2104⟩) (.leaf ⟨4088,-1512,-2238,6835,-2105⟩) (.leaf ⟨4093,-1503,-2280,6791,-2084⟩)) (.branch (.leaf ⟨4100,-1515,-2327,6767,-2081⟩) (.leaf ⟨4105,-1505,-2370,6717,-2059⟩) (.leaf ⟨4098,-1494,-2322,6743,-2062⟩) (.leaf ⟨4103,-1484,-2364,6693,-2040⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001332 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4065,-1522,-2071,6960,-2166⟩) (.leaf ⟨4070,-1515,-2111,6927,-2146⟩) (.leaf ⟨4062,-1502,-2068,6938,-2143⟩) (.leaf ⟨4067,-1495,-2108,6906,-2124⟩)) (.branch (.leaf ⟨4075,-1508,-2152,6892,-2126⟩) (.leaf ⟨4080,-1500,-2193,6854,-2105⟩) (.leaf ⟨4073,-1488,-2148,6870,-2104⟩) (.leaf ⟨4078,-1480,-2189,6832,-2085⟩)) (.branch (.leaf ⟨4060,-1482,-2064,6916,-2122⟩) (.leaf ⟨4065,-1475,-2104,6884,-2103⟩) (.leaf ⟨4057,-1463,-2061,6895,-2101⟩) (.leaf ⟨4062,-1455,-2100,6863,-2082⟩)) (.branch (.leaf ⟨4070,-1468,-2144,6849,-2084⟩) (.leaf ⟨4075,-1459,-2184,6811,-2065⟩) (.leaf ⟨4068,-1448,-2140,6828,-2064⟩) (.leaf ⟨4073,-1439,-2180,6789,-2046⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001333 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4085,-1491,-2234,6813,-2085⟩) (.leaf ⟨4090,-1482,-2275,6768,-2064⟩) (.leaf ⟨4083,-1471,-2229,6790,-2065⟩) (.leaf ⟨4088,-1462,-2271,6746,-2045⟩)) (.branch (.leaf ⟨4095,-1473,-2317,6721,-2043⟩) (.leaf ⟨4100,-1463,-2359,6670,-2023⟩) (.leaf ⟨4093,-1452,-2312,6698,-2025⟩) (.leaf ⟨4098,-1442,-2354,6647,-2006⟩)) (.branch (.leaf ⟨4080,-1450,-2225,6769,-2046⟩) (.leaf ⟨4085,-1441,-2266,6724,-2027⟩) (.leaf ⟨4078,-1430,-2220,6748,-2028⟩) (.leaf ⟨4083,-1421,-2261,6703,-2010⟩)) (.branch (.leaf ⟨4090,-1431,-2307,6676,-2008⟩) (.leaf ⟨4096,-1421,-2349,6624,-1990⟩) (.leaf ⟨4088,-1411,-2302,6654,-1992⟩) (.leaf ⟨4093,-1400,-2343,6602,-1974⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003100 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4014,-1485,-1756,7007,-2373⟩) (.leaf ⟨4019,-1482,-1792,7000,-2320⟩) (.leaf ⟨4011,-1467,-1754,6981,-2376⟩) (.leaf ⟨4016,-1463,-1791,6973,-2324⟩)) (.branch (.leaf ⟨4024,-1478,-1829,6991,-2269⟩) (.leaf ⟨4029,-1473,-1867,6980,-2222⟩) (.leaf ⟨4021,-1459,-1827,6964,-2271⟩) (.leaf ⟨4027,-1454,-1864,6954,-2221⟩)) (.branch (.leaf ⟨4009,-1449,-1752,6955,-2380⟩) (.leaf ⟨4014,-1445,-1789,6947,-2328⟩) (.leaf ⟨4006,-1431,-1751,6929,-2384⟩) (.leaf ⟨4011,-1427,-1786,6921,-2332⟩)) (.branch (.leaf ⟨4019,-1441,-1825,6938,-2275⟩) (.leaf ⟨4024,-1436,-1862,6928,-2223⟩) (.leaf ⟨4016,-1423,-1823,6911,-2280⟩) (.leaf ⟨4021,-1418,-1859,6901,-2227⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003101 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4034,-1468,-1904,6967,-2182⟩) (.leaf ⟨4039,-1463,-1942,6949,-2149⟩) (.leaf ⟨4032,-1449,-1901,6942,-2176⟩) (.leaf ⟨4037,-1444,-1939,6926,-2138⟩)) (.branch (.leaf ⟨4045,-1457,-1980,6928,-2123⟩) (.leaf ⟨4050,-1450,-2019,6903,-2101⟩) (.leaf ⟨4042,-1438,-1977,6906,-2108⟩) (.leaf ⟨4047,-1431,-2015,6882,-2083⟩)) (.branch (.leaf ⟨4029,-1431,-1899,6916,-2175⟩) (.leaf ⟨4034,-1425,-1936,6901,-2132⟩) (.leaf ⟨4027,-1412,-1896,6890,-2176⟩) (.leaf ⟨4032,-1406,-1933,6876,-2129⟩)) (.branch (.leaf ⟨4040,-1419,-1974,6883,-2097⟩) (.leaf ⟨4045,-1412,-2012,6860,-2069⟩) (.leaf ⟨4037,-1400,-1970,6860,-2089⟩) (.leaf ⟨4042,-1393,-2008,6838,-2057⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003102 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4003,-1413,-1749,6903,-2388⟩) (.leaf ⟨4009,-1409,-1784,6895,-2336⟩) (.leaf ⟨4001,-1396,-1747,6878,-2392⟩) (.leaf ⟨4006,-1391,-1782,6869,-2341⟩)) (.branch (.leaf ⟨4014,-1405,-1820,6885,-2284⟩) (.leaf ⟨4019,-1399,-1856,6875,-2232⟩) (.leaf ⟨4011,-1387,-1818,6859,-2289⟩) (.leaf ⟨4016,-1381,-1854,6849,-2237⟩)) (.branch (.leaf ⟨3998,-1378,-1744,6852,-2396⟩) (.leaf ⟨4003,-1374,-1780,6843,-2345⟩) (.leaf ⟨3996,-1361,-1742,6827,-2401⟩) (.leaf ⟨4001,-1356,-1777,6818,-2350⟩)) (.branch (.leaf ⟨4009,-1369,-1815,6833,-2294⟩) (.leaf ⟨4014,-1363,-1851,6823,-2243⟩) (.leaf ⟨4006,-1351,-1812,6808,-2299⟩) (.leaf ⟨4011,-1345,-1848,6797,-2248⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003103 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4024,-1394,-1893,6864,-2180⟩) (.leaf ⟨4029,-1388,-1930,6851,-2130⟩) (.leaf ⟨4022,-1375,-1890,6838,-2185⟩) (.leaf ⟨4027,-1369,-1927,6825,-2134⟩)) (.branch (.leaf ⟨4034,-1381,-1967,6835,-2086⟩) (.leaf ⟨4040,-1374,-2004,6815,-2049⟩) (.leaf ⟨4032,-1362,-1963,6810,-2086⟩) (.leaf ⟨4037,-1355,-2001,6792,-2044⟩)) (.branch (.leaf ⟨4019,-1357,-1887,6811,-2191⟩) (.leaf ⟨4024,-1351,-1923,6799,-2139⟩) (.leaf ⟨4016,-1339,-1884,6785,-2196⟩) (.leaf ⟨4022,-1333,-1920,6773,-2144⟩)) (.branch (.leaf ⟨4029,-1344,-1960,6785,-2089⟩) (.leaf ⟨4035,-1337,-1997,6768,-2043⟩) (.leaf ⟨4027,-1326,-1956,6759,-2093⟩) (.leaf ⟨4032,-1318,-1993,6743,-2045⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003110 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4055,-1443,-2057,6874,-2081⟩) (.leaf ⟨4060,-1436,-2096,6842,-2063⟩) (.leaf ⟨4052,-1424,-2054,6854,-2063⟩) (.leaf ⟨4057,-1416,-2093,6822,-2044⟩)) (.branch (.leaf ⟨4065,-1428,-2136,6807,-2045⟩) (.leaf ⟨4070,-1419,-2176,6769,-2027⟩) (.leaf ⟨4063,-1408,-2132,6787,-2027⟩) (.leaf ⟨4068,-1399,-2171,6748,-2010⟩)) (.branch (.leaf ⟨4050,-1404,-2050,6833,-2046⟩) (.leaf ⟨4055,-1397,-2089,6802,-2027⟩) (.leaf ⟨4047,-1385,-2046,6812,-2032⟩) (.leaf ⟨4052,-1377,-2084,6782,-2011⟩)) (.branch (.leaf ⟨4060,-1388,-2127,6767,-2009⟩) (.leaf ⟨4065,-1379,-2167,6728,-1993⟩) (.leaf ⟨4058,-1369,-2123,6747,-1993⟩) (.leaf ⟨4063,-1360,-2162,6708,-1977⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003111 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4075,-1410,-2216,6727,-2010⟩) (.leaf ⟨4080,-1400,-2256,6682,-1993⟩) (.leaf ⟨4073,-1390,-2211,6706,-1993⟩) (.leaf ⟨4078,-1380,-2251,6661,-1977⟩)) (.branch (.leaf ⟨4086,-1390,-2297,6632,-1976⟩) (.leaf ⟨4091,-1379,-2338,6580,-1960⟩) (.leaf ⟨4083,-1370,-2291,6612,-1961⟩) (.leaf ⟨4088,-1359,-2332,6559,-1945⟩)) (.branch (.leaf ⟨4070,-1370,-2206,6686,-1977⟩) (.leaf ⟨4076,-1360,-2246,6640,-1962⟩) (.leaf ⟨4068,-1350,-2201,6666,-1962⟩) (.leaf ⟨4073,-1340,-2241,6620,-1947⟩)) (.branch (.leaf ⟨4081,-1350,-2286,6590,-1947⟩) (.leaf ⟨4086,-1338,-2327,6537,-1932⟩) (.leaf ⟨4078,-1329,-2281,6570,-1933⟩) (.leaf ⟨4084,-1318,-2321,6516,-1920⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003112 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4045,-1366,-2042,6791,-2020⟩) (.leaf ⟨4050,-1358,-2080,6761,-1997⟩) (.leaf ⟨4042,-1347,-2038,6769,-2011⟩) (.leaf ⟨4048,-1339,-2076,6741,-1985⟩)) (.branch (.leaf ⟨4055,-1350,-2119,6727,-1978⟩) (.leaf ⟨4060,-1340,-2157,6689,-1962⟩) (.leaf ⟨4053,-1330,-2114,6708,-1965⟩) (.leaf ⟨4058,-1321,-2153,6670,-1949⟩)) (.branch (.leaf ⟨4040,-1329,-2034,6747,-2005⟩) (.leaf ⟨4045,-1320,-2072,6720,-1976⟩) (.leaf ⟨4037,-1310,-2030,6723,-2003⟩) (.leaf ⟨4043,-1301,-2067,6698,-1969⟩)) (.branch (.leaf ⟨4050,-1311,-2110,6688,-1953⟩) (.leaf ⟨4056,-1302,-2148,6650,-1936⟩) (.leaf ⟨4048,-1292,-2105,6668,-1944⟩) (.leaf ⟨4053,-1283,-2143,6631,-1925⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003113 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4066,-1331,-2196,6646,-1948⟩) (.leaf ⟨4071,-1320,-2236,6600,-1934⟩) (.leaf ⟨4063,-1311,-2191,6627,-1934⟩) (.leaf ⟨4068,-1301,-2230,6581,-1921⟩)) (.branch (.leaf ⟨4076,-1310,-2275,6550,-1921⟩) (.leaf ⟨4081,-1298,-2315,6495,-1908⟩) (.leaf ⟨4074,-1290,-2270,6530,-1909⟩) (.leaf ⟨4079,-1278,-2309,6475,-1897⟩)) (.branch (.leaf ⟨4061,-1292,-2186,6608,-1922⟩) (.leaf ⟨4066,-1281,-2225,6562,-1909⟩) (.leaf ⟨4058,-1273,-2181,6589,-1910⟩) (.leaf ⟨4064,-1262,-2219,6542,-1897⟩)) (.branch (.leaf ⟨4071,-1270,-2264,6510,-1897⟩) (.leaf ⟨4076,-1258,-2303,6455,-1886⟩) (.leaf ⟨4069,-1251,-2258,6491,-1886⟩) (.leaf ⟨4074,-1239,-2297,6435,-1876⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003120 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3993,-1343,-1740,6802,-2405⟩) (.leaf ⟨3998,-1339,-1775,6792,-2355⟩) (.leaf ⟨3990,-1326,-1738,6777,-2410⟩) (.leaf ⟨3996,-1321,-1772,6767,-2360⟩)) (.branch (.leaf ⟨4003,-1333,-1810,6782,-2305⟩) (.leaf ⟨4009,-1328,-1845,6771,-2254⟩) (.leaf ⟨4001,-1316,-1807,6757,-2310⟩) (.leaf ⟨4006,-1310,-1842,6746,-2259⟩)) (.branch (.leaf ⟨3988,-1309,-1735,6752,-2414⟩) (.leaf ⟨3993,-1304,-1769,6743,-2365⟩) (.leaf ⟨3985,-1292,-1733,6728,-2419⟩) (.leaf ⟨3991,-1287,-1767,6718,-2370⟩)) (.branch (.leaf ⟨3998,-1298,-1804,6732,-2315⟩) (.leaf ⟨4004,-1292,-1839,6720,-2265⟩) (.leaf ⟨3996,-1281,-1801,6707,-2321⟩) (.leaf ⟨4001,-1275,-1836,6695,-2271⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003121 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4014,-1321,-1881,6759,-2202⟩) (.leaf ⟨4019,-1315,-1916,6747,-2151⟩) (.leaf ⟨4011,-1303,-1877,6734,-2208⟩) (.leaf ⟨4017,-1297,-1913,6721,-2157⟩)) (.branch (.leaf ⟨4025,-1307,-1953,6733,-2099⟩) (.leaf ⟨4030,-1300,-1989,6718,-2049⟩) (.leaf ⟨4022,-1289,-1949,6707,-2106⟩) (.leaf ⟨4027,-1281,-1985,6692,-2055⟩)) (.branch (.leaf ⟨4009,-1286,-1874,6708,-2215⟩) (.leaf ⟨4014,-1279,-1909,6695,-2164⟩) (.leaf ⟨4006,-1268,-1870,6683,-2221⟩) (.leaf ⟨4012,-1261,-1906,6670,-2170⟩)) (.branch (.leaf ⟨4020,-1271,-1945,6681,-2112⟩) (.leaf ⟨4025,-1263,-1981,6666,-2061⟩) (.leaf ⟨4017,-1253,-1941,6656,-2120⟩) (.leaf ⟨4022,-1245,-1977,6641,-2068⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003122 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3983,-1275,-1730,6704,-2424⟩) (.leaf ⟨3988,-1270,-1764,6693,-2376⟩) (.leaf ⟨3980,-1259,-1728,6680,-2429⟩) (.leaf ⟨3986,-1253,-1761,6669,-2381⟩)) (.branch (.leaf ⟨3993,-1264,-1798,6682,-2327⟩) (.leaf ⟨3999,-1258,-1832,6670,-2277⟩) (.leaf ⟨3991,-1247,-1795,6658,-2333⟩) (.leaf ⟨3996,-1240,-1829,6646,-2284⟩)) (.branch (.outside) (.leaf ⟨3983,-1236,-1758,6645,-2387⟩) (.outside) (.leaf ⟨3981,-1220,-1755,6621,-2392⟩)) (.branch (.leaf ⟨3988,-1230,-1792,6634,-2338⟩) (.leaf ⟨3994,-1223,-1826,6621,-2290⟩) (.leaf ⟨3986,-1213,-1789,6609,-2344⟩) (.leaf ⟨3991,-1206,-1822,6597,-2296⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003123 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4004,-1251,-1867,6658,-2228⟩) (.leaf ⟨4009,-1243,-1902,6644,-2177⟩) (.leaf ⟨4002,-1233,-1863,6633,-2234⟩) (.leaf ⟨4007,-1226,-1898,6619,-2184⟩)) (.branch (.leaf ⟨4015,-1236,-1937,6630,-2127⟩) (.leaf ⟨4020,-1227,-1973,6615,-2076⟩) (.leaf ⟨4012,-1218,-1933,6605,-2134⟩) (.leaf ⟨4018,-1210,-1968,6590,-2084⟩)) (.branch (.leaf ⟨3999,-1216,-1860,6608,-2241⟩) (.leaf ⟨4004,-1209,-1894,6594,-2191⟩) (.leaf ⟨3997,-1199,-1856,6584,-2248⟩) (.leaf ⟨4002,-1191,-1890,6570,-2198⟩)) (.branch (.leaf ⟨4010,-1201,-1929,6580,-2142⟩) (.leaf ⟨4015,-1192,-1964,6564,-2091⟩) (.leaf ⟨4007,-1183,-1925,6555,-2149⟩) (.leaf ⟨4013,-1175,-1960,6539,-2099⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003130 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4035,-1291,-2026,6699,-2004⟩) (.leaf ⟨4040,-1283,-2063,6676,-1966⟩) (.leaf ⟨4033,-1273,-2022,6675,-2007⟩) (.leaf ⟨4038,-1264,-2058,6653,-1965⟩)) (.branch (.leaf ⟨4046,-1273,-2100,6647,-1937⟩) (.leaf ⟨4051,-1264,-2138,6612,-1915⟩) (.leaf ⟨4043,-1255,-2096,6626,-1932⟩) (.leaf ⟨4048,-1245,-2133,6592,-1908⟩)) (.branch (.leaf ⟨4030,-1255,-2017,6650,-2012⟩) (.leaf ⟨4035,-1246,-2054,6629,-1967⟩) (.leaf ⟨4028,-1237,-2013,6624,-2018⟩) (.leaf ⟨4033,-1228,-2049,6605,-1971⟩)) (.branch (.leaf ⟨4041,-1236,-2091,6604,-1930⟩) (.leaf ⟨4046,-1226,-2128,6572,-1902⟩) (.leaf ⟨4038,-1218,-2086,6581,-1931⟩) (.leaf ⟨4044,-1208,-2123,6551,-1899⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003131 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4056,-1253,-2176,6570,-1899⟩) (.leaf ⟨4061,-1243,-2214,6524,-1887⟩) (.leaf ⟨4054,-1234,-2170,6551,-1891⟩) (.leaf ⟨4059,-1224,-2208,6505,-1878⟩)) (.branch (.leaf ⟨4066,-1231,-2252,6472,-1876⟩) (.leaf ⟨4072,-1219,-2291,6415,-1867⟩) (.leaf ⟨4064,-1212,-2247,6453,-1867⟩) (.leaf ⟨4069,-1200,-2285,6396,-1859⟩)) (.branch (.leaf ⟨4051,-1216,-2165,6532,-1883⟩) (.leaf ⟨4056,-1205,-2203,6486,-1869⟩) (.leaf ⟨4049,-1197,-2160,6513,-1877⟩) (.leaf ⟨4054,-1186,-2197,6468,-1862⟩)) (.branch (.leaf ⟨4062,-1193,-2241,6434,-1859⟩) (.leaf ⟨4067,-1181,-2279,6376,-1851⟩) (.leaf ⟨4059,-1174,-2235,6416,-1852⟩) (.leaf ⟨4065,-1162,-2273,6357,-1845⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003132 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4025,-1219,-2008,6599,-2025⟩) (.leaf ⟨4031,-1209,-2045,6580,-1977⟩) (.leaf ⟨4023,-1201,-2004,6573,-2033⟩) (.leaf ⟨4028,-1191,-2040,6555,-1984⟩)) (.branch (.leaf ⟨4036,-1200,-2081,6558,-1933⟩) (.leaf ⟨4041,-1189,-2117,6529,-1898⟩) (.leaf ⟨4033,-1181,-2076,6534,-1938⟩) (.leaf ⟨4039,-1171,-2112,6507,-1900⟩)) (.branch (.leaf ⟨4020,-1183,-1999,6548,-2041⟩) (.leaf ⟨4026,-1173,-2035,6530,-1991⟩) (.leaf ⟨4018,-1165,-1995,6523,-2049⟩) (.leaf ⟨4023,-1156,-2030,6505,-2000⟩)) (.branch (.leaf ⟨4031,-1163,-2071,6510,-1944⟩) (.leaf ⟨4036,-1153,-2107,6484,-1903⟩) (.leaf ⟨4029,-1146,-2065,6485,-1952⟩) (.leaf ⟨4034,-1135,-2101,6461,-1908⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003133 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4046,-1178,-2154,6493,-1873⟩) (.leaf ⟨4052,-1167,-2191,6448,-1857⟩) (.leaf ⟨4044,-1160,-2149,6472,-1871⟩) (.leaf ⟨4049,-1149,-2185,6430,-1852⟩)) (.branch (.leaf ⟨4057,-1155,-2229,6397,-1846⟩) (.leaf ⟨4062,-1143,-2266,6338,-1838⟩) (.leaf ⟨4055,-1136,-2222,6378,-1841⟩) (.leaf ⟨4060,-1124,-2260,6319,-1834⟩)) (.branch (.leaf ⟨4042,-1142,-2143,6451,-1872⟩) (.leaf ⟨4047,-1130,-2179,6410,-1850⟩) (.leaf ⟨4039,-1124,-2137,6430,-1873⟩) (.leaf ⟨4045,-1112,-2173,6390,-1849⟩)) (.branch (.leaf ⟨4052,-1118,-2216,6359,-1837⟩) (.leaf ⟨4057,-1105,-2253,6301,-1829⟩) (.leaf ⟨4050,-1100,-2210,6340,-1834⟩) (.leaf ⟨4055,-1087,-2247,6281,-1826⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003300 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3983,-1196,-1785,6585,-2351⟩) (.leaf ⟨3989,-1190,-1819,6573,-2303⟩) (.leaf ⟨3981,-1180,-1782,6562,-2357⟩) (.leaf ⟨3986,-1173,-1815,6549,-2309⟩)) (.outside) (.branch (.leaf ⟨3978,-1163,-1778,6538,-2363⟩) (.leaf ⟨3984,-1156,-1812,6525,-2316⟩) (.outside) (.leaf ⟨3981,-1140,-1808,6502,-2323⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003301 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3994,-1182,-1852,6559,-2254⟩) (.leaf ⟨3999,-1174,-1886,6545,-2206⟩) (.leaf ⟨3992,-1165,-1849,6535,-2261⟩) (.leaf ⟨3997,-1157,-1883,6521,-2213⟩)) (.branch (.leaf ⟨4005,-1166,-1921,6530,-2157⟩) (.leaf ⟨4010,-1157,-1955,6514,-2107⟩) (.leaf ⟨4002,-1149,-1916,6506,-2164⟩) (.leaf ⟨4008,-1140,-1950,6490,-2115⟩)) (.branch (.leaf ⟨3989,-1149,-1845,6511,-2268⟩) (.leaf ⟨3995,-1140,-1879,6497,-2221⟩) (.leaf ⟨3987,-1132,-1841,6488,-2276⟩) (.leaf ⟨3992,-1124,-1874,6473,-2228⟩)) (.branch (.leaf ⟨4000,-1132,-1912,6481,-2172⟩) (.leaf ⟨4005,-1123,-1946,6465,-2124⟩) (.leaf ⟨3998,-1115,-1907,6457,-2180⟩) (.leaf ⟨4003,-1106,-1941,6441,-2132⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003302 : BoxCovered ⟨⟨-3328,-3264⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨3979,-1123,-1805,6478,-2330⟩) (.outside) (.leaf ⟨3976,-1107,-1800,6455,-2336⟩)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003303 : BoxCovered ⟨⟨-3264,-3200⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3984,-1115,-1837,6464,-2283⟩) (.leaf ⟨3990,-1107,-1870,6449,-2236⟩) (.leaf ⟨3982,-1099,-1832,6441,-2290⟩) (.leaf ⟨3987,-1091,-1865,6425,-2243⟩)) (.branch (.leaf ⟨3995,-1098,-1903,6433,-2188⟩) (.leaf ⟨4000,-1089,-1936,6417,-2140⟩) (.leaf ⟨3993,-1082,-1898,6410,-2196⟩) (.leaf ⟨3998,-1072,-1932,6393,-2149⟩)) (.branch (.leaf ⟨3979,-1083,-1828,6417,-2298⟩) (.leaf ⟨3985,-1074,-1861,6402,-2251⟩) (.leaf ⟨3977,-1067,-1824,6394,-2305⟩) (.leaf ⟨3982,-1058,-1856,6379,-2259⟩)) (.branch (.leaf ⟨3990,-1065,-1894,6386,-2204⟩) (.leaf ⟨3996,-1055,-1927,6369,-2157⟩) (.leaf ⟨3988,-1049,-1889,6363,-2213⟩) (.leaf ⟨3993,-1039,-1922,6346,-2166⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003310 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4016,-1148,-1990,6498,-2058⟩) (.leaf ⟨4021,-1138,-2025,6480,-2008⟩) (.leaf ⟨4013,-1130,-1985,6473,-2066⟩) (.leaf ⟨4018,-1121,-2020,6455,-2017⟩)) (.branch (.leaf ⟨4026,-1128,-2060,6460,-1959⟩) (.leaf ⟨4032,-1117,-2096,6437,-1915⟩) (.leaf ⟨4024,-1110,-2055,6436,-1968⟩) (.leaf ⟨4029,-1099,-2090,6413,-1922⟩)) (.branch (.leaf ⟨4011,-1113,-1980,6448,-2075⟩) (.leaf ⟨4016,-1103,-2015,6430,-2026⟩) (.leaf ⟨4008,-1096,-1975,6424,-2083⟩) (.leaf ⟨4014,-1086,-2009,6406,-2035⟩)) (.branch (.leaf ⟨4021,-1093,-2049,6411,-1977⟩) (.leaf ⟨4027,-1082,-2084,6389,-1930⟩) (.leaf ⟨4019,-1075,-2044,6386,-1986⟩) (.leaf ⟨4024,-1064,-2079,6365,-1939⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003311 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4037,-1106,-2131,6408,-1877⟩) (.leaf ⟨4042,-1094,-2167,6369,-1850⟩) (.leaf ⟨4034,-1088,-2126,6385,-1882⟩) (.leaf ⟨4040,-1076,-2161,6348,-1852⟩)) (.branch (.leaf ⟨4047,-1081,-2204,6321,-1833⟩) (.leaf ⟨4053,-1068,-2240,6262,-1825⟩) (.leaf ⟨4045,-1063,-2197,6301,-1833⟩) (.leaf ⟨4050,-1050,-2234,6243,-1824⟩)) (.branch (.leaf ⟨4032,-1070,-2120,6362,-1889⟩) (.leaf ⟨4037,-1058,-2155,6327,-1856⟩) (.leaf ⟨4030,-1052,-2114,6339,-1896⟩) (.leaf ⟨4035,-1040,-2149,6305,-1862⟩)) (.branch (.leaf ⟨4043,-1045,-2191,6280,-1835⟩) (.leaf ⟨4048,-1032,-2227,6223,-1824⟩) (.leaf ⟨4040,-1027,-2184,6260,-1838⟩) (.leaf ⟨4046,-1014,-2220,6202,-1826⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003312 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4006,-1079,-1970,6400,-2092⟩) (.leaf ⟨4011,-1069,-2004,6381,-2044⟩) (.leaf ⟨4003,-1062,-1965,6375,-2101⟩) (.leaf ⟨4009,-1052,-1999,6357,-2053⟩)) (.branch (.leaf ⟨4017,-1058,-2038,6362,-1995⟩) (.leaf ⟨4022,-1047,-2073,6341,-1948⟩) (.leaf ⟨4014,-1041,-2033,6338,-2005⟩) (.leaf ⟨4019,-1029,-2067,6317,-1958⟩)) (.branch (.leaf ⟨4001,-1045,-1960,6352,-2110⟩) (.leaf ⟨4006,-1035,-1994,6333,-2062⟩) (.leaf ⟨3999,-1029,-1955,6328,-2119⟩) (.leaf ⟨4004,-1018,-1988,6309,-2072⟩)) (.branch (.leaf ⟨4012,-1024,-2027,6314,-2015⟩) (.leaf ⟨4017,-1012,-2061,6292,-1967⟩) (.leaf ⟨4009,-1007,-2022,6290,-2024⟩) (.leaf ⟨4015,-995,-2055,6269,-1977⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003313 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4027,-1035,-2108,6315,-1904⟩) (.leaf ⟨4033,-1022,-2143,6282,-1868⟩) (.leaf ⟨4025,-1017,-2102,6292,-1913⟩) (.leaf ⟨4030,-1005,-2136,6260,-1875⟩)) (.branch (.leaf ⟨4038,-1010,-2178,6239,-1843⟩) (.leaf ⟨4043,-996,-2213,6182,-1829⟩) (.leaf ⟨4036,-992,-2171,6217,-1848⟩) (.leaf ⟨4041,-978,-2206,6161,-1833⟩)) (.branch (.leaf ⟨4022,-1000,-2095,6268,-1923⟩) (.leaf ⟨4028,-988,-2130,6237,-1884⟩) (.leaf ⟨4020,-983,-2089,6244,-1932⟩) (.leaf ⟨4025,-970,-2123,6214,-1892⟩)) (.branch (.leaf ⟨4033,-975,-2165,6195,-1854⟩) (.leaf ⟨4039,-961,-2199,6139,-1838⟩) (.leaf ⟨4031,-957,-2158,6173,-1862⟩) (.leaf ⟨4036,-943,-2193,6118,-1844⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003330 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3996,-1012,-1950,6304,-2128⟩) (.leaf ⟨4002,-1001,-1983,6286,-2081⟩) (.leaf ⟨3994,-996,-1944,6281,-2137⟩) (.leaf ⟨3999,-985,-1977,6262,-2091⟩)) (.branch (.leaf ⟨4007,-990,-2016,6266,-2034⟩) (.leaf ⟨4012,-978,-2049,6245,-1988⟩) (.leaf ⟨4005,-974,-2010,6242,-2044⟩) (.leaf ⟨4010,-962,-2043,6221,-1998⟩)) (.branch (.leaf ⟨3991,-980,-1939,6258,-2147⟩) (.leaf ⟨3997,-969,-1971,6239,-2101⟩) (.leaf ⟨3989,-963,-1934,6235,-2156⟩) (.leaf ⟨3994,-952,-1966,6216,-2110⟩)) (.branch (.leaf ⟨4002,-957,-2004,6219,-2054⟩) (.leaf ⟨4008,-945,-2037,6198,-2008⟩) (.leaf ⟨4000,-941,-1998,6196,-2064⟩) (.leaf ⟨4005,-929,-2031,6174,-2019⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003331 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4018,-966,-2083,6221,-1943⟩) (.leaf ⟨4023,-953,-2117,6191,-1902⟩) (.leaf ⟨4015,-949,-2077,6197,-1953⟩) (.leaf ⟨4021,-936,-2110,6167,-1912⟩)) (.branch (.leaf ⟨4028,-940,-2151,6151,-1870⟩) (.leaf ⟨4034,-926,-2185,6095,-1851⟩) (.leaf ⟨4026,-923,-2144,6128,-1879⟩) (.leaf ⟨4032,-909,-2178,6072,-1860⟩)) (.branch (.leaf ⟨4013,-933,-2070,6173,-1963⟩) (.leaf ⟨4018,-920,-2104,6144,-1922⟩) (.leaf ⟨4011,-916,-2064,6150,-1974⟩) (.leaf ⟨4016,-903,-2097,6120,-1933⟩)) (.branch (.leaf ⟨4024,-906,-2137,6104,-1889⟩) (.leaf ⟨4029,-892,-2171,6049,-1868⟩) (.leaf ⟨4021,-889,-2131,6081,-1899⟩) (.leaf ⟨4027,-875,-2164,6025,-1878⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003332 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3987,-947,-1928,6213,-2165⟩) (.leaf ⟨3992,-936,-1960,6193,-2120⟩) (.leaf ⟨3984,-931,-1923,6190,-2175⟩) (.leaf ⟨3990,-920,-1954,6170,-2130⟩)) (.branch (.leaf ⟨3997,-924,-1992,6173,-2075⟩) (.leaf ⟨4003,-912,-2025,6151,-2029⟩) (.leaf ⟨3995,-908,-1986,6150,-2085⟩) (.leaf ⟨4000,-896,-2019,6128,-2040⟩)) (.branch (.leaf ⟨3982,-916,-1917,6168,-2185⟩) (.leaf ⟨3987,-904,-1949,6148,-2140⟩) (.leaf ⟨3979,-900,-1911,6146,-2194⟩) (.leaf ⟨3985,-888,-1943,6126,-2150⟩)) (.branch (.leaf ⟨3993,-892,-1980,6127,-2095⟩) (.leaf ⟨3998,-880,-2012,6105,-2051⟩) (.leaf ⟨3990,-876,-1974,6105,-2106⟩) (.leaf ⟨3996,-864,-2006,6082,-2061⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003333 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4008,-900,-2058,6127,-1985⟩) (.leaf ⟨4014,-886,-2090,6097,-1944⟩) (.leaf ⟨4006,-883,-2051,6103,-1996⟩) (.leaf ⟨4011,-870,-2084,6073,-1955⟩)) (.branch (.leaf ⟨4019,-873,-2124,6057,-1910⟩) (.leaf ⟨4024,-858,-2157,6001,-1888⟩) (.leaf ⟨4017,-856,-2117,6032,-1922⟩) (.leaf ⟨4022,-842,-2150,5975,-1900⟩)) (.branch (.leaf ⟨4004,-867,-2045,6080,-2007⟩) (.leaf ⟨4009,-854,-2077,6050,-1967⟩) (.leaf ⟨4001,-851,-2038,6057,-2018⟩) (.leaf ⟨4007,-837,-2070,6026,-1978⟩)) (.branch (.leaf ⟨4014,-840,-2109,6008,-1933⟩) (.leaf ⟨4020,-825,-2142,5948,-1912⟩) (.leaf ⟨4012,-823,-2102,5983,-1945⟩) (.leaf ⟨4017,-809,-2135,5922,-1924⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010010 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4210,-1983,-2900,6958,-2449⟩) (.leaf ⟨4214,-1957,-2944,6895,-2394⟩) (.leaf ⟨4208,-1960,-2900,6922,-2408⟩) (.leaf ⟨4212,-1934,-2943,6859,-2355⟩)) (.branch (.leaf ⟨4218,-1927,-2986,6830,-2341⟩) (.leaf ⟨4222,-1895,-3027,6764,-2289⟩) (.leaf ⟨4216,-1905,-2986,6793,-2304⟩) (.leaf ⟨4220,-1873,-3027,6726,-2253⟩)) (.branch (.leaf ⟨4205,-1937,-2898,6888,-2370⟩) (.leaf ⟨4210,-1911,-2942,6823,-2318⟩) (.leaf ⟨4203,-1914,-2896,6853,-2333⟩) (.leaf ⟨4207,-1888,-2940,6789,-2284⟩)) (.branch (.leaf ⟨4214,-1882,-2985,6757,-2269⟩) (.leaf ⟨4218,-1850,-3026,6689,-2220⟩) (.leaf ⟨4212,-1859,-2983,6721,-2235⟩) (.leaf ⟨4216,-1827,-3025,6653,-2188⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010011 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4226,-1860,-3066,6695,-2238⟩) (.leaf ⟨4230,-1823,-3105,6625,-2188⟩) (.leaf ⟨4224,-1838,-3067,6658,-2204⟩) (.leaf ⟨4228,-1800,-3105,6587,-2155⟩)) (.branch (.leaf ⟨4234,-1783,-3142,6553,-2138⟩) (.leaf ⟨4238,-1740,-3178,6479,-2090⟩) (.leaf ⟨4232,-1759,-3142,6514,-2107⟩) (.leaf ⟨4236,-1716,-3178,6439,-2061⟩)) (.branch (.leaf ⟨4222,-1815,-3066,6620,-2172⟩) (.leaf ⟨4226,-1776,-3105,6548,-2124⟩) (.leaf ⟨4220,-1791,-3065,6582,-2141⟩) (.leaf ⟨4224,-1753,-3103,6510,-2095⟩)) (.branch (.leaf ⟨4230,-1736,-3142,6475,-2078⟩) (.leaf ⟨4234,-1692,-3178,6399,-2032⟩) (.leaf ⟨4228,-1712,-3141,6435,-2050⟩) (.leaf ⟨4232,-1668,-3177,6358,-2006⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010012 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4201,-1891,-2893,6818,-2298⟩) (.leaf ⟨4205,-1865,-2938,6753,-2251⟩) (.leaf ⟨4198,-1867,-2890,6785,-2266⟩) (.leaf ⟨4203,-1841,-2935,6718,-2219⟩)) (.branch (.leaf ⟨4209,-1836,-2981,6686,-2204⟩) (.leaf ⟨4213,-1803,-3022,6618,-2158⟩) (.leaf ⟨4207,-1812,-2978,6651,-2174⟩) (.leaf ⟨4211,-1780,-3020,6581,-2129⟩)) (.branch (.leaf ⟨4196,-1843,-2887,6751,-2234⟩) (.leaf ⟨4201,-1818,-2931,6683,-2189⟩) (.leaf ⟨4194,-1854,-2903,6717,-2204⟩) (.leaf ⟨4198,-1794,-2927,6650,-2161⟩)) (.branch (.leaf ⟨4205,-1788,-2974,6615,-2145⟩) (.leaf ⟨4209,-1756,-3016,6545,-2102⟩) (.leaf ⟨4203,-1764,-2971,6580,-2118⟩) (.leaf ⟨4207,-1732,-3012,6509,-2076⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010013 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4218,-1768,-3063,6545,-2112⟩) (.leaf ⟨4222,-1729,-3101,6472,-2068⟩) (.leaf ⟨4215,-1744,-3060,6509,-2085⟩) (.leaf ⟨4219,-1705,-3099,6435,-2042⟩)) (.branch (.leaf ⟨4226,-1687,-3139,6396,-2024⟩) (.leaf ⟨4230,-1643,-3175,6318,-1981⟩) (.leaf ⟨4223,-1663,-3137,6359,-2000⟩) (.leaf ⟨4227,-1618,-3173,6280,-1958⟩)) (.branch (.leaf ⟨4213,-1720,-3057,6472,-2059⟩) (.leaf ⟨4217,-1680,-3096,6397,-2018⟩) (.leaf ⟨4211,-1695,-3053,6435,-2035⟩) (.leaf ⟨4215,-1656,-3092,6359,-1994⟩)) (.branch (.leaf ⟨4221,-1638,-3133,6320,-1976⟩) (.leaf ⟨4225,-1593,-3170,6239,-1936⟩) (.leaf ⟨4219,-1613,-3130,6280,-1954⟩) (.leaf ⟨4223,-1567,-3166,6199,-1915⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010020 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.leaf ⟨4210,-1892,-2517,7046,-2459⟩) (.branch (.leaf ⟨4164,-1892,-2593,7051,-2443⟩) (.leaf ⟨4169,-1883,-2643,6992,-2395⟩) (.leaf ⟨4161,-1865,-2588,7018,-2405⟩) (.leaf ⟨4166,-1858,-2638,6961,-2360⟩)) (.branch (.leaf ⟨4150,-1860,-2487,7101,-2464⟩) (.leaf ⟨4154,-1851,-2536,7043,-2414⟩) (.leaf ⟨4147,-1836,-2483,7066,-2423⟩) (.leaf ⟨4152,-1827,-2531,7010,-2378⟩)) (.branch (.leaf ⟨4159,-1843,-2584,6986,-2369⟩) (.leaf ⟨4164,-1833,-2633,6929,-2327⟩) (.leaf ⟨4157,-1818,-2580,6955,-2336⟩) (.leaf ⟨4161,-1809,-2628,6899,-2295⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010021 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4173,-1873,-2693,6934,-2350⟩) (.leaf ⟨4178,-1863,-2743,6874,-2305⟩) (.leaf ⟨4171,-1848,-2688,6902,-2316⟩) (.leaf ⟨4176,-1838,-2738,6842,-2273⟩)) (.branch (.leaf ⟨4182,-1836,-2785,6813,-2261⟩) (.leaf ⟨4187,-1840,-2845,6749,-2218⟩) (.leaf ⟨4180,-1826,-2788,6781,-2232⟩) (.leaf ⟨4185,-1815,-2839,6716,-2190⟩)) (.branch (.leaf ⟨4168,-1818,-2680,6872,-2285⟩) (.leaf ⟨4173,-1812,-2732,6811,-2244⟩) (.leaf ⟨4166,-1798,-2677,6841,-2255⟩) (.leaf ⟨4171,-1788,-2727,6780,-2215⟩)) (.branch (.leaf ⟨4178,-1801,-2782,6749,-2203⟩) (.leaf ⟨4182,-1769,-2822,6685,-2163⟩) (.leaf ⟨4175,-1764,-2770,6718,-2176⟩) (.leaf ⟨4180,-1764,-2827,6653,-2137⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010022 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4145,-1812,-2479,7033,-2385⟩) (.leaf ⟨4149,-1803,-2527,6980,-2344⟩) (.leaf ⟨4142,-1788,-2475,7003,-2351⟩) (.leaf ⟨4147,-1780,-2522,6950,-2312⟩)) (.branch (.leaf ⟨4154,-1794,-2575,6926,-2304⟩) (.leaf ⟨4159,-1784,-2623,6869,-2265⟩) (.leaf ⟨4152,-1770,-2570,6896,-2274⟩) (.leaf ⟨4156,-1760,-2618,6840,-2237⟩)) (.branch (.leaf ⟨4140,-1765,-2471,6974,-2319⟩) (.leaf ⟨4144,-1756,-2518,6922,-2283⟩) (.leaf ⟨4137,-1741,-2467,6946,-2289⟩) (.leaf ⟨4142,-1732,-2513,6894,-2254⟩)) (.branch (.leaf ⟨4149,-1746,-2565,6868,-2246⟩) (.leaf ⟨4154,-1736,-2613,6811,-2210⟩) (.leaf ⟨4147,-1723,-2560,6839,-2219⟩) (.leaf ⟨4152,-1712,-2608,6782,-2184⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010023 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4164,-1774,-2672,6810,-2227⟩) (.leaf ⟨4168,-1763,-2721,6750,-2189⟩) (.leaf ⟨4161,-1750,-2667,6781,-2200⟩) (.leaf ⟨4166,-1738,-2715,6720,-2163⟩)) (.branch (.leaf ⟨4173,-1751,-2771,6687,-2151⟩) (.leaf ⟨4178,-1739,-2820,6621,-2113⟩) (.leaf ⟨4171,-1726,-2764,6656,-2126⟩) (.leaf ⟨4175,-1696,-2806,6590,-2090⟩)) (.branch (.leaf ⟨4159,-1725,-2661,6751,-2174⟩) (.leaf ⟨4164,-1714,-2709,6689,-2138⟩) (.leaf ⟨4156,-1701,-2655,6723,-2150⟩) (.leaf ⟨4161,-1690,-2704,6660,-2115⟩)) (.branch (.leaf ⟨4168,-1702,-2758,6626,-2103⟩) (.leaf ⟨4173,-1689,-2807,6558,-2068⟩) (.leaf ⟨4166,-1677,-2752,6595,-2081⟩) (.leaf ⟨4171,-1664,-2801,6526,-2047⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010030 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4192,-1828,-2897,6683,-2176⟩) (.leaf ⟨4196,-1770,-2923,6616,-2134⟩) (.leaf ⟨4189,-1771,-2873,6651,-2149⟩) (.leaf ⟨4194,-1789,-2942,6582,-2108⟩)) (.branch (.leaf ⟨4200,-1740,-2966,6546,-2093⟩) (.leaf ⟨4205,-1707,-3008,6473,-2052⟩) (.leaf ⟨4198,-1716,-2962,6511,-2068⟩) (.leaf ⟨4202,-1683,-3003,6438,-2029⟩)) (.branch (.leaf ⟨4187,-1776,-2884,6618,-2123⟩) (.leaf ⟨4191,-1721,-2913,6549,-2084⟩) (.leaf ⟨4185,-1751,-2877,6585,-2099⟩) (.leaf ⟨4189,-1697,-2908,6515,-2061⟩)) (.branch (.leaf ⟨4196,-1692,-2956,6476,-2045⟩) (.leaf ⟨4200,-1658,-2998,6403,-2007⟩) (.leaf ⟨4194,-1667,-2951,6441,-2023⟩) (.leaf ⟨4198,-1633,-2993,6367,-1986⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010031 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4209,-1671,-3049,6398,-2012⟩) (.leaf ⟨4213,-1631,-3088,6321,-1972⟩) (.leaf ⟨4207,-1646,-3044,6361,-1990⟩) (.leaf ⟨4211,-1605,-3083,6283,-1951⟩)) (.branch (.leaf ⟨4217,-1587,-3126,6241,-1933⟩) (.leaf ⟨4221,-1541,-3162,6159,-1895⟩) (.leaf ⟨4215,-1562,-3121,6202,-1914⟩) (.leaf ⟨4219,-1514,-3158,6118,-1876⟩)) (.branch (.leaf ⟨4204,-1621,-3039,6326,-1969⟩) (.leaf ⟨4209,-1580,-3078,6245,-1932⟩) (.leaf ⟨4202,-1595,-3033,6289,-1950⟩) (.leaf ⟨4207,-1554,-3073,6207,-1913⟩)) (.branch (.leaf ⟨4213,-1535,-3116,6163,-1895⟩) (.leaf ⟨4217,-1488,-3153,6078,-1859⟩) (.leaf ⟨4211,-1509,-3110,6123,-1878⟩) (.leaf ⟨4215,-1461,-3147,6037,-1843⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010032 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4182,-1698,-2857,6553,-2076⟩) (.leaf ⟨4187,-1712,-2921,6481,-2039⟩) (.leaf ⟨4180,-1701,-2864,6520,-2054⟩) (.leaf ⟨4185,-1687,-2914,6448,-2018⟩)) (.branch (.leaf ⟨4191,-1642,-2945,6408,-2003⟩) (.leaf ⟨4196,-1608,-2987,6331,-1967⟩) (.leaf ⟨4189,-1617,-2939,6374,-1983⟩) (.leaf ⟨4193,-1583,-2981,6297,-1949⟩)) (.branch (.leaf ⟨4178,-1676,-2857,6488,-2033⟩) (.leaf ⟨4182,-1622,-2890,6416,-1999⟩) (.leaf ⟨4175,-1624,-2839,6456,-2014⟩) (.leaf ⟨4180,-1597,-2883,6382,-1980⟩)) (.branch (.leaf ⟨4187,-1592,-2933,6339,-1965⟩) (.leaf ⟨4191,-1557,-2974,6261,-1931⟩) (.leaf ⟨4185,-1622,-2950,6304,-1948⟩) (.leaf ⟨4189,-1531,-2968,6225,-1915⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010033 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4200,-1570,-3028,6252,-1931⟩) (.leaf ⟨4204,-1528,-3067,6171,-1897⟩) (.leaf ⟨4198,-1544,-3021,6215,-1914⟩) (.leaf ⟨4202,-1501,-3060,6132,-1881⟩)) (.branch (.leaf ⟨4208,-1482,-3104,6086,-1862⟩) (.leaf ⟨4213,-1433,-3141,5996,-1828⟩) (.leaf ⟨4206,-1455,-3098,6046,-1847⟩) (.leaf ⟨4210,-1405,-3135,5957,-1815⟩)) (.branch (.leaf ⟨4196,-1518,-3015,6178,-1898⟩) (.leaf ⟨4200,-1475,-3054,6094,-1866⟩) (.leaf ⟨4193,-1491,-3008,6143,-1883⟩) (.leaf ⟨4198,-1447,-3047,6055,-1852⟩)) (.branch (.leaf ⟨4204,-1428,-3091,6007,-1833⟩) (.leaf ⟨4208,-1377,-3128,5916,-1802⟩) (.leaf ⟨4202,-1400,-3085,5967,-1821⟩) (.leaf ⟨4206,-1348,-3121,5875,-1790⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010100 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4242,-1695,-3212,6403,-2043⟩) (.leaf ⟨4245,-1648,-3246,6327,-1998⟩) (.leaf ⟨4240,-1671,-3213,6362,-2015⟩) (.leaf ⟨4243,-1623,-3247,6285,-1970⟩)) (.branch (.leaf ⟨4249,-1599,-3278,6247,-1952⟩) (.leaf ⟨4253,-1547,-3309,6164,-1908⟩) (.leaf ⟨4247,-1573,-3279,6203,-1926⟩) (.leaf ⟨4251,-1521,-3310,6119,-1883⟩)) (.branch (.leaf ⟨4237,-1646,-3213,6322,-1989⟩) (.leaf ⟨4241,-1598,-3247,6242,-1945⟩) (.leaf ⟨4235,-1621,-3212,6281,-1963⟩) (.leaf ⟨4239,-1572,-3246,6200,-1921⟩)) (.branch (.leaf ⟨4245,-1547,-3279,6159,-1902⟩) (.leaf ⟨4249,-1494,-3311,6074,-1860⟩) (.leaf ⟨4243,-1521,-3279,6116,-1879⟩) (.leaf ⟨4247,-1468,-3310,6029,-1838⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010101 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4256,-1493,-3339,6081,-1865⟩) (.leaf ⟨4260,-1438,-3367,5994,-1823⟩) (.leaf ⟨4254,-1467,-3340,6035,-1842⟩) (.leaf ⟨4258,-1410,-3369,5947,-1800⟩)) (.branch (.leaf ⟨4263,-1380,-3394,5908,-1783⟩) (.leaf ⟨4266,-1320,-3420,5819,-1744⟩) (.leaf ⟨4261,-1351,-3396,5859,-1761⟩) (.leaf ⟨4265,-1290,-3422,5766,-1722⟩)) (.branch (.leaf ⟨4252,-1439,-3341,5989,-1819⟩) (.leaf ⟨4256,-1382,-3370,5900,-1779⟩) (.leaf ⟨4250,-1412,-3341,5943,-1799⟩) (.leaf ⟨4254,-1354,-3369,5852,-1760⟩)) (.branch (.leaf ⟨4259,-1323,-3397,5810,-1741⟩) (.leaf ⟨4263,-1261,-3423,5716,-1703⟩) (.leaf ⟨4257,-1293,-3397,5761,-1722⟩) (.leaf ⟨4261,-1231,-3423,5665,-1685⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010102 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4233,-1596,-3211,6240,-1939⟩) (.leaf ⟨4237,-1547,-3245,6157,-1898⟩) (.leaf ⟨4231,-1570,-3208,6198,-1917⟩) (.leaf ⟨4235,-1520,-3242,6114,-1876⟩)) (.branch (.leaf ⟨4241,-1495,-3277,6072,-1857⟩) (.leaf ⟨4245,-1440,-3309,5984,-1817⟩) (.leaf ⟨4239,-1468,-3275,6028,-1837⟩) (.leaf ⟨4243,-1413,-3307,5939,-1798⟩)) (.branch (.leaf ⟨4229,-1544,-3205,6157,-1896⟩) (.leaf ⟨4233,-1494,-3239,6072,-1856⟩) (.leaf ⟨4227,-1518,-3202,6115,-1876⟩) (.leaf ⟨4231,-1467,-3236,6029,-1838⟩)) (.branch (.leaf ⟨4237,-1440,-3273,5984,-1818⟩) (.leaf ⟨4241,-1385,-3304,5894,-1780⟩) (.leaf ⟨4235,-1413,-3269,5940,-1800⟩) (.leaf ⟨4239,-1356,-3301,5848,-1764⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010103 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4248,-1384,-3339,5897,-1779⟩) (.leaf ⟨4252,-1325,-3368,5804,-1741⟩) (.leaf ⟨4246,-1355,-3338,5850,-1761⟩) (.leaf ⟨4250,-1296,-3367,5756,-1724⟩)) (.branch (.leaf ⟨4255,-1264,-3396,5712,-1705⟩) (.leaf ⟨4259,-1200,-3423,5614,-1669⟩) (.leaf ⟨4253,-1234,-3395,5662,-1689⟩) (.leaf ⟨4257,-1169,-3421,5563,-1654⟩)) (.branch (.leaf ⟨4244,-1327,-3335,5803,-1744⟩) (.leaf ⟨4248,-1266,-3364,5708,-1708⟩) (.leaf ⟨4242,-1297,-3332,5756,-1729⟩) (.leaf ⟨4246,-1236,-3361,5659,-1694⟩)) (.branch (.leaf ⟨4251,-1203,-3392,5612,-1674⟩) (.leaf ⟨4255,-1138,-3419,5512,-1640⟩) (.leaf ⟨4249,-1172,-3389,5562,-1661⟩) (.leaf ⟨4253,-1106,-3416,5460,-1628⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010110 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4270,-1258,-3444,5725,-1705⟩) (.leaf ⟨4273,-1193,-3466,5632,-1668⟩) (.leaf ⟨4268,-1228,-3446,5674,-1685⟩) (.leaf ⟨4271,-1162,-3469,5579,-1649⟩)) (.branch (.leaf ⟨4276,-1127,-3487,5537,-1632⟩) (.leaf ⟨4279,-1059,-3505,5440,-1598⟩) (.leaf ⟨4274,-1095,-3489,5482,-1615⟩) (.leaf ⟨4278,-1026,-3508,5381,-1581⟩)) (.branch (.leaf ⟨4266,-1197,-3447,5622,-1667⟩) (.leaf ⟨4269,-1131,-3470,5526,-1632⟩) (.leaf ⟨4264,-1166,-3448,5570,-1650⟩) (.leaf ⟨4267,-1099,-3471,5472,-1616⟩)) (.branch (.leaf ⟨4273,-1063,-3491,5425,-1598⟩) (.leaf ⟨4276,-993,-3510,5324,-1565⟩) (.leaf ⟨4271,-1030,-3492,5370,-1583⟩) (.leaf ⟨4274,-959,-3511,5268,-1551⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010111 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4283,-989,-3522,5338,-1565⟩) (.leaf ⟨4286,-917,-3536,5237,-1533⟩) (.leaf ⟨4281,-955,-3525,5280,-1549⟩) (.leaf ⟨4284,-882,-3540,5178,-1518⟩)) (.branch (.leaf ⟨4289,-842,-3549,5134,-1504⟩) (.leaf ⟨4291,-766,-3559,5032,-1476⟩) (.leaf ⟨4287,-806,-3553,5073,-1489⟩) (.leaf ⟨4290,-729,-3563,4967,-1462⟩)) (.branch (.leaf ⟨4279,-921,-3527,5222,-1534⟩) (.leaf ⟨4282,-846,-3542,5118,-1505⟩) (.leaf ⟨4277,-886,-3529,5164,-1521⟩) (.leaf ⟨4280,-810,-3544,5057,-1492⟩)) (.branch (.leaf ⟨4285,-770,-3555,5012,-1476⟩) (.leaf ⟨4288,-692,-3566,4903,-1450⟩) (.leaf ⟨4283,-733,-3557,4950,-1465⟩) (.leaf ⟨4286,-653,-3568,4840,-1439⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010112 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4262,-1135,-3447,5517,-1635⟩) (.leaf ⟨4266,-1067,-3470,5415,-1601⟩) (.leaf ⟨4260,-1103,-3446,5465,-1621⟩) (.leaf ⟨4264,-1034,-3469,5361,-1588⟩)) (.branch (.leaf ⟨4269,-997,-3492,5314,-1569⟩) (.leaf ⟨4272,-925,-3511,5210,-1539⟩) (.leaf ⟨4267,-963,-3491,5258,-1557⟩) (.leaf ⟨4270,-890,-3511,5152,-1527⟩)) (.branch (.leaf ⟨4258,-1070,-3444,5411,-1608⟩) (.leaf ⟨4262,-1001,-3467,5306,-1576⟩) (.leaf ⟨4256,-1037,-3441,5358,-1596⟩) (.leaf ⟨4260,-966,-3465,5251,-1565⟩)) (.branch (.leaf ⟨4265,-928,-3489,5201,-1546⟩) (.leaf ⟨4268,-854,-3509,5094,-1517⟩) (.leaf ⟨4263,-893,-3487,5144,-1536⟩) (.leaf ⟨4266,-818,-3507,5035,-1508⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010113 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4275,-850,-3529,5104,-1509⟩) (.leaf ⟨4278,-774,-3544,4997,-1481⟩) (.leaf ⟨4273,-814,-3528,5045,-1499⟩) (.leaf ⟨4276,-736,-3544,4935,-1472⟩)) (.branch (.leaf ⟨4281,-695,-3558,4887,-1455⟩) (.leaf ⟨4284,-615,-3569,4775,-1430⟩) (.leaf ⟨4279,-657,-3558,4824,-1446⟩) (.leaf ⟨4282,-575,-3569,4710,-1422⟩)) (.branch (.leaf ⟨4271,-777,-3527,4985,-1490⟩) (.leaf ⟨4274,-698,-3543,4873,-1463⟩) (.leaf ⟨4269,-740,-3525,4924,-1482⟩) (.leaf ⟨4272,-660,-3541,4810,-1456⟩)) (.branch (.leaf ⟨4277,-617,-3557,4760,-1438⟩) (.leaf ⟨4280,-534,-3568,4644,-1415⟩) (.leaf ⟨4275,-577,-3555,4695,-1432⟩) (.leaf ⟨4278,-493,-3566,4578,-1409⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010120 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4225,-1492,-3198,6074,-1857⟩) (.leaf ⟨4229,-1439,-3232,5986,-1820⟩) (.leaf ⟨4223,-1464,-3193,6032,-1840⟩) (.leaf ⟨4227,-1412,-3227,5943,-1804⟩)) (.branch (.leaf ⟨4233,-1385,-3265,5895,-1784⟩) (.leaf ⟨4237,-1327,-3297,5802,-1749⟩) (.leaf ⟨4231,-1356,-3261,5851,-1769⟩) (.leaf ⟨4234,-1298,-3293,5758,-1735⟩)) (.branch (.leaf ⟨4221,-1437,-3188,5990,-1824⟩) (.leaf ⟨4225,-1384,-3222,5899,-1789⟩) (.leaf ⟨4219,-1409,-3183,5948,-1809⟩) (.leaf ⟨4223,-1355,-3217,5856,-1775⟩)) (.branch (.leaf ⟨4229,-1327,-3256,5806,-1755⟩) (.leaf ⟨4232,-1268,-3288,5712,-1722⟩) (.leaf ⟨4227,-1298,-3250,5761,-1742⟩) (.leaf ⟨4230,-1238,-3282,5665,-1710⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010121 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4240,-1268,-3328,5709,-1715⟩) (.leaf ⟨4244,-1205,-3358,5610,-1681⟩) (.leaf ⟨4238,-1237,-3324,5661,-1702⟩) (.leaf ⟨4242,-1174,-3353,5561,-1669⟩)) (.branch (.leaf ⟨4247,-1140,-3386,5511,-1648⟩) (.leaf ⟨4251,-1073,-3413,5407,-1616⟩) (.leaf ⟨4245,-1108,-3382,5460,-1637⟩) (.leaf ⟨4249,-1040,-3409,5354,-1606⟩)) (.branch (.leaf ⟨4236,-1206,-3319,5613,-1690⟩) (.leaf ⟨4240,-1142,-3349,5511,-1658⟩) (.leaf ⟨4234,-1175,-3313,5564,-1679⟩) (.leaf ⟨4238,-1110,-3343,5460,-1648⟩)) (.branch (.leaf ⟨4243,-1075,-3377,5409,-1627⟩) (.leaf ⟨4247,-1006,-3404,5301,-1597⟩) (.leaf ⟨4241,-1042,-3372,5356,-1619⟩) (.leaf ⟨4245,-971,-3399,5247,-1590⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010122 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4217,-1381,-3177,5906,-1795⟩) (.leaf ⟨4221,-1326,-3211,5812,-1762⟩) (.leaf ⟨4214,-1352,-3170,5865,-1783⟩) (.leaf ⟨4218,-1296,-3205,5770,-1751⟩)) (.branch (.leaf ⟨4224,-1268,-3244,5718,-1731⟩) (.leaf ⟨4228,-1207,-3277,5618,-1700⟩) (.leaf ⟨4222,-1237,-3238,5672,-1720⟩) (.leaf ⟨4226,-1175,-3270,5570,-1690⟩)) (.branch (.leaf ⟨4212,-1323,-3164,5823,-1771⟩) (.leaf ⟨4216,-1266,-3198,5726,-1741⟩) (.leaf ⟨4210,-1293,-3157,5779,-1760⟩) (.leaf ⟨4214,-1235,-3191,5681,-1731⟩)) (.branch (.leaf ⟨4220,-1206,-3232,5626,-1711⟩) (.leaf ⟨4224,-1143,-3264,5522,-1682⟩) (.leaf ⟨4218,-1174,-3225,5579,-1702⟩) (.leaf ⟨4222,-1110,-3257,5474,-1674⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010123 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4232,-1143,-3308,5515,-1669⟩) (.leaf ⟨4236,-1077,-3338,5410,-1640⟩) (.leaf ⟨4230,-1110,-3302,5466,-1661⟩) (.leaf ⟨4233,-1043,-3332,5361,-1632⟩)) (.branch (.leaf ⟨4239,-1008,-3366,5304,-1611⟩) (.leaf ⟨4243,-936,-3393,5192,-1583⟩) (.leaf ⟨4237,-972,-3360,5250,-1605⟩) (.leaf ⟨4240,-899,-3388,5140,-1578⟩)) (.branch (.leaf ⟨4228,-1077,-3295,5416,-1653⟩) (.leaf ⟨4231,-1008,-3325,5309,-1626⟩) (.leaf ⟨4225,-1043,-3288,5368,-1647⟩) (.leaf ⟨4229,-972,-3318,5256,-1621⟩)) (.branch (.leaf ⟨4235,-936,-3354,5196,-1599⟩) (.leaf ⟨4238,-862,-3381,5084,-1573⟩) (.leaf ⟨4233,-900,-3347,5142,-1595⟩) (.leaf ⟨4236,-824,-3375,5027,-1570⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010130 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4254,-1004,-3438,5304,-1586⟩) (.leaf ⟨4258,-932,-3462,5195,-1556⟩) (.leaf ⟨4252,-969,-3434,5249,-1577⟩) (.leaf ⟨4256,-896,-3458,5138,-1548⟩)) (.branch (.leaf ⟨4261,-857,-3484,5086,-1528⟩) (.leaf ⟨4264,-780,-3504,4975,-1501⟩) (.leaf ⟨4259,-820,-3480,5028,-1520⟩) (.leaf ⟨4262,-742,-3500,4915,-1494⟩)) (.branch (.leaf ⟨4250,-934,-3430,5194,-1569⟩) (.leaf ⟨4254,-860,-3453,5081,-1541⟩) (.leaf ⟨4248,-898,-3425,5138,-1562⟩) (.leaf ⟨4251,-823,-3449,5026,-1535⟩)) (.branch (.leaf ⟨4257,-783,-3476,4968,-1514⟩) (.leaf ⟨4260,-704,-3496,4854,-1489⟩) (.leaf ⟨4255,-744,-3471,4908,-1509⟩) (.leaf ⟨4258,-664,-3492,4792,-1485⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010131 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4267,-701,-3522,4862,-1475⟩) (.leaf ⟨4270,-620,-3538,4747,-1450⟩) (.leaf ⟨4265,-662,-3519,4800,-1469⟩) (.leaf ⟨4268,-579,-3535,4683,-1445⟩)) (.branch (.leaf ⟨4273,-536,-3552,4630,-1427⟩) (.leaf ⟨4276,-451,-3564,4511,-1405⟩) (.leaf ⟨4271,-494,-3549,4563,-1423⟩) (.leaf ⟨4274,-407,-3561,4442,-1401⟩)) (.branch (.leaf ⟨4263,-622,-3515,4737,-1465⟩) (.leaf ⟨4266,-538,-3531,4617,-1441⟩) (.leaf ⟨4261,-581,-3510,4672,-1461⟩) (.leaf ⟨4264,-495,-3527,4551,-1439⟩)) (.branch (.leaf ⟨4269,-451,-3546,4496,-1420⟩) (.leaf ⟨4272,-363,-3558,4373,-1399⟩) (.leaf ⟨4267,-407,-3541,4428,-1418⟩) (.leaf ⟨4270,-317,-3553,4303,-1398⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010132 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4246,-861,-3419,5081,-1556⟩) (.leaf ⟨4249,-784,-3443,4967,-1531⟩) (.leaf ⟨4244,-824,-3413,5024,-1552⟩) (.leaf ⟨4247,-745,-3438,4908,-1527⟩)) (.branch (.leaf ⟨4253,-705,-3466,4848,-1505⟩) (.leaf ⟨4256,-623,-3487,4729,-1481⟩) (.leaf ⟨4251,-664,-3460,4786,-1502⟩) (.leaf ⟨4254,-581,-3481,4665,-1479⟩)) (.branch (.leaf ⟨4242,-785,-3407,4965,-1548⟩) (.leaf ⟨4245,-705,-3432,4847,-1524⟩) (.leaf ⟨4240,-745,-3401,4906,-1545⟩) (.leaf ⟨4243,-664,-3425,4786,-1522⟩)) (.branch (.leaf ⟨4248,-623,-3454,4726,-1501⟩) (.leaf ⟨4252,-537,-3475,4600,-1478⟩) (.leaf ⟨4246,-579,-3448,4663,-1500⟩) (.leaf ⟨4249,-493,-3469,4537,-1479⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010133 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4259,-538,-3505,4607,-1459⟩) (.leaf ⟨4262,-451,-3522,4484,-1437⟩) (.leaf ⟨4257,-495,-3500,4541,-1458⟩) (.leaf ⟨4260,-406,-3517,4416,-1437⟩)) (.branch (.leaf ⟨4265,-362,-3537,4359,-1417⟩) (.leaf ⟨4268,-270,-3549,4231,-1398⟩) (.leaf ⟨4263,-315,-3531,4288,-1417⟩) (.leaf ⟨4266,-221,-3544,4159,-1399⟩)) (.branch (.leaf ⟨4255,-450,-3494,4474,-1457⟩) (.leaf ⟨4258,-359,-3511,4347,-1437⟩) (.leaf ⟨4252,-403,-3488,4410,-1459⟩) (.leaf ⟨4255,-311,-3505,4280,-1440⟩)) (.branch (.leaf ⟨4261,-266,-3526,4217,-1419⟩) (.leaf ⟨4264,-171,-3538,4086,-1401⟩) (.leaf ⟨4258,-216,-3520,4148,-1421⟩) (.leaf ⟨4261,-119,-3532,4015,-1405⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010200 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4135,-1718,-2462,6918,-2261⟩) (.leaf ⟨4139,-1709,-2508,6867,-2227⟩) (.leaf ⟨4132,-1695,-2458,6892,-2234⟩) (.leaf ⟨4137,-1686,-2504,6839,-2201⟩)) (.branch (.leaf ⟨4144,-1699,-2555,6812,-2193⟩) (.leaf ⟨4149,-1689,-2602,6754,-2160⟩) (.leaf ⟨4142,-1676,-2550,6784,-2169⟩) (.leaf ⟨4147,-1665,-2597,6726,-2136⟩)) (.branch (.leaf ⟨4130,-1672,-2453,6865,-2208⟩) (.leaf ⟨4135,-1663,-2499,6812,-2176⟩) (.leaf ⟨4127,-1650,-2448,6839,-2183⟩) (.leaf ⟨4132,-1640,-2494,6786,-2153⟩)) (.branch (.leaf ⟨4139,-1652,-2545,6757,-2145⟩) (.leaf ⟨4144,-1642,-2591,6698,-2114⟩) (.leaf ⟨4137,-1629,-2539,6730,-2123⟩) (.leaf ⟨4142,-1618,-2586,6670,-2093⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010201 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4154,-1677,-2650,6694,-2126⟩) (.leaf ⟨4159,-1666,-2698,6630,-2093⟩) (.leaf ⟨4152,-1654,-2644,6665,-2104⟩) (.leaf ⟨4156,-1642,-2691,6602,-2072⟩)) (.branch (.leaf ⟨4164,-1653,-2746,6564,-2060⟩) (.leaf ⟨4168,-1623,-2787,6496,-2028⟩) (.leaf ⟨4161,-1629,-2739,6535,-2040⟩) (.leaf ⟨4166,-1616,-2787,6465,-2009⟩)) (.branch (.leaf ⟨4149,-1630,-2638,6637,-2083⟩) (.leaf ⟨4154,-1618,-2685,6572,-2052⟩) (.leaf ⟨4147,-1607,-2632,6608,-2063⟩) (.leaf ⟨4152,-1594,-2679,6543,-2033⟩)) (.branch (.leaf ⟨4159,-1605,-2733,6504,-2021⟩) (.leaf ⟨4164,-1592,-2781,6433,-1991⟩) (.leaf ⟨4157,-1581,-2726,6474,-2004⟩) (.leaf ⟨4161,-1549,-2768,6404,-1974⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010202 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4125,-1627,-2443,6813,-2159⟩) (.leaf ⟨4130,-1617,-2488,6759,-2130⟩) (.leaf ⟨4122,-1605,-2438,6788,-2136⟩) (.leaf ⟨4127,-1595,-2483,6734,-2108⟩)) (.branch (.leaf ⟨4135,-1606,-2534,6702,-2101⟩) (.leaf ⟨4140,-1595,-2580,6642,-2072⟩) (.leaf ⟨4132,-1584,-2528,6676,-2080⟩) (.leaf ⟨4137,-1572,-2574,6616,-2053⟩)) (.branch (.leaf ⟨4120,-1582,-2433,6762,-2114⟩) (.leaf ⟨4125,-1572,-2478,6707,-2088⟩) (.leaf ⟨4117,-1560,-2428,6737,-2094⟩) (.leaf ⟨4122,-1550,-2473,6682,-2068⟩)) (.branch (.leaf ⟨4130,-1561,-2523,6650,-2061⟩) (.leaf ⟨4135,-1550,-2568,6589,-2034⟩) (.leaf ⟨4127,-1539,-2517,6624,-2042⟩) (.leaf ⟨4132,-1527,-2562,6562,-2017⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010203 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4144,-1583,-2626,6581,-2043⟩) (.leaf ⟨4149,-1571,-2673,6515,-2015⟩) (.leaf ⟨4142,-1560,-2620,6552,-2025⟩) (.leaf ⟨4147,-1548,-2666,6486,-1998⟩)) (.branch (.leaf ⟨4154,-1558,-2719,6445,-1987⟩) (.leaf ⟨4159,-1544,-2767,6372,-1959⟩) (.leaf ⟨4152,-1534,-2713,6415,-1971⟩) (.leaf ⟨4157,-1520,-2760,6341,-1944⟩)) (.branch (.leaf ⟨4140,-1537,-2614,6524,-2008⟩) (.leaf ⟨4145,-1524,-2660,6457,-1982⟩) (.leaf ⟨4137,-1515,-2607,6497,-1991⟩) (.leaf ⟨4142,-1502,-2653,6429,-1966⟩)) (.branch (.leaf ⟨4150,-1511,-2706,6385,-1956⟩) (.leaf ⟨4154,-1476,-2747,6312,-1930⟩) (.leaf ⟨4147,-1488,-2699,6357,-1941⟩) (.leaf ⟨4152,-1474,-2745,6281,-1917⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010210 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4173,-1626,-2843,6424,-1995⟩) (.leaf ⟨4178,-1612,-2892,6348,-1963⟩) (.leaf ⟨4171,-1602,-2836,6392,-1978⟩) (.leaf ⟨4175,-1547,-2870,6317,-1947⟩)) (.branch (.leaf ⟨4182,-1541,-2919,6271,-1931⟩) (.leaf ⟨4187,-1505,-2961,6189,-1900⟩) (.leaf ⟨4180,-1515,-2912,6237,-1916⟩) (.leaf ⟨4184,-1478,-2954,6155,-1886⟩)) (.branch (.leaf ⟨4168,-1550,-2819,6361,-1961⟩) (.leaf ⟨4173,-1522,-2863,6283,-1931⟩) (.leaf ⟨4166,-1525,-2812,6328,-1945⟩) (.leaf ⟨4171,-1538,-2870,6250,-1917⟩)) (.branch (.leaf ⟨4178,-1489,-2905,6202,-1902⟩) (.leaf ⟨4182,-1452,-2946,6119,-1873⟩) (.leaf ⟨4175,-1463,-2898,6169,-1889⟩) (.leaf ⟨4180,-1425,-2938,6083,-1861⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010211 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4191,-1464,-3001,6106,-1869⟩) (.leaf ⟨4195,-1420,-3040,6019,-1839⟩) (.leaf ⟨4189,-1437,-2993,6068,-1856⟩) (.leaf ⟨4193,-1392,-3032,5980,-1827⟩)) (.branch (.leaf ⟨4200,-1371,-3077,5927,-1809⟩) (.leaf ⟨4204,-1319,-3114,5833,-1780⟩) (.leaf ⟨4197,-1342,-3070,5888,-1798⟩) (.leaf ⟨4202,-1289,-3106,5791,-1770⟩)) (.branch (.leaf ⟨4187,-1410,-2986,6031,-1844⟩) (.leaf ⟨4191,-1363,-3025,5941,-1816⟩) (.leaf ⟨4184,-1382,-2978,5995,-1833⟩) (.leaf ⟨4189,-1334,-3017,5902,-1806⟩)) (.branch (.leaf ⟨4195,-1313,-3062,5848,-1789⟩) (.leaf ⟨4199,-1258,-3099,5751,-1762⟩) (.leaf ⟨4193,-1282,-3054,5807,-1780⟩) (.leaf ⟨4197,-1227,-3091,5708,-1754⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010212 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4164,-1529,-2814,6296,-1931⟩) (.leaf ⟨4169,-1514,-2862,6216,-1903⟩) (.leaf ⟨4162,-1506,-2807,6264,-1917⟩) (.leaf ⟨4166,-1444,-2840,6184,-1891⟩)) (.branch (.leaf ⟨4173,-1436,-2890,6134,-1876⟩) (.leaf ⟨4178,-1397,-2931,6047,-1850⟩) (.leaf ⟨4171,-1409,-2882,6099,-1865⟩) (.leaf ⟨4175,-1369,-2923,6012,-1840⟩)) (.branch (.leaf ⟨4159,-1449,-2790,6233,-1904⟩) (.leaf ⟨4164,-1418,-2833,6151,-1879⟩) (.leaf ⟨4157,-1459,-2792,6201,-1893⟩) (.leaf ⟨4162,-1443,-2838,6117,-1869⟩)) (.branch (.leaf ⟨4169,-1450,-2894,6064,-1855⟩) (.leaf ⟨4173,-1341,-2915,5976,-1830⟩) (.leaf ⟨4166,-1354,-2866,6031,-1845⟩) (.leaf ⟨4171,-1312,-2906,5939,-1822⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010213 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4182,-1353,-2970,5958,-1823⟩) (.leaf ⟨4186,-1305,-3009,5864,-1798⟩) (.leaf ⟨4180,-1324,-2962,5919,-1814⟩) (.leaf ⟨4184,-1274,-3000,5825,-1790⟩)) (.branch (.leaf ⟨4191,-1252,-3046,5765,-1772⟩) (.leaf ⟨4195,-1195,-3083,5665,-1747⟩) (.leaf ⟨4188,-1220,-3038,5726,-1766⟩) (.leaf ⟨4193,-1162,-3074,5621,-1742⟩)) (.branch (.leaf ⟨4178,-1294,-2954,5881,-1806⟩) (.leaf ⟨4182,-1243,-2992,5785,-1783⟩) (.leaf ⟨4175,-1264,-2946,5845,-1799⟩) (.leaf ⟨4180,-1212,-2984,5744,-1777⟩)) (.branch (.leaf ⟨4186,-1188,-3030,5684,-1760⟩) (.leaf ⟨4190,-1128,-3066,5579,-1737⟩) (.leaf ⟨4184,-1154,-3021,5641,-1755⟩) (.leaf ⟨4188,-1093,-3058,5534,-1733⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010220 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4115,-1538,-2423,6712,-2074⟩) (.leaf ⟨4120,-1528,-2467,6657,-2049⟩) (.leaf ⟨4113,-1517,-2418,6687,-2054⟩) (.leaf ⟨4118,-1506,-2462,6631,-2031⟩)) (.branch (.leaf ⟨4125,-1516,-2511,6598,-2024⟩) (.leaf ⟨4130,-1504,-2556,6535,-2000⟩) (.leaf ⟨4123,-1494,-2506,6572,-2007⟩) (.leaf ⟨4128,-1482,-2550,6509,-1984⟩)) (.branch (.leaf ⟨4110,-1495,-2413,6664,-2036⟩) (.leaf ⟨4115,-1484,-2456,6607,-2014⟩) (.leaf ⟨4108,-1473,-2407,6639,-2019⟩) (.leaf ⟨4113,-1462,-2450,6582,-1997⟩)) (.branch (.leaf ⟨4120,-1472,-2500,6547,-1991⟩) (.leaf ⟨4125,-1460,-2544,6483,-1969⟩) (.leaf ⟨4118,-1450,-2494,6521,-1976⟩) (.leaf ⟨4123,-1438,-2537,6457,-1955⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010221 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4135,-1492,-2601,6470,-1976⟩) (.leaf ⟨4140,-1479,-2646,6400,-1952⟩) (.leaf ⟨4133,-1469,-2595,6442,-1961⟩) (.leaf ⟨4138,-1456,-2639,6372,-1938⟩)) (.branch (.leaf ⟨4145,-1465,-2692,6327,-1928⟩) (.leaf ⟨4150,-1450,-2738,6250,-1905⟩) (.leaf ⟨4143,-1442,-2685,6297,-1916⟩) (.leaf ⟨4147,-1401,-2725,6220,-1893⟩)) (.branch (.leaf ⟨4130,-1447,-2588,6416,-1947⟩) (.leaf ⟨4135,-1434,-2633,6344,-1925⟩) (.leaf ⟨4128,-1425,-2581,6388,-1934⟩) (.leaf ⟨4133,-1411,-2626,6316,-1914⟩)) (.branch (.leaf ⟨4140,-1420,-2678,6269,-1904⟩) (.leaf ⟨4145,-1405,-2723,6189,-1883⟩) (.leaf ⟨4138,-1397,-2670,6239,-1893⟩) (.leaf ⟨4143,-1382,-2715,6158,-1873⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010222 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4105,-1452,-2402,6616,-2002⟩) (.leaf ⟨4110,-1440,-2444,6558,-1982⟩) (.leaf ⟨4103,-1431,-2396,6592,-1986⟩) (.leaf ⟨4108,-1419,-2439,6534,-1967⟩)) (.branch (.leaf ⟨4116,-1429,-2488,6496,-1962⟩) (.leaf ⟨4121,-1416,-2531,6430,-1942⟩) (.leaf ⟨4113,-1407,-2481,6472,-1948⟩) (.leaf ⟨4118,-1394,-2525,6406,-1929⟩)) (.branch (.leaf ⟨4101,-1410,-2391,6569,-1971⟩) (.leaf ⟨4106,-1398,-2433,6510,-1953⟩) (.leaf ⟨4098,-1389,-2385,6546,-1957⟩) (.leaf ⟨4103,-1377,-2427,6487,-1939⟩)) (.branch (.leaf ⟨4111,-1386,-2475,6447,-1935⟩) (.leaf ⟨4116,-1373,-2518,6380,-1917⟩) (.leaf ⟨4108,-1364,-2469,6423,-1922⟩) (.leaf ⟨4114,-1351,-2511,6354,-1906⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010223 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4126,-1403,-2575,6361,-1922⟩) (.leaf ⟨4131,-1389,-2619,6288,-1903⟩) (.leaf ⟨4123,-1381,-2568,6335,-1910⟩) (.leaf ⟨4128,-1367,-2612,6261,-1892⟩)) (.branch (.leaf ⟨4136,-1375,-2663,6210,-1884⟩) (.leaf ⟨4140,-1324,-2702,6129,-1865⟩) (.leaf ⟨4133,-1353,-2656,6182,-1874⟩) (.leaf ⟨4138,-1337,-2700,6098,-1857⟩)) (.branch (.leaf ⟨4121,-1359,-2561,6308,-1900⟩) (.leaf ⟨4126,-1345,-2604,6233,-1883⟩) (.leaf ⟨4119,-1338,-2554,6281,-1890⟩) (.leaf ⟨4124,-1324,-2597,6204,-1874⟩)) (.branch (.leaf ⟨4131,-1331,-2648,6152,-1866⟩) (.leaf ⟨4136,-1315,-2692,6067,-1850⟩) (.leaf ⟨4129,-1309,-2641,6122,-1859⟩) (.leaf ⟨4133,-1241,-2680,6037,-1843⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010230 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4155,-1435,-2784,6169,-1882⟩) (.leaf ⟨4159,-1365,-2817,6085,-1859⟩) (.leaf ⟨4152,-1372,-2767,6138,-1871⟩) (.leaf ⟨4157,-1337,-2809,6051,-1850⟩)) (.branch (.leaf ⟨4164,-1326,-2858,5996,-1837⟩) (.leaf ⟨4169,-1282,-2898,5902,-1815⟩) (.leaf ⟨4162,-1297,-2850,5960,-1829⟩) (.leaf ⟨4166,-1252,-2890,5866,-1808⟩)) (.branch (.leaf ⟨4150,-1389,-2768,6106,-1862⟩) (.leaf ⟨4155,-1373,-2814,6017,-1842⟩) (.leaf ⟨4148,-1367,-2760,6073,-1854⟩) (.leaf ⟨4152,-1280,-2793,5985,-1835⟩)) (.branch (.leaf ⟨4159,-1268,-2842,5926,-1822⟩) (.leaf ⟨4164,-1220,-2882,5829,-1802⟩) (.leaf ⟨4157,-1237,-2834,5890,-1816⟩) (.leaf ⟨4162,-1188,-2873,5791,-1798⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010231 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4173,-1233,-2937,5806,-1793⟩) (.leaf ⟨4177,-1179,-2975,5705,-1772⟩) (.leaf ⟨4171,-1201,-2929,5766,-1788⟩) (.leaf ⟨4175,-1145,-2967,5664,-1768⟩)) (.branch (.leaf ⟨4182,-1120,-3013,5598,-1751⟩) (.leaf ⟨4186,-1057,-3050,5489,-1731⟩) (.leaf ⟨4179,-1085,-3005,5557,-1748⟩) (.leaf ⟨4183,-1020,-3042,5445,-1729⟩)) (.branch (.leaf ⟨4168,-1168,-2921,5729,-1783⟩) (.leaf ⟨4173,-1110,-2959,5622,-1764⟩) (.leaf ⟨4166,-1134,-2912,5688,-1780⟩) (.leaf ⟨4170,-1074,-2951,5581,-1762⟩)) (.branch (.leaf ⟨4177,-1048,-2997,5512,-1746⟩) (.leaf ⟨4181,-981,-3034,5398,-1728⟩) (.leaf ⟨4175,-1009,-2989,5467,-1745⟩) (.leaf ⟨4179,-940,-3026,5350,-1728⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010232 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4145,-1290,-2744,6042,-1846⟩) (.leaf ⟨4150,-1251,-2785,5950,-1828⟩) (.leaf ⟨4143,-1262,-2736,6009,-1840⟩) (.leaf ⟨4148,-1221,-2777,5916,-1823⟩)) (.branch (.leaf ⟨4155,-1206,-2825,5854,-1811⟩) (.leaf ⟨4159,-1155,-2865,5754,-1794⟩) (.leaf ⟨4152,-1173,-2817,5819,-1807⟩) (.leaf ⟨4157,-1120,-2857,5715,-1791⟩)) (.branch (.leaf ⟨4141,-1299,-2736,5976,-1834⟩) (.leaf ⟨4145,-1189,-2769,5883,-1818⟩) (.leaf ⟨4138,-1202,-2721,5945,-1829⟩) (.leaf ⟨4143,-1156,-2762,5847,-1815⟩)) (.branch (.leaf ⟨4150,-1140,-2810,5782,-1803⟩) (.leaf ⟨4154,-1084,-2850,5678,-1788⟩) (.leaf ⟨4148,-1104,-2802,5744,-1801⟩) (.leaf ⟨4152,-1046,-2842,5638,-1787⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010233 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4164,-1098,-2904,5648,-1777⟩) (.leaf ⟨4168,-1036,-2943,5538,-1760⟩) (.leaf ⟨4161,-1061,-2897,5609,-1775⟩) (.leaf ⟨4166,-997,-2935,5494,-1760⟩)) (.branch (.leaf ⟨4172,-969,-2981,5424,-1744⟩) (.leaf ⟨4176,-898,-3019,5304,-1728⟩) (.leaf ⟨4170,-927,-2974,5377,-1745⟩) (.leaf ⟨4174,-853,-3012,5255,-1730⟩)) (.branch (.leaf ⟨4159,-1023,-2889,5566,-1774⟩) (.leaf ⟨4163,-956,-2928,5452,-1760⟩) (.leaf ⟨4156,-982,-2882,5526,-1774⟩) (.leaf ⟨4161,-912,-2922,5406,-1761⟩)) (.branch (.leaf ⟨4167,-883,-2967,5332,-1746⟩) (.leaf ⟨4171,-806,-3006,5207,-1733⟩) (.leaf ⟨4165,-837,-2962,5283,-1749⟩) (.leaf ⟨4169,-756,-3001,5155,-1736⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010300 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4208,-1263,-3149,5736,-1751⟩) (.leaf ⟨4212,-1204,-3184,5635,-1723⟩) (.leaf ⟨4206,-1232,-3142,5692,-1742⟩) (.leaf ⟨4210,-1171,-3176,5590,-1715⟩)) (.branch (.leaf ⟨4216,-1141,-3217,5532,-1695⟩) (.leaf ⟨4220,-1076,-3250,5424,-1668⟩) (.leaf ⟨4214,-1108,-3210,5484,-1689⟩) (.leaf ⟨4217,-1041,-3242,5377,-1663⟩)) (.branch (.leaf ⟨4203,-1200,-3134,5650,-1735⟩) (.leaf ⟨4207,-1138,-3169,5546,-1709⟩) (.leaf ⟨4201,-1168,-3126,5605,-1729⟩) (.leaf ⟨4205,-1105,-3161,5499,-1704⟩)) (.branch (.leaf ⟨4211,-1074,-3202,5438,-1684⟩) (.leaf ⟨4215,-1005,-3235,5327,-1659⟩) (.leaf ⟨4209,-1038,-3195,5389,-1679⟩) (.leaf ⟨4213,-969,-3227,5276,-1655⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010301 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4223,-1007,-3281,5317,-1642⟩) (.leaf ⟨4227,-936,-3311,5203,-1616⟩) (.leaf ⟨4221,-971,-3274,5265,-1638⟩) (.leaf ⟨4225,-898,-3304,5149,-1613⟩)) (.branch (.leaf ⟨4230,-862,-3340,5089,-1592⟩) (.leaf ⟨4234,-784,-3368,4969,-1567⟩) (.leaf ⟨4228,-822,-3333,5033,-1589⟩) (.leaf ⟨4232,-743,-3361,4910,-1566⟩)) (.branch (.leaf ⟨4219,-934,-3266,5212,-1634⟩) (.leaf ⟨4222,-860,-3297,5097,-1611⟩) (.leaf ⟨4217,-896,-3259,5158,-1632⟩) (.leaf ⟨4220,-819,-3289,5041,-1610⟩)) (.branch (.leaf ⟨4226,-782,-3326,4975,-1588⟩) (.leaf ⟨4229,-701,-3354,4854,-1566⟩) (.leaf ⟨4224,-740,-3319,4917,-1587⟩) (.leaf ⟨4227,-658,-3347,4793,-1566⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010302 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4199,-1134,-3118,5560,-1723⟩) (.leaf ⟨4203,-1070,-3153,5452,-1699⟩) (.leaf ⟨4197,-1100,-3110,5514,-1718⟩) (.leaf ⟨4201,-1034,-3145,5404,-1696⟩)) (.branch (.leaf ⟨4207,-1002,-3187,5340,-1676⟩) (.leaf ⟨4211,-931,-3219,5224,-1653⟩) (.leaf ⟨4205,-964,-3179,5289,-1673⟩) (.leaf ⟨4208,-891,-3212,5174,-1652⟩)) (.branch (.leaf ⟨4194,-1064,-3102,5470,-1715⟩) (.leaf ⟨4198,-997,-3137,5358,-1693⟩) (.leaf ⟨4192,-1028,-3094,5423,-1712⟩) (.leaf ⟨4196,-958,-3129,5308,-1692⟩)) (.branch (.leaf ⟨4202,-925,-3171,5241,-1672⟩) (.leaf ⟨4206,-851,-3204,5120,-1651⟩) (.leaf ⟨4200,-885,-3163,5189,-1672⟩) (.leaf ⟨4204,-808,-3196,5065,-1652⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010303 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4214,-856,-3251,5107,-1631⟩) (.leaf ⟨4218,-778,-3282,4984,-1609⟩) (.leaf ⟨4212,-815,-3244,5052,-1630⟩) (.leaf ⟨4216,-735,-3275,4926,-1610⟩)) (.branch (.leaf ⟨4221,-697,-3311,4861,-1588⟩) (.leaf ⟨4225,-612,-3340,4731,-1568⟩) (.leaf ⟨4219,-651,-3304,4800,-1590⟩) (.leaf ⟨4223,-565,-3333,4668,-1570⟩)) (.branch (.leaf ⟨4210,-772,-3236,4995,-1631⟩) (.leaf ⟨4213,-690,-3267,4870,-1611⟩) (.leaf ⟨4207,-727,-3229,4941,-1633⟩) (.leaf ⟨4211,-643,-3260,4810,-1614⟩)) (.branch (.leaf ⟨4217,-604,-3297,4738,-1592⟩) (.leaf ⟨4220,-515,-3326,4607,-1574⟩) (.leaf ⟨4214,-555,-3291,4679,-1596⟩) (.leaf ⟨4218,-464,-3320,4541,-1578⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010310 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4237,-704,-3394,4849,-1544⟩) (.leaf ⟨4241,-621,-3419,4723,-1522⟩) (.leaf ⟨4235,-661,-3387,4788,-1544⟩) (.leaf ⟨4238,-577,-3412,4663,-1522⟩)) (.branch (.leaf ⟨4244,-535,-3442,4598,-1500⟩) (.leaf ⟨4247,-446,-3463,4470,-1480⟩) (.leaf ⟨4242,-489,-3435,4532,-1501⟩) (.leaf ⟨4245,-398,-3456,4402,-1482⟩)) (.branch (.leaf ⟨4233,-617,-3380,4726,-1544⟩) (.leaf ⟨4236,-531,-3405,4599,-1524⟩) (.leaf ⟨4231,-572,-3373,4663,-1546⟩) (.leaf ⟨4234,-483,-3399,4533,-1526⟩)) (.branch (.leaf ⟨4239,-441,-3429,4469,-1504⟩) (.leaf ⟨4243,-349,-3450,4333,-1485⟩) (.leaf ⟨4237,-391,-3422,4401,-1507⟩) (.leaf ⟨4240,-297,-3443,4266,-1489⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010311 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4250,-355,-3482,4341,-1460⟩) (.leaf ⟨4253,-261,-3499,4208,-1442⟩) (.leaf ⟨4248,-305,-3476,4270,-1463⟩) (.leaf ⟨4251,-209,-3493,4136,-1446⟩)) (.branch (.leaf ⟨4256,-164,-3514,4074,-1425⟩) (.leaf ⟨4259,-65,-3527,3939,-1409⟩) (.leaf ⟨4254,-110,-3508,3999,-1429⟩) (.leaf ⟨4257,-9,-3521,3861,-1413⟩)) (.branch (.leaf ⟨4246,-253,-3469,4198,-1467⟩) (.leaf ⟨4249,-155,-3487,4062,-1450⟩) (.leaf ⟨4243,-199,-3463,4129,-1472⟩) (.leaf ⟨4246,-99,-3481,3990,-1456⟩)) (.branch (.leaf ⟨4251,-54,-3502,3927,-1435⟩) (.leaf ⟨4255,49,-3514,3783,-1419⟩) (.leaf ⟨4249,4,-3496,3850,-1441⟩) (.leaf ⟨4254,109,-3508,3699,-1425⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010312 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4228,-524,-3367,4602,-1548⟩) (.leaf ⟨4232,-433,-3392,4466,-1529⟩) (.leaf ⟨4226,-475,-3360,4536,-1552⟩) (.leaf ⟨4229,-382,-3385,4401,-1534⟩)) (.branch (.leaf ⟨4235,-340,-3415,4331,-1511⟩) (.leaf ⟨4238,-243,-3437,4194,-1494⟩) (.leaf ⟨4232,-285,-3409,4264,-1516⟩) (.leaf ⟨4235,-186,-3431,4124,-1500⟩)) (.branch (.leaf ⟨4224,-423,-3353,4469,-1556⟩) (.leaf ⟨4227,-328,-3379,4331,-1539⟩) (.leaf ⟨4221,-369,-3347,4404,-1561⟩) (.leaf ⟨4224,-271,-3373,4264,-1545⟩)) (.branch (.leaf ⟨4230,-229,-3403,4192,-1522⟩) (.leaf ⟨4233,-127,-3425,4050,-1506⟩) (.leaf ⟨4227,-169,-3398,4122,-1529⟩) (.leaf ⟨4230,-65,-3420,3978,-1514⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010313 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4241,-143,-3457,4055,-1477⟩) (.leaf ⟨4244,-40,-3474,3913,-1462⟩) (.leaf ⟨4238,-84,-3451,3983,-1484⟩) (.leaf ⟨4242,21,-3469,3835,-1469⟩)) (.branch (.leaf ⟨4248,65,-3490,3767,-1447⟩) (.leaf ⟨4252,173,-3503,3618,-1433⟩) (.leaf ⟨4246,129,-3484,3686,-1455⟩) (.leaf ⟨4251,239,-3497,3531,-1441⟩)) (.branch (.leaf ⟨4236,-22,-3445,3906,-1492⟩) (.leaf ⟨4240,85,-3463,3756,-1477⟩) (.leaf ⟨4234,43,-3440,3827,-1500⟩) (.leaf ⟨4239,153,-3458,3671,-1485⟩)) (.branch (.leaf ⟨4245,196,-3479,3600,-1463⟩) (.leaf ⟨4249,308,-3492,3448,-1450⟩) (.leaf ⟨4243,266,-3474,3517,-1472⟩) (.leaf ⟨4248,381,-3487,3358,-1460⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010320 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4190,-990,-3086,5375,-1711⟩) (.leaf ⟨4194,-918,-3121,5257,-1691⟩) (.leaf ⟨4187,-950,-3078,5329,-1710⟩) (.leaf ⟨4191,-877,-3113,5209,-1691⟩)) (.branch (.leaf ⟨4198,-843,-3155,5135,-1672⟩) (.leaf ⟨4201,-764,-3189,5012,-1653⟩) (.leaf ⟨4195,-799,-3148,5084,-1673⟩) (.leaf ⟨4199,-718,-3182,4955,-1656⟩)) (.branch (.leaf ⟨4185,-909,-3070,5280,-1710⟩) (.leaf ⟨4189,-833,-3106,5156,-1693⟩) (.leaf ⟨4183,-866,-3063,5229,-1711⟩) (.leaf ⟨4187,-788,-3099,5103,-1695⟩)) (.branch (.leaf ⟨4193,-753,-3141,5029,-1676⟩) (.leaf ⟨4197,-669,-3176,4897,-1659⟩) (.leaf ⟨4190,-705,-3135,4976,-1679⟩) (.leaf ⟨4194,-618,-3170,4841,-1663⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010321 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4205,-681,-3222,4882,-1635⟩) (.leaf ⟨4209,-594,-3254,4748,-1617⟩) (.leaf ⟨4203,-632,-3215,4822,-1638⟩) (.leaf ⟨4206,-543,-3247,4689,-1622⟩)) (.branch (.leaf ⟨4212,-504,-3284,4615,-1600⟩) (.leaf ⟨4215,-410,-3314,4478,-1583⟩) (.leaf ⟨4210,-449,-3278,4549,-1605⟩) (.leaf ⟨4213,-352,-3308,4409,-1590⟩)) (.branch (.leaf ⟨4200,-581,-3209,4765,-1643⟩) (.leaf ⟨4204,-488,-3242,4625,-1627⟩) (.leaf ⟨4198,-527,-3204,4702,-1648⟩) (.leaf ⟨4201,-431,-3237,4563,-1633⟩)) (.branch (.leaf ⟨4207,-392,-3273,4486,-1612⟩) (.leaf ⟨4210,-292,-3304,4343,-1597⟩) (.leaf ⟨4205,-332,-3269,4417,-1619⟩) (.leaf ⟨4208,-229,-3300,4272,-1604⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010322 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4180,-821,-3056,5180,-1713⟩) (.leaf ⟨4184,-740,-3093,5051,-1698⟩) (.leaf ⟨4178,-773,-3050,5127,-1716⟩) (.leaf ⟨4182,-689,-3087,4995,-1702⟩)) (.branch (.leaf ⟨4188,-654,-3129,4918,-1683⟩) (.leaf ⟨4192,-564,-3165,4780,-1668⟩) (.leaf ⟨4185,-600,-3124,4862,-1688⟩) (.leaf ⟨4189,-507,-3160,4721,-1674⟩)) (.branch (.leaf ⟨4175,-723,-3045,5077,-1720⟩) (.leaf ⟨4179,-635,-3083,4941,-1707⟩) (.leaf ⟨4173,-669,-3040,5021,-1724⟩) (.leaf ⟨4177,-578,-3079,4883,-1712⟩)) (.branch (.leaf ⟨4183,-543,-3120,4802,-1694⟩) (.leaf ⟨4187,-446,-3157,4657,-1681⟩) (.leaf ⟨4180,-482,-3118,4743,-1700⟩) (.leaf ⟨4184,-381,-3156,4596,-1689⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010323 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4195,-469,-3199,4642,-1654⟩) (.leaf ⟨4199,-371,-3233,4496,-1640⟩) (.leaf ⟨4193,-409,-3196,4576,-1661⟩) (.leaf ⟨4196,-306,-3230,4431,-1648⟩)) (.branch (.leaf ⟨4202,-268,-3266,4351,-1626⟩) (.leaf ⟨4205,-161,-3297,4203,-1613⟩) (.leaf ⟨4199,-200,-3264,4283,-1635⟩) (.leaf ⟨4203,-89,-3296,4128,-1623⟩)) (.branch (.leaf ⟨4190,-344,-3194,4513,-1669⟩) (.leaf ⟨4193,-238,-3229,4365,-1657⟩) (.leaf ⟨4187,-275,-3193,4448,-1677⟩) (.leaf ⟨4191,-165,-3230,4293,-1666⟩)) (.branch (.leaf ⟨4197,-128,-3263,4210,-1645⟩) (.leaf ⟨4200,-13,-3296,4056,-1633⟩) (.leaf ⟨4194,-51,-3265,4139,-1655⟩) (.leaf ⟨4198,68,-3298,3978,-1644⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010330 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4219,-312,-3342,4334,-1567⟩) (.leaf ⟨4222,-211,-3368,4192,-1552⟩) (.leaf ⟨4216,-252,-3337,4267,-1574⟩) (.leaf ⟨4219,-148,-3363,4122,-1560⟩)) (.branch (.leaf ⟨4225,-107,-3393,4047,-1537⟩) (.leaf ⟨4228,1,-3415,3900,-1522⟩) (.leaf ⟨4222,-41,-3388,3975,-1545⟩) (.leaf ⟨4227,70,-3411,3817,-1531⟩)) (.branch (.leaf ⟨4214,-189,-3332,4194,-1582⟩) (.leaf ⟨4217,-82,-3360,4046,-1568⟩) (.leaf ⟨4211,-122,-3329,4124,-1591⟩) (.leaf ⟨4214,-11,-3357,3974,-1578⟩)) (.branch (.leaf ⟨4220,29,-3385,3897,-1555⟩) (.leaf ⟨4225,142,-3408,3736,-1541⟩) (.leaf ⟨4219,102,-3383,3813,-1564⟩) (.leaf ⟨4224,219,-3407,3650,-1551⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010331 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4233,111,-3436,3743,-1508⟩) (.leaf ⟨4237,224,-3454,3589,-1495⟩) (.leaf ⟨4231,183,-3432,3662,-1518⟩) (.leaf ⟨4236,299,-3451,3501,-1505⟩)) (.branch (.leaf ⟨4242,340,-3470,3429,-1482⟩) (.leaf ⟨4246,457,-3483,3272,-1470⟩) (.leaf ⟨4240,417,-3467,3343,-1493⟩) (.leaf ⟨4245,538,-3480,3181,-1482⟩)) (.branch (.leaf ⟨4230,259,-3430,3575,-1528⟩) (.leaf ⟨4235,378,-3448,3412,-1516⟩) (.leaf ⟨4229,339,-3428,3486,-1539⟩) (.leaf ⟨4233,461,-3447,3326,-1528⟩)) (.branch (.leaf ⟨4239,499,-3464,3253,-1504⟩) (.leaf ⟨4243,622,-3478,3093,-1494⟩) (.leaf ⟨4238,585,-3463,3161,-1517⟩) (.leaf ⟨4242,711,-3477,3000,-1507⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010332 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4208,-51,-3327,4052,-1600⟩) (.leaf ⟨4213,63,-3355,3891,-1587⟩) (.leaf ⟨4206,25,-3327,3975,-1610⟩) (.leaf ⟨4211,142,-3355,3811,-1598⟩)) (.branch (.leaf ⟨4218,180,-3382,3727,-1575⟩) (.leaf ⟨4222,300,-3406,3567,-1563⟩) (.leaf ⟨4216,263,-3382,3645,-1586⟩) (.leaf ⟨4221,386,-3407,3478,-1575⟩)) (.branch (.leaf ⟨4205,105,-3328,3892,-1621⟩) (.leaf ⟨4210,226,-3357,3725,-1610⟩) (.leaf ⟨4204,190,-3330,3806,-1633⟩) (.leaf ⟨4209,315,-3361,3637,-1622⟩)) (.branch (.leaf ⟨4215,350,-3384,3557,-1599⟩) (.leaf ⟨4220,477,-3409,3388,-1588⟩) (.leaf ⟨4214,443,-3388,3467,-1611⟩) (.leaf ⟨4219,573,-3414,3297,-1601⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010333 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4227,423,-3428,3401,-1551⟩) (.leaf ⟨4232,548,-3447,3235,-1540⟩) (.leaf ⟨4226,512,-3429,3310,-1564⟩) (.leaf ⟨4230,641,-3448,3147,-1554⟩)) (.branch (.leaf ⟨4236,676,-3463,3073,-1530⟩) (.leaf ⟨4241,804,-3477,2906,-1520⟩) (.leaf ⟨4235,771,-3465,2980,-1544⟩) (.leaf ⟨4239,902,-3478,2817,-1535⟩)) (.branch (.leaf ⟨4225,607,-3432,3219,-1577⟩) (.leaf ⟨4229,738,-3451,3054,-1567⟩) (.leaf ⟨4223,706,-3436,3131,-1591⟩) (.leaf ⟨4228,840,-3456,2961,-1582⟩)) (.branch (.leaf ⟨4234,871,-3468,2886,-1558⟩) (.leaf ⟨4238,1005,-3481,2724,-1550⟩) (.leaf ⟨4232,976,-3472,2797,-1573⟩) (.leaf ⟨4236,1113,-3485,2635,-1566⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011000 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4294,-689,-3566,4926,-1450⟩) (.leaf ⟨4297,-609,-3571,4818,-1425⟩) (.leaf ⟨4292,-650,-3571,4861,-1437⟩) (.leaf ⟨4295,-569,-3576,4752,-1413⟩)) (.branch (.leaf ⟨4300,-527,-3574,4708,-1402⟩) (.leaf ⟨4302,-444,-3573,4600,-1382⟩) (.leaf ⟨4298,-487,-3579,4640,-1391⟩) (.leaf ⟨4301,-403,-3578,4527,-1370⟩)) (.branch (.leaf ⟨4291,-612,-3574,4793,-1425⟩) (.leaf ⟨4293,-529,-3580,4685,-1402⟩) (.leaf ⟨4289,-572,-3576,4728,-1415⟩) (.leaf ⟨4292,-489,-3582,4615,-1392⟩)) (.branch (.leaf ⟨4296,-446,-3582,4572,-1381⟩) (.leaf ⟨4299,-360,-3582,4457,-1361⟩) (.leaf ⟨4294,-404,-3585,4503,-1372⟩) (.leaf ⟨4297,-317,-3585,4386,-1353⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011001 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4305,-360,-3570,4487,-1363⟩) (.leaf ⟨4307,-273,-3563,4377,-1347⟩) (.leaf ⟨4303,-317,-3575,4416,-1353⟩) (.leaf ⟨4306,-229,-3569,4300,-1336⟩)) (.branch (.leaf ⟨4310,-186,-3553,4261,-1331⟩) (.leaf ⟨4312,-97,-3540,4148,-1320⟩) (.leaf ⟨4308,-140,-3559,4187,-1323⟩) (.leaf ⟨4310,-50,-3546,4072,-1311⟩)) (.branch (.leaf ⟨4301,-273,-3579,4344,-1344⟩) (.leaf ⟨4304,-184,-3573,4227,-1328⟩) (.leaf ⟨4299,-228,-3583,4272,-1337⟩) (.leaf ⟨4302,-138,-3577,4152,-1321⟩)) (.branch (.leaf ⟨4306,-94,-3564,4111,-1315⟩) (.leaf ⟨4308,-2,-3551,3995,-1304⟩) (.leaf ⟨4304,-46,-3568,4036,-1309⟩) (.leaf ⟨4307,47,-3555,3914,-1298⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011002 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4287,-532,-3577,4662,-1406⟩) (.leaf ⟨4290,-447,-3583,4547,-1384⟩) (.leaf ⟨4285,-491,-3578,4595,-1399⟩) (.leaf ⟨4288,-405,-3584,4478,-1378⟩)) (.branch (.leaf ⟨4292,-361,-3587,4433,-1365⟩) (.leaf ⟨4295,-273,-3587,4315,-1346⟩) (.leaf ⟨4290,-317,-3587,4363,-1359⟩) (.leaf ⟨4293,-228,-3588,4242,-1341⟩)) (.branch (.leaf ⟨4283,-449,-3577,4527,-1393⟩) (.leaf ⟨4286,-362,-3583,4408,-1372⟩) (.leaf ⟨4281,-406,-3576,4459,-1388⟩) (.leaf ⟨4284,-318,-3582,4338,-1368⟩)) (.branch (.leaf ⟨4289,-273,-3587,4288,-1353⟩) (.leaf ⟨4291,-182,-3588,4169,-1337⟩) (.leaf ⟨4287,-227,-3586,4216,-1350⟩) (.leaf ⟨4289,-135,-3587,4095,-1334⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011003 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4298,-183,-3585,4195,-1330⟩) (.leaf ⟨4300,-91,-3579,4077,-1316⟩) (.leaf ⟨4296,-136,-3586,4121,-1325⟩) (.leaf ⟨4298,-43,-3580,4002,-1312⟩)) (.branch (.leaf ⟨4302,2,-3570,3959,-1304⟩) (.leaf ⟨4306,96,-3558,3831,-1292⟩) (.leaf ⟨4301,51,-3572,3877,-1300⟩) (.leaf ⟨4305,147,-3559,3748,-1288⟩)) (.branch (.leaf ⟨4294,-89,-3586,4046,-1322⟩) (.leaf ⟨4296,5,-3580,3925,-1309⟩) (.leaf ⟨4292,-41,-3585,3970,-1319⟩) (.leaf ⟨4295,55,-3580,3843,-1306⟩)) (.branch (.leaf ⟨4300,101,-3572,3795,-1296⟩) (.leaf ⟨4303,199,-3560,3668,-1287⟩) (.leaf ⟨4298,153,-3571,3715,-1295⟩) (.leaf ⟨4302,252,-3559,3583,-1285⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011010 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4314,-7,-3523,0,0⟩) (.leaf ⟨4317,85,-3503,0,0⟩) (.leaf ⟨4313,42,-3530,0,0⟩) (.leaf ⟨4316,135,-3510,0,0⟩)) (.branch (.leaf ⟨4321,177,-3479,0,0⟩) (.leaf ⟨4324,270,-3451,0,0⟩) (.leaf ⟨4319,228,-3486,0,0⟩) (.leaf ⟨4322,323,-3459,0,0⟩)) (.branch (.leaf ⟨4312,91,-3535,0,0⟩) (.leaf ⟨4315,185,-3516,0,0⟩) (.leaf ⟨4311,141,-3539,0,0⟩) (.leaf ⟨4314,237,-3520,0,0⟩)) (.branch (.leaf ⟨4318,280,-3492,0,0⟩) (.leaf ⟨4321,377,-3465,0,0⟩) (.leaf ⟨4317,333,-3496,0,0⟩) (.leaf ⟨4320,431,-3469,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011011 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4327,364,-3420,0,0⟩) (.leaf ⟨4329,459,-3384,0,0⟩) (.leaf ⟨4325,419,-3427,0,0⟩) (.leaf ⟨4328,515,-3391,0,0⟩)) (.branch (.leaf ⟨4332,555,-3344,0,0⟩) (.leaf ⟨4335,650,-3300,0,0⟩) (.leaf ⟨4331,611,-3352,0,0⟩) (.leaf ⟨4333,709,-3307,0,0⟩)) (.branch (.leaf ⟨4324,473,-3433,0,0⟩) (.leaf ⟨4327,571,-3398,0,0⟩) (.leaf ⟨4323,529,-3438,0,0⟩) (.leaf ⟨4326,628,-3402,0,0⟩)) (.branch (.leaf ⟨4330,669,-3358,0,0⟩) (.leaf ⟨4332,768,-3314,0,0⟩) (.leaf ⟨4329,728,-3363,0,0⟩) (.leaf ⟨4331,828,-3318,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011012 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4309,192,-3542,0,0⟩) (.leaf ⟨4313,289,-3523,0,0⟩) (.leaf ⟨4308,244,-3544,0,0⟩) (.leaf ⟨4311,343,-3524,0,0⟩)) (.branch (.leaf ⟨4316,387,-3499,0,0⟩) (.leaf ⟨4319,486,-3472,0,0⟩) (.leaf ⟨4314,442,-3501,0,0⟩) (.leaf ⟨4318,543,-3474,0,0⟩)) (.branch (.leaf ⟨4307,297,-3544,0,0⟩) (.leaf ⟨4310,397,-3525,0,0⟩) (.leaf ⟨4305,352,-3544,0,0⟩) (.leaf ⟨4309,453,-3525,0,0⟩)) (.branch (.leaf ⟨4313,498,-3502,0,0⟩) (.leaf ⟨4316,600,-3475,0,0⟩) (.leaf ⟨4312,556,-3502,0,0⟩) (.leaf ⟨4315,659,-3475,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011013 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4322,586,-3441,0,0⟩) (.leaf ⟨4325,686,-3406,0,0⟩) (.leaf ⟨4320,644,-3443,0,0⟩) (.leaf ⟨4323,746,-3408,0,0⟩)) (.branch (.leaf ⟨4327,787,-3366,0,0⟩) (.leaf ⟨4330,889,-3322,0,0⟩) (.leaf ⟨4326,848,-3368,0,0⟩) (.leaf ⟨4329,951,-3324,0,0⟩)) (.branch (.leaf ⟨4319,703,-3444,0,0⟩) (.leaf ⟨4322,806,-3408,0,0⟩) (.leaf ⟨4318,763,-3444,0,0⟩) (.leaf ⟨4321,868,-3408,0,0⟩)) (.branch (.leaf ⟨4325,910,-3369,0,0⟩) (.leaf ⟨4327,1014,-3324,0,0⟩) (.leaf ⟨4323,973,-3368,0,0⟩) (.leaf ⟨4326,1078,-3324,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011020 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4279,-363,-3573,4390,-1384⟩) (.leaf ⟨4282,-273,-3580,4267,-1365⟩) (.leaf ⟨4277,-318,-3571,4319,-1381⟩) (.leaf ⟨4280,-226,-3577,4195,-1363⟩)) (.branch (.leaf ⟨4285,-181,-3584,4142,-1347⟩) (.leaf ⟨4287,-87,-3585,4020,-1332⟩) (.leaf ⟨4282,-133,-3581,4072,-1347⟩) (.leaf ⟨4285,-37,-3583,3944,-1332⟩)) (.branch (.leaf ⟨4275,-272,-3567,4248,-1380⟩) (.leaf ⟨4278,-179,-3574,4121,-1362⟩) (.leaf ⟨4273,-224,-3563,4176,-1380⟩) (.leaf ⟨4276,-130,-3570,4047,-1363⟩)) (.branch (.leaf ⟨4280,-84,-3578,3997,-1347⟩) (.leaf ⟨4283,13,-3579,3867,-1332⟩) (.leaf ⟨4278,-33,-3574,3921,-1348⟩) (.leaf ⟨4282,65,-3576,3785,-1333⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011021 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4290,9,-3583,3893,-1318⟩) (.leaf ⟨4294,106,-3578,3761,-1305⟩) (.leaf ⟨4288,60,-3581,3815,-1318⟩) (.leaf ⟨4292,159,-3576,3681,-1306⟩)) (.branch (.leaf ⟨4297,205,-3570,3631,-1294⟩) (.leaf ⟨4301,306,-3558,3496,-1285⟩) (.leaf ⟨4296,259,-3568,3545,-1294⟩) (.leaf ⟨4299,361,-3556,3413,-1286⟩)) (.branch (.leaf ⟨4287,112,-3578,3732,-1318⟩) (.leaf ⟨4291,213,-3573,3596,-1306⟩) (.leaf ⟨4286,166,-3574,3648,-1320⟩) (.leaf ⟨4289,268,-3569,3514,-1309⟩)) (.branch (.leaf ⟨4294,315,-3564,3463,-1297⟩) (.leaf ⟨4298,418,-3553,3324,-1288⟩) (.leaf ⟨4293,372,-3561,3375,-1299⟩) (.leaf ⟨4296,477,-3549,3239,-1292⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011022 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4271,-176,-3558,4102,-1380⟩) (.leaf ⟨4273,-79,-3566,3975,-1365⟩) (.leaf ⟨4269,-125,-3553,4028,-1382⟩) (.leaf ⟨4271,-27,-3561,3899,-1367⟩)) (.branch (.leaf ⟨4276,19,-3570,3843,-1350⟩) (.leaf ⟨4280,119,-3571,3706,-1336⟩) (.leaf ⟨4275,73,-3565,3761,-1352⟩) (.leaf ⟨4279,175,-3566,3621,-1338⟩)) (.branch (.leaf ⟨4266,-73,-3548,3956,-1385⟩) (.leaf ⟨4269,26,-3555,3821,-1370⟩) (.leaf ⟨4264,-20,-3542,3879,-1389⟩) (.leaf ⟨4268,82,-3550,3739,-1374⟩)) (.branch (.leaf ⟨4273,128,-3560,3681,-1356⟩) (.leaf ⟨4277,232,-3561,3540,-1343⟩) (.leaf ⟨4272,186,-3554,3596,-1360⟩) (.leaf ⟨4276,291,-3555,3453,-1348⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011023 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4284,221,-3570,3567,-1323⟩) (.leaf ⟨4288,325,-3565,3427,-1312⟩) (.leaf ⟨4283,278,-3565,3481,-1326⟩) (.leaf ⟨4286,384,-3560,3343,-1317⟩)) (.branch (.leaf ⟨4292,430,-3556,3286,-1303⟩) (.leaf ⟨4295,537,-3545,3148,-1296⟩) (.leaf ⟨4290,491,-3551,3200,-1308⟩) (.leaf ⟨4294,599,-3540,3056,-1301⟩)) (.branch (.leaf ⟨4281,337,-3559,3397,-1332⟩) (.leaf ⟨4285,445,-3554,3253,-1322⟩) (.leaf ⟨4280,399,-3554,3308,-1337⟩) (.leaf ⟨4284,508,-3549,3163,-1328⟩)) (.branch (.leaf ⟨4289,553,-3546,3109,-1314⟩) (.leaf ⟨4292,663,-3534,2968,-1308⟩) (.leaf ⟨4287,618,-3540,3021,-1321⟩) (.leaf ⟨4291,730,-3528,2874,-1315⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011030 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4304,407,-3543,3365,-1278⟩) (.leaf ⟨4307,510,-3523,0,0⟩) (.leaf ⟨4303,464,-3540,3275,-1279⟩) (.leaf ⟨4306,569,-3521,0,0⟩)) (.branch (.leaf ⟨4310,614,-3500,0,0⟩) (.leaf ⟨4314,719,-3473,0,0⟩) (.leaf ⟨4309,674,-3498,0,0⟩) (.leaf ⟨4312,780,-3471,0,0⟩)) (.branch (.leaf ⟨4301,523,-3537,3189,-1282⟩) (.leaf ⟨4305,629,-3518,3049,-1278⟩) (.leaf ⟨4300,583,-3534,3098,-1286⟩) (.leaf ⟨4303,691,-3514,2961,-1283⟩)) (.branch (.leaf ⟨4308,736,-3495,0,0⟩) (.leaf ⟨4311,843,-3468,0,0⟩) (.leaf ⟨4306,799,-3491,2823,-1282⟩) (.leaf ⟨4309,908,-3464,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011031 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4317,824,-3442,0,0⟩) (.leaf ⟨4319,930,-3407,0,0⟩) (.leaf ⟨4315,887,-3440,0,0⟩) (.leaf ⟨4318,995,-3404,0,0⟩)) (.branch (.leaf ⟨4322,1037,-3367,0,0⟩) (.leaf ⟨4325,1143,-3322,0,0⟩) (.leaf ⟨4321,1102,-3364,0,0⟩) (.leaf ⟨4323,1210,-3320,0,0⟩)) (.branch (.leaf ⟨4314,952,-3436,0,0⟩) (.leaf ⟨4317,1061,-3401,0,0⟩) (.leaf ⟨4312,1018,-3432,0,0⟩) (.leaf ⟨4315,1128,-3396,0,0⟩)) (.branch (.leaf ⟨4319,1170,-3361,0,0⟩) (.leaf ⟨4322,1279,-3316,0,0⟩) (.leaf ⟨4318,1238,-3356,0,0⟩) (.leaf ⟨4320,1349,-3311,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011032 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4298,645,-3529,3010,-1291⟩) (.leaf ⟨4302,754,-3510,2867,-1288⟩) (.leaf ⟨4297,709,-3524,2917,-1297⟩) (.leaf ⟨4300,819,-3504,2776,-1294⟩)) (.branch (.leaf ⟨4305,864,-3486,2728,-1287⟩) (.leaf ⟨4308,975,-3459,2588,-1288⟩) (.leaf ⟨4303,931,-3481,2636,-1294⟩) (.leaf ⟨4306,1043,-3453,2495,-1296⟩)) (.branch (.leaf ⟨4296,775,-3518,2822,-1303⟩) (.leaf ⟨4299,887,-3499,2681,-1301⟩) (.leaf ⟨4294,843,-3512,2731,-1311⟩) (.leaf ⟨4297,956,-3492,2589,-1310⟩)) (.branch (.leaf ⟨4302,1000,-3475,2539,-1301⟩) (.leaf ⟨4305,1113,-3447,2397,-1304⟩) (.leaf ⟨4300,1071,-3469,2446,-1311⟩) (.leaf ⟨4303,1186,-3440,2303,-1313⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011033 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4311,1086,-3427,0,0⟩) (.leaf ⟨4314,1197,-3391,0,0⟩) (.leaf ⟨4309,1155,-3421,2355,-1300⟩) (.leaf ⟨4312,1268,-3385,0,0⟩)) (.branch (.leaf ⟨4316,1309,-3351,0,0⟩) (.leaf ⟨4319,1420,-3305,0,0⟩) (.leaf ⟨4315,1381,-3344,0,0⟩) (.leaf ⟨4317,1494,-3299,0,0⟩)) (.branch (.leaf ⟨4308,1227,-3415,2255,-1308⟩) (.leaf ⟨4311,1341,-3378,2114,-1315⟩) (.leaf ⟨4306,1301,-3408,2161,-1318⟩) (.leaf ⟨4309,1416,-3371,2018,-1325⟩)) (.branch (.leaf ⟨4313,1455,-3337,0,0⟩) (.leaf ⟨4316,1569,-3291,0,0⟩) (.leaf ⟨4312,1532,-3329,1877,-1335⟩) (.leaf ⟨4314,1646,-3283,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011100 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4337,746,-3251,0,0⟩) (.leaf ⟨4339,842,-3198,0,0⟩) (.leaf ⟨4336,806,-3259,0,0⟩) (.leaf ⟨4338,903,-3206,0,0⟩)) (.branch (.leaf ⟨4342,938,-3140,0,0⟩) (.leaf ⟨4344,1034,-3078,0,0⟩) (.leaf ⟨4341,1001,-3148,0,0⟩) (.leaf ⟨4343,1098,-3086,0,0⟩)) (.branch (.leaf ⟨4335,866,-3265,0,0⟩) (.leaf ⟨4337,965,-3212,0,0⟩) (.leaf ⟨4334,928,-3270,0,0⟩) (.leaf ⟨4336,1028,-3217,0,0⟩)) (.branch (.leaf ⟨4339,1064,-3154,0,0⟩) (.leaf ⟨4342,1163,-3092,0,0⟩) (.leaf ⟨4338,1128,-3159,0,0⟩) (.leaf ⟨4340,1228,-3096,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011101 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4346,1130,-3011,0,0⟩) (.leaf ⟨4348,1226,-2939,0,0⟩) (.leaf ⟨4345,1195,-3018,0,0⟩) (.leaf ⟨4347,1292,-2947,0,0⟩)) (.branch (.leaf ⟨4350,1320,-2863,0,0⟩) (.leaf ⟨4351,1415,-2782,0,0⟩) (.leaf ⟨4348,1388,-2870,0,0⟩) (.leaf ⟨4350,1483,-2788,0,0⟩)) (.branch (.leaf ⟨4344,1261,-3024,0,0⟩) (.leaf ⟨4346,1359,-2952,0,0⟩) (.leaf ⟨4342,1327,-3029,0,0⟩) (.leaf ⟨4344,1426,-2956,0,0⟩)) (.branch (.leaf ⟨4347,1456,-2875,0,0⟩) (.leaf ⟨4349,1552,-2793,0,0⟩) (.leaf ⟨4346,1524,-2879,0,0⟩) (.leaf ⟨4348,1622,-2796,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011102 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4332,990,-3273,0,0⟩) (.leaf ⟨4335,1092,-3220,0,0⟩) (.leaf ⟨4331,1053,-3275,0,0⟩) (.leaf ⟨4333,1156,-3222,0,0⟩)) (.branch (.leaf ⟨4337,1193,-3162,0,0⟩) (.leaf ⟨4339,1294,-3099,0,0⟩) (.leaf ⟨4336,1259,-3164,0,0⟩) (.leaf ⟨4338,1361,-3101,0,0⟩)) (.branch (.leaf ⟨4330,1118,-3276,0,0⟩) (.leaf ⟨4332,1222,-3222,0,0⟩) (.leaf ⟨4329,1183,-3275,0,0⟩) (.leaf ⟨4331,1289,-3221,0,0⟩)) (.branch (.leaf ⟨4334,1326,-3164,0,0⟩) (.leaf ⟨4337,1429,-3101,0,0⟩) (.leaf ⟨4333,1394,-3163,0,0⟩) (.leaf ⟨4335,1498,-3100,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011103 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4341,1395,-3031,0,0⟩) (.leaf ⟨4343,1495,-2959,0,0⟩) (.leaf ⟨4340,1463,-3033,0,0⟩) (.leaf ⟨4342,1564,-2960,0,0⟩)) (.branch (.leaf ⟨4345,1594,-2881,0,0⟩) (.leaf ⟨4347,1692,-2798,0,0⟩) (.leaf ⟨4344,1664,-2882,0,0⟩) (.leaf ⟨4345,1764,-2799,0,0⟩)) (.branch (.leaf ⟨4339,1532,-3033,0,0⟩) (.leaf ⟨4341,1634,-2959,0,0⟩) (.leaf ⟨4337,1602,-3031,0,0⟩) (.leaf ⟨4339,1705,-2958,0,0⟩)) (.branch (.leaf ⟨4342,1735,-2881,0,0⟩) (.leaf ⟨4344,1836,-2798,0,0⟩) (.leaf ⟨4341,1807,-2879,0,0⟩) (.leaf ⟨4343,1908,-2795,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011110 : BoxCovered ⟨⟨-2176,-2112⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4353,1508,-2696,0,0⟩) (.leaf ⟨4354,1601,-2605,0,0⟩) (.leaf ⟨4352,1578,-2702,0,0⟩) (.leaf ⟨4353,1671,-2610,0,0⟩)) (.branch (.leaf ⟨4356,1692,-2509,0,0⟩) (.leaf ⟨4357,1783,-2408,0,0⟩) (.leaf ⟨4355,1764,-2514,0,0⟩) (.leaf ⟨4356,1855,-2412,0,0⟩)) (.branch (.leaf ⟨4351,1648,-2706,0,0⟩) (.leaf ⟨4352,1742,-2614,0,0⟩) (.leaf ⟨4349,1718,-2709,0,0⟩) (.leaf ⟨4351,1814,-2617,0,0⟩)) (.branch (.leaf ⟨4353,1835,-2517,0,0⟩) (.leaf ⟨4355,1927,-2415,0,0⟩) (.leaf ⟨4352,1908,-2519,0,0⟩) (.leaf ⟨4353,2001,-2416,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011111 : BoxCovered ⟨⟨-2112,-2048⟩,⟨2048,2080⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4358,1872,-2303,0,0⟩) (.leaf ⟨4359,1960,-2192,0,0⟩) (.leaf ⟨4357,1945,-2306,0,0⟩) (.leaf ⟨4358,2034,-2195,0,0⟩)) (.branch (.leaf ⟨4360,2047,-2077,0,0⟩) (.leaf ⟨4361,2132,-1957,0,0⟩) (.leaf ⟨4359,2121,-2079,0,0⟩) (.leaf ⟨4359,2207,-1958,0,0⟩)) (.branch (.leaf ⟨4356,2018,-2308,0,0⟩) (.leaf ⟨4357,2107,-2196,0,0⟩) (.leaf ⟨4354,2092,-2309,0,0⟩) (.leaf ⟨4355,2182,-2196,0,0⟩)) (.branch (.leaf ⟨4358,2195,-2079,0,0⟩) (.leaf ⟨4358,2281,-1957,0,0⟩) (.leaf ⟨4356,2270,-2078,0,0⟩) (.leaf ⟨4357,2356,-1955,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011112 : BoxCovered ⟨⟨-2176,-2112⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4348,1790,-2710,0,0⟩) (.leaf ⟨4350,1886,-2617,0,0⟩) (.leaf ⟨4347,1862,-2710,0,0⟩) (.leaf ⟨4348,1959,-2617,0,0⟩)) (.branch (.leaf ⟨4351,1981,-2519,0,0⟩) (.leaf ⟨4352,2074,-2416,0,0⟩) (.leaf ⟨4350,2054,-2518,0,0⟩) (.leaf ⟨4351,2148,-2414,0,0⟩)) (.branch (.leaf ⟨4346,1935,-2709,0,0⟩) (.leaf ⟨4347,2032,-2615,0,0⟩) (.leaf ⟨4344,2008,-2706,0,0⟩) (.leaf ⟨4346,2107,-2612,0,0⟩)) (.branch (.leaf ⟨4348,2128,-2516,0,0⟩) (.leaf ⟨4349,2223,-2411,0,0⟩) (.leaf ⟨4347,2203,-2512,0,0⟩) (.leaf ⟨4348,2298,-2407,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011113 : BoxCovered ⟨⟨-2112,-2048⟩,⟨2080,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4353,2166,-2308,0,0⟩) (.leaf ⟨4354,2256,-2194,0,0⟩) (.leaf ⟨4352,2241,-2305,0,0⟩) (.leaf ⟨4353,2331,-2191,0,0⟩)) (.branch (.leaf ⟨4355,2345,-2076,0,0⟩) (.leaf ⟨4356,2431,-1952,0,0⟩) (.leaf ⟨4354,2420,-2072,0,0⟩) (.leaf ⟨4354,2507,-1947,0,0⟩)) (.branch (.leaf ⟨4351,2316,-2302,0,0⟩) (.leaf ⟨4351,2407,-2187,0,0⟩) (.leaf ⟨4349,2391,-2297,0,0⟩) (.leaf ⟨4350,2483,-2181,0,0⟩)) (.branch (.leaf ⟨4352,2496,-2067,0,0⟩) (.leaf ⟨4353,2583,-1941,0,0⟩) (.leaf ⟨4351,2572,-2060,0,0⟩) (.leaf ⟨4352,2659,-1934,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011120 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4327,1250,-3273,0,0⟩) (.leaf ⟨4330,1357,-3219,0,0⟩) (.leaf ⟨4326,1318,-3270,0,0⟩) (.leaf ⟨4328,1426,-3216,0,0⟩)) (.branch (.leaf ⟨4332,1463,-3161,0,0⟩) (.leaf ⟨4334,1568,-3097,0,0⟩) (.leaf ⟨4330,1533,-3157,0,0⟩) (.leaf ⟨4332,1640,-3093,0,0⟩)) (.branch (.leaf ⟨4324,1388,-3266,0,0⟩) (.leaf ⟨4327,1497,-3212,0,0⟩) (.leaf ⟨4323,1459,-3261,0,0⟩) (.leaf ⟨4325,1569,-3207,0,0⟩)) (.branch (.leaf ⟨4329,1605,-3153,0,0⟩) (.leaf ⟨4331,1713,-3089,0,0⟩) (.leaf ⟨4327,1678,-3147,0,0⟩) (.leaf ⟨4330,1787,-3083,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011121 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4336,1673,-3028,0,0⟩) (.leaf ⟨4338,1777,-2955,0,0⟩) (.leaf ⟨4334,1746,-3024,0,0⟩) (.leaf ⟨4336,1851,-2950,0,0⟩)) (.branch (.leaf ⟨4340,1880,-2875,0,0⟩) (.leaf ⟨4341,1982,-2791,0,0⟩) (.leaf ⟨4338,1955,-2871,0,0⟩) (.leaf ⟨4340,2057,-2786,0,0⟩)) (.branch (.leaf ⟨4333,1819,-3019,0,0⟩) (.leaf ⟨4335,1925,-2945,0,0⟩) (.leaf ⟨4332,1894,-3013,0,0⟩) (.leaf ⟨4333,2001,-2938,0,0⟩)) (.branch (.leaf ⟨4337,2030,-2865,0,0⟩) (.leaf ⟨4338,2133,-2780,0,0⟩) (.leaf ⟨4335,2106,-2858,0,0⟩) (.leaf ⟨4337,2210,-2772,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011122 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4321,1532,-3255,0,0⟩) (.leaf ⟨4324,1643,-3200,0,0⟩) (.leaf ⟨4320,1606,-3248,0,0⟩) (.leaf ⟨4322,1718,-3193,0,0⟩)) (.branch (.leaf ⟨4326,1753,-3140,0,0⟩) (.leaf ⟨4328,1862,-3075,0,0⟩) (.leaf ⟨4324,1829,-3133,0,0⟩) (.leaf ⟨4326,1940,-3067,0,0⟩)) (.branch (.leaf ⟨4318,1683,-3241,0,0⟩) (.leaf ⟨4321,1795,-3185,0,0⟩) (.leaf ⟨4317,1761,-3232,0,0⟩) (.leaf ⟨4319,1874,-3176,0,0⟩)) (.branch (.leaf ⟨4323,1907,-3124,0,0⟩) (.leaf ⟨4325,2018,-3058,0,0⟩) (.leaf ⟨4321,1987,-3115,0,0⟩) (.leaf ⟨4323,2099,-3048,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011123 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4330,1971,-3005,0,0⟩) (.leaf ⟨4332,2078,-2930,0,0⟩) (.leaf ⟨4328,2049,-2997,0,0⟩) (.leaf ⟨4330,2156,-2921,0,0⟩)) (.branch (.leaf ⟨4334,2184,-2849,0,0⟩) (.leaf ⟨4335,2288,-2763,0,0⟩) (.leaf ⟨4332,2263,-2840,0,0⟩) (.leaf ⟨4334,2367,-2753,0,0⟩)) (.branch (.leaf ⟨4327,2128,-2987,0,0⟩) (.leaf ⟨4329,2236,-2911,0,0⟩) (.leaf ⟨4325,2209,-2977,0,0⟩) (.leaf ⟨4327,2317,-2900,0,0⟩)) (.branch (.leaf ⟨4330,2343,-2829,0,0⟩) (.leaf ⟨4332,2448,-2742,0,0⟩) (.leaf ⟨4329,2424,-2818,0,0⟩) (.leaf ⟨4330,2529,-2730,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011130 : BoxCovered ⟨⟨-2176,-2112⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4343,2083,-2702,0,0⟩) (.leaf ⟨4344,2182,-2607,0,0⟩) (.leaf ⟨4341,2158,-2696,0,0⟩) (.leaf ⟨4343,2258,-2601,0,0⟩)) (.branch (.leaf ⟨4345,2279,-2507,0,0⟩) (.leaf ⟨4347,2374,-2401,0,0⟩) (.leaf ⟨4344,2355,-2500,0,0⟩) (.leaf ⟨4345,2451,-2394,0,0⟩)) (.branch (.leaf ⟨4340,2235,-2689,0,0⟩) (.leaf ⟨4341,2334,-2593,0,0⟩) (.leaf ⟨4338,2312,-2681,0,0⟩) (.leaf ⟨4340,2412,-2585,0,0⟩)) (.branch (.leaf ⟨4342,2432,-2492,0,0⟩) (.leaf ⟨4344,2528,-2385,0,0⟩) (.leaf ⟨4341,2510,-2483,0,0⟩) (.leaf ⟨4342,2606,-2376,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011131 : BoxCovered ⟨⟨-2112,-2048⟩,⟨2112,2144⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4348,2468,-2290,0,0⟩) (.leaf ⟨4349,2559,-2174,0,0⟩) (.leaf ⟨4346,2545,-2282,0,0⟩) (.leaf ⟨4347,2636,-2165,0,0⟩)) (.branch (.leaf ⟨4350,2648,-2052,0,0⟩) (.leaf ⟨4350,2735,-1925,0,0⟩) (.leaf ⟨4348,2725,-2043,0,0⟩) (.leaf ⟨4349,2812,-1915,0,0⟩)) (.branch (.leaf ⟨4345,2622,-2273,0,0⟩) (.leaf ⟨4346,2713,-2156,0,0⟩) (.leaf ⟨4343,2700,-2263,0,0⟩) (.leaf ⟨4344,2791,-2145,0,0⟩)) (.branch (.leaf ⟨4347,2802,-2033,0,0⟩) (.leaf ⟨4347,2889,-1904,0,0⟩) (.leaf ⟨4345,2880,-2021,0,0⟩) (.leaf ⟨4346,2966,-1892,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011132 : BoxCovered ⟨⟨-2176,-2112⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4337,2390,-2672,0,0⟩) (.leaf ⟨4338,2491,-2575,0,0⟩) (.leaf ⟨4335,2470,-2661,0,0⟩) (.leaf ⟨4336,2570,-2564,0,0⟩)) (.branch (.leaf ⟨4339,2589,-2473,0,0⟩) (.leaf ⟨4341,2685,-2365,0,0⟩) (.leaf ⟨4338,2669,-2461,0,0⟩) (.leaf ⟨4339,2765,-2353,0,0⟩)) (.branch (.leaf ⟨4333,2550,-2650,0,0⟩) (.leaf ⟨4335,2651,-2552,0,0⟩) (.leaf ⟨4332,2632,-2637,0,0⟩) (.leaf ⟨4333,2732,-2539,0,0⟩)) (.branch (.leaf ⟨4336,2749,-2449,0,0⟩) (.leaf ⟨4337,2845,-2340,0,0⟩) (.leaf ⟨4334,2831,-2435,0,0⟩) (.leaf ⟨4335,2926,-2325,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011133 : BoxCovered ⟨⟨-2112,-2048⟩,⟨2144,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4342,2779,-2252,0,0⟩) (.leaf ⟨4343,2870,-2133,0,0⟩) (.leaf ⟨4340,2858,-2239,0,0⟩) (.leaf ⟨4341,2949,-2119,0,0⟩)) (.branch (.leaf ⟨4343,2958,-2008,0,0⟩) (.leaf ⟨4344,3044,-1879,0,0⟩) (.leaf ⟨4342,3037,-1995,0,0⟩) (.leaf ⟨4342,3122,-1864,0,0⟩)) (.branch (.leaf ⟨4338,2938,-2225,0,0⟩) (.leaf ⟨4339,3028,-2105,0,0⟩) (.leaf ⟨4336,3019,-2210,0,0⟩) (.leaf ⟨4337,3108,-2090,0,0⟩)) (.branch (.leaf ⟨4340,3116,-1980,0,0⟩) (.leaf ⟨4341,3200,-1849,0,0⟩) (.leaf ⟨4338,3195,-1964,0,0⟩) (.leaf ⟨4339,3278,-1832,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011200 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4262,36,-3537,3801,-1394⟩) (.leaf ⟨4266,140,-3544,3658,-1379⟩) (.leaf ⟨4261,94,-3531,3718,-1398⟩) (.leaf ⟨4265,199,-3538,3573,-1385⟩)) (.branch (.leaf ⟨4271,245,-3548,3510,-1365⟩) (.leaf ⟨4275,353,-3550,3365,-1354⟩) (.leaf ⟨4269,307,-3542,3427,-1372⟩) (.leaf ⟨4273,417,-3544,3279,-1361⟩)) (.branch (.leaf ⟨4259,154,-3525,3637,-1405⟩) (.leaf ⟨4264,262,-3532,3486,-1391⟩) (.leaf ⟨4258,217,-3519,3551,-1412⟩) (.leaf ⟨4262,327,-3526,3402,-1399⟩)) (.branch (.leaf ⟨4268,371,-3536,3338,-1379⟩) (.leaf ⟨4272,483,-3538,3189,-1369⟩) (.leaf ⟨4266,439,-3530,3252,-1388⟩) (.leaf ⟨4270,552,-3531,3101,-1378⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011201 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4278,462,-3548,3222,-1344⟩) (.leaf ⟨4282,573,-3543,3075,-1335⟩) (.leaf ⟨4277,528,-3542,3131,-1351⟩) (.leaf ⟨4281,640,-3537,2982,-1343⟩)) (.branch (.leaf ⟨4286,685,-3534,2927,-1328⟩) (.leaf ⟨4289,799,-3522,2784,-1323⟩) (.leaf ⟨4284,755,-3528,2838,-1337⟩) (.leaf ⟨4288,870,-3515,2688,-1332⟩)) (.branch (.leaf ⟨4275,596,-3536,3043,-1360⟩) (.leaf ⟨4279,711,-3530,2893,-1352⟩) (.leaf ⟨4274,667,-3529,2950,-1369⟩) (.leaf ⟨4278,784,-3524,2799,-1362⟩)) (.branch (.leaf ⟨4283,827,-3521,2743,-1346⟩) (.leaf ⟨4286,944,-3509,2597,-1342⟩) (.leaf ⟨4281,902,-3515,2651,-1357⟩) (.leaf ⟨4285,1020,-3502,2500,-1353⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011202 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4256,282,-3513,3468,-1420⟩) (.leaf ⟨4261,395,-3520,3313,-1407⟩) (.leaf ⟨4255,351,-3507,3379,-1428⟩) (.leaf ⟨4259,465,-3514,3227,-1417⟩)) (.branch (.leaf ⟨4265,509,-3524,3161,-1397⟩) (.leaf ⟨4269,624,-3525,3009,-1387⟩) (.leaf ⟨4263,582,-3519,3073,-1407⟩) (.leaf ⟨4267,700,-3520,2920,-1398⟩)) (.branch (.leaf ⟨4253,423,-3502,3294,-1438⟩) (.leaf ⟨4258,540,-3509,3135,-1427⟩) (.leaf ⟨4252,498,-3497,3203,-1448⟩) (.leaf ⟨4256,617,-3505,3047,-1438⟩)) (.branch (.leaf ⟨4262,658,-3513,2980,-1417⟩) (.leaf ⟨4266,778,-3514,2825,-1409⟩) (.leaf ⟨4260,738,-3509,2891,-1429⟩) (.leaf ⟨4264,860,-3509,2735,-1421⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011203 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4272,741,-3523,2861,-1380⟩) (.leaf ⟨4276,860,-3518,2708,-1373⟩) (.leaf ⟨4271,819,-3517,2766,-1390⟩) (.leaf ⟨4274,939,-3511,2617,-1385⟩)) (.branch (.leaf ⟨4280,980,-3508,2555,-1368⟩) (.leaf ⟨4283,1100,-3495,2407,-1365⟩) (.leaf ⟨4278,1061,-3502,2463,-1380⟩) (.leaf ⟨4281,1183,-3488,2315,-1378⟩)) (.branch (.leaf ⟨4269,900,-3512,2675,-1402⟩) (.leaf ⟨4273,1022,-3505,2521,-1397⟩) (.leaf ⟨4268,984,-3507,2579,-1415⟩) (.leaf ⟨4271,1108,-3500,2429,-1410⟩)) (.branch (.leaf ⟨4276,1145,-3495,2371,-1393⟩) (.leaf ⟨4280,1269,-3481,2218,-1391⟩) (.leaf ⟨4275,1233,-3489,2275,-1406⟩) (.leaf ⟨4278,1358,-3475,2126,-1405⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011210 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4293,913,-3506,2635,-1320⟩) (.leaf ⟨4296,1028,-3486,2491,-1319⟩) (.leaf ⟨4291,986,-3499,2543,-1330⟩) (.leaf ⟨4294,1103,-3479,2398,-1329⟩)) (.branch (.leaf ⟨4299,1144,-3462,2348,-1320⟩) (.leaf ⟨4302,1261,-3433,2204,-1323⟩) (.leaf ⟨4297,1220,-3454,2254,-1331⟩) (.leaf ⟨4300,1338,-3425,2109,-1334⟩)) (.branch (.leaf ⟨4289,1061,-3492,2451,-1341⟩) (.leaf ⟨4293,1180,-3471,2300,-1340⟩) (.leaf ⟨4288,1140,-3485,2353,-1351⟩) (.leaf ⟨4291,1260,-3464,2207,-1352⟩)) (.branch (.leaf ⟨4296,1299,-3446,2155,-1341⟩) (.leaf ⟨4299,1418,-3417,2010,-1345⟩) (.leaf ⟨4294,1380,-3438,2061,-1354⟩) (.leaf ⟨4297,1500,-3409,1916,-1358⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011211 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4305,1377,-3400,2061,-1328⟩) (.leaf ⟨4308,1494,-3363,1918,-1335⟩) (.leaf ⟨4303,1456,-3392,1966,-1340⟩) (.leaf ⟨4306,1573,-3354,1822,-1348⟩)) (.branch (.leaf ⟨4310,1610,-3321,1780,-1346⟩) (.leaf ⟨4313,1726,-3274,1639,-1358⟩) (.leaf ⟨4309,1691,-3312,1680,-1358⟩) (.leaf ⟨4311,1807,-3265,1543,-1371⟩)) (.branch (.leaf ⟨4302,1537,-3384,1866,-1351⟩) (.leaf ⟨4304,1655,-3345,1727,-1361⟩) (.leaf ⟨4300,1620,-3375,1772,-1365⟩) (.leaf ⟨4303,1740,-3336,1628,-1373⟩)) (.branch (.leaf ⟨4307,1773,-3302,1585,-1371⟩) (.leaf ⟨4309,1891,-3255,1447,-1385⟩) (.leaf ⟨4305,1859,-3292,1490,-1385⟩) (.leaf ⟨4308,1977,-3244,1348,-1399⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011212 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4286,1221,-3478,2260,-1364⟩) (.leaf ⟨4289,1342,-3456,2113,-1365⟩) (.leaf ⟨4285,1305,-3470,2163,-1376⟩) (.leaf ⟨4288,1428,-3448,2016,-1378⟩)) (.branch (.leaf ⟨4293,1464,-3430,1963,-1367⟩) (.leaf ⟨4295,1585,-3400,1822,-1372⟩) (.leaf ⟨4291,1551,-3422,1870,-1381⟩) (.leaf ⟨4294,1673,-3391,1724,-1386⟩)) (.branch (.leaf ⟨4283,1393,-3463,2070,-1391⟩) (.leaf ⟨4286,1517,-3441,1923,-1392⟩) (.leaf ⟨4281,1484,-3456,1978,-1406⟩) (.leaf ⟨4285,1609,-3433,1827,-1407⟩)) (.branch (.leaf ⟨4289,1641,-3414,1777,-1396⟩) (.leaf ⟨4292,1764,-3383,1632,-1402⟩) (.leaf ⟨4287,1734,-3406,1686,-1412⟩) (.leaf ⟨4290,1858,-3374,1541,-1418⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011213 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4298,1706,-3366,1678,-1379⟩) (.leaf ⟨4301,1827,-3326,1534,-1388⟩) (.leaf ⟨4297,1795,-3356,1580,-1393⟩) (.leaf ⟨4299,1916,-3316,1442,-1404⟩)) (.branch (.leaf ⟨4303,1946,-3282,1396,-1400⟩) (.leaf ⟨4306,2065,-3233,1255,-1414⟩) (.leaf ⟨4302,2037,-3272,1300,-1416⟩) (.leaf ⟨4304,2156,-3222,1164,-1430⟩)) (.branch (.leaf ⟨4295,1887,-3347,1489,-1410⟩) (.leaf ⟨4297,2009,-3306,1351,-1420⟩) (.leaf ⟨4293,1981,-3337,1398,-1426⟩) (.leaf ⟨4296,2104,-3296,1257,-1437⟩)) (.branch (.leaf ⟨4300,2130,-3261,1209,-1432⟩) (.leaf ⟨4302,2249,-3210,1074,-1448⟩) (.leaf ⟨4298,2225,-3250,1121,-1450⟩) (.leaf ⟨4300,2345,-3198,986,-1466⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011220 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4251,577,-3493,3111,-1459⟩) (.leaf ⟨4255,699,-3501,2954,-1450⟩) (.leaf ⟨4249,660,-3490,3022,-1471⟩) (.leaf ⟨4253,784,-3497,2864,-1462⟩)) (.branch (.leaf ⟨4259,822,-3505,2797,-1441⟩) (.leaf ⟨4262,946,-3505,2644,-1434⟩) (.leaf ⟨4257,910,-3501,2706,-1454⟩) (.leaf ⟨4261,1036,-3501,2549,-1448⟩)) (.branch (.leaf ⟨4248,747,-3488,2929,-1484⟩) (.leaf ⟨4252,874,-3495,2770,-1475⟩) (.leaf ⟨4246,839,-3487,2840,-1498⟩) (.leaf ⟨4250,968,-3494,2680,-1490⟩)) (.branch (.leaf ⟨4256,1002,-3498,2612,-1468⟩) (.leaf ⟨4259,1130,-3498,2459,-1462⟩) (.leaf ⟨4254,1098,-3497,2521,-1483⟩) (.leaf ⟨4258,1228,-3496,2364,-1477⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011221 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4266,1072,-3502,2488,-1428⟩) (.leaf ⟨4270,1198,-3495,2333,-1424⟩) (.leaf ⟨4265,1164,-3498,2393,-1442⟩) (.leaf ⟨4268,1292,-3490,2242,-1439⟩)) (.branch (.leaf ⟨4273,1324,-3484,2183,-1421⟩) (.leaf ⟨4277,1451,-3469,2030,-1420⟩) (.leaf ⟨4272,1420,-3479,2088,-1436⟩) (.leaf ⟨4275,1548,-3463,1940,-1436⟩)) (.branch (.leaf ⟨4263,1260,-3494,2302,-1457⟩) (.leaf ⟨4267,1389,-3487,2147,-1454⟩) (.leaf ⟨4261,1359,-3492,2212,-1473⟩) (.leaf ⟨4265,1491,-3483,2058,-1470⟩)) (.branch (.leaf ⟨4270,1519,-3474,1998,-1452⟩) (.leaf ⟨4273,1648,-3458,1850,-1453⟩) (.leaf ⟨4268,1621,-3471,1909,-1469⟩) (.leaf ⟨4271,1752,-3454,1763,-1470⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011222 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4245,935,-3487,2746,-1512⟩) (.leaf ⟨4249,1066,-3493,2586,-1504⟩) (.leaf ⟨4243,1035,-3488,2656,-1527⟩) (.leaf ⟨4247,1169,-3494,2496,-1520⟩)) (.branch (.leaf ⟨4253,1198,-3496,2427,-1498⟩) (.leaf ⟨4256,1331,-3495,2275,-1493⟩) (.leaf ⟨4251,1303,-3497,2338,-1514⟩) (.leaf ⟨4255,1437,-3495,2182,-1510⟩)) (.branch (.leaf ⟨4242,1140,-3491,2563,-1542⟩) (.leaf ⟨4246,1276,-3496,2403,-1536⟩) (.leaf ⟨4240,1250,-3495,2474,-1559⟩) (.leaf ⟨4244,1388,-3500,2316,-1553⟩)) (.branch (.leaf ⟨4249,1412,-3498,2250,-1531⟩) (.leaf ⟨4253,1548,-3496,2095,-1527⟩) (.leaf ⟨4248,1525,-3501,2159,-1549⟩) (.leaf ⟨4251,1662,-3498,2009,-1546⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011223 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4260,1463,-3490,2119,-1489⟩) (.leaf ⟨4263,1596,-3481,1970,-1488⟩) (.leaf ⟨4258,1571,-3490,2032,-1507⟩) (.leaf ⟨4262,1705,-3480,1879,-1505⟩)) (.branch (.leaf ⟨4267,1728,-3468,1818,-1487⟩) (.leaf ⟨4270,1859,-3450,1673,-1488⟩) (.leaf ⟨4265,1838,-3465,1733,-1506⟩) (.leaf ⟨4268,1970,-3447,1589,-1508⟩)) (.branch (.leaf ⟨4257,1683,-3490,1941,-1525⟩) (.leaf ⟨4260,1818,-3479,1795,-1524⟩) (.leaf ⟨4255,1799,-3491,1858,-1544⟩) (.leaf ⟨4258,1934,-3479,1713,-1544⟩)) (.branch (.leaf ⟨4263,1952,-3464,1650,-1525⟩) (.leaf ⟨4266,2084,-3444,1508,-1528⟩) (.leaf ⟨4261,2069,-3463,1570,-1545⟩) (.leaf ⟨4264,2201,-3442,1430,-1549⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011230 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4280,1578,-3450,1882,-1421⟩) (.leaf ⟨4283,1704,-3426,1736,-1423⟩) (.leaf ⟨4278,1676,-3443,1793,-1437⟩) (.leaf ⟨4281,1803,-3419,1647,-1441⟩)) (.branch (.leaf ⟨4286,1830,-3398,1591,-1428⟩) (.leaf ⟨4288,1955,-3365,1452,-1435⟩) (.leaf ⟨4284,1929,-3390,1503,-1446⟩) (.leaf ⟨4287,2055,-3357,1361,-1453⟩)) (.branch (.leaf ⟨4276,1777,-3438,1704,-1455⟩) (.leaf ⟨4279,1905,-3412,1560,-1458⟩) (.leaf ⟨4275,1881,-3432,1613,-1472⟩) (.leaf ⟨4277,2010,-3406,1474,-1477⟩)) (.branch (.leaf ⟨4282,2032,-3383,1417,-1464⟩) (.leaf ⟨4285,2158,-3348,1276,-1472⟩) (.leaf ⟨4280,2138,-3375,1333,-1484⟩) (.leaf ⟨4283,2264,-3340,1193,-1492⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011231 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4291,2079,-3328,1310,-1444⟩) (.leaf ⟨4294,2202,-3285,1170,-1455⟩) (.leaf ⟨4289,2179,-3318,1224,-1463⟩) (.leaf ⟨4292,2302,-3275,1085,-1474⟩)) (.branch (.leaf ⟨4296,2323,-3238,1035,-1469⟩) (.leaf ⟨4298,2442,-3186,901,-1485⟩) (.leaf ⟨4294,2423,-3227,951,-1489⟩) (.leaf ⟨4296,2543,-3174,819,-1505⟩)) (.branch (.leaf ⟨4287,2282,-3309,1140,-1482⟩) (.leaf ⟨4290,2405,-3265,1002,-1494⟩) (.leaf ⟨4285,2388,-3300,1059,-1503⟩) (.leaf ⟨4288,2511,-3254,923,-1515⟩)) (.branch (.leaf ⟨4292,2526,-3216,870,-1509⟩) (.leaf ⟨4294,2645,-3162,740,-1526⟩) (.leaf ⟨4290,2632,-3204,793,-1531⟩) (.leaf ⟨4292,2750,-3149,664,-1548⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011232 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4273,1990,-3427,1529,-1491⟩) (.leaf ⟨4276,2119,-3400,1387,-1496⟩) (.leaf ⟨4271,2101,-3423,1447,-1511⟩) (.leaf ⟨4274,2230,-3395,1307,-1517⟩)) (.branch (.leaf ⟨4278,2246,-3369,1252,-1504⟩) (.leaf ⟨4281,2373,-3332,1114,-1513⟩) (.leaf ⟨4276,2358,-3362,1173,-1525⟩) (.leaf ⟨4279,2484,-3325,1037,-1534⟩)) (.branch (.leaf ⟨4269,2215,-3419,1368,-1532⟩) (.leaf ⟨4272,2345,-3390,1230,-1538⟩) (.leaf ⟨4267,2333,-3416,1292,-1554⟩) (.leaf ⟨4270,2462,-3386,1156,-1561⟩)) (.branch (.leaf ⟨4274,2472,-3356,1098,-1547⟩) (.leaf ⟨4277,2598,-3317,964,-1557⟩) (.leaf ⟨4272,2589,-3351,1026,-1570⟩) (.leaf ⟨4275,2714,-3310,895,-1581⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011233 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4283,2497,-3291,982,-1524⟩) (.leaf ⟨4286,2619,-3244,847,-1537⟩) (.leaf ⟨4281,2608,-3282,907,-1547⟩) (.leaf ⟨4284,2730,-3234,775,-1560⟩)) (.branch (.leaf ⟨4288,2739,-3193,719,-1553⟩) (.leaf ⟨4290,2857,-3137,591,-1571⟩) (.leaf ⟨4286,2849,-3182,648,-1577⟩) (.leaf ⟨4288,2966,-3125,523,-1595⟩)) (.branch (.leaf ⟨4279,2721,-3273,836,-1570⟩) (.leaf ⟨4282,2842,-3225,706,-1584⟩) (.leaf ⟨4277,2837,-3265,769,-1594⟩) (.leaf ⟨4279,2957,-3215,645,-1609⟩)) (.branch (.leaf ⟨4284,2961,-3171,582,-1601⟩) (.leaf ⟨4286,3077,-3112,459,-1620⟩) (.leaf ⟨4281,3074,-3160,522,-1627⟩) (.leaf ⟨4283,3189,-3100,402,-1646⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011300 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4315,1841,-3223,1503,-1374⟩) (.leaf ⟨4317,1955,-3166,1367,-1392⟩) (.leaf ⟨4313,1923,-3213,1406,-1387⟩) (.leaf ⟨4316,2038,-3156,1266,-1405⟩)) (.branch (.leaf ⟨4320,2069,-3104,1228,-1412⟩) (.leaf ⟨4322,2181,-3038,1094,-1436⟩) (.leaf ⟨4318,2152,-3093,1132,-1426⟩) (.leaf ⟨4320,2264,-3026,998,-1450⟩)) (.branch (.leaf ⟨4312,2008,-3202,1306,-1400⟩) (.leaf ⟨4314,2123,-3144,1171,-1419⟩) (.leaf ⟨4310,2094,-3191,1212,-1415⟩) (.leaf ⟨4312,2210,-3133,1077,-1434⟩)) (.branch (.leaf ⟨4316,2237,-3082,1037,-1441⟩) (.leaf ⟨4318,2350,-3014,903,-1465⟩) (.leaf ⟨4314,2324,-3069,943,-1456⟩) (.leaf ⟨4316,2437,-3001,810,-1481⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011301 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4323,2291,-2966,0,0⟩) (.leaf ⟨4325,2400,-2888,0,0⟩) (.leaf ⟨4322,2375,-2953,866,-1477⟩) (.leaf ⟨4323,2484,-2875,739,-1508⟩)) (.branch (.leaf ⟨4327,2507,-2806,0,0⟩) (.leaf ⟨4328,2612,-2717,0,0⟩) (.leaf ⟨4325,2591,-2792,608,-1540⟩) (.leaf ⟨4327,2696,-2704,479,-1576⟩)) (.branch (.leaf ⟨4320,2461,-2940,771,-1492⟩) (.leaf ⟨4322,2570,-2862,640,-1522⟩) (.leaf ⟨4318,2548,-2927,679,-1508⟩) (.leaf ⟨4320,2657,-2848,548,-1538⟩)) (.branch (.leaf ⟨4323,2677,-2778,515,-1556⟩) (.leaf ⟨4325,2781,-2689,386,-1591⟩) (.leaf ⟨4321,2764,-2763,423,-1572⟩) (.leaf ⟨4323,2868,-2673,295,-1608⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011302 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4308,2183,-3179,1119,-1431⟩) (.leaf ⟨4310,2299,-3120,985,-1451⟩) (.leaf ⟨4306,2274,-3167,1028,-1448⟩) (.leaf ⟨4308,2390,-3108,895,-1468⟩)) (.branch (.leaf ⟨4312,2414,-3056,851,-1473⟩) (.leaf ⟨4314,2526,-2987,719,-1498⟩) (.leaf ⟨4311,2505,-3043,757,-1489⟩) (.leaf ⟨4312,2617,-2973,630,-1515⟩)) (.branch (.leaf ⟨4304,2367,-3155,939,-1466⟩) (.leaf ⟨4307,2483,-3094,802,-1485⟩) (.leaf ⟨4303,2463,-3142,849,-1483⟩) (.leaf ⟨4305,2579,-3081,717,-1504⟩)) (.branch (.leaf ⟨4309,2598,-3029,670,-1508⟩) (.leaf ⟨4310,2710,-2958,544,-1534⟩) (.leaf ⟨4307,2693,-3014,586,-1527⟩) (.leaf ⟨4308,2805,-2943,461,-1554⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011303 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4316,2637,-2912,588,-1525⟩) (.leaf ⟨4318,2746,-2833,458,-1555⟩) (.leaf ⟨4314,2728,-2897,500,-1543⟩) (.leaf ⟨4316,2836,-2817,371,-1574⟩)) (.branch (.leaf ⟨4319,2852,-2747,334,-1590⟩) (.leaf ⟨4321,2956,-2657,207,-1626⟩) (.leaf ⟨4317,2942,-2731,248,-1608⟩) (.leaf ⟨4319,3045,-2640,121,-1644⟩)) (.branch (.leaf ⟨4312,2820,-2882,415,-1562⟩) (.leaf ⟨4314,2928,-2801,287,-1593⟩) (.leaf ⟨4310,2914,-2866,333,-1582⟩) (.leaf ⟨4312,3021,-2784,206,-1613⟩)) (.branch (.leaf ⟨4315,3033,-2714,165,-1627⟩) (.leaf ⟨4317,3135,-2622,39,-1664⟩) (.leaf ⟨4313,3125,-2696,85,-1648⟩) (.leaf ⟨4315,3226,-2604,-39,-1685⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011310 : BoxCovered ⟨⟨-2176,-2112⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4330,2715,-2624,0,0⟩) (.leaf ⟨4331,2815,-2525,0,0⟩) (.leaf ⟨4328,2799,-2609,356,-1616⟩) (.leaf ⟨4329,2899,-2510,234,-1659⟩)) (.branch (.leaf ⟨4333,2913,-2420,0,0⟩) (.leaf ⟨4334,3008,-2310,0,0⟩) (.leaf ⟨4331,2996,-2405,108,-1704⟩) (.leaf ⟨4332,3090,-2294,-11,-1753⟩)) (.branch (.leaf ⟨4326,2883,-2594,263,-1631⟩) (.leaf ⟨4328,2983,-2494,137,-1673⟩) (.leaf ⟨4324,2970,-2578,173,-1648⟩) (.leaf ⟨4326,3068,-2477,47,-1690⟩)) (.branch (.leaf ⟨4329,3080,-2388,16,-1720⟩) (.leaf ⟨4330,3173,-2277,-103,-1769⟩) (.leaf ⟨4327,3164,-2371,-73,-1736⟩) (.leaf ⟨4328,3257,-2259,-191,-1786⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011311 : BoxCovered ⟨⟨-2112,-2048⟩,⟨2176,2208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4335,3100,-2195,0,0⟩) (.leaf ⟨4336,3189,-2073,0,0⟩) (.leaf ⟨4333,3182,-2178,-129,-1806⟩) (.leaf ⟨4334,3270,-2056,-246,-1863⟩)) (.branch (.leaf ⟨4336,3275,-1947,0,0⟩) (.leaf ⟨4337,3357,-1815,0,0⟩) (.leaf ⟨4334,3355,-1929,0,0⟩) (.leaf ⟨4335,3436,-1796,0,0⟩)) (.branch (.leaf ⟨4331,3264,-2160,-220,-1822⟩) (.leaf ⟨4332,3351,-2038,-337,-1878⟩) (.leaf ⟨4329,3347,-2142,-308,-1839⟩) (.leaf ⟨4330,3433,-2019,-424,-1895⟩)) (.branch (.leaf ⟨4332,3435,-1910,-447,-1939⟩) (.leaf ⟨4333,3516,-1777,0,0⟩) (.leaf ⟨4330,3516,-1890,-534,-1956⟩) (.leaf ⟨4331,3595,-1757,-646,-2019⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011312 : BoxCovered ⟨⟨-2176,-2112⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4322,3057,-2561,85,-1666⟩) (.leaf ⟨4324,3155,-2459,-40,-1708⟩) (.leaf ⟨4320,3145,-2543,0,-1684⟩) (.leaf ⟨4322,3242,-2441,-123,-1727⟩)) (.branch (.leaf ⟨4325,3250,-2352,-159,-1754⟩) (.leaf ⟨4326,3342,-2240,-277,-1804⟩) (.leaf ⟨4323,3336,-2333,-242,-1773⟩) (.leaf ⟨4324,3427,-2220,-359,-1822⟩)) (.branch (.leaf ⟨4318,3234,-2525,-81,-1704⟩) (.leaf ⟨4320,3330,-2422,-203,-1747⟩) (.leaf ⟨4316,3324,-2506,-158,-1725⟩) (.leaf ⟨4317,3419,-2402,-276,-1768⟩)) (.branch (.leaf ⟨4321,3423,-2314,-321,-1793⟩) (.leaf ⟨4322,3513,-2200,-437,-1842⟩) (.leaf ⟨4319,3511,-2293,-396,-1814⟩) (.leaf ⟨4320,3599,-2179,-511,-1863⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011313 : BoxCovered ⟨⟨-2112,-2048⟩,⟨2208,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4327,3430,-2122,-393,-1856⟩) (.leaf ⟨4328,3516,-1999,-508,-1912⟩) (.leaf ⟨4325,3514,-2102,-474,-1875⟩) (.leaf ⟨4326,3598,-1978,-588,-1931⟩)) (.branch (.leaf ⟨4328,3597,-1870,-617,-1973⟩) (.leaf ⟨4329,3675,-1736,-729,-2036⟩) (.leaf ⟨4326,3678,-1849,-697,-1991⟩) (.leaf ⟨4327,3754,-1714,-808,-2054⟩)) (.branch (.leaf ⟨4323,3599,-2081,-551,-1895⟩) (.leaf ⟨4323,3681,-1957,-661,-1952⟩) (.leaf ⟨4320,3684,-2059,-620,-1917⟩) (.leaf ⟨4321,3765,-1935,-733,-1973⟩)) (.branch (.leaf ⟨4324,3760,-1827,-772,-2011⟩) (.leaf ⟨4325,3834,-1692,-883,-2074⟩) (.leaf ⟨4322,3841,-1804,-843,-2032⟩) (.leaf ⟨4322,3914,-1669,-949,-2095⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011320 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4301,2560,-3129,765,-1503⟩) (.leaf ⟨4303,2676,-3067,634,-1524⟩) (.leaf ⟨4299,2660,-3116,684,-1523⟩) (.leaf ⟨4301,2775,-3053,555,-1545⟩)) (.branch (.leaf ⟨4305,2790,-3000,505,-1547⟩) (.leaf ⟨4306,2901,-2927,381,-1574⟩) (.leaf ⟨4302,2888,-2985,431,-1570⟩) (.leaf ⟨4304,2999,-2911,304,-1596⟩)) (.branch (.leaf ⟨4296,2762,-3103,610,-1546⟩) (.leaf ⟨4298,2877,-3038,483,-1568⟩) (.leaf ⟨4294,2866,-3089,536,-1568⟩) (.leaf ⟨4296,2980,-3024,410,-1590⟩)) (.branch (.leaf ⟨4300,2989,-2969,356,-1592⟩) (.leaf ⟨4302,3098,-2895,231,-1619⟩) (.leaf ⟨4298,3091,-2954,286,-1615⟩) (.leaf ⟨4300,3199,-2878,163,-1642⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011321 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4308,3009,-2849,254,-1603⟩) (.leaf ⟨4310,3115,-2766,129,-1634⟩) (.leaf ⟨4306,3106,-2833,179,-1625⟩) (.leaf ⟨4308,3211,-2749,55,-1657⟩)) (.branch (.leaf ⟨4311,3219,-2678,9,-1669⟩) (.leaf ⟨4313,3319,-2585,-114,-1706⟩) (.leaf ⟨4309,3313,-2660,-64,-1692⟩) (.leaf ⟨4311,3412,-2565,-185,-1729⟩)) (.branch (.leaf ⟨4304,3205,-2815,108,-1648⟩) (.leaf ⟨4305,3309,-2731,-11,-1681⟩) (.leaf ⟨4302,3305,-2798,41,-1672⟩) (.leaf ⟨4303,3407,-2712,-76,-1705⟩)) (.branch (.leaf ⟨4307,3409,-2641,-131,-1716⟩) (.leaf ⟨4308,3507,-2545,-247,-1754⟩) (.leaf ⟨4305,3506,-2621,-195,-1740⟩) (.leaf ⟨4306,3602,-2525,-309,-1779⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011322 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4292,2972,-3076,466,-1592⟩) (.leaf ⟨4294,3085,-3009,342,-1614⟩) (.leaf ⟨4290,3080,-3062,400,-1616⟩) (.leaf ⟨4292,3192,-2995,278,-1639⟩)) (.branch (.leaf ⟨4296,3195,-2938,219,-1640⟩) (.leaf ⟨4298,3302,-2861,98,-1667⟩) (.leaf ⟨4294,3300,-2922,157,-1665⟩) (.leaf ⟨4295,3406,-2844,41,-1694⟩)) (.branch (.leaf ⟨4288,3190,-3049,337,-1641⟩) (.leaf ⟨4289,3300,-2980,221,-1666⟩) (.leaf ⟨4285,3301,-3035,282,-1668⟩) (.leaf ⟨4287,3409,-2965,165,-1693⟩)) (.branch (.leaf ⟨4291,3407,-2906,102,-1692⟩) (.leaf ⟨4293,3511,-2827,-15,-1720⟩) (.leaf ⟨4289,3515,-2890,49,-1719⟩) (.leaf ⟨4291,3617,-2810,-66,-1748⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011323 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4299,3406,-2780,-18,-1698⟩) (.leaf ⟨4301,3507,-2693,-137,-1731⟩) (.leaf ⟨4297,3508,-2762,-77,-1724⟩) (.leaf ⟨4298,3607,-2674,-190,-1758⟩)) (.branch (.leaf ⟨4302,3604,-2601,-251,-1767⟩) (.leaf ⟨4304,3698,-2504,-366,-1805⟩) (.leaf ⟨4300,3703,-2581,-305,-1793⟩) (.leaf ⟨4301,3795,-2483,-416,-1832⟩)) (.branch (.leaf ⟨4295,3611,-2744,-130,-1751⟩) (.leaf ⟨4296,3709,-2655,-242,-1785⟩) (.leaf ⟨4292,3716,-2725,-176,-1780⟩) (.leaf ⟨4294,3811,-2635,-289,-1814⟩)) (.branch (.leaf ⟨4297,3803,-2561,-352,-1822⟩) (.leaf ⟨4299,3893,-2462,-464,-1860⟩) (.leaf ⟨4295,3903,-2540,-397,-1850⟩) (.leaf ⟨4296,3991,-2441,-504,-1890⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011330 : BoxCovered ⟨⟨-2176,-2112⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4314,3416,-2486,-232,-1747⟩) (.leaf ⟨4315,3509,-2382,-348,-1790⟩) (.leaf ⟨4312,3508,-2466,-301,-1770⟩) (.leaf ⟨4313,3600,-2361,-416,-1814⟩)) (.branch (.leaf ⟨4316,3600,-2272,-463,-1837⟩) (.leaf ⟨4317,3686,-2157,-577,-1887⟩) (.leaf ⟨4314,3689,-2251,-529,-1860⟩) (.leaf ⟨4315,3774,-2135,-642,-1910⟩)) (.branch (.leaf ⟨4310,3601,-2445,-366,-1794⟩) (.leaf ⟨4311,3691,-2339,-479,-1838⟩) (.leaf ⟨4307,3694,-2424,-423,-1820⟩) (.leaf ⟨4308,3783,-2318,-534,-1864⟩)) (.branch (.leaf ⟨4312,3778,-2229,-591,-1884⟩) (.leaf ⟨4313,3861,-2112,-702,-1934⟩) (.leaf ⟨4309,3868,-2206,-645,-1911⟩) (.leaf ⟨4310,3950,-2089,-755,-1960⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011331 : BoxCovered ⟨⟨-2112,-2048⟩,⟨2240,2272⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4318,3769,-2037,-689,-1939⟩) (.leaf ⟨4319,3848,-1912,-800,-1995⟩) (.leaf ⟨4316,3855,-2015,-753,-1962⟩) (.leaf ⟨4317,3932,-1889,-863,-2018⟩)) (.branch (.leaf ⟨4320,3923,-1781,-910,-2054⟩) (.leaf ⟨4320,3994,-1645,-1014,-2117⟩) (.leaf ⟨4317,4005,-1757,-968,-2078⟩) (.leaf ⟨4318,4074,-1621,-1075,-2140⟩)) (.branch (.leaf ⟨4314,3941,-1991,-812,-1987⟩) (.leaf ⟨4314,4016,-1865,-917,-2043⟩) (.leaf ⟨4311,4027,-1967,-863,-2013⟩) (.leaf ⟨4312,4100,-1840,-970,-2069⟩)) (.branch (.leaf ⟨4315,4087,-1733,-1024,-2102⟩) (.leaf ⟨4315,4154,-1596,-1127,-2164⟩) (.leaf ⟨4312,4169,-1708,-1073,-2128⟩) (.leaf ⟨4313,4234,-1571,-1177,-2190⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011332 : BoxCovered ⟨⟨-2176,-2112⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4305,3789,-2402,-478,-1846⟩) (.leaf ⟨4306,3876,-2295,-588,-1890⟩) (.leaf ⟨4302,3884,-2381,-526,-1874⟩) (.leaf ⟨4303,3969,-2273,-634,-1918⟩)) (.branch (.leaf ⟨4307,3959,-2183,-697,-1937⟩) (.leaf ⟨4308,4038,-2066,-805,-1987⟩) (.leaf ⟨4304,4050,-2160,-742,-1965⟩) (.leaf ⟨4305,4127,-2042,-848,-2015⟩)) (.branch (.leaf ⟨4300,3979,-2358,-572,-1902⟩) (.leaf ⟨4301,4062,-2250,-678,-1947⟩) (.leaf ⟨4297,4075,-2336,-610,-1932⟩) (.leaf ⟨4298,4156,-2226,-715,-1976⟩)) (.branch (.leaf ⟨4302,4141,-2136,-784,-1994⟩) (.leaf ⟨4303,4216,-2017,-888,-2044⟩) (.leaf ⟨4299,4232,-2112,-819,-2024⟩) (.leaf ⟨4300,4305,-1993,-922,-2074⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011333 : BoxCovered ⟨⟨-2112,-2048⟩,⟨2272,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4309,4113,-1943,-912,-2039⟩) (.leaf ⟨4309,4184,-1816,-1015,-2096⟩) (.leaf ⟨4306,4200,-1919,-953,-2068⟩) (.leaf ⟨4307,4269,-1791,-1057,-2123⟩)) (.leaf ⟨4334,4323,-1602,-1254,-2183⟩) (.branch (.leaf ⟨4303,4286,-1894,-989,-2097⟩) (.leaf ⟨4304,4353,-1765,-1092,-2152⟩) (.leaf ⟨4301,4373,-1868,-1023,-2126⟩) (.leaf ⟨4301,4437,-1739,-1122,-2182⟩)) (.leaf ⟨4329,4485,-1550,-1311,-2243⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012000 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4096,-1368,-2379,6523,-1943⟩) (.leaf ⟨4101,-1356,-2421,6463,-1927⟩) (.leaf ⟨4093,-1347,-2373,6502,-1930⟩) (.leaf ⟨4099,-1335,-2414,6440,-1915⟩)) (.branch (.leaf ⟨4106,-1343,-2463,6399,-1911⟩) (.leaf ⟨4111,-1330,-2505,6330,-1896⟩) (.leaf ⟨4104,-1322,-2456,6374,-1900⟩) (.leaf ⟨4109,-1309,-2498,6304,-1886⟩)) (.branch (.leaf ⟨4091,-1327,-2367,6479,-1918⟩) (.leaf ⟨4096,-1315,-2408,6418,-1904⟩) (.leaf ⟨4089,-1306,-2361,6457,-1906⟩) (.leaf ⟨4094,-1294,-2402,6395,-1894⟩)) (.branch (.leaf ⟨4101,-1302,-2450,6351,-1890⟩) (.leaf ⟨4106,-1275,-2491,6280,-1877⟩) (.leaf ⟨4099,-1281,-2443,6327,-1881⟩) (.leaf ⟨4104,-1267,-2484,6255,-1869⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012001 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4116,-1317,-2547,6256,-1881⟩) (.leaf ⟨4121,-1302,-2590,6178,-1866⟩) (.leaf ⟨4114,-1295,-2540,6229,-1872⟩) (.leaf ⟨4119,-1281,-2583,6149,-1859⟩)) (.branch (.leaf ⟨4126,-1248,-2631,6094,-1852⟩) (.leaf ⟨4131,-1212,-2672,6006,-1838⟩) (.leaf ⟨4124,-1266,-2625,6064,-1846⟩) (.leaf ⟨4129,-1250,-2668,5974,-1833⟩)) (.branch (.leaf ⟨4112,-1274,-2533,6203,-1865⟩) (.leaf ⟨4117,-1260,-2575,6121,-1853⟩) (.leaf ⟨4109,-1253,-2526,6178,-1858⟩) (.leaf ⟨4114,-1196,-2568,6095,-1847⟩)) (.branch (.leaf ⟨4122,-1244,-2617,6034,-1841⟩) (.leaf ⟨4126,-1150,-2658,5944,-1829⟩) (.leaf ⟨4119,-1160,-2610,6006,-1836⟩) (.leaf ⟨4124,-1117,-2651,5912,-1826⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012002 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4086,-1286,-2355,6436,-1895⟩) (.leaf ⟨4092,-1274,-2396,6372,-1884⟩) (.leaf ⟨4084,-1266,-2349,6415,-1885⟩) (.leaf ⟨4089,-1253,-2389,6350,-1875⟩)) (.branch (.leaf ⟨4097,-1261,-2436,6303,-1873⟩) (.leaf ⟨4102,-1247,-2477,6230,-1862⟩) (.leaf ⟨4094,-1240,-2430,6281,-1864⟩) (.leaf ⟨4099,-1226,-2470,6206,-1855⟩)) (.branch (.leaf ⟨4082,-1246,-2343,6394,-1876⟩) (.leaf ⟨4087,-1233,-2383,6328,-1866⟩) (.leaf ⟨4079,-1226,-2336,6373,-1867⟩) (.leaf ⟨4084,-1213,-2376,6307,-1858⟩)) (.branch (.leaf ⟨4092,-1220,-2423,6258,-1857⟩) (.leaf ⟨4097,-1206,-2463,6181,-1849⟩) (.leaf ⟨4090,-1200,-2416,6234,-1851⟩) (.leaf ⟨4095,-1186,-2456,6156,-1844⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012003 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4107,-1233,-2518,6151,-1852⟩) (.leaf ⟨4112,-1218,-2560,6066,-1842⟩) (.leaf ⟨4105,-1212,-2511,6124,-1846⟩) (.leaf ⟨4110,-1197,-2552,6038,-1838⟩)) (.branch (.leaf ⟨4117,-1202,-2602,5976,-1833⟩) (.leaf ⟨4122,-1186,-2644,5879,-1824⟩) (.leaf ⟨4114,-1094,-2598,5947,-1830⟩) (.leaf ⟨4119,-1043,-2640,5848,-1823⟩)) (.branch (.leaf ⟨4102,-1191,-2504,6099,-1841⟩) (.leaf ⟨4107,-1104,-2550,6011,-1834⟩) (.leaf ⟨4100,-1171,-2496,6073,-1838⟩) (.leaf ⟨4105,-1156,-2537,5982,-1832⟩)) (.branch (.leaf ⟨4112,-1057,-2593,5916,-1828⟩) (.leaf ⟨4117,-1003,-2636,5815,-1822⟩) (.leaf ⟨4110,-1140,-2578,5885,-1827⟩) (.leaf ⟨4115,-959,-2633,5781,-1822⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012010 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4136,-1171,-2713,5911,-1825⟩) (.leaf ⟨4141,-1122,-2754,5812,-1812⟩) (.leaf ⟨4134,-1233,-2711,5878,-1821⟩) (.leaf ⟨4138,-1086,-2747,5778,-1809⟩)) (.branch (.leaf ⟨4145,-1068,-2795,5708,-1799⟩) (.leaf ⟨4150,-1006,-2835,5597,-1787⟩) (.leaf ⟨4143,-1029,-2788,5670,-1798⟩) (.leaf ⟨4147,-964,-2829,5558,-1787⟩)) (.branch (.leaf ⟨4131,-1103,-2699,5846,-1819⟩) (.leaf ⟨4136,-1049,-2741,5741,-1808⟩) (.leaf ⟨4129,-1066,-2693,5811,-1817⟩) (.leaf ⟨4133,-1008,-2735,5706,-1808⟩)) (.branch (.leaf ⟨4140,-987,-2782,5633,-1798⟩) (.leaf ⟨4145,-920,-2824,5516,-1789⟩) (.leaf ⟨4138,-944,-2777,5593,-1799⟩) (.leaf ⟨4142,-872,-2820,5475,-1791⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012011 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4154,-939,-2876,5483,-1775⟩) (.leaf ⟨4158,-866,-2916,5362,-1763⟩) (.leaf ⟨4152,-894,-2871,5438,-1777⟩) (.leaf ⟨4156,-817,-2912,5314,-1766⟩)) (.branch (.leaf ⟨4162,-787,-2957,5236,-1752⟩) (.leaf ⟨4166,-702,-2997,5105,-1741⟩) (.leaf ⟨4160,-734,-2953,5185,-1756⟩) (.leaf ⟨4164,-646,-2995,5050,-1746⟩)) (.branch (.leaf ⟨4149,-845,-2866,5395,-1779⟩) (.leaf ⟨4153,-764,-2908,5269,-1770⟩) (.leaf ⟨4147,-793,-2863,5349,-1783⟩) (.leaf ⟨4151,-708,-2907,5218,-1775⟩)) (.branch (.leaf ⟨4157,-678,-2951,5136,-1761⟩) (.leaf ⟨4161,-585,-2994,4998,-1752⟩) (.leaf ⟨4155,-617,-2950,5082,-1767⟩) (.leaf ⟨4159,-520,-2994,4940,-1759⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012012 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4126,-1027,-2688,5778,-1816⟩) (.leaf ⟨4131,-965,-2730,5668,-1808⟩) (.leaf ⟨4124,-985,-2683,5742,-1816⟩) (.leaf ⟨4129,-919,-2727,5630,-1810⟩)) (.branch (.leaf ⟨4136,-897,-2774,5552,-1801⟩) (.leaf ⟨4140,-821,-2817,5431,-1794⟩) (.leaf ⟨4133,-846,-2771,5513,-1803⟩) (.leaf ⟨4138,-765,-2816,5386,-1798⟩)) (.branch (.leaf ⟨4122,-940,-2680,5706,-1817⟩) (.leaf ⟨4126,-870,-2725,5593,-1811⟩) (.leaf ⟨4119,-892,-2678,5672,-1818⟩) (.leaf ⟨4124,-816,-2725,5553,-1815⟩)) (.branch (.leaf ⟨4131,-792,-2771,5470,-1807⟩) (.leaf ⟨4135,-706,-2818,5342,-1802⟩) (.leaf ⟨4128,-733,-2772,5429,-1811⟩) (.leaf ⟨4133,-641,-2821,5294,-1808⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012013 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4144,-738,-2862,5304,-1787⟩) (.leaf ⟨4148,-648,-2907,5170,-1780⟩) (.leaf ⟨4142,-678,-2862,5255,-1792⟩) (.leaf ⟨4146,-583,-2909,5117,-1787⟩)) (.branch (.leaf ⟨4152,-552,-2952,5030,-1773⟩) (.leaf ⟨4156,-449,-2998,4885,-1767⟩) (.leaf ⟨4150,-482,-2956,4974,-1781⟩) (.leaf ⟨4154,-374,-3004,4824,-1776⟩)) (.branch (.leaf ⟨4139,-613,-2865,5208,-1798⟩) (.leaf ⟨4143,-513,-2914,5066,-1794⟩) (.leaf ⟨4137,-543,-2871,5156,-1805⟩) (.leaf ⟨4141,-437,-2922,5010,-1802⟩)) (.branch (.leaf ⟨4147,-406,-2963,4919,-1790⟩) (.leaf ⟨4151,-293,-3012,4765,-1785⟩) (.leaf ⟨4145,-324,-2973,4858,-1799⟩) (.leaf ⟨4148,-205,-3024,4705,-1795⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012020 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4077,-1207,-2330,6353,-1859⟩) (.leaf ⟨4082,-1194,-2369,6285,-1852⟩) (.leaf ⟨4075,-1187,-2324,6332,-1852⟩) (.leaf ⟨4080,-1174,-2363,6264,-1846⟩)) (.branch (.leaf ⟨4087,-1180,-2409,6212,-1845⟩) (.leaf ⟨4092,-1117,-2456,6133,-1839⟩) (.leaf ⟨4085,-1160,-2402,6189,-1840⟩) (.leaf ⟨4090,-1146,-2441,6108,-1836⟩)) (.branch (.leaf ⟨4072,-1168,-2317,6313,-1845⟩) (.leaf ⟨4077,-1155,-2356,6243,-1840⟩) (.leaf ⟨4070,-1149,-2311,6292,-1839⟩) (.leaf ⟨4075,-1135,-2349,6222,-1835⟩)) (.branch (.leaf ⟨4083,-1141,-2395,6166,-1836⟩) (.leaf ⟨4088,-1126,-2434,6083,-1833⟩) (.leaf ⟨4080,-1121,-2388,6144,-1832⟩) (.leaf ⟨4085,-1012,-2446,6060,-1830⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012021 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4097,-1078,-2498,6047,-1834⟩) (.leaf ⟨4102,-1031,-2541,5955,-1830⟩) (.leaf ⟨4095,-1131,-2481,6021,-1832⟩) (.leaf ⟨4100,-990,-2539,5926,-1829⟩)) (.branch (.leaf ⟨4107,-975,-2586,5856,-1826⟩) (.leaf ⟨4112,-911,-2632,5749,-1823⟩) (.leaf ⟨4105,-929,-2585,5824,-1827⟩) (.leaf ⟨4110,-860,-2632,5714,-1825⟩)) (.branch (.leaf ⟨4093,-1111,-2473,5994,-1830⟩) (.leaf ⟨4098,-1095,-2513,5896,-1829⟩) (.leaf ⟨4090,-958,-2492,5968,-1829⟩) (.leaf ⟨4095,-895,-2540,5868,-1829⟩)) (.branch (.leaf ⟨4103,-878,-2586,5791,-1828⟩) (.leaf ⟨4107,-803,-2636,5680,-1827⟩) (.leaf ⟨4100,-823,-2590,5760,-1830⟩) (.leaf ⟨4105,-741,-2642,5644,-1831⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012022 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4067,-1130,-2304,6273,-1833⟩) (.leaf ⟨4073,-1116,-2342,6200,-1831⟩) (.leaf ⟨4065,-1111,-2297,6253,-1829⟩) (.leaf ⟨4070,-1097,-2335,6180,-1827⟩)) (.branch (.leaf ⟨4078,-1102,-2381,6121,-1829⟩) (.leaf ⟨4083,-1087,-2419,6035,-1829⟩) (.leaf ⟨4076,-1083,-2373,6098,-1827⟩) (.leaf ⟨4081,-1068,-2412,6009,-1828⟩)) (.branch (.leaf ⟨4063,-1092,-2291,6233,-1826⟩) (.leaf ⟨4068,-1078,-2328,6159,-1825⟩) (.leaf ⟨4060,-1073,-2284,6214,-1823⟩) (.leaf ⟨4066,-1059,-2321,6137,-1823⟩)) (.branch (.leaf ⟨4073,-1064,-2366,6076,-1825⟩) (.leaf ⟨4079,-1049,-2404,5984,-1828⟩) (.leaf ⟨4071,-1045,-2359,6053,-1825⟩) (.leaf ⟨4076,-1030,-2396,5960,-1829⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012023 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4088,-1072,-2458,5940,-1829⟩) (.leaf ⟨4093,-841,-2544,5838,-1831⟩) (.leaf ⟨4086,-1052,-2450,5912,-1830⟩) (.leaf ⟨4091,-1036,-2489,5807,-1833⟩)) (.branch (.leaf ⟨4098,-761,-2597,5726,-1833⟩) (.leaf ⟨4103,-673,-2652,5606,-1836⟩) (.leaf ⟨4096,-694,-2608,5692,-1837⟩) (.leaf ⟨4100,-598,-2665,5570,-1841⟩)) (.branch (.leaf ⟨4084,-1033,-2442,5884,-1832⟩) (.leaf ⟨4089,-1017,-2481,5775,-1836⟩) (.leaf ⟨4081,-732,-2520,5857,-1834⟩) (.leaf ⟨4086,-641,-2579,5745,-1840⟩)) (.branch (.leaf ⟨4093,-620,-2622,5659,-1841⟩) (.leaf ⟨4098,-517,-2683,5530,-1847⟩) (.leaf ⟨4091,-540,-2641,5622,-1847⟩) (.leaf ⟨4096,-430,-2706,5489,-1854⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012030 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4117,-839,-2679,5634,-1821⟩) (.leaf ⟨4121,-758,-2727,5514,-1818⟩) (.leaf ⟨4114,-781,-2681,5598,-1824⟩) (.leaf ⟨4119,-694,-2732,5472,-1823⟩)) (.branch (.leaf ⟨4126,-668,-2777,5384,-1816⟩) (.leaf ⟨4130,-571,-2828,5248,-1815⟩) (.leaf ⟨4123,-599,-2784,5340,-1822⟩) (.leaf ⟨4128,-495,-2837,5198,-1822⟩)) (.branch (.leaf ⟨4112,-718,-2687,5559,-1828⟩) (.leaf ⟨4117,-625,-2740,5428,-1829⟩) (.leaf ⟨4110,-649,-2696,5518,-1833⟩) (.leaf ⟨4114,-549,-2752,5386,-1835⟩)) (.branch (.leaf ⟨4121,-523,-2795,5293,-1829⟩) (.leaf ⟨4125,-413,-2851,5149,-1830⟩) (.leaf ⟨4118,-441,-2809,5247,-1837⟩) (.leaf ⟨4122,-325,-2868,5099,-1839⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012031 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4134,-467,-2880,5106,-1813⟩) (.leaf ⟨4138,-355,-2933,4956,-1811⟩) (.leaf ⟨4132,-385,-2892,5051,-1822⟩) (.leaf ⟨4135,-267,-2947,4901,-1821⟩)) (.branch (.leaf ⟨4142,-237,-2986,4800,-1809⟩) (.leaf ⟨4146,-112,-3040,4638,-1807⟩) (.leaf ⟨4139,-143,-3003,4740,-1820⟩) (.leaf ⟨4143,-13,-3058,4574,-1819⟩)) (.branch (.leaf ⟨4129,-296,-2908,4998,-1831⟩) (.leaf ⟨4133,-173,-2966,4839,-1832⟩) (.leaf ⟨4126,-202,-2928,4943,-1841⟩) (.leaf ⟨4130,-72,-2987,4780,-1843⟩)) (.branch (.leaf ⟨4136,-43,-3023,4679,-1832⟩) (.leaf ⟨4142,92,-3080,4499,-1833⟩) (.leaf ⟨4135,63,-3047,4606,-1845⟩) (.leaf ⟨4142,203,-3106,4417,-1848⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012032 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4107,-575,-2709,5479,-1839⟩) (.leaf ⟨4112,-468,-2768,5340,-1843⟩) (.leaf ⟨4105,-493,-2726,5436,-1846⟩) (.leaf ⟨4109,-380,-2787,5296,-1850⟩)) (.branch (.leaf ⟨4116,-353,-2828,5196,-1846⟩) (.leaf ⟨4120,-231,-2889,5043,-1850⟩) (.leaf ⟨4113,-258,-2850,5146,-1855⟩) (.leaf ⟨4117,-130,-2914,4989,-1860⟩)) (.branch (.leaf ⟨4102,-405,-2746,5394,-1853⟩) (.leaf ⟨4107,-285,-2811,5246,-1860⟩) (.leaf ⟨4100,-311,-2772,5348,-1862⟩) (.leaf ⟨4104,-185,-2839,5198,-1870⟩)) (.branch (.leaf ⟨4111,-158,-2877,5092,-1866⟩) (.leaf ⟨4114,-24,-2942,4933,-1872⟩) (.leaf ⟨4108,-52,-2906,5039,-1877⟩) (.leaf ⟨4114,87,-2974,4862,-1886⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012033 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4124,-101,-2951,4882,-1853⟩) (.leaf ⟨4128,33,-3013,4714,-1856⟩) (.leaf ⟨4121,5,-2978,4823,-1865⟩) (.leaf ⟨4128,144,-3041,4637,-1871⟩)) (.branch (.leaf ⟨4135,174,-3074,4526,-1860⟩) (.leaf ⟨4141,318,-3134,4337,-1863⟩) (.leaf ⟨4135,289,-3103,4443,-1876⟩) (.leaf ⟨4141,437,-3164,4249,-1880⟩)) (.branch (.leaf ⟨4121,116,-3008,4749,-1880⟩) (.leaf ⟨4128,260,-3072,4556,-1887⟩) (.leaf ⟨4121,231,-3040,4671,-1896⟩) (.leaf ⟨4127,378,-3105,4478,-1903⟩)) (.branch (.leaf ⟨4134,408,-3135,4362,-1892⟩) (.leaf ⟨4140,559,-3195,4164,-1897⟩) (.leaf ⟨4134,529,-3167,4274,-1910⟩) (.leaf ⟨4140,-801,-2866,4072,-1915⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012100 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4170,-612,-3037,4968,-1730⟩) (.leaf ⟨4174,-517,-3077,4826,-1719⟩) (.leaf ⟨4168,-552,-3036,4910,-1736⟩) (.leaf ⟨4172,-452,-3077,4764,-1726⟩)) (.branch (.leaf ⟨4178,-417,-3117,4679,-1708⟩) (.leaf ⟨4181,-312,-3156,4532,-1697⟩) (.leaf ⟨4175,-347,-3118,4618,-1716⟩) (.leaf ⟨4179,-238,-3158,4464,-1707⟩)) (.branch (.leaf ⟨4165,-486,-3036,4854,-1743⟩) (.leaf ⟨4169,-382,-3079,4705,-1735⟩) (.leaf ⟨4163,-416,-3039,4792,-1751⟩) (.leaf ⟨4166,-307,-3083,4644,-1744⟩)) (.branch (.leaf ⟨4173,-273,-3121,4551,-1726⟩) (.leaf ⟨4176,-158,-3162,4397,-1717⟩) (.leaf ⟨4170,-193,-3126,4486,-1736⟩) (.leaf ⟨4173,-74,-3169,4330,-1728⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012101 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4185,-202,-3194,4378,-1687⟩) (.leaf ⟨4188,-87,-3232,4224,-1676⟩) (.leaf ⟨4182,-123,-3198,4310,-1697⟩) (.leaf ⟨4185,-4,-3236,4153,-1687⟩)) (.branch (.leaf ⟨4192,31,-3268,4063,-1666⟩) (.leaf ⟨4197,154,-3302,3895,-1656⟩) (.leaf ⟨4191,119,-3273,3980,-1678⟩) (.leaf ⟨4196,245,-3309,3809,-1668⟩)) (.branch (.leaf ⟨4179,-39,-3203,4240,-1708⟩) (.leaf ⟨4184,84,-3243,4071,-1699⟩) (.leaf ⟨4177,50,-3211,4165,-1720⟩) (.leaf ⟨4183,178,-3252,3988,-1712⟩)) (.branch (.leaf ⟨4190,211,-3281,3895,-1691⟩) (.leaf ⟨4195,342,-3317,3722,-1682⟩) (.leaf ⟨4189,310,-3291,3809,-1704⟩) (.leaf ⟨4194,445,-3328,3633,-1696⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012102 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4160,-341,-3044,4733,-1760⟩) (.leaf ⟨4164,-227,-3089,4577,-1754⟩) (.leaf ⟨4157,-260,-3051,4672,-1770⟩) (.leaf ⟨4161,-141,-3098,4512,-1764⟩)) (.branch (.leaf ⟨4167,-108,-3134,4420,-1747⟩) (.leaf ⟨4171,16,-3179,4256,-1740⟩) (.leaf ⟨4164,-17,-3145,4352,-1758⟩) (.leaf ⟨4170,113,-3191,4175,-1753⟩)) (.branch (.leaf ⟨4155,-174,-3062,4606,-1781⟩) (.leaf ⟨4158,-49,-3111,4446,-1776⟩) (.leaf ⟨4152,-81,-3076,4542,-1792⟩) (.leaf ⟨4156,49,-3126,4374,-1788⟩)) (.branch (.leaf ⟨4163,81,-3159,4274,-1771⟩) (.leaf ⟨4169,214,-3206,4093,-1766⟩) (.leaf ⟨4162,183,-3176,4193,-1785⟩) (.leaf ⟨4168,322,-3225,4008,-1781⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012103 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4177,145,-3222,4078,-1733⟩) (.leaf ⟨4182,277,-3264,3903,-1726⟩) (.leaf ⟨4176,246,-3236,3994,-1747⟩) (.leaf ⟨4181,383,-3279,3816,-1740⟩)) (.branch (.leaf ⟨4188,413,-3304,3721,-1718⟩) (.leaf ⟨4193,552,-3342,3543,-1710⟩) (.leaf ⟨4187,523,-3319,3632,-1733⟩) (.leaf ⟨4192,665,-3358,3453,-1726⟩)) (.branch (.leaf ⟨4175,352,-3252,3909,-1761⟩) (.leaf ⟨4181,493,-3296,3723,-1755⟩) (.leaf ⟨4174,464,-3271,3821,-1776⟩) (.leaf ⟨4180,609,-3316,3633,-1771⟩)) (.branch (.leaf ⟨4186,637,-3337,3542,-1749⟩) (.leaf ⟨4191,783,-3376,3361,-1742⟩) (.leaf ⟨4185,756,-3357,3451,-1765⟩) (.leaf ⟨4190,905,-3396,3269,-1759⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012110 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4203,280,-3335,3720,-1645⟩) (.leaf ⟨4208,409,-3366,3549,-1635⟩) (.leaf ⟨4201,375,-3342,3637,-1659⟩) (.leaf ⟨4207,508,-3374,3459,-1649⟩)) (.branch (.leaf ⟨4213,540,-3394,3377,-1625⟩) (.leaf ⟨4217,674,-3420,3210,-1615⟩) (.leaf ⟨4211,643,-3402,3290,-1639⟩) (.leaf ⟨4216,780,-3428,3117,-1630⟩)) (.branch (.leaf ⟨4200,476,-3352,3547,-1672⟩) (.leaf ⟨4205,612,-3383,3372,-1663⟩) (.leaf ⟨4199,582,-3363,3457,-1687⟩) (.leaf ⟨4204,722,-3395,3281,-1679⟩)) (.branch (.leaf ⟨4210,751,-3412,3198,-1655⟩) (.leaf ⟨4215,891,-3439,3025,-1646⟩) (.leaf ⟨4209,864,-3425,3106,-1670⟩) (.leaf ⟨4214,1007,-3451,2932,-1662⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012111 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4222,810,-3443,3038,-1606⟩) (.leaf ⟨4227,947,-3463,2868,-1597⟩) (.leaf ⟨4221,919,-3451,2945,-1621⟩) (.leaf ⟨4225,1059,-3471,2780,-1613⟩)) (.branch (.leaf ⟨4231,1086,-3479,2704,-1589⟩) (.leaf ⟨4235,1225,-3491,2542,-1582⟩) (.leaf ⟨4229,1200,-3487,2616,-1606⟩) (.leaf ⟨4233,1341,-3499,2455,-1600⟩)) (.branch (.leaf ⟨4220,1033,-3461,2853,-1638⟩) (.leaf ⟨4224,1175,-3481,2688,-1630⟩) (.leaf ⟨4218,1151,-3473,2765,-1655⟩) (.leaf ⟨4222,1296,-3492,2601,-1648⟩)) (.branch (.leaf ⟨4228,1318,-3496,2525,-1623⟩) (.leaf ⟨4232,1461,-3508,2365,-1617⟩) (.leaf ⟨4227,1440,-3507,2435,-1641⟩) (.leaf ⟨4230,1585,-3518,2281,-1636⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012112 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4198,694,-3377,3366,-1702⟩) (.leaf ⟨4203,837,-3410,3189,-1694⟩) (.leaf ⟨4197,810,-3393,3274,-1718⟩) (.leaf ⟨4202,956,-3426,3096,-1711⟩)) (.branch (.leaf ⟨4208,982,-3439,3013,-1687⟩) (.leaf ⟨4213,1127,-3465,2840,-1679⟩) (.leaf ⟨4207,1103,-3455,2921,-1704⟩) (.leaf ⟨4211,1251,-3480,2753,-1697⟩)) (.branch (.leaf ⟨4196,931,-3412,3182,-1735⟩) (.leaf ⟨4201,1079,-3444,3004,-1728⟩) (.leaf ⟨4195,1055,-3432,3090,-1752⟩) (.leaf ⟨4200,1206,-3463,2913,-1746⟩)) (.branch (.leaf ⟨4206,1229,-3473,2830,-1721⟩) (.leaf ⟨4210,1378,-3497,2663,-1715⟩) (.leaf ⟨4204,1357,-3491,2744,-1740⟩) (.leaf ⟨4208,1508,-3515,2578,-1734⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012113 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4217,1274,-3487,2674,-1672⟩) (.leaf ⟨4221,1420,-3505,2511,-1666⟩) (.leaf ⟨4215,1399,-3502,2588,-1691⟩) (.leaf ⟨4220,1547,-3519,2422,-1685⟩)) (.branch (.leaf ⟨4225,1566,-3519,2351,-1660⟩) (.leaf ⟨4229,1711,-3529,2194,-1656⟩) (.leaf ⟨4223,1694,-3533,2268,-1680⟩) (.leaf ⟨4227,1840,-3541,2114,-1676⟩)) (.branch (.leaf ⟨4214,1528,-3518,2499,-1710⟩) (.leaf ⟨4218,1676,-3535,2340,-1704⟩) (.leaf ⟨4213,1658,-3535,2413,-1729⟩) (.leaf ⟨4216,1807,-3550,2260,-1725⟩)) (.branch (.leaf ⟨4222,1824,-3547,2184,-1700⟩) (.leaf ⟨4225,1971,-3554,2036,-1697⟩) (.leaf ⟨4220,1956,-3561,2106,-1721⟩) (.leaf ⟨4224,2103,-3567,1957,-1719⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012120 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4149,18,-3093,4476,-1804⟩) (.leaf ⟨4156,153,-3145,4290,-1802⟩) (.leaf ⟨4149,122,-3113,4394,-1818⟩) (.leaf ⟨4155,262,-3167,4208,-1817⟩)) (.branch (.leaf ⟨4162,292,-3196,4105,-1800⟩) (.leaf ⟨4168,435,-3246,3917,-1796⟩) (.leaf ⟨4161,406,-3219,4020,-1815⟩) (.leaf ⟨4167,552,-3269,3829,-1812⟩)) (.branch (.leaf ⟨4148,232,-3137,4314,-1833⟩) (.leaf ⟨4155,376,-3191,4120,-1833⟩) (.leaf ⟨4148,347,-3163,4227,-1849⟩) (.leaf ⟨4154,495,-3218,4034,-1849⟩)) (.branch (.leaf ⟨4161,524,-3244,3928,-1831⟩) (.leaf ⟨4166,674,-3295,3739,-1829⟩) (.leaf ⟨4160,645,-3272,3839,-1848⟩) (.leaf ⟨4166,798,-3322,3644,-1846⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012121 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4173,581,-3293,3732,-1792⟩) (.leaf ⟨4179,729,-3338,3543,-1787⟩) (.leaf ⟨4173,701,-3317,3637,-1808⟩) (.leaf ⟨4178,852,-3362,3451,-1804⟩)) (.branch (.leaf ⟨4184,879,-3379,3359,-1782⟩) (.leaf ⟨4189,1030,-3418,3177,-1776⟩) (.leaf ⟨4183,1005,-3403,3267,-1799⟩) (.leaf ⟨4188,1158,-3441,3085,-1794⟩)) (.branch (.leaf ⟨4172,825,-3342,3546,-1826⟩) (.leaf ⟨4177,979,-3387,3359,-1822⟩) (.leaf ⟨4171,952,-3369,3454,-1844⟩) (.leaf ⟨4176,1107,-3413,3267,-1840⟩)) (.branch (.leaf ⟨4182,1133,-3428,3175,-1818⟩) (.leaf ⟨4187,1287,-3465,2994,-1813⟩) (.leaf ⟨4181,1262,-3453,3084,-1836⟩) (.leaf ⟨4185,1417,-3489,2909,-1832⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012122 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4148,466,-3192,4138,-1865⟩) (.leaf ⟨4154,617,-3247,3941,-1866⟩) (.leaf ⟨4147,588,-3222,4051,-1882⟩) (.leaf ⟨4153,741,-3277,3852,-1884⟩)) (.branch (.leaf ⟨4159,770,-3300,3749,-1866⟩) (.leaf ⟨4165,924,-3350,3552,-1864⟩) (.leaf ⟨4158,896,-3330,3658,-1884⟩) (.leaf ⟨4164,1052,-3379,3460,-1883⟩)) (.branch (.leaf ⟨4146,712,-3253,3963,-1900⟩) (.leaf ⟨4152,867,-3308,3761,-1902⟩) (.leaf ⟨4145,-778,-2906,3873,-1918⟩) (.leaf ⟨4151,-754,-2947,3670,-1921⟩)) (.branch (.leaf ⟨4157,1023,-3359,3566,-1903⟩) (.leaf ⟨4162,1179,-3407,3373,-1902⟩) (.leaf ⟨4156,-729,-2987,3474,-1922⟩) (.leaf ⟨4161,-703,-3028,3281,-1922⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012123 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4170,1080,-3396,3362,-1862⟩) (.leaf ⟨4175,1236,-3439,3176,-1859⟩) (.leaf ⟨4169,1208,-3424,3270,-1881⟩) (.leaf ⟨4173,1364,-3465,3090,-1879⟩)) (.branch (.leaf ⟨4179,1391,-3478,2998,-1856⟩) (.leaf ⟨4184,1547,-3512,2820,-1852⟩) (.leaf ⟨4178,1520,-3502,2909,-1876⟩) (.leaf ⟨4182,1675,-3534,2738,-1873⟩)) (.branch (.leaf ⟨4167,1335,-3450,3184,-1901⟩) (.leaf ⟨4172,1491,-3489,3000,-1899⟩) (.leaf ⟨4166,1461,-3475,3093,-1921⟩) (.leaf ⟨4170,1616,-3512,2916,-1920⟩)) (.branch (.leaf ⟨4176,1646,-3524,2825,-1897⟩) (.leaf ⟨4180,1800,-3555,2657,-1894⟩) (.leaf ⟨4174,1770,-3545,2744,-1918⟩) (.leaf ⟨4178,1922,-3573,2579,-1916⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012130 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4194,1182,-3453,2998,-1770⟩) (.leaf ⟨4198,1334,-3484,2827,-1765⟩) (.leaf ⟨4193,1311,-3475,2907,-1789⟩) (.leaf ⟨4197,1465,-3505,2737,-1784⟩)) (.branch (.leaf ⟨4203,1487,-3511,2655,-1759⟩) (.leaf ⟨4207,1638,-3534,2491,-1754⟩) (.leaf ⟨4201,1618,-3531,2572,-1779⟩) (.leaf ⟨4205,1770,-3553,2411,-1775⟩)) (.branch (.leaf ⟨4191,1442,-3498,2822,-1808⟩) (.leaf ⟨4196,1596,-3527,2649,-1804⟩) (.leaf ⟨4190,1572,-3520,2734,-1828⟩) (.leaf ⟨4194,1726,-3548,2568,-1824⟩)) (.branch (.leaf ⟨4200,1749,-3551,2486,-1799⟩) (.leaf ⟨4204,1901,-3571,2328,-1796⟩) (.leaf ⟨4198,1879,-3570,2408,-1821⟩) (.leaf ⟨4202,2030,-3588,2253,-1817⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012131 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4211,1789,-3552,2332,-1750⟩) (.leaf ⟨4215,1939,-3566,2178,-1746⟩) (.leaf ⟨4209,1921,-3570,2254,-1771⟩) (.leaf ⟨4213,2070,-3582,2103,-1768⟩)) (.branch (.leaf ⟨4218,2087,-3575,2031,-1743⟩) (.leaf ⟨4222,2234,-3580,1886,-1741⟩) (.leaf ⟨4216,2218,-3589,1959,-1766⟩) (.leaf ⟨4220,2364,-3592,1817,-1764⟩)) (.branch (.leaf ⟨4207,2051,-3586,2179,-1793⟩) (.leaf ⟨4211,2201,-3597,2031,-1790⟩) (.leaf ⟨4205,2180,-3602,2106,-1815⟩) (.leaf ⟨4209,2329,-3611,1962,-1813⟩)) (.branch (.leaf ⟨4214,2348,-3603,1891,-1789⟩) (.leaf ⟨4217,2493,-3604,1755,-1788⟩) (.leaf ⟨4212,2475,-3614,1825,-1812⟩) (.leaf ⟨4215,2619,-3613,1693,-1813⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012132 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4188,1701,-3542,2652,-1849⟩) (.leaf ⟨4192,1855,-3567,2489,-1845⟩) (.leaf ⟨4186,1829,-3562,2572,-1870⟩) (.leaf ⟨4190,1981,-3586,2412,-1867⟩)) (.branch (.leaf ⟨4196,2007,-3588,2332,-1842⟩) (.leaf ⟨4199,2158,-3605,2184,-1840⟩) (.leaf ⟨4194,2132,-3605,2258,-1865⟩) (.leaf ⟨4197,2282,-3619,2114,-1863⟩)) (.branch (.leaf ⟨4184,1953,-3581,2494,-1892⟩) (.leaf ⟨4188,2104,-3602,2338,-1890⟩) (.leaf ⟨4182,2074,-3597,2419,-1914⟩) (.leaf ⟨4185,2223,-3616,2270,-1912⟩)) (.branch (.leaf ⟨4191,2254,-3619,2191,-1888⟩) (.leaf ⟨4195,2402,-3631,2047,-1886⟩) (.leaf ⟨4189,2371,-3630,2124,-1911⟩) (.leaf ⟨4192,2517,-3640,1987,-1911⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012133 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4203,2307,-3616,2037,-1838⟩) (.leaf ⟨4206,2454,-3623,1899,-1837⟩) (.leaf ⟨4200,2430,-3628,1974,-1862⟩) (.leaf ⟨4204,2575,-3633,1837,-1861⟩)) (.branch (.leaf ⟨4209,2599,-3624,1766,-1837⟩) (.leaf ⟨4212,2742,-3622,1638,-1838⟩) (.leaf ⟨4207,2719,-3632,1708,-1862⟩) (.leaf ⟨4210,2861,-3628,1583,-1863⟩)) (.branch (.leaf ⟨4198,2548,-3638,1911,-1886⟩) (.leaf ⟨4201,2692,-3640,1781,-1886⟩) (.leaf ⟨4195,2661,-3645,1855,-1911⟩) (.leaf ⟨4198,2804,-3645,1728,-1912⟩)) (.branch (.leaf ⟨4204,2834,-3638,1655,-1887⟩) (.leaf ⟨4207,2974,-3631,1534,-1890⟩) (.leaf ⟨4201,2944,-3641,1606,-1913⟩) (.leaf ⟨4204,3082,-3632,1489,-1916⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012200 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4058,-1055,-2277,6194,-1822⟩) (.leaf ⟨4063,-1041,-2314,6117,-1822⟩) (.leaf ⟨4056,-1036,-2270,6173,-1821⟩) (.leaf ⟨4061,-1022,-2307,6095,-1822⟩)) (.branch (.leaf ⟨4069,-1026,-2351,6029,-1826⟩) (.leaf ⟨4074,-1011,-2389,5933,-1831⟩) (.leaf ⟨4066,-1008,-2344,6007,-1826⟩) (.leaf ⟨4072,-992,-2381,5906,-1833⟩)) (.branch (.leaf ⟨4053,-1018,-2263,6154,-1821⟩) (.leaf ⟨4059,-1004,-2299,6073,-1823⟩) (.leaf ⟨4051,-1000,-2256,6133,-1822⟩) (.leaf ⟨4056,-986,-2292,6052,-1825⟩)) (.branch (.leaf ⟨4064,-989,-2336,5982,-1829⟩) (.leaf ⟨4069,-974,-2373,5881,-1836⟩) (.leaf ⟨4062,-971,-2329,5957,-1832⟩) (.leaf ⟨4067,-955,-2365,5852,-1841⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012201 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4079,-995,-2426,5827,-1837⟩) (.leaf ⟨4084,-562,-2599,5711,-1845⟩) (.leaf ⟨4077,-976,-2418,5797,-1841⟩) (.leaf ⟨4082,-960,-2456,5676,-1851⟩)) (.branch (.leaf ⟨4089,-453,-2664,5584,-1853⟩) (.leaf ⟨4093,-336,-2732,5449,-1862⟩) (.leaf ⟨4086,-360,-2692,5548,-1860⟩) (.leaf ⟨4091,-237,-2762,5405,-1871⟩)) (.branch (.leaf ⟨4075,-958,-2410,5766,-1847⟩) (.leaf ⟨4079,-384,-2652,5643,-1857⟩) (.leaf ⟨4072,-939,-2402,5736,-1852⟩) (.leaf ⟨4077,-286,-2684,5606,-1865⟩)) (.branch (.leaf ⟨4084,-262,-2723,5507,-1869⟩) (.leaf ⟨4088,-133,-2795,5362,-1881⟩) (.leaf ⟨4081,-159,-2757,5468,-1877⟩) (.leaf ⟨4085,-25,-2831,5317,-1891⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012202 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4049,-982,-2249,6112,-1825⟩) (.leaf ⟨4054,-968,-2285,6029,-1828⟩) (.leaf ⟨4046,-964,-2242,6091,-1828⟩) (.leaf ⟨4052,-950,-2277,6005,-1832⟩)) (.branch (.leaf ⟨4059,-953,-2321,5933,-1835⟩) (.leaf ⟨4065,-937,-2357,5823,-1847⟩) (.leaf ⟨4057,-935,-2313,5907,-1840⟩) (.leaf ⟨4062,-919,-2349,5795,-1852⟩)) (.branch (.leaf ⟨4044,-947,-2235,6069,-1833⟩) (.leaf ⟨4049,-932,-2270,5983,-1836⟩) (.leaf ⟨4042,-929,-2227,6046,-1839⟩) (.leaf ⟨4047,-914,-2262,5958,-1842⟩)) (.branch (.leaf ⟨4055,-917,-2305,5880,-1846⟩) (.leaf ⟨4060,-901,-2341,5764,-1860⟩) (.leaf ⟨4052,-899,-2298,5854,-1853⟩) (.leaf ⟨4058,-883,-2333,5731,-1868⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012203 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4070,-921,-2394,5702,-1859⟩) (.leaf ⟨4075,-904,-2430,5568,-1874⟩) (.leaf ⟨4068,-903,-2385,5667,-1868⟩) (.leaf ⟨4072,-79,-2756,5530,-1883⟩)) (.branch (.leaf ⟨4079,-52,-2794,5423,-1888⟩) (.leaf ⟨4085,86,-2868,5259,-1905⟩) (.leaf ⟨4078,-868,-2458,5373,-1901⟩) (.leaf ⟨4084,-850,-2495,5201,-1920⟩)) (.branch (.leaf ⟨4065,-884,-2377,5633,-1876⟩) (.leaf ⟨4070,29,-2794,5488,-1894⟩) (.leaf ⟨4063,-867,-2369,5595,-1886⟩) (.leaf ⟨4069,-849,-2405,5440,-1907⟩)) (.branch (.leaf ⟨4076,-850,-2449,5324,-1914⟩) (.leaf ⟨4082,-832,-2486,5145,-1934⟩) (.leaf ⟨4074,-832,-2441,5272,-1928⟩) (.leaf ⟨4079,-814,-2477,5091,-1949⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012210 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4097,-211,-2801,5304,-1871⟩) (.leaf ⟨4101,-79,-2870,5149,-1880⟩) (.leaf ⟨4095,-106,-2833,5254,-1882⟩) (.leaf ⟨4099,30,-2903,5093,-1892⟩)) (.branch (.leaf ⟨4107,59,-2939,4975,-1891⟩) (.leaf ⟨4114,202,-3007,4788,-1902⟩) (.leaf ⟨4107,173,-2973,4904,-1907⟩) (.leaf ⟨4114,-848,-2686,4710,-1919⟩)) (.branch (.leaf ⟨4092,3,-2867,5206,-1893⟩) (.leaf ⟨4099,144,-2939,5026,-1908⟩) (.leaf ⟨4092,115,-2904,5143,-1908⟩) (.leaf ⟨4099,-850,-2589,4956,-1924⟩)) (.branch (.leaf ⟨4107,-849,-2637,4830,-1923⟩) (.leaf ⟨4112,-829,-2675,4639,-1935⟩) (.leaf ⟨4104,-830,-2627,4767,-1938⟩) (.leaf ⟨4110,-810,-2665,4566,-1952⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012211 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4121,349,-3074,4591,-1913⟩) (.leaf ⟨4127,-826,-2775,4392,-1921⟩) (.leaf ⟨4120,-827,-2725,4512,-1930⟩) (.leaf ⟨4125,-806,-2764,4314,-1938⟩)) (.branch (.leaf ⟨4132,-804,-2814,4194,-1927⟩) (.leaf ⟨4138,-781,-2854,3988,-1933⟩) (.leaf ⟨4130,-784,-2803,4112,-1945⟩) (.leaf ⟨4136,-761,-2843,3904,-1952⟩)) (.branch (.leaf ⟨4117,-808,-2714,4441,-1946⟩) (.leaf ⟨4123,-786,-2753,4233,-1956⟩) (.leaf ⟨4115,-789,-2703,4363,-1964⟩) (.leaf ⟨4121,-767,-2742,4151,-1975⟩)) (.branch (.leaf ⟨4128,-764,-2792,4028,-1964⟩) (.leaf ⟨4133,-741,-2831,3823,-1971⟩) (.leaf ⟨4126,-745,-2781,3943,-1984⟩) (.leaf ⟨4131,-722,-2819,3736,-1991⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012212 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4091,-850,-2542,5081,-1923⟩) (.leaf ⟨4097,-831,-2579,4892,-1940⟩) (.leaf ⟨4089,-831,-2532,5021,-1938⟩) (.leaf ⟨4095,-812,-2569,4825,-1956⟩)) (.branch (.leaf ⟨4102,-811,-2617,4697,-1955⟩) (.leaf ⟨4108,-791,-2655,4490,-1970⟩) (.leaf ⟨4100,-792,-2607,4624,-1972⟩) (.leaf ⟨4105,-772,-2644,4417,-1987⟩)) (.branch (.leaf ⟨4087,-813,-2523,4958,-1954⟩) (.leaf ⟨4092,-794,-2560,4760,-1972⟩) (.leaf ⟨4085,-795,-2513,4892,-1971⟩) (.leaf ⟨4090,-775,-2550,4687,-1990⟩)) (.branch (.leaf ⟨4098,-774,-2597,4548,-1991⟩) (.leaf ⟨4103,-753,-2634,4336,-2007⟩) (.leaf ⟨4096,-755,-2586,4470,-2010⟩) (.leaf ⟨4101,-734,-2623,4253,-2027⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012213 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4113,-769,-2693,4282,-1982⟩) (.leaf ⟨4118,-748,-2731,4073,-1994⟩) (.leaf ⟨4111,-751,-2682,4200,-2002⟩) (.leaf ⟨4116,-729,-2720,3987,-2014⟩)) (.branch (.leaf ⟨4124,-725,-2769,3857,-2004⟩) (.leaf ⟨4129,-702,-2808,3649,-2011⟩) (.leaf ⟨4122,-706,-2758,3770,-2024⟩) (.leaf ⟨4127,-683,-2796,3561,-2033⟩)) (.branch (.leaf ⟨4109,-732,-2671,4115,-2022⟩) (.leaf ⟨4114,-710,-2709,3900,-2035⟩) (.leaf ⟨4106,-713,-2660,4035,-2042⟩) (.leaf ⟨4112,-691,-2698,3812,-2056⟩)) (.branch (.leaf ⟨4119,-687,-2746,3688,-2045⟩) (.leaf ⟨4125,-664,-2784,3474,-2055⟩) (.leaf ⟨4117,-668,-2735,3599,-2067⟩) (.leaf ⟨4123,-645,-2772,3386,-2077⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012220 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4039,-912,-2220,6023,-1845⟩) (.leaf ⟨4045,-897,-2255,5932,-1850⟩) (.leaf ⟨4037,-895,-2213,5999,-1853⟩) (.leaf ⟨4042,-880,-2247,5907,-1857⟩)) (.branch (.leaf ⟨4050,-881,-2290,5824,-1861⟩) (.leaf ⟨4055,-865,-2325,5700,-1877⟩) (.leaf ⟨4048,-864,-2282,5794,-1870⟩) (.leaf ⟨4053,-848,-2317,5664,-1888⟩)) (.branch (.leaf ⟨4035,-877,-2205,5974,-1862⟩) (.leaf ⟨4040,-862,-2239,5879,-1866⟩) (.leaf ⟨4032,-860,-2198,5949,-1871⟩) (.leaf ⟨4038,-845,-2232,5849,-1877⟩)) (.branch (.leaf ⟨4045,-847,-2274,5764,-1880⟩) (.leaf ⟨4051,-830,-2309,5625,-1900⟩) (.leaf ⟨4043,-829,-2266,5729,-1891⟩) (.leaf ⟨4049,-813,-2300,5585,-1913⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012221 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4061,-849,-2360,5555,-1898⟩) (.leaf ⟨4066,-832,-2396,5396,-1919⟩) (.leaf ⟨4059,-831,-2352,5512,-1910⟩) (.leaf ⟨4064,-814,-2387,5346,-1933⟩)) (.branch (.leaf ⟨4072,-814,-2432,5218,-1943⟩) (.leaf ⟨4077,-795,-2467,5029,-1965⟩) (.leaf ⟨4069,-796,-2422,5165,-1957⟩) (.leaf ⟨4075,-778,-2458,4964,-1983⟩)) (.branch (.leaf ⟨4056,-814,-2343,5471,-1923⟩) (.leaf ⟨4062,-796,-2378,5293,-1949⟩) (.leaf ⟨4054,-796,-2335,5422,-1938⟩) (.leaf ⟨4059,-779,-2369,5242,-1964⟩)) (.branch (.leaf ⟨4067,-778,-2413,5104,-1974⟩) (.leaf ⟨4073,-760,-2449,4895,-2001⟩) (.leaf ⟨4065,-761,-2404,5040,-1993⟩) (.leaf ⟨4070,-742,-2439,4829,-2020⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012222 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4030,-844,-2190,5922,-1882⟩) (.leaf ⟨4035,-828,-2224,5821,-1887⟩) (.leaf ⟨4028,-827,-2183,5893,-1894⟩) (.leaf ⟨4033,-811,-2216,5788,-1900⟩)) (.branch (.leaf ⟨4041,-812,-2258,5693,-1904⟩) (.leaf ⟨4046,-796,-2292,5545,-1926⟩) (.leaf ⟨4038,-795,-2250,5657,-1917⟩) (.leaf ⟨4044,-779,-2284,5499,-1942⟩)) (.branch (.leaf ⟨4025,-810,-2175,5865,-1905⟩) (.leaf ⟨4031,-795,-2208,5753,-1914⟩) (.leaf ⟨4023,-794,-2168,5834,-1919⟩) (.leaf ⟨4028,-778,-2200,5719,-1927⟩)) (.branch (.leaf ⟨4036,-779,-2242,5616,-1932⟩) (.leaf ⟨4042,-762,-2275,5449,-1959⟩) (.leaf ⟨4034,-762,-2233,5571,-1948⟩) (.leaf ⟨4039,-745,-2267,5400,-1975⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012223 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4052,-779,-2326,5371,-1954⟩) (.leaf ⟨4057,-761,-2361,5182,-1982⟩) (.leaf ⟨4049,-762,-2317,5321,-1969⟩) (.leaf ⟨4055,-744,-2352,5119,-2001⟩)) (.branch (.leaf ⟨4063,-743,-2395,4972,-2012⟩) (.leaf ⟨4068,-725,-2430,4754,-2040⟩) (.leaf ⟨4060,-726,-2386,4906,-2031⟩) (.leaf ⟨4066,-707,-2420,4675,-2062⟩)) (.branch (.leaf ⟨4047,-745,-2309,5263,-1988⟩) (.leaf ⟨4053,-727,-2343,5052,-2021⟩) (.leaf ⟨4045,-728,-2300,5201,-2007⟩) (.leaf ⟨4050,-710,-2334,4987,-2040⟩)) (.branch (.leaf ⟨4058,-709,-2377,4831,-2052⟩) (.leaf ⟨4063,-690,-2411,4599,-2083⟩) (.leaf ⟨4056,-692,-2367,4752,-2074⟩) (.leaf ⟨4061,-673,-2401,4514,-2106⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012230 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4082,-776,-2504,4828,-1987⟩) (.leaf ⟨4088,-757,-2540,4612,-2010⟩) (.leaf ⟨4080,-758,-2494,4756,-2006⟩) (.leaf ⟨4086,-739,-2530,4533,-2030⟩)) (.branch (.leaf ⟨4093,-737,-2576,4395,-2029⟩) (.leaf ⟨4099,-716,-2613,4168,-2048⟩) (.leaf ⟨4091,-719,-2566,4312,-2050⟩) (.leaf ⟨4097,-698,-2602,4082,-2070⟩)) (.branch (.leaf ⟨4078,-741,-2484,4680,-2026⟩) (.leaf ⟨4083,-721,-2520,4458,-2049⟩) (.leaf ⟨4076,-723,-2474,4602,-2047⟩) (.leaf ⟨4081,-703,-2510,4375,-2071⟩)) (.branch (.leaf ⟨4089,-701,-2556,4226,-2072⟩) (.leaf ⟨4094,-680,-2592,4000,-2091⟩) (.leaf ⟨4087,-683,-2545,4139,-2094⟩) (.leaf ⟨4092,-662,-2581,3910,-2114⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012231 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4104,-695,-2649,3948,-2064⟩) (.leaf ⟨4110,-673,-2686,3724,-2078⟩) (.leaf ⟨4102,-676,-2639,3859,-2086⟩) (.leaf ⟨4107,-654,-2675,3641,-2100⟩)) (.branch (.leaf ⟨4115,-650,-2723,3511,-2090⟩) (.leaf ⟨4121,-626,-2761,3300,-2100⟩) (.leaf ⟨4113,-631,-2712,3424,-2113⟩) (.leaf ⟨4118,-608,-2749,3221,-2123⟩)) (.branch (.leaf ⟨4100,-658,-2628,3770,-2109⟩) (.leaf ⟨4105,-636,-2664,3552,-2123⟩) (.leaf ⟨4098,-640,-2617,3680,-2132⟩) (.leaf ⟨4103,-618,-2653,3464,-2147⟩)) (.branch (.leaf ⟨4111,-613,-2700,3337,-2136⟩) (.leaf ⟨4116,-590,-2737,3137,-2147⟩) (.leaf ⟨4109,-595,-2689,3251,-2160⟩) (.leaf ⟨4114,-571,-2725,3055,-2171⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012232 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4073,-705,-2465,4527,-2067⟩) (.leaf ⟨4079,-685,-2500,4288,-2094⟩) (.leaf ⟨4071,-688,-2455,4442,-2090⟩) (.leaf ⟨4077,-668,-2490,4200,-2117⟩)) (.branch (.leaf ⟨4084,-665,-2535,4056,-2116⟩) (.leaf ⟨4090,-644,-2570,3820,-2138⟩) (.leaf ⟨4082,-647,-2524,3966,-2140⟩) (.leaf ⟨4088,-626,-2560,3730,-2162⟩)) (.branch (.leaf ⟨4069,-671,-2445,4355,-2113⟩) (.leaf ⟨4074,-651,-2479,4117,-2140⟩) (.leaf ⟨4067,-654,-2435,4266,-2137⟩) (.leaf ⟨4072,-633,-2469,4025,-2164⟩)) (.branch (.leaf ⟨4080,-630,-2514,3874,-2165⟩) (.leaf ⟨4085,-609,-2549,3646,-2186⟩) (.leaf ⟨4078,-613,-2504,3783,-2190⟩) (.leaf ⟨4083,-591,-2538,3556,-2211⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012233 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4095,-622,-2606,3597,-2156⟩) (.leaf ⟨4101,-600,-2641,3377,-2172⟩) (.leaf ⟨4093,-604,-2595,3508,-2180⟩) (.leaf ⟨4099,-582,-2630,3291,-2196⟩)) (.branch (.leaf ⟨4106,-577,-2677,3173,-2184⟩) (.leaf ⟨4112,-553,-2713,2976,-2195⟩) (.leaf ⟨4104,-559,-2665,3091,-2209⟩) (.leaf ⟨4108,2053,-3416,2909,-2219⟩)) (.branch (.leaf ⟨4091,-587,-2584,3420,-2205⟩) (.leaf ⟨4097,-564,-2619,3206,-2221⟩) (.leaf ⟨4089,-570,-2573,3333,-2231⟩) (.leaf ⟨4094,-547,-2607,3130,-2246⟩)) (.branch (.leaf ⟨4102,-541,-2654,3011,-2234⟩) (.leaf ⟨4104,2107,-3401,2844,-2244⟩) (.leaf ⟨4098,2039,-3367,2945,-2259⟩) (.leaf ⟨4100,2156,-3383,2781,-2268⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012300 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4143,-757,-2894,3788,-1937⟩) (.leaf ⟨4149,-733,-2934,3583,-1940⟩) (.leaf ⟨4141,-737,-2882,3701,-1956⟩) (.leaf ⟨4146,-713,-2922,3501,-1960⟩)) (.branch (.leaf ⟨4154,-709,-2975,3387,-1942⟩) (.leaf ⟨4159,-683,-3015,3195,-1942⟩) (.leaf ⟨4152,-688,-2962,3300,-1962⟩) (.leaf ⟨4157,-663,-3002,3110,-1963⟩)) (.branch (.leaf ⟨4139,-718,-2870,3614,-1976⟩) (.leaf ⟨4144,-693,-2910,3414,-1980⟩) (.leaf ⟨4137,-698,-2858,3527,-1997⟩) (.leaf ⟨4142,-674,-2898,3328,-2001⟩)) (.branch (.leaf ⟨4150,-668,-2949,3214,-1983⟩) (.leaf ⟨4155,-643,-2989,3026,-1985⟩) (.leaf ⟨4148,-649,-2937,3129,-2005⟩) (.leaf ⟨4153,-623,-2976,2943,-2006⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012301 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4164,1583,-3498,3009,-1942⟩) (.leaf ⟨4168,1737,-3533,2834,-1941⟩) (.leaf ⟨4162,1702,-3518,2926,-1963⟩) (.leaf ⟨4166,1853,-3551,2753,-1963⟩)) (.branch (.leaf ⟨4172,1889,-3563,2665,-1940⟩) (.leaf ⟨4176,2040,-3589,2503,-1938⟩) (.leaf ⟨4170,2004,-3578,2588,-1962⟩) (.leaf ⟨4173,2152,-3601,2433,-1961⟩)) (.branch (.leaf ⟨4160,1815,-3535,2844,-1985⟩) (.leaf ⟨4164,1965,-3565,2675,-1985⟩) (.leaf ⟨4157,1924,-3549,2770,-2007⟩) (.leaf ⟨4161,2071,-3576,2604,-2008⟩)) (.branch (.leaf ⟨4167,2113,-3590,2518,-1985⟩) (.leaf ⟨4171,2259,-3611,2363,-1984⟩) (.leaf ⟨4164,2216,-3598,2450,-2008⟩) (.leaf ⟨4168,2360,-3616,2299,-2008⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012302 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4135,-679,-2846,3440,-2018⟩) (.leaf ⟨4140,-654,-2885,3242,-2023⟩) (.leaf ⟨4132,-659,-2834,3358,-2039⟩) (.leaf ⟨4138,-635,-2873,3157,-2045⟩)) (.branch (.leaf ⟨4145,-629,-2924,3051,-2026⟩) (.leaf ⟨4151,-603,-2963,2863,-2029⟩) (.leaf ⟨4143,-610,-2911,2968,-2049⟩) (.leaf ⟨4148,1979,-3539,2789,-2052⟩)) (.branch (.leaf ⟨4130,-640,-2822,3272,-2062⟩) (.leaf ⟨4136,-616,-2860,3073,-2068⟩) (.leaf ⟨4128,-621,-2810,3187,-2084⟩) (.leaf ⟨4134,-597,-2848,2991,-2091⟩)) (.branch (.leaf ⟨4141,-590,-2899,2888,-2072⟩) (.leaf ⟨4145,2072,-3544,2717,-2075⟩) (.leaf ⟨4139,-571,-2886,2810,-2095⟩) (.leaf ⟨4142,2157,-3545,2648,-2098⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012303 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4155,2026,-3559,2693,-2030⟩) (.leaf ⟨4158,2170,-3583,2535,-2031⟩) (.leaf ⟨4152,2122,-3565,2623,-2053⟩) (.leaf ⟨4155,2263,-3586,2469,-2055⟩)) (.branch (.leaf ⟨4161,2313,-3602,2385,-2032⟩) (.leaf ⟨4165,2454,-3617,2238,-2032⟩) (.leaf ⟨4158,2403,-3603,2323,-2056⟩) (.leaf ⟨4161,2541,-3615,2184,-2057⟩)) (.branch (.leaf ⟨4149,2211,-3567,2555,-2077⟩) (.leaf ⟨4152,2350,-3585,2406,-2079⟩) (.leaf ⟨4145,2294,-3564,2494,-2101⟩) (.leaf ⟨4148,2429,-3580,2349,-2103⟩)) (.branch (.leaf ⟨4155,2486,-3599,2264,-2080⟩) (.leaf ⟨4158,2621,-3609,2129,-2082⟩) (.leaf ⟨4151,2563,-3591,2211,-2105⟩) (.leaf ⟨4154,2695,-3599,2080,-2107⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012310 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4179,2189,-3610,2351,-1937⟩) (.leaf ⟨4183,2337,-3627,2202,-1936⟩) (.leaf ⟨4177,2300,-3620,2282,-1960⟩) (.leaf ⟨4180,2445,-3634,2140,-1960⟩)) (.branch (.leaf ⟨4186,2483,-3638,2063,-1935⟩) (.leaf ⟨4189,2627,-3646,1929,-1935⟩) (.leaf ⟨4183,2589,-3644,2005,-1960⟩) (.leaf ⟨4186,2731,-3649,1876,-1960⟩)) (.branch (.leaf ⟨4174,2404,-3627,2219,-1984⟩) (.leaf ⟨4177,2547,-3638,2082,-1984⟩) (.leaf ⟨4171,2502,-3629,2159,-2008⟩) (.leaf ⟨4174,2643,-3638,2026,-2009⟩)) (.branch (.leaf ⟨4180,2688,-3645,1950,-1985⟩) (.leaf ⟨4183,2828,-3648,1825,-1986⟩) (.leaf ⟨4177,2781,-3643,1899,-2010⟩) (.leaf ⟨4179,2919,-3644,1780,-2012⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012311 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4192,2769,-3649,1802,-1936⟩) (.leaf ⟨4195,2910,-3647,1679,-1937⟩) (.leaf ⟨4189,2871,-3649,1752,-1962⟩) (.leaf ⟨4192,3009,-3645,1633,-1964⟩)) (.branch (.leaf ⟨4198,3048,-3640,1561,-1940⟩) (.leaf ⟨4200,3185,-3629,1449,-1944⟩) (.leaf ⟨4194,3146,-3637,1521,-1967⟩) (.leaf ⟨4197,3281,-3624,1410,-1971⟩)) (.branch (.leaf ⟨4186,2966,-3646,1705,-1988⟩) (.leaf ⟨4188,3102,-3640,1592,-1990⟩) (.leaf ⟨4182,3054,-3640,1664,-2014⟩) (.leaf ⟨4185,3189,-3632,1552,-2017⟩)) (.branch (.leaf ⟨4191,3237,-3630,1481,-1994⟩) (.leaf ⟨4193,3370,-3615,1377,-1999⟩) (.leaf ⟨4187,3321,-3619,1447,-2022⟩) (.leaf ⟨4189,3452,-3603,1346,-2027⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012312 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4168,2593,-3628,2103,-2033⟩) (.leaf ⟨4170,2731,-3635,1976,-2034⟩) (.leaf ⟨4164,2678,-3623,2052,-2058⟩) (.leaf ⟨4167,2813,-3628,1927,-2060⟩)) (.branch (.leaf ⟨4173,2868,-3637,1853,-2036⟩) (.leaf ⟨4176,3003,-3636,1735,-2038⟩) (.leaf ⟨4169,2947,-3628,1810,-2062⟩) (.leaf ⟨4172,3079,-3624,1696,-2065⟩)) (.branch (.leaf ⟨4160,2755,-3615,2005,-2083⟩) (.leaf ⟨4163,2888,-3617,1883,-2085⟩) (.leaf ⟨4157,2826,-3602,1957,-2109⟩) (.leaf ⟨4159,2956,-3602,1842,-2112⟩)) (.branch (.leaf ⟨4166,3019,-3615,1768,-2088⟩) (.leaf ⟨4168,3149,-3609,1660,-2091⟩) (.leaf ⟨4162,3084,-3598,1731,-2115⟩) (.leaf ⟨4164,3212,-3590,1626,-2118⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012313 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4178,3136,-3630,1625,-2041⟩) (.leaf ⟨4181,3268,-3620,1517,-2045⟩) (.leaf ⟨4174,3210,-3616,1590,-2068⟩) (.leaf ⟨4177,3340,-3604,1485,-2072⟩)) (.branch (.leaf ⟨4183,3398,-3606,1416,-2049⟩) (.leaf ⟨4185,3527,-3587,1317,-2055⟩) (.leaf ⟨4179,3469,-3588,1387,-2077⟩) (.leaf ⟨4181,3596,-3569,1291,-2084⟩)) (.branch (.leaf ⟨4170,3278,-3599,1557,-2095⟩) (.leaf ⟨4173,3406,-3585,1456,-2100⟩) (.leaf ⟨4166,3338,-3578,1527,-2123⟩) (.leaf ⟨4168,3464,-3563,1430,-2128⟩)) (.branch (.leaf ⟨4175,3532,-3568,1360,-2106⟩) (.leaf ⟨4177,3657,-3546,1268,-2112⟩) (.leaf ⟨4171,3589,-3544,1336,-2134⟩) (.leaf ⟨4173,3712,-3521,1247,-2141⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012320 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4126,-602,-2798,3104,-2108⟩) (.leaf ⟨4132,-578,-2835,2912,-2114⟩) (.leaf ⟨4124,-584,-2786,3022,-2131⟩) (.leaf ⟨4129,-559,-2823,2839,-2138⟩)) (.branch (.leaf ⟨4136,2102,-3521,2740,-2119⟩) (.leaf ⟨4139,2236,-3541,2582,-2122⟩) (.leaf ⟨4132,2177,-3516,2676,-2142⟩) (.leaf ⟨4135,2309,-3534,2522,-2146⟩)) (.branch (.leaf ⟨4122,-565,-2774,2942,-2155⟩) (.leaf ⟨4126,2117,-3488,2769,-2162⟩) (.leaf ⟨4119,2055,-3459,2870,-2179⟩) (.leaf ⟨4122,2182,-3479,2706,-2186⟩)) (.branch (.leaf ⟨4129,2246,-3507,2610,-2166⟩) (.leaf ⟨4131,2374,-3522,2464,-2170⟩) (.leaf ⟨4125,2308,-3495,2551,-2191⟩) (.leaf ⟨4128,2433,-3508,2406,-2195⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012321 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4142,2370,-3558,2432,-2125⟩) (.leaf ⟨4145,2502,-3571,2291,-2127⟩) (.leaf ⟨4138,2439,-3548,2376,-2149⟩) (.leaf ⟨4141,2567,-3558,2239,-2152⟩)) (.branch (.leaf ⟨4147,2632,-3580,2161,-2130⟩) (.leaf ⟨4150,2761,-3585,2034,-2132⟩) (.leaf ⟨4143,2695,-3564,2113,-2155⟩) (.leaf ⟨4146,2821,-3567,1991,-2158⟩)) (.branch (.leaf ⟨4134,2501,-3534,2323,-2174⟩) (.leaf ⟨4137,2627,-3542,2191,-2177⟩) (.leaf ⟨4130,2557,-3517,2273,-2199⟩) (.leaf ⟨4133,2680,-3522,2145,-2203⟩)) (.branch (.leaf ⟨4139,2751,-3546,2069,-2180⟩) (.leaf ⟨4142,2875,-3547,1951,-2184⟩) (.leaf ⟨4135,2801,-3524,2027,-2206⟩) (.leaf ⟨4138,2922,-3523,1913,-2210⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012322 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4115,2118,-3448,2805,-2203⟩) (.leaf ⟨4118,2242,-3466,2645,-2210⟩) (.leaf ⟨4111,2175,-3434,2742,-2227⟩) (.leaf ⟨4114,2295,-3449,2586,-2234⟩)) (.branch (.leaf ⟨4121,2365,-3479,2495,-2215⟩) (.leaf ⟨4123,2486,-3489,2357,-2220⟩) (.leaf ⟨4117,2415,-3460,2441,-2240⟩) (.leaf ⟨4119,2534,-3468,2308,-2245⟩)) (.branch (.leaf ⟨4107,2226,-3417,2682,-2252⟩) (.leaf ⟨4110,2343,-3429,2531,-2259⟩) (.leaf ⟨4103,2271,-3397,2624,-2277⟩) (.leaf ⟨4106,2386,-3406,2477,-2284⟩)) (.branch (.leaf ⟨4112,2460,-3438,2393,-2265⟩) (.leaf ⟨4115,2575,-3444,2261,-2270⟩) (.leaf ⟨4108,2499,-3413,2344,-2290⟩) (.leaf ⟨4110,2612,-3417,2220,-2295⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012323 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4126,2607,-3496,2225,-2224⟩) (.leaf ⟨4128,2727,-3499,2104,-2228⟩) (.leaf ⟨4122,2651,-3472,2180,-2249⟩) (.leaf ⟨4124,2768,-3474,2063,-2254⟩)) (.branch (.leaf ⟨4131,2846,-3499,1987,-2232⟩) (.leaf ⟨4133,2964,-3496,1880,-2236⟩) (.leaf ⟨4126,2885,-3472,1953,-2258⟩) (.leaf ⟨4129,3000,-3467,1847,-2262⟩)) (.branch (.leaf ⟨4117,2690,-3446,2141,-2275⟩) (.leaf ⟨4120,2804,-3446,2025,-2279⟩) (.leaf ⟨4113,2724,-3418,2101,-2300⟩) (.leaf ⟨4115,2836,-3415,1992,-2305⟩)) (.branch (.leaf ⟨4122,2918,-3442,1919,-2284⟩) (.leaf ⟨4124,3032,-3435,1818,-2288⟩) (.leaf ⟨4117,2947,-3410,1889,-2310⟩) (.leaf ⟨4119,3058,-3402,1792,-2314⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012330 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4153,2890,-3586,1915,-2135⟩) (.leaf ⟨4155,3017,-3584,1804,-2138⟩) (.leaf ⟨4148,2947,-3566,1878,-2161⟩) (.leaf ⟨4151,3071,-3562,1769,-2164⟩)) (.branch (.leaf ⟨4157,3143,-3578,1698,-2141⟩) (.leaf ⟨4160,3268,-3568,1595,-2145⟩) (.leaf ⟨4153,3195,-3554,1666,-2168⟩) (.leaf ⟨4155,3318,-3543,1569,-2173⟩)) (.branch (.leaf ⟨4144,2998,-3544,1841,-2187⟩) (.leaf ⟨4146,3120,-3537,1738,-2191⟩) (.leaf ⟨4140,3043,-3518,1807,-2213⟩) (.leaf ⟨4142,3162,-3510,1707,-2217⟩)) (.branch (.leaf ⟨4149,3241,-3528,1637,-2195⟩) (.leaf ⟨4151,3362,-3515,1543,-2200⟩) (.leaf ⟨4144,3281,-3499,1612,-2222⟩) (.leaf ⟨4146,3399,-3484,1520,-2227⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012331 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4162,3392,-3555,1499,-2150⟩) (.leaf ⟨4164,3516,-3538,1406,-2156⟩) (.leaf ⟨4158,3440,-3528,1474,-2178⟩) (.leaf ⟨4160,3561,-3510,1384,-2184⟩)) (.branch (.leaf ⟨4166,3638,-3517,1316,-2162⟩) (.leaf ⟨4168,3760,-3493,1230,-2169⟩) (.leaf ⟨4162,3682,-3488,1297,-2190⟩) (.leaf ⟨4164,3802,-3463,1213,-2198⟩)) (.branch (.leaf ⟨4153,3482,-3498,1452,-2205⟩) (.leaf ⟨4155,3601,-3479,1365,-2212⟩) (.leaf ⟨4148,3517,-3467,1432,-2233⟩) (.leaf ⟨4150,3635,-3446,1348,-2240⟩)) (.branch (.leaf ⟨4157,3720,-3456,1281,-2219⟩) (.leaf ⟨4159,3838,-3429,1199,-2227⟩) (.leaf ⟨4152,3752,-3421,1266,-2247⟩) (.leaf ⟨4154,3868,-3394,1187,-2256⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012332 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4135,3082,-3490,1778,-2240⟩) (.leaf ⟨4137,3199,-3480,1681,-2244⟩) (.leaf ⟨4131,3116,-3459,1749,-2266⟩) (.leaf ⟨4133,3230,-3448,1655,-2271⟩)) (.branch (.leaf ⟨4140,3316,-3467,1587,-2249⟩) (.leaf ⟨4142,3432,-3451,1498,-2255⟩) (.leaf ⟨4135,3345,-3434,1566,-2276⟩) (.leaf ⟨4137,3459,-3416,1480,-2282⟩)) (.branch (.leaf ⟨4126,3144,-3426,1723,-2293⟩) (.leaf ⟨4128,3257,-3413,1633,-2298⟩) (.leaf ⟨4121,3169,-3391,1700,-2319⟩) (.leaf ⟨4123,3279,-3377,1613,-2324⟩)) (.branch (.leaf ⟨4130,3370,-3398,1546,-2303⟩) (.leaf ⟨4132,3482,-3380,1463,-2309⟩) (.leaf ⟨4125,3390,-3361,1529,-2330⟩) (.leaf ⟨4127,3500,-3341,1448,-2337⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012333 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4144,3548,-3432,1414,-2261⟩) (.leaf ⟨4146,3663,-3410,1332,-2268⟩) (.leaf ⟨4139,3573,-3396,1398,-2288⟩) (.leaf ⟨4141,3687,-3373,1318,-2296⟩)) (.branch (.leaf ⟨4147,3779,-3385,1253,-2275⟩) (.leaf ⟨4149,3893,-3356,1176,-2284⟩) (.leaf ⟨4143,3800,-3347,1241,-2304⟩) (.leaf ⟨4144,3914,-3317,1167,-2313⟩)) (.branch (.leaf ⟨4134,3594,-3358,1384,-2316⟩) (.leaf ⟨4136,3706,-3334,1306,-2324⟩) (.leaf ⟨4129,3610,-3319,1371,-2344⟩) (.leaf ⟨4131,3721,-3294,1296,-2351⟩)) (.branch (.leaf ⟨4138,3818,-3307,1231,-2332⟩) (.leaf ⟨4140,3929,-3277,1158,-2341⟩) (.leaf ⟨4133,3831,-3266,1223,-2360⟩) (.leaf ⟨4135,3941,-3235,1152,-2369⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013000 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4239,1364,-3500,2382,-1576⟩) (.leaf ⟨4243,1503,-3505,2225,-1571⟩) (.leaf ⟨4237,1482,-3507,2296,-1594⟩) (.leaf ⟨4241,1623,-3511,2140,-1590⟩)) (.branch (.leaf ⟨4246,1642,-3505,2074,-1567⟩) (.leaf ⟨4250,1780,-3502,1922,-1565⟩) (.leaf ⟨4245,1763,-3511,1987,-1586⟩) (.leaf ⟨4248,1902,-3506,1841,-1585⟩)) (.branch (.leaf ⟨4236,1604,-3515,2207,-1612⟩) (.leaf ⟨4239,1745,-3518,2057,-1609⟩) (.leaf ⟨4234,1728,-3524,2125,-1632⟩) (.leaf ⟨4238,1871,-3526,1973,-1629⟩)) (.branch (.leaf ⟨4243,1886,-3517,1906,-1606⟩) (.leaf ⟨4246,2026,-3511,1762,-1605⟩) (.leaf ⟨4241,2013,-3524,1828,-1627⟩) (.leaf ⟨4244,2153,-3517,1686,-1627⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013001 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4253,1918,-3493,1776,-1564⟩) (.leaf ⟨4256,2054,-3480,1633,-1564⟩) (.leaf ⟨4251,2040,-3496,1697,-1584⟩) (.leaf ⟨4254,2176,-3482,1556,-1586⟩)) (.branch (.leaf ⟨4259,2188,-3463,1492,-1567⟩) (.leaf ⟨4262,2321,-3441,1354,-1571⟩) (.leaf ⟨4257,2311,-3464,1418,-1589⟩) (.leaf ⟨4260,2444,-3440,1282,-1593⟩)) (.branch (.leaf ⟨4249,2164,-3500,1621,-1606⟩) (.leaf ⟨4252,2301,-3485,1482,-1608⟩) (.leaf ⟨4248,2291,-3505,1544,-1628⟩) (.leaf ⟨4250,2428,-3488,1412,-1631⟩)) (.branch (.leaf ⟨4255,2436,-3465,1346,-1612⟩) (.leaf ⟨4258,2568,-3440,1213,-1617⟩) (.leaf ⟨4253,2562,-3467,1279,-1635⟩) (.leaf ⟨4256,2694,-3440,1149,-1641⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013002 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4233,1856,-3535,2041,-1652⟩) (.leaf ⟨4236,1999,-3535,1895,-1650⟩) (.leaf ⟨4231,1986,-3546,1963,-1673⟩) (.leaf ⟨4234,2129,-3545,1820,-1672⟩)) (.branch (.leaf ⟨4239,2141,-3532,1753,-1649⟩) (.leaf ⟨4242,2281,-3523,1613,-1649⟩) (.leaf ⟨4237,2271,-3540,1680,-1671⟩) (.leaf ⟨4240,2411,-3530,1544,-1672⟩)) (.branch (.leaf ⟨4229,2116,-3557,1888,-1695⟩) (.leaf ⟨4232,2260,-3555,1748,-1694⟩) (.leaf ⟨4227,2248,-3568,1816,-1717⟩) (.leaf ⟨4230,2391,-3565,1679,-1717⟩)) (.branch (.leaf ⟨4235,2402,-3548,1611,-1694⟩) (.leaf ⟨4238,2541,-3537,1478,-1696⟩) (.leaf ⟨4233,2532,-3557,1546,-1718⟩) (.leaf ⟨4236,2671,-3543,1416,-1721⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013003 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4246,2420,-3510,1474,-1651⟩) (.leaf ⟨4248,2556,-3492,1344,-1655⟩) (.leaf ⟨4243,2549,-3515,1411,-1675⟩) (.leaf ⟨4246,2684,-3495,1281,-1679⟩)) (.branch (.leaf ⟨4251,2689,-3468,1214,-1660⟩) (.leaf ⟨4254,2821,-3440,1087,-1666⟩) (.leaf ⟨4249,2818,-3470,1154,-1685⟩) (.leaf ⟨4251,2948,-3441,1033,-1693⟩)) (.branch (.leaf ⟨4241,2679,-3520,1348,-1700⟩) (.leaf ⟨4244,2813,-3499,1221,-1704⟩) (.leaf ⟨4239,2808,-3525,1289,-1725⟩) (.leaf ⟨4242,2942,-3502,1165,-1730⟩)) (.branch (.leaf ⟨4247,2946,-3472,1098,-1711⟩) (.leaf ⟨4249,3075,-3441,979,-1719⟩) (.leaf ⟨4244,3073,-3474,1048,-1738⟩) (.leaf ⟨4246,3201,-3441,932,-1747⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013010 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4265,2452,-3414,1219,-1576⟩) (.leaf ⟨4268,2581,-3382,1085,-1584⟩) (.leaf ⟨4263,2574,-3412,1149,-1600⟩) (.leaf ⟨4266,2703,-3379,1018,-1608⟩)) (.branch (.leaf ⟨4270,2708,-3345,958,-1594⟩) (.leaf ⟨4273,2832,-3304,829,-1605⟩) (.leaf ⟨4268,2829,-3340,893,-1618⟩) (.leaf ⟨4270,2952,-3297,770,-1631⟩)) (.branch (.leaf ⟨4261,2698,-3410,1083,-1624⟩) (.leaf ⟨4263,2826,-3375,958,-1633⟩) (.leaf ⟨4259,2823,-3409,1021,-1649⟩) (.leaf ⟨4261,2950,-3372,899,-1659⟩)) (.branch (.leaf ⟨4266,2951,-3336,833,-1644⟩) (.leaf ⟨4268,3073,-3291,712,-1657⟩) (.leaf ⟨4263,3074,-3331,779,-1671⟩) (.leaf ⟨4266,3195,-3285,659,-1684⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013011 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4275,2954,-3257,705,-1619⟩) (.leaf ⟨4277,3073,-3206,584,-1635⟩) (.leaf ⟨4273,3073,-3249,646,-1645⟩) (.leaf ⟨4275,3191,-3196,527,-1661⟩)) (.branch (.leaf ⟨4279,3189,-3149,464,-1653⟩) (.leaf ⟨4281,3302,-3088,346,-1673⟩) (.leaf ⟨4277,3305,-3138,410,-1680⟩) (.leaf ⟨4279,3417,-3076,294,-1701⟩)) (.branch (.leaf ⟨4270,3193,-3242,594,-1672⟩) (.leaf ⟨4272,3309,-3187,477,-1689⟩) (.leaf ⟨4268,3314,-3234,543,-1700⟩) (.leaf ⟨4270,3429,-3178,429,-1717⟩)) (.branch (.leaf ⟨4274,3423,-3128,362,-1708⟩) (.leaf ⟨4276,3533,-3063,249,-1730⟩) (.leaf ⟨4272,3540,-3117,317,-1737⟩) (.leaf ⟨4273,3649,-3051,208,-1759⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013012 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4256,2949,-3407,966,-1675⟩) (.leaf ⟨4259,3075,-3370,844,-1685⟩) (.leaf ⟨4254,3076,-3406,911,-1702⟩) (.leaf ⟨4256,3200,-3367,795,-1713⟩)) (.branch (.leaf ⟨4261,3198,-3327,727,-1698⟩) (.leaf ⟨4263,3318,-3279,612,-1712⟩) (.leaf ⟨4258,3322,-3322,681,-1726⟩) (.leaf ⟨4261,3441,-3273,566,-1741⟩)) (.branch (.leaf ⟨4251,3202,-3405,864,-1729⟩) (.leaf ⟨4254,3325,-3364,748,-1741⟩) (.leaf ⟨4249,3327,-3403,817,-1757⟩) (.leaf ⟨4251,3449,-3360,707,-1770⟩)) (.branch (.leaf ⟨4256,3445,-3317,636,-1754⟩) (.leaf ⟨4258,3563,-3266,527,-1770⟩) (.leaf ⟨4253,3568,-3312,598,-1784⟩) (.leaf ⟨4255,3684,-3259,491,-1800⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013013 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4265,3435,-3226,499,-1728⟩) (.leaf ⟨4267,3548,-3169,387,-1747⟩) (.leaf ⟨4262,3556,-3218,458,-1758⟩) (.leaf ⟨4264,3668,-3159,349,-1777⟩)) (.branch (.leaf ⟨4269,3658,-3106,278,-1767⟩) (.leaf ⟨4271,3765,-3039,169,-1789⟩) (.leaf ⟨4266,3776,-3095,242,-1797⟩) (.leaf ⟨4268,3881,-3026,137,-1820⟩)) (.branch (.leaf ⟨4260,3676,-3210,419,-1787⟩) (.leaf ⟨4262,3787,-3150,313,-1807⟩) (.leaf ⟨4257,3796,-3202,386,-1818⟩) (.leaf ⟨4259,3905,-3140,283,-1838⟩)) (.branch (.leaf ⟨4264,3894,-3084,209,-1828⟩) (.leaf ⟨4265,3997,-3014,108,-1852⟩) (.leaf ⟨4261,4010,-3072,181,-1860⟩) (.leaf ⟨4262,4112,-3001,82,-1884⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013020 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4225,2379,-3580,1748,-1740⟩) (.leaf ⟨4228,2522,-3574,1614,-1741⟩) (.leaf ⟨4223,2509,-3590,1682,-1764⟩) (.leaf ⟨4226,2651,-3583,1552,-1766⟩)) (.branch (.leaf ⟨4231,2662,-3564,1483,-1743⟩) (.leaf ⟨4234,2800,-3549,1357,-1746⟩) (.leaf ⟨4229,2790,-3571,1425,-1768⟩) (.leaf ⟨4231,2927,-3555,1305,-1772⟩)) (.branch (.leaf ⟨4220,2636,-3600,1624,-1789⟩) (.leaf ⟨4223,2777,-3591,1497,-1791⟩) (.leaf ⟨4218,2761,-3608,1566,-1814⟩) (.leaf ⟨4221,2901,-3597,1442,-1817⟩)) (.branch (.leaf ⟨4226,2916,-3577,1373,-1794⟩) (.leaf ⟨4229,3052,-3559,1253,-1799⟩) (.leaf ⟨4223,3039,-3581,1325,-1821⟩) (.leaf ⟨4226,3173,-3561,1208,-1826⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013021 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4236,2936,-3529,1236,-1751⟩) (.leaf ⟨4239,3069,-3505,1116,-1757⟩) (.leaf ⟨4234,3062,-3533,1185,-1778⟩) (.leaf ⟨4236,3194,-3506,1070,-1785⟩)) (.branch (.leaf ⟨4242,3199,-3475,999,-1765⟩) (.leaf ⟨4244,3326,-3440,887,-1775⟩) (.leaf ⟨4239,3323,-3475,956,-1793⟩) (.leaf ⟨4241,3449,-3438,847,-1804⟩)) (.branch (.leaf ⟨4231,3185,-3535,1139,-1805⟩) (.leaf ⟨4234,3316,-3507,1026,-1813⟩) (.leaf ⟨4228,3306,-3536,1097,-1833⟩) (.leaf ⟨4231,3435,-3506,987,-1841⟩)) (.branch (.leaf ⟨4236,3444,-3473,917,-1822⟩) (.leaf ⟨4238,3569,-3435,811,-1833⟩) (.leaf ⟨4233,3562,-3471,881,-1851⟩) (.leaf ⟨4235,3685,-3431,778,-1863⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013022 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4215,2883,-3614,1514,-1840⟩) (.leaf ⟨4218,3021,-3601,1394,-1843⟩) (.leaf ⟨4212,3000,-3618,1465,-1866⟩) (.leaf ⟨4215,3137,-3603,1349,-1870⟩)) (.branch (.leaf ⟨4220,3157,-3584,1280,-1848⟩) (.leaf ⟨4223,3291,-3562,1167,-1854⟩) (.leaf ⟨4217,3272,-3584,1238,-1876⟩) (.leaf ⟨4220,3404,-3560,1128,-1882⟩)) (.branch (.leaf ⟨4209,3112,-3619,1420,-1893⟩) (.leaf ⟨4212,3248,-3603,1307,-1898⟩) (.leaf ⟨4206,3219,-3618,1378,-1920⟩) (.leaf ⟨4209,3353,-3600,1269,-1926⟩)) (.branch (.leaf ⟨4214,3381,-3582,1200,-1904⟩) (.leaf ⟨4217,3512,-3556,1093,-1911⟩) (.leaf ⟨4211,3484,-3577,1165,-1932⟩) (.leaf ⟨4213,3614,-3550,1063,-1940⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013023 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4225,3422,-3535,1059,-1861⟩) (.leaf ⟨4228,3550,-3503,952,-1870⟩) (.leaf ⟨4222,3534,-3532,1024,-1890⟩) (.leaf ⟨4224,3661,-3498,922,-1900⟩)) (.branch (.leaf ⟨4230,3676,-3466,849,-1881⟩) (.leaf ⟨4232,3798,-3425,749,-1893⟩) (.leaf ⟨4227,3785,-3460,820,-1911⟩) (.leaf ⟨4229,3906,-3417,723,-1923⟩)) (.branch (.leaf ⟨4219,3640,-3526,992,-1920⟩) (.leaf ⟨4221,3766,-3491,893,-1930⟩) (.leaf ⟨4215,3741,-3518,965,-1949⟩) (.leaf ⟨4218,3866,-3482,867,-1960⟩)) (.branch (.leaf ⟨4223,3889,-3452,796,-1941⟩) (.leaf ⟨4225,4010,-3407,701,-1954⟩) (.leaf ⟨4220,3988,-3441,773,-1972⟩) (.leaf ⟨4222,4107,-3395,680,-1985⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013030 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4246,3450,-3400,777,-1786⟩) (.leaf ⟨4248,3571,-3356,669,-1799⟩) (.leaf ⟨4243,3572,-3397,740,-1816⟩) (.leaf ⟨4245,3691,-3351,635,-1829⟩)) (.branch (.leaf ⟨4250,3689,-3306,563,-1814⟩) (.leaf ⟨4252,3803,-3252,459,-1831⟩) (.leaf ⟨4247,3808,-3300,532,-1845⟩) (.leaf ⟨4249,3921,-3244,431,-1862⟩)) (.branch (.leaf ⟨4240,3690,-3392,707,-1845⟩) (.leaf ⟨4242,3809,-3345,605,-1860⟩) (.leaf ⟨4237,3806,-3387,677,-1876⟩) (.leaf ⟨4239,3923,-3337,578,-1890⟩)) (.branch (.leaf ⟨4244,3924,-3292,505,-1876⟩) (.leaf ⟨4246,4036,-3235,406,-1893⟩) (.leaf ⟨4241,4037,-3283,480,-1907⟩) (.leaf ⟨4243,4148,-3224,384,-1925⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013031 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4254,3914,-3193,357,-1849⟩) (.leaf ⟨4256,4022,-3129,256,-1870⟩) (.leaf ⟨4251,4030,-3183,331,-1881⟩) (.leaf ⟨4253,4136,-3118,233,-1902⟩)) (.branch (.leaf ⟨4258,4125,-3060,157,-1892⟩) (.leaf ⟨4259,4225,-2987,61,-1916⟩) (.leaf ⟨4255,4238,-3048,136,-1924⟩) (.leaf ⟨4256,4337,-2973,42,-1949⟩)) (.branch (.leaf ⟨4248,4144,-3173,309,-1913⟩) (.leaf ⟨4250,4249,-3106,213,-1934⟩) (.leaf ⟨4245,4255,-3161,290,-1945⟩) (.leaf ⟨4247,4358,-3093,196,-1967⟩)) (.branch (.leaf ⟨4252,4350,-3034,119,-1957⟩) (.leaf ⟨4253,4446,-2958,27,-1982⟩) (.leaf ⟨4248,4458,-3020,106,-1991⟩) (.leaf ⟨4250,4554,-2943,15,-2016⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013032 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4234,3918,-3379,650,-1906⟩) (.leaf ⟨4236,4034,-3328,554,-1922⟩) (.leaf ⟨4231,4025,-3370,627,-1937⟩) (.leaf ⟨4233,4140,-3318,533,-1953⟩)) (.branch (.leaf ⟨4238,4147,-3273,459,-1939⟩) (.leaf ⟨4240,4256,-3213,365,-1957⟩) (.leaf ⟨4234,4252,-3261,442,-1971⟩) (.leaf ⟨4236,4361,-3200,351,-1990⟩)) (.branch (.leaf ⟨4227,4127,-3359,608,-1969⟩) (.leaf ⟨4229,4241,-3305,516,-1985⟩) (.leaf ⟨4224,4224,-3345,590,-2000⟩) (.leaf ⟨4225,4338,-3291,502,-2017⟩)) (.branch (.leaf ⟨4231,4353,-3247,426,-2003⟩) (.leaf ⟨4233,4460,-3185,337,-2022⟩) (.leaf ⟨4227,4448,-3232,414,-2035⟩) (.leaf ⟨4229,4555,-3168,328,-2055⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013033 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4242,4362,-3148,273,-1978⟩) (.leaf ⟨4243,4465,-3079,184,-2000⟩) (.leaf ⟨4238,4466,-3134,261,-2011⟩) (.leaf ⟨4240,4567,-3063,172,-2033⟩)) (.branch (.leaf ⟨4245,4563,-3005,94,-2024⟩) (.leaf ⟨4247,4658,-2926,5,-2050⟩) (.leaf ⟨4242,4665,-2988,85,-2057⟩) (.leaf ⟨4243,4758,-2908,-1,-2084⟩)) (.branch (.leaf ⟨4235,4565,-3118,250,-2043⟩) (.leaf ⟨4236,4666,-3046,164,-2066⟩) (.leaf ⟨4231,4659,-3100,242,-2077⟩) (.leaf ⟨4233,4759,-3027,158,-2100⟩)) (.branch (.leaf ⟨4238,4762,-2970,79,-2091⟩) (.leaf ⟨4240,4855,-2889,-6,-2117⟩) (.leaf ⟨4234,4855,-2950,75,-2125⟩) (.leaf ⟨4236,4948,-2869,-8,-2151⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013100 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4283,3413,-3021,229,-1696⟩) (.leaf ⟨4285,3520,-2950,114,-1720⟩) (.leaf ⟨4280,3526,-3008,182,-1724⟩) (.leaf ⟨4282,3631,-2935,69,-1749⟩)) (.branch (.leaf ⟨4286,3623,-2874,3,-1748⟩) (.leaf ⟨4288,3724,-2793,-110,-1777⟩) (.leaf ⟨4284,3733,-2858,-42,-1777⟩) (.leaf ⟨4285,3831,-2775,-150,-1807⟩)) (.branch (.leaf ⟨4278,3640,-2994,137,-1753⟩) (.leaf ⟨4280,3743,-2920,27,-1779⟩) (.leaf ⟨4275,3754,-2981,99,-1783⟩) (.leaf ⟨4277,3855,-2905,-9,-1809⟩)) (.branch (.leaf ⟨4281,3843,-2841,-80,-1807⟩) (.leaf ⟨4283,3939,-2757,-187,-1837⟩) (.leaf ⟨4279,3953,-2825,-115,-1838⟩) (.leaf ⟨4280,4048,-2740,-219,-1869⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013101 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2304,2336⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4290,3821,-2706,-221,-1809⟩) (.leaf ⟨4291,3914,-2615,-328,-1843⟩) (.leaf ⟨4287,3926,-2688,-258,-1839⟩) (.leaf ⟨4288,4017,-2596,-364,-1874⟩)) (.branch (.leaf ⟨4292,4004,-2520,-435,-1881⟩) (.leaf ⟨4293,4090,-2419,-540,-1920⟩) (.leaf ⟨4290,4105,-2499,-470,-1911⟩) (.leaf ⟨4291,4188,-2397,-573,-1951⟩)) (.branch (.leaf ⟨4284,4032,-2669,-292,-1870⟩) (.leaf ⟨4286,4121,-2576,-397,-1905⟩) (.leaf ⟨4282,4138,-2650,-323,-1902⟩) (.leaf ⟨4283,4225,-2555,-424,-1937⟩)) (.branch (.leaf ⟨4287,4206,-2477,-499,-1943⟩) (.leaf ⟨4288,4288,-2375,-600,-1983⟩) (.leaf ⟨4284,4308,-2456,-524,-1975⟩) (.leaf ⟨4285,4387,-2352,-623,-2015⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013102 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4273,3868,-2967,63,-1814⟩) (.leaf ⟨4274,3968,-2890,-41,-1841⟩) (.leaf ⟨4270,3983,-2953,32,-1845⟩) (.leaf ⟨4271,4080,-2874,-69,-1872⟩)) (.branch (.leaf ⟨4276,4064,-2808,-145,-1869⟩) (.leaf ⟨4277,4156,-2722,-246,-1901⟩) (.leaf ⟨4273,4174,-2791,-170,-1902⟩) (.leaf ⟨4274,4264,-2704,-269,-1933⟩)) (.branch (.leaf ⟨4267,4096,-2939,6,-1877⟩) (.leaf ⟨4269,4192,-2859,-94,-1905⟩) (.leaf ⟨4264,4209,-2924,-17,-1910⟩) (.leaf ⟨4266,4303,-2843,-115,-1937⟩)) (.branch (.leaf ⟨4270,4284,-2774,-192,-1934⟩) (.leaf ⟨4272,4372,-2685,-290,-1966⟩) (.leaf ⟨4267,4393,-2757,-210,-1968⟩) (.leaf ⟨4269,4479,-2667,-306,-2000⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013103 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2336,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4279,4244,-2631,-348,-1934⟩) (.leaf ⟨4280,4329,-2535,-447,-1970⟩) (.leaf ⟨4276,4350,-2611,-369,-1967⟩) (.leaf ⟨4277,4433,-2514,-466,-2003⟩)) (.branch (.leaf ⟨4281,4409,-2435,-545,-2008⟩) (.leaf ⟨4282,4486,-2330,-642,-2049⟩) (.leaf ⟨4278,4511,-2413,-562,-2041⟩) (.leaf ⟨4279,4585,-2307,-657,-2082⟩)) (.branch (.leaf ⟨4273,4456,-2592,-386,-2000⟩) (.leaf ⟨4274,4536,-2494,-481,-2037⟩) (.leaf ⟨4270,4561,-2572,-400,-2034⟩) (.leaf ⟨4271,4639,-2473,-493,-2071⟩)) (.branch (.leaf ⟨4275,4612,-2391,-575,-2075⟩) (.leaf ⟨4276,4683,-2284,-668,-2116⟩) (.leaf ⟨4272,4712,-2369,-585,-2110⟩) (.leaf ⟨4273,4782,-2261,-676,-2151⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013120 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4261,4321,-2909,-36,-1943⟩) (.leaf ⟨4263,4413,-2827,-132,-1971⟩) (.leaf ⟨4258,4431,-2894,-52,-1976⟩) (.leaf ⟨4260,4522,-2810,-146,-2004⟩)) (.branch (.leaf ⟨4264,4501,-2740,-225,-2001⟩) (.leaf ⟨4265,4585,-2648,-318,-2034⟩) (.leaf ⟨4261,4608,-2721,-237,-2035⟩) (.leaf ⟨4262,4690,-2629,-328,-2068⟩)) (.branch (.leaf ⟨4255,4539,-2878,-65,-2009⟩) (.leaf ⟨4256,4628,-2793,-155,-2039⟩) (.leaf ⟨4252,4645,-2861,-75,-2043⟩) (.leaf ⟨4253,4733,-2774,-164,-2073⟩)) (.branch (.leaf ⟨4258,4713,-2703,-246,-2069⟩) (.leaf ⟨4259,4793,-2609,-334,-2103⟩) (.leaf ⟨4254,4816,-2684,-251,-2104⟩) (.leaf ⟨4256,4895,-2589,-338,-2137⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013121 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2368,2400⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4267,4665,-2552,-411,-2068⟩) (.leaf ⟨4268,4741,-2452,-502,-2105⟩) (.leaf ⟨4263,4768,-2532,-417,-2103⟩) (.leaf ⟨4265,4842,-2430,-507,-2140⟩)) (.branch (.leaf ⟨4269,4812,-2347,-592,-2144⟩) (.leaf ⟨4270,4879,-2238,-681,-2186⟩) (.leaf ⟨4266,4911,-2324,-595,-2179⟩) (.leaf ⟨4267,4976,-2214,-683,-2221⟩)) (.branch (.leaf ⟨4260,4870,-2511,-422,-2138⟩) (.leaf ⟨4261,4941,-2408,-509,-2175⟩) (.leaf ⟨4257,4969,-2489,-424,-2173⟩) (.leaf ⟨4258,5039,-2386,-510,-2210⟩)) (.branch (.leaf ⟨4262,5009,-2301,-596,-2214⟩) (.leaf ⟨4263,5071,-2190,-681,-2256⟩) (.leaf ⟨4259,5105,-2278,-594,-2249⟩) (.leaf ⟨4260,5166,-2166,-678,-2291⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013122 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4248,4748,-2843,-82,-2077⟩) (.leaf ⟨4250,4835,-2756,-169,-2107⟩) (.leaf ⟨4245,4848,-2824,-87,-2111⟩) (.leaf ⟨4246,4933,-2736,-171,-2141⟩)) (.branch (.leaf ⟨4251,4917,-2664,-255,-2138⟩) (.leaf ⟨4252,4994,-2568,-339,-2172⟩) (.leaf ⟨4247,5014,-2643,-255,-2173⟩) (.leaf ⟨4249,5091,-2546,-339,-2207⟩)) (.branch (.leaf ⟨4241,4944,-2804,-89,-2146⟩) (.leaf ⟨4242,5029,-2715,-172,-2176⟩) (.leaf ⟨4237,5036,-2783,-89,-2180⟩) (.leaf ⟨4239,5120,-2693,-171,-2210⟩)) (.branch (.leaf ⟨4244,5109,-2621,-254,-2208⟩) (.leaf ⟨4245,5184,-2523,-336,-2242⟩) (.leaf ⟨4240,5200,-2598,-251,-2242⟩) (.leaf ⟨4241,5275,-2500,-331,-2276⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013123 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2400,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4253,5067,-2467,-423,-2208⟩) (.leaf ⟨4254,5136,-2363,-507,-2245⟩) (.leaf ⟨4250,5163,-2445,-421,-2242⟩) (.leaf ⟨4251,5230,-2339,-503,-2280⟩)) (.leaf ⟨4294,5276,-2186,-649,-2319⟩) (.branch (.leaf ⟨4246,5255,-2421,-416,-2277⟩) (.leaf ⟨4247,5321,-2315,-497,-2315⟩) (.leaf ⟨4242,5345,-2397,-410,-2312⟩) (.leaf ⟨4243,5410,-2290,-489,-2350⟩)) (.leaf ⟨4288,5455,-2136,-627,-2390⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013200 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4203,3319,-3614,1340,-1948⟩) (.leaf ⟨4205,3452,-3594,1236,-1954⟩) (.leaf ⟨4199,3413,-3607,1306,-1976⟩) (.leaf ⟨4202,3544,-3585,1203,-1982⟩)) (.branch (.leaf ⟨4208,3582,-3570,1133,-1961⟩) (.leaf ⟨4210,3710,-3541,1034,-1969⟩) (.leaf ⟨4204,3673,-3559,1105,-1990⟩) (.leaf ⟨4206,3800,-3529,1010,-1999⟩)) (.branch (.leaf ⟨4196,3501,-3596,1274,-2004⟩) (.leaf ⟨4198,3630,-3573,1176,-2011⟩) (.leaf ⟨4192,3581,-3582,1246,-2033⟩) (.leaf ⟨4194,3709,-3558,1151,-2040⟩)) (.branch (.leaf ⟨4200,3758,-3545,1081,-2019⟩) (.leaf ⟨4202,3883,-3514,988,-2029⟩) (.leaf ⟨4196,3835,-3529,1059,-2049⟩) (.leaf ⟨4198,3959,-3496,969,-2059⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013201 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4212,3836,-3508,939,-1979⟩) (.leaf ⟨4214,3960,-3470,845,-1990⟩) (.leaf ⟨4208,3925,-3494,917,-2009⟩) (.leaf ⟨4210,4047,-3455,826,-2021⟩)) (.branch (.leaf ⟨4216,4081,-3428,754,-2003⟩) (.leaf ⟨4218,4199,-3381,664,-2017⟩) (.leaf ⟨4212,4167,-3412,737,-2034⟩) (.leaf ⟨4214,4285,-3364,650,-2048⟩)) (.branch (.leaf ⟨4204,4007,-3478,898,-2039⟩) (.leaf ⟨4206,4128,-3437,809,-2051⟩) (.leaf ⟨4200,4082,-3458,881,-2070⟩) (.leaf ⟨4202,4202,-3417,795,-2082⟩)) (.branch (.leaf ⟨4208,4247,-3393,723,-2065⟩) (.leaf ⟨4210,4364,-3344,638,-2080⟩) (.leaf ⟨4204,4321,-3371,711,-2096⟩) (.leaf ⟨4206,4437,-3322,628,-2111⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013202 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4188,3655,-3565,1221,-2062⟩) (.leaf ⟨4190,3781,-3539,1129,-2070⟩) (.leaf ⟨4184,3722,-3545,1198,-2091⟩) (.leaf ⟨4186,3846,-3517,1109,-2099⟩)) (.branch (.leaf ⟨4192,3906,-3509,1039,-2079⟩) (.leaf ⟨4194,4029,-3474,952,-2089⟩) (.leaf ⟨4188,3970,-3486,1022,-2108⟩) (.leaf ⟨4190,4091,-3450,937,-2119⟩)) (.branch (.leaf ⟨4179,3782,-3521,1179,-2120⟩) (.leaf ⟨4181,3905,-3493,1092,-2128⟩) (.leaf ⟨4175,3835,-3495,1160,-2149⟩) (.leaf ⟨4177,3956,-3465,1076,-2158⟩)) (.branch (.leaf ⟨4183,4026,-3460,1007,-2138⟩) (.leaf ⟨4185,4147,-3423,925,-2149⟩) (.leaf ⟨4179,4077,-3431,994,-2168⟩) (.leaf ⟨4181,4196,-3394,914,-2179⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013203 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4196,4150,-3436,866,-2100⟩) (.leaf ⟨4198,4270,-3394,783,-2113⟩) (.leaf ⟨4192,4211,-3411,854,-2131⟩) (.leaf ⟨4194,4330,-3368,772,-2144⟩)) (.branch (.leaf ⟨4200,4387,-3347,701,-2127⟩) (.leaf ⟨4202,4503,-3297,620,-2143⟩) (.leaf ⟨4196,4447,-3320,692,-2158⟩) (.leaf ⟨4197,4562,-3269,614,-2174⟩)) (.branch (.leaf ⟨4187,4266,-3383,844,-2161⟩) (.leaf ⟨4189,4384,-3339,764,-2175⟩) (.leaf ⟨4183,4314,-3352,835,-2192⟩) (.leaf ⟨4185,4431,-3307,758,-2205⟩)) (.branch (.leaf ⟨4191,4500,-3291,686,-2190⟩) (.leaf ⟨4193,4614,-3239,609,-2206⟩) (.leaf ⟨4187,4546,-3259,681,-2221⟩) (.leaf ⟨4189,4660,-3206,606,-2237⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013210 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4220,4315,-3330,576,-2032⟩) (.leaf ⟨4222,4428,-3274,489,-2049⟩) (.leaf ⟨4216,4400,-3311,564,-2064⟩) (.leaf ⟨4218,4512,-3255,479,-2081⟩)) (.branch (.leaf ⟨4224,4538,-3214,403,-2068⟩) (.leaf ⟨4225,4645,-3149,320,-2088⟩) (.leaf ⟨4220,4622,-3194,396,-2100⟩) (.leaf ⟨4222,4728,-3128,313,-2121⟩)) (.branch (.leaf ⟨4212,4479,-3291,554,-2096⟩) (.leaf ⟨4214,4591,-3233,472,-2114⟩) (.leaf ⟨4208,4551,-3268,546,-2128⟩) (.leaf ⟨4210,4662,-3209,466,-2146⟩)) (.branch (.leaf ⟨4216,4700,-3172,390,-2133⟩) (.leaf ⟨4218,4806,-3105,310,-2154⟩) (.leaf ⟨4212,4771,-3147,386,-2165⟩) (.leaf ⟨4213,4877,-3080,308,-2186⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013211 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4227,4748,-3080,237,-2110⟩) (.leaf ⟨4229,4848,-3007,154,-2133⟩) (.leaf ⟨4223,4831,-3059,233,-2143⟩) (.leaf ⟨4225,4931,-2985,152,-2167⟩)) (.branch (.leaf ⟨4230,4944,-2929,73,-2158⟩) (.leaf ⟨4232,5036,-2847,-8,-2185⟩) (.leaf ⟨4227,5027,-2906,72,-2192⟩) (.leaf ⟨4228,5119,-2823,-7,-2219⟩)) (.branch (.leaf ⟨4219,4909,-3035,231,-2176⟩) (.leaf ⟨4221,5008,-2960,152,-2200⟩) (.leaf ⟨4215,4980,-3009,230,-2209⟩) (.leaf ⟨4217,5079,-2934,153,-2233⟩)) (.branch (.leaf ⟨4222,5104,-2881,74,-2226⟩) (.leaf ⟨4224,5196,-2798,-3,-2253⟩) (.leaf ⟨4218,5175,-2854,77,-2259⟩) (.leaf ⟨4220,5267,-2771,1,-2287⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013212 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4204,4616,-3242,540,-2160⟩) (.leaf ⟨4206,4727,-3183,462,-2178⟩) (.leaf ⟨4199,4675,-3213,536,-2191⟩) (.leaf ⟨4201,4785,-3154,460,-2210⟩)) (.branch (.leaf ⟨4207,4836,-3120,384,-2198⟩) (.leaf ⟨4209,4942,-3053,308,-2219⟩) (.leaf ⟨4203,4894,-3090,384,-2230⟩) (.leaf ⟨4205,5000,-3023,308,-2252⟩)) (.branch (.leaf ⟨4195,4727,-3183,533,-2223⟩) (.leaf ⟨4197,4837,-3123,458,-2242⟩) (.leaf ⟨4190,4772,-3149,532,-2255⟩) (.leaf ⟨4192,4882,-3089,459,-2274⟩)) (.branch (.leaf ⟨4199,4945,-3059,384,-2262⟩) (.leaf ⟨4200,5051,-2991,311,-2284⟩) (.leaf ⟨4194,4990,-3025,386,-2294⟩) (.leaf ⟨4196,5096,-2956,314,-2316⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013213 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4211,5044,-2981,231,-2242⟩) (.leaf ⟨4212,5144,-2905,156,-2266⟩) (.leaf ⟨4206,5103,-2951,234,-2275⟩) (.leaf ⟨4208,5203,-2875,160,-2299⟩)) (.branch (.leaf ⟨4214,5240,-2826,81,-2292⟩) (.leaf ⟨4216,5333,-2741,7,-2320⟩) (.leaf ⟨4210,5299,-2795,86,-2325⟩) (.leaf ⟨4211,5392,-2710,14,-2353⟩)) (.branch (.leaf ⟨4202,5154,-2918,238,-2307⟩) (.leaf ⟨4204,5254,-2842,165,-2332⟩) (.leaf ⟨4197,5199,-2884,242,-2339⟩) (.leaf ⟨4199,5300,-2808,171,-2364⟩)) (.branch (.leaf ⟨4205,5352,-2762,93,-2358⟩) (.leaf ⟨4207,5445,-2678,21,-2386⟩) (.leaf ⟨4201,5397,-2727,100,-2391⟩) (.leaf ⟨4202,5492,-2643,30,-2419⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013220 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4170,3881,-3466,1145,-2178⟩) (.leaf ⟨4172,4001,-3435,1063,-2187⟩) (.leaf ⟨4166,3921,-3434,1131,-2207⟩) (.leaf ⟨4168,4040,-3402,1051,-2217⟩)) (.branch (.leaf ⟨4174,4120,-3400,983,-2198⟩) (.leaf ⟨4176,4238,-3361,905,-2209⟩) (.leaf ⟨4170,4158,-3366,974,-2227⟩) (.leaf ⟨4171,4274,-3327,898,-2239⟩)) (.branch (.leaf ⟨4161,3956,-3400,1119,-2236⟩) (.leaf ⟨4163,4073,-3366,1042,-2246⟩) (.leaf ⟨4156,3984,-3363,1109,-2265⟩) (.leaf ⟨4158,4100,-3329,1034,-2275⟩)) (.branch (.leaf ⟨4165,4189,-3330,966,-2257⟩) (.leaf ⟨4167,4305,-3290,892,-2269⟩) (.leaf ⟨4160,4215,-3292,960,-2286⟩) (.leaf ⟨4162,4330,-3251,887,-2299⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013221 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4178,4355,-3319,828,-2222⟩) (.leaf ⟨4180,4471,-3274,753,-2236⟩) (.leaf ⟨4173,4390,-3284,823,-2252⟩) (.leaf ⟨4175,4505,-3238,749,-2267⟩)) (.branch (.leaf ⟨4182,4586,-3224,678,-2251⟩) (.leaf ⟨4184,4699,-3171,605,-2268⟩) (.leaf ⟨4177,4619,-3188,676,-2282⟩) (.leaf ⟨4179,4732,-3134,604,-2299⟩)) (.branch (.leaf ⟨4169,4420,-3247,819,-2283⟩) (.leaf ⟨4171,4534,-3200,746,-2297⟩) (.leaf ⟨4164,4443,-3207,816,-2313⟩) (.leaf ⟨4166,4556,-3160,745,-2327⟩)) (.branch (.leaf ⟨4172,4647,-3149,676,-2313⟩) (.leaf ⟨4174,4759,-3095,605,-2330⟩) (.leaf ⟨4168,4669,-3109,676,-2343⟩) (.leaf ⟨4169,4780,-3054,607,-2361⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013222 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4151,4008,-3325,1101,-2294⟩) (.leaf ⟨4153,4122,-3290,1027,-2304⟩) (.leaf ⟨4146,4027,-3285,1093,-2322⟩) (.leaf ⟨4148,4139,-3249,1022,-2333⟩)) (.branch (.leaf ⟨4155,4236,-3252,955,-2316⟩) (.leaf ⟨4157,4349,-3211,884,-2329⟩) (.leaf ⟨4150,4252,-3211,951,-2345⟩) (.leaf ⟨4152,4364,-3169,882,-2358⟩)) (.branch (.leaf ⟨4141,4041,-3243,1087,-2351⟩) (.leaf ⟨4143,4152,-3207,1017,-2362⟩) (.leaf ⟨4136,4051,-3201,1083,-2379⟩) (.leaf ⟨4138,4161,-3164,1014,-2391⟩)) (.branch (.leaf ⟨4145,4263,-3168,949,-2374⟩) (.leaf ⟨4147,4374,-3125,881,-2387⟩) (.leaf ⟨4140,4271,-3124,947,-2403⟩) (.leaf ⟨4142,4380,-3081,881,-2416⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013223 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4159,4462,-3166,814,-2342⟩) (.leaf ⟨4161,4574,-3118,745,-2357⟩) (.leaf ⟨4154,4475,-3123,814,-2372⟩) (.leaf ⟨4156,4587,-3075,746,-2387⟩)) (.branch (.leaf ⟨4163,4685,-3067,677,-2374⟩) (.leaf ⟨4165,4796,-3012,609,-2391⟩) (.leaf ⟨4158,4697,-3023,679,-2404⟩) (.leaf ⟨4160,4807,-2968,613,-2421⟩)) (.branch (.leaf ⟨4149,4485,-3080,814,-2401⟩) (.leaf ⟨4151,4595,-3031,748,-2417⟩) (.leaf ⟨4144,4490,-3035,815,-2431⟩) (.leaf ⟨4146,4599,-2986,750,-2446⟩)) (.branch (.leaf ⟨4153,4704,-2979,682,-2433⟩) (.leaf ⟨4154,4813,-2923,617,-2451⟩) (.leaf ⟨4148,4707,-2933,686,-2463⟩) (.leaf ⟨4149,4815,-2878,622,-2481⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013230 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4186,4810,-3114,532,-2286⟩) (.leaf ⟨4188,4920,-3053,460,-2305⟩) (.leaf ⟨4181,4843,-3077,533,-2317⟩) (.leaf ⟨4183,4952,-3016,463,-2337⟩)) (.branch (.leaf ⟨4189,5028,-2989,389,-2326⟩) (.leaf ⟨4191,5134,-2920,318,-2348⟩) (.leaf ⟨4185,5060,-2951,393,-2358⟩) (.leaf ⟨4186,5166,-2882,324,-2380⟩)) (.branch (.leaf ⟨4176,4869,-3037,536,-2348⟩) (.leaf ⟨4178,4979,-2976,466,-2368⟩) (.leaf ⟨4171,4890,-2996,539,-2379⟩) (.leaf ⟨4173,4999,-2935,471,-2399⟩)) (.branch (.leaf ⟨4180,5086,-2911,398,-2389⟩) (.leaf ⟨4181,5192,-2842,330,-2411⟩) (.leaf ⟨4175,5106,-2869,403,-2420⟩) (.leaf ⟨4176,5212,-2800,337,-2442⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013231 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4193,5238,-2848,248,-2372⟩) (.leaf ⟨4194,5339,-2771,178,-2397⟩) (.leaf ⟨4188,5270,-2809,255,-2403⟩) (.leaf ⟨4190,5371,-2733,186,-2429⟩)) (.branch (.leaf ⟨4196,5437,-2691,109,-2423⟩) (.leaf ⟨4197,5532,-2606,40,-2451⟩) (.leaf ⟨4191,5470,-2653,118,-2455⟩) (.leaf ⟨4193,5565,-2568,50,-2483⟩)) (.branch (.leaf ⟨4183,5296,-2769,262,-2435⟩) (.leaf ⟨4185,5397,-2693,194,-2460⟩) (.leaf ⟨4178,5316,-2728,270,-2466⟩) (.leaf ⟨4180,5418,-2651,203,-2492⟩)) (.leaf ⟨4241,5556,-2550,92,-2516⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013232 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4166,4905,-2954,542,-2410⟩) (.leaf ⟨4168,5014,-2892,476,-2430⟩) (.leaf ⟨4161,4916,-2910,547,-2440⟩) (.leaf ⟨4163,5023,-2848,482,-2460⟩)) (.branch (.leaf ⟨4170,5121,-2826,410,-2451⟩) (.leaf ⟨4171,5226,-2757,344,-2473⟩) (.leaf ⟨4165,5130,-2782,417,-2481⟩) (.leaf ⟨4166,5236,-2713,352,-2504⟩)) (.branch (.leaf ⟨4156,4921,-2865,552,-2470⟩) (.leaf ⟨4158,5029,-2803,488,-2490⟩) (.leaf ⟨4151,4923,-2819,558,-2500⟩) (.leaf ⟨4153,5029,-2756,495,-2520⟩)) (.branch (.leaf ⟨4160,5135,-2737,424,-2512⟩) (.leaf ⟨4161,5240,-2668,360,-2534⟩) (.leaf ⟨4154,5135,-2691,432,-2542⟩) (.leaf ⟨4156,5240,-2622,369,-2565⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013233 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4173,5330,-2685,278,-2497⟩) (.leaf ⟨4175,5432,-2608,213,-2523⟩) (.leaf ⟨4168,5339,-2641,287,-2528⟩) (.leaf ⟨4170,5441,-2564,223,-2554⟩)) (.leaf ⟨4232,5587,-2465,116,-2579⟩) (.leaf ⟨4221,5395,-2535,265,-2586⟩) (.leaf ⟨4222,5595,-2375,141,-2640⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2021110 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3977,-884,-1906,6124,-2204⟩) (.leaf ⟨3982,-873,-1937,6104,-2160⟩) (.leaf ⟨3975,-869,-1900,6102,-2214⟩) (.leaf ⟨3980,-857,-1931,6082,-2170⟩)) (.branch (.leaf ⟨3988,-861,-1968,6082,-2116⟩) (.leaf ⟨3993,-848,-2000,6060,-2072⟩) (.leaf ⟨3985,-845,-1962,6060,-2127⟩) (.leaf ⟨3991,-832,-1993,6037,-2083⟩)) (.branch (.leaf ⟨3972,-854,-1894,6080,-2224⟩) (.leaf ⟨3978,-842,-1925,6060,-2180⟩) (.outside) (.leaf ⟨3975,-827,-1919,6038,-2191⟩)) (.branch (.leaf ⟨3983,-830,-1956,6038,-2137⟩) (.leaf ⟨3989,-817,-1987,6015,-2094⟩) (.leaf ⟨3981,-814,-1949,6016,-2148⟩) (.leaf ⟨3986,-801,-1980,5993,-2106⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2021111 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3999,-835,-2031,6034,-2030⟩) (.leaf ⟨4004,-821,-2063,6002,-1990⟩) (.leaf ⟨3996,-819,-2025,6011,-2041⟩) (.leaf ⟨4002,-805,-2056,5978,-2002⟩)) (.branch (.leaf ⟨4010,-807,-2095,5957,-1958⟩) (.leaf ⟨4015,-793,-2127,5893,-1937⟩) (.leaf ⟨4007,-791,-2088,5932,-1970⟩) (.leaf ⟨4013,-777,-2120,5864,-1951⟩)) (.branch (.leaf ⟨3994,-803,-2018,5988,-2053⟩) (.leaf ⟨4000,-790,-2049,5953,-2014⟩) (.leaf ⟨3992,-788,-2011,5965,-2064⟩) (.leaf ⟨3997,-774,-2042,5929,-2027⟩)) (.branch (.leaf ⟨4005,-775,-2081,5905,-1983⟩) (.leaf ⟨4011,-761,-2112,5832,-1966⟩) (.leaf ⟨4003,-760,-2073,5877,-1997⟩) (.leaf ⟨4008,-745,-2105,5801,-1980⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2021112 : BoxCovered ⟨⟨-3200,-3136⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3973,-811,-1913,6016,-2201⟩) (.outside) (.outside)) (.branch (.leaf ⟨3978,-799,-1943,5995,-2159⟩) (.leaf ⟨3984,-786,-1974,5970,-2117⟩) (.leaf ⟨3976,-784,-1937,5973,-2170⟩) (.leaf ⟨3981,-771,-1967,5948,-2128⟩)) (.outside) (.branch (.leaf ⟨3974,-769,-1930,5950,-2181⟩) (.leaf ⟨3979,-755,-1960,5925,-2139⟩) (.outside) (.leaf ⟨3977,-741,-1953,5901,-2151⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2021113 : BoxCovered ⟨⟨-3136,-3072⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3989,-772,-2004,5941,-2076⟩) (.leaf ⟨3995,-758,-2035,5903,-2039⟩) (.leaf ⟨3987,-757,-1997,5918,-2088⟩) (.leaf ⟨3992,-743,-2028,5878,-2052⟩)) (.branch (.leaf ⟨4000,-744,-2066,5849,-2010⟩) (.leaf ⟨4006,-729,-2097,5765,-1996⟩) (.leaf ⟨3998,-728,-2059,5818,-2025⟩) (.leaf ⟨4003,-713,-2090,5730,-2011⟩)) (.branch (.leaf ⟨3985,-742,-1990,5893,-2100⟩) (.leaf ⟨3990,-728,-2021,5851,-2065⟩) (.leaf ⟨3982,-727,-1983,5869,-2112⟩) (.leaf ⟨3988,-713,-2014,5822,-2078⟩)) (.branch (.leaf ⟨3996,-713,-2051,5786,-2039⟩) (.leaf ⟨4001,-698,-2082,5690,-2028⟩) (.leaf ⟨3993,-698,-2044,5753,-2054⟩) (.leaf ⟨3999,-683,-2074,5647,-2046⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030000 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4021,-777,-2160,5801,-1933⟩) (.leaf ⟨4026,-762,-2192,5679,-1943⟩) (.leaf ⟨4018,-761,-2152,5768,-1947⟩) (.leaf ⟨4024,-746,-2184,5636,-1960⟩)) (.branch (.leaf ⟨4032,-746,-2225,5523,-1966⟩) (.leaf ⟨4037,-729,-2258,5343,-1994⟩) (.leaf ⟨4029,-729,-2217,5476,-1983⟩) (.leaf ⟨4035,-712,-2250,5282,-2014⟩)) (.branch (.leaf ⟨4016,-745,-2144,5730,-1964⟩) (.leaf ⟨4021,-729,-2176,5594,-1976⟩) (.leaf ⟨4014,-729,-2137,5689,-1981⟩) (.leaf ⟨4019,-713,-2168,5544,-1995⟩)) (.branch (.leaf ⟨4027,-713,-2209,5420,-2002⟩) (.leaf ⟨4032,-696,-2241,5222,-2034⟩) (.leaf ⟨4025,-697,-2200,5360,-2023⟩) (.leaf ⟨4030,-680,-2232,5152,-2056⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030001 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4043,-712,-2291,5134,-2028⟩) (.leaf ⟨4048,-694,-2325,4912,-2062⟩) (.leaf ⟨4040,-695,-2282,5069,-2048⟩) (.leaf ⟨4046,-677,-2315,4832,-2085⟩)) (.branch (.leaf ⟨4053,-675,-2358,4676,-2096⟩) (.leaf ⟨4059,-656,-2392,4426,-2130⟩) (.leaf ⟨4051,-659,-2349,4590,-2120⟩) (.leaf ⟨4057,-639,-2382,4336,-2155⟩)) (.branch (.leaf ⟨4038,-679,-2274,4994,-2071⟩) (.leaf ⟨4043,-661,-2306,4756,-2108⟩) (.leaf ⟨4036,-662,-2265,4915,-2095⟩) (.leaf ⟨4041,-644,-2297,4669,-2133⟩)) (.branch (.leaf ⟨4049,-642,-2339,4501,-2145⟩) (.leaf ⟨4054,-623,-2372,4250,-2180⟩) (.leaf ⟨4047,-626,-2330,4409,-2171⟩) (.leaf ⟨4052,-606,-2362,4156,-2206⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030002 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4011,-714,-2129,5649,-1997⟩) (.leaf ⟨4017,-698,-2160,5491,-2015⟩) (.leaf ⟨4009,-698,-2121,5602,-2016⟩) (.leaf ⟨4014,-682,-2152,5438,-2034⟩)) (.branch (.leaf ⟨4022,-681,-2192,5301,-2043⟩) (.leaf ⟨4028,-664,-2224,5077,-2080⟩) (.leaf ⟨4020,-665,-2184,5232,-2066⟩) (.leaf ⟨4025,-648,-2215,5005,-2102⟩)) (.branch (.leaf ⟨4007,-682,-2113,5551,-2035⟩) (.leaf ⟨4012,-666,-2144,5375,-2056⟩) (.leaf ⟨4004,-667,-2105,5501,-2054⟩) (.leaf ⟨4010,-651,-2136,5309,-2079⟩)) (.branch (.leaf ⟨4018,-649,-2175,5159,-2090⟩) (.leaf ⟨4023,-632,-2206,4921,-2128⟩) (.leaf ⟨4015,-634,-2167,5087,-2112⟩) (.leaf ⟨4021,-617,-2198,4834,-2154⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030003 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4033,-646,-2256,4838,-2118⟩) (.leaf ⟨4039,-628,-2288,4579,-2159⟩) (.leaf ⟨4031,-630,-2247,4751,-2144⟩) (.leaf ⟨4037,-612,-2279,4486,-2186⟩)) (.branch (.leaf ⟨4044,-609,-2320,4322,-2196⟩) (.leaf ⟨4050,-590,-2353,4060,-2233⟩) (.leaf ⟨4042,-593,-2311,4226,-2224⟩) (.leaf ⟨4048,-574,-2343,3963,-2261⟩)) (.branch (.leaf ⟨4029,-614,-2238,4660,-2171⟩) (.leaf ⟨4034,-596,-2269,4398,-2211⟩) (.leaf ⟨4026,-599,-2229,4573,-2196⟩) (.leaf ⟨4032,-580,-2260,4300,-2240⟩)) (.branch (.leaf ⟨4040,-577,-2301,4129,-2252⟩) (.leaf ⟨4045,-558,-2333,3874,-2288⟩) (.leaf ⟨4038,-561,-2292,4031,-2281⟩) (.leaf ⟨4043,-542,-2323,3778,-2317⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030010 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4065,-637,-2425,4174,-2162⟩) (.leaf ⟨4070,-616,-2459,3932,-2190⟩) (.leaf ⟨4062,-620,-2415,4088,-2186⟩) (.leaf ⟨4068,-600,-2449,3839,-2216⟩)) (.branch (.leaf ⟨4076,-596,-2493,3691,-2216⟩) (.leaf ⟨4081,-574,-2527,3466,-2237⟩) (.leaf ⟨4073,-579,-2483,3606,-2241⟩) (.leaf ⟨4079,-557,-2516,3379,-2263⟩)) (.branch (.leaf ⟨4060,-603,-2405,3994,-2213⟩) (.leaf ⟨4066,-583,-2439,3746,-2242⟩) (.leaf ⟨4058,-587,-2395,3900,-2240⟩) (.leaf ⟨4063,-566,-2428,3660,-2268⟩)) (.branch (.leaf ⟨4071,-562,-2472,3516,-2267⟩) (.leaf ⟨4077,-540,-2505,3293,-2290⟩) (.leaf ⟨4069,-545,-2461,3427,-2294⟩) (.leaf ⟨4073,1878,-3238,3221,-2315⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030011 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4087,-552,-2561,3248,-2256⟩) (.leaf ⟨4091,1972,-3331,3055,-2271⟩) (.leaf ⟨4084,-535,-2550,3171,-2282⟩) (.leaf ⟨4087,2016,-3313,2988,-2296⟩)) (.branch (.leaf ⟨4094,2086,-3349,2880,-2283⟩) (.leaf ⟨4096,2199,-3363,2721,-2293⟩) (.leaf ⟨4089,2128,-3328,2822,-2307⟩) (.leaf ⟨4092,2238,-3339,2663,-2318⟩)) (.branch (.leaf ⟨4080,1947,-3276,3101,-2306⟩) (.leaf ⟨4083,2056,-3291,2923,-2321⟩) (.leaf ⟨4076,1985,-3254,3034,-2332⟩) (.leaf ⟨4078,2092,-3268,2865,-2345⟩)) (.branch (.leaf ⟨4085,2164,-3304,2762,-2332⟩) (.leaf ⟨4088,2272,-3314,2608,-2343⟩) (.leaf ⟨4081,2197,-3278,2704,-2358⟩) (.leaf ⟨4083,2302,-3286,2559,-2368⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030012 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4055,-570,-2385,3812,-2266⟩) (.leaf ⟨4061,-550,-2418,3569,-2295⟩) (.leaf ⟨4053,-554,-2375,3718,-2293⟩) (.leaf ⟨4059,-533,-2407,3478,-2323⟩)) (.branch (.leaf ⟨4066,1810,-3199,3346,-2320⟩) (.leaf ⟨4069,1915,-3216,3150,-2340⟩) (.leaf ⟨4062,1846,-3178,3273,-2346⟩) (.leaf ⟨4065,1948,-3193,3082,-2366⟩)) (.branch (.leaf ⟨4051,-538,-2365,3624,-2322⟩) (.leaf ⟨4055,1778,-3138,3403,-2349⟩) (.leaf ⟨4048,1710,-3098,3539,-2349⟩) (.leaf ⟨4051,1809,-3115,3329,-2375⟩)) (.branch (.leaf ⟨4058,1878,-3154,3202,-2372⟩) (.leaf ⟨4060,1978,-3167,3022,-2390⟩) (.leaf ⟨4053,1907,-3129,3139,-2397⟩) (.leaf ⟨4056,2004,-3140,2958,-2416⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030013 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4071,2020,-3231,2974,-2356⟩) (.leaf ⟨4074,2123,-3242,2805,-2371⟩) (.leaf ⟨4067,2050,-3205,2910,-2382⟩) (.leaf ⟨4069,2151,-3214,2751,-2396⟩)) (.branch (.leaf ⟨4076,2226,-3251,2653,-2382⟩) (.leaf ⟨4079,2328,-3257,2509,-2393⟩) (.leaf ⟨4072,2251,-3221,2600,-2408⟩) (.leaf ⟨4074,2350,-3226,2465,-2418⟩)) (.branch (.leaf ⟨4063,2077,-3178,2850,-2407⟩) (.leaf ⟨4065,2175,-3185,2696,-2421⟩) (.leaf ⟨4058,2100,-3149,2796,-2432⟩) (.leaf ⟨4060,2196,-3155,2647,-2446⟩)) (.branch (.leaf ⟨4067,2272,-3191,2554,-2433⟩) (.leaf ⟨4069,2370,-3194,2423,-2443⟩) (.leaf ⟨4063,2291,-3159,2506,-2459⟩) (.leaf ⟨4065,2386,-3160,2381,-2469⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030020 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4002,-652,-2097,5442,-2075⟩) (.leaf ⟨4007,-635,-2127,5243,-2100⟩) (.leaf ⟨4000,-636,-2089,5379,-2096⟩) (.leaf ⟨4005,-620,-2119,5168,-2124⟩)) (.branch (.leaf ⟨4013,-618,-2158,5005,-2138⟩) (.leaf ⟨4019,-601,-2189,4742,-2181⟩) (.leaf ⟨4011,-603,-2149,4918,-2164⟩) (.leaf ⟨4016,-586,-2180,4656,-2207⟩)) (.branch (.leaf ⟨3997,-621,-2081,5317,-2117⟩) (.leaf ⟨4003,-605,-2111,5088,-2149⟩) (.leaf ⟨3995,-607,-2073,2519,-2708⟩) (.leaf ⟨4001,-590,-2102,2481,-2699⟩)) (.branch (.leaf ⟨4008,-588,-2141,4836,-2189⟩) (.leaf ⟨4014,-571,-2171,4560,-2236⟩) (.leaf ⟨4006,-573,-2132,2442,-2691⟩) (.leaf ⟨4012,-555,-2162,2403,-2683⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030021 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4024,-583,-2220,4477,-2224⟩) (.leaf ⟨4030,-565,-2251,4201,-2268⟩) (.leaf ⟨4022,-568,-2211,4378,-2253⟩) (.leaf ⟨4027,-549,-2241,4110,-2296⟩)) (.branch (.leaf ⟨4035,-546,-2282,3940,-2308⟩) (.leaf ⟨4041,-526,-2313,3683,-2346⟩) (.leaf ⟨4033,-530,-2272,3843,-2338⟩) (.leaf ⟨4037,1674,-3036,3605,-2372⟩)) (.branch (.leaf ⟨4020,-553,-2201,4279,-2283⟩) (.leaf ⟨4025,-534,-2232,4011,-2326⟩) (.leaf ⟨4017,-537,-2192,4187,-2311⟩) (.leaf ⟨4023,-519,-2223,3912,-2356⟩)) (.branch (.leaf ⟨4030,1608,-2995,3754,-2366⟩) (.leaf ⟨4033,1701,-3011,3528,-2399⟩) (.leaf ⟨4026,1635,-2972,3675,-2393⟩) (.leaf ⟨4028,1725,-2986,3459,-2425⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030022 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3993,-592,-2064,2515,-2727⟩) (.leaf ⟨3998,-575,-2094,2477,-2718⟩) (.leaf ⟨3990,-577,-2056,2511,-2745⟩) (.leaf ⟨3996,-561,-2086,2473,-2737⟩)) (.branch (.leaf ⟨4004,-558,-2124,2438,-2710⟩) (.leaf ⟨4009,-540,-2153,2399,-2702⟩) (.leaf ⟨4001,-543,-2115,2435,-2729⟩) (.leaf ⟨4007,-526,-2144,2396,-2722⟩)) (.branch (.leaf ⟨3988,-563,-2048,2507,-2764⟩) (.leaf ⟨3994,-546,-2077,2469,-2756⟩) (.leaf ⟨3986,-548,-2040,2503,-2783⟩) (.leaf ⟨3991,-531,-2069,2465,-2775⟩)) (.branch (.leaf ⟨3999,-529,-2106,2431,-2749⟩) (.leaf ⟨4005,-511,-2135,2392,-2741⟩) (.leaf ⟨3997,-514,-2097,2427,-2768⟩) (.leaf ⟨4001,1469,-2828,2389,-2761⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030023 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4015,-522,-2183,2360,-2695⟩) (.leaf ⟨4019,1570,-2932,3831,-2383⟩) (.leaf ⟨4012,1507,-2892,2356,-2715⟩) (.leaf ⟨4015,1594,-2907,3751,-2411⟩)) (.branch (.leaf ⟨4021,1658,-2947,3604,-2419⟩) (.leaf ⟨4024,1746,-2959,3385,-2452⟩) (.leaf ⟨4017,1679,-2920,3528,-2446⟩) (.leaf ⟨4019,1765,-2931,3321,-2478⟩)) (.branch (.leaf ⟨4008,1530,-2868,2353,-2734⟩) (.leaf ⟨4010,1614,-2882,3680,-2436⟩) (.leaf ⟨4003,1551,-2843,3843,-2423⟩) (.leaf ⟨4006,1633,-2855,3604,-2464⟩)) (.branch (.leaf ⟨4013,1698,-2893,3454,-2474⟩) (.leaf ⟨4015,1781,-2903,3252,-2505⟩) (.leaf ⟨4008,1715,-2865,3389,-2500⟩) (.leaf ⟨4010,1796,-2874,3191,-2531⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030030 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4044,1741,-3075,3463,-2375⟩) (.leaf ⟨4046,1837,-3090,3264,-2400⟩) (.leaf ⟨4040,1768,-3051,3389,-2402⟩) (.leaf ⟨4042,1861,-3064,3194,-2427⟩)) (.branch (.leaf ⟨4049,1932,-3102,3073,-2423⟩) (.leaf ⟨4051,2026,-3112,2902,-2441⟩) (.leaf ⟨4044,1954,-3074,3014,-2448⟩) (.leaf ⟨4047,2046,-3082,2843,-2468⟩)) (.branch (.leaf ⟨4035,1792,-3025,3322,-2427⟩) (.leaf ⟨4038,1883,-3036,3126,-2453⟩) (.leaf ⟨4031,1814,-2998,3252,-2454⟩) (.leaf ⟨4033,1902,-3007,3067,-2479⟩)) (.branch (.leaf ⟨4040,1974,-3045,2952,-2475⟩) (.leaf ⟨4042,2064,-3051,2792,-2493⟩) (.leaf ⟨4035,1991,-3014,2898,-2500⟩) (.leaf ⟨4037,2079,-3020,2743,-2518⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030031 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4053,2120,-3119,2745,-2458⟩) (.leaf ⟨4056,2214,-3123,2597,-2472⟩) (.leaf ⟨4049,2138,-3088,2692,-2483⟩) (.leaf ⟨4051,2229,-3091,2553,-2497⟩)) (.branch (.leaf ⟨4058,2307,-3126,2465,-2484⟩) (.leaf ⟨4060,2400,-3126,2344,-2494⟩) (.leaf ⟨4053,2321,-3092,2426,-2509⟩) (.leaf ⟨4055,2412,-3091,2309,-2519⟩)) (.branch (.leaf ⟨4044,2153,-3055,2645,-2509⟩) (.leaf ⟨4046,2243,-3058,2511,-2522⟩) (.leaf ⟨4040,2166,-3023,2598,-2535⟩) (.leaf ⟨4042,2254,-3024,2469,-2548⟩)) (.branch (.leaf ⟨4048,2332,-3058,2389,-2534⟩) (.leaf ⟨4050,2421,-3056,2276,-2544⟩) (.leaf ⟨4044,2341,-3023,2351,-2559⟩) (.leaf ⟨4046,2429,-3020,2244,-2569⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030032 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4026,1833,-2969,3190,-2480⟩) (.leaf ⟨4028,1919,-2977,3010,-2504⟩) (.leaf ⟨4022,1849,-2940,3124,-2507⟩) (.leaf ⟨4024,1934,-2947,2950,-2531⟩)) (.branch (.leaf ⟨4031,2005,-2983,2841,-2527⟩) (.leaf ⟨4033,2091,-2987,2692,-2544⟩) (.leaf ⟨4026,2018,-2952,2792,-2552⟩) (.leaf ⟨4028,2102,-2955,2648,-2570⟩)) (.branch (.leaf ⟨4017,1864,-2910,3067,-2533⟩) (.leaf ⟨4019,1947,-2916,2898,-2557⟩) (.leaf ⟨4013,1877,-2880,3006,-2560⟩) (.leaf ⟨4015,1958,-2885,2843,-2584⟩)) (.branch (.leaf ⟨4021,2029,-2920,2745,-2578⟩) (.leaf ⟨4023,2112,-2922,2606,-2595⟩) (.leaf ⟨4017,2039,-2887,2696,-2604⟩) (.leaf ⟨4019,2120,-2888,2563,-2621⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030033 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4035,2177,-2989,2556,-2560⟩) (.leaf ⟨4037,2263,-2989,2432,-2573⟩) (.leaf ⟨4030,2187,-2956,2517,-2585⟩) (.leaf ⟨4032,2271,-2955,2398,-2598⟩)) (.branch (.leaf ⟨4039,2349,-2987,2319,-2584⟩) (.leaf ⟨4041,2435,-2984,2215,-2594⟩) (.leaf ⟨4034,2355,-2952,2289,-2609⟩) (.leaf ⟨4036,2440,-2947,2189,-2618⟩)) (.branch (.leaf ⟨4025,2194,-2922,2480,-2610⟩) (.leaf ⟨4027,2277,-2920,2365,-2623⟩) (.leaf ⟨4021,2201,-2887,2442,-2635⟩) (.leaf ⟨4022,2331,-2900,2335,-2647⟩)) (.branch (.leaf ⟨4029,2360,-2916,2261,-2633⟩) (.leaf ⟨4031,2443,-2910,2165,-2643⟩) (.leaf ⟨4024,2363,-2880,2234,-2658⟩) (.leaf ⟨4026,2445,-2874,2142,-2667⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030100 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4099,2312,-3374,2568,-2302⟩) (.leaf ⟨4101,2423,-3381,2430,-2309⟩) (.leaf ⟨4094,2347,-3348,2519,-2326⟩) (.leaf ⟨4097,2456,-3354,2382,-2334⟩)) (.branch (.leaf ⟨4104,2534,-3386,2298,-2315⟩) (.leaf ⟨4106,2644,-3388,2178,-2321⟩) (.leaf ⟨4099,2564,-3357,2258,-2340⟩) (.leaf ⟨4101,2672,-3357,2142,-2346⟩)) (.branch (.leaf ⟨4090,2378,-3321,2469,-2351⟩) (.leaf ⟨4092,2484,-3325,2340,-2359⟩) (.leaf ⟨4085,2406,-3291,2424,-2376⟩) (.leaf ⟨4088,2509,-3293,2297,-2384⟩)) (.branch (.leaf ⟨4095,2590,-3326,2217,-2366⟩) (.leaf ⟨4097,2695,-3324,2105,-2372⟩) (.leaf ⟨4090,2612,-3293,2181,-2391⟩) (.leaf ⟨4092,2715,-3290,2073,-2397⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030101 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4108,2754,-3387,2066,-2326⟩) (.leaf ⟨4110,2863,-3383,1961,-2331⟩) (.leaf ⟨4103,2779,-3354,2033,-2351⟩) (.leaf ⟨4106,2886,-3349,1930,-2357⟩)) (.branch (.leaf ⟨4112,2972,-3376,1862,-2336⟩) (.leaf ⟨4114,3081,-3367,1768,-2340⟩) (.leaf ⟨4108,2992,-3341,1834,-2362⟩) (.leaf ⟨4110,3099,-3330,1744,-2367⟩)) (.branch (.leaf ⟨4099,2800,-3320,2001,-2377⟩) (.leaf ⟨4101,2905,-3314,1903,-2382⟩) (.leaf ⟨4094,2818,-3285,1973,-2403⟩) (.leaf ⟨4096,2921,-3277,1878,-2408⟩)) (.branch (.leaf ⟨4103,3009,-3304,1811,-2388⟩) (.leaf ⟨4105,3114,-3292,1724,-2393⟩) (.leaf ⟨4098,3023,-3266,1789,-2413⟩) (.leaf ⟨4100,3126,-3253,1705,-2419⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030102 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4081,2429,-3260,2379,-2402⟩) (.leaf ⟨4083,2530,-3261,2259,-2409⟩) (.leaf ⟨4076,2449,-3228,2340,-2427⟩) (.leaf ⟨4078,2548,-3227,2224,-2435⟩)) (.branch (.leaf ⟨4085,2631,-3259,2148,-2416⟩) (.leaf ⟨4087,2732,-3255,2044,-2422⟩) (.leaf ⟨4080,2647,-3224,2116,-2441⟩) (.leaf ⟨4082,2746,-3218,2016,-2448⟩)) (.branch (.leaf ⟨4071,2466,-3194,2302,-2452⟩) (.leaf ⟨4074,2563,-3192,2188,-2460⟩) (.leaf ⟨4067,2481,-3159,2265,-2477⟩) (.leaf ⟨4069,2576,-3156,2157,-2485⟩)) (.branch (.leaf ⟨4076,2660,-3188,2085,-2467⟩) (.leaf ⟨4077,2757,-3181,1991,-2473⟩) (.leaf ⟨4071,2671,-3151,2058,-2492⟩) (.leaf ⟨4073,2766,-3143,1965,-2498⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030103 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4089,2833,-3248,1947,-2428⟩) (.leaf ⟨4091,2933,-3239,1856,-2434⟩) (.leaf ⟨4084,2844,-3211,1923,-2454⟩) (.leaf ⟨4086,2943,-3200,1835,-2459⟩)) (.branch (.leaf ⟨4093,3034,-3228,1770,-2439⟩) (.leaf ⟨4095,3135,-3214,1688,-2445⟩) (.leaf ⟨4088,3042,-3188,1752,-2465⟩) (.leaf ⟨4090,3141,-3173,1673,-2471⟩)) (.branch (.leaf ⟨4079,2854,-3172,1900,-2479⟩) (.leaf ⟨4081,2951,-3161,1816,-2485⟩) (.leaf ⟨4074,2861,-3134,1880,-2504⟩) (.leaf ⟨4076,2956,-3121,1798,-2510⟩)) (.branch (.leaf ⟨4083,3048,-3148,1735,-2491⟩) (.leaf ⟨4085,3145,-3132,1659,-2497⟩) (.leaf ⟨4078,3052,-3107,1720,-2516⟩) (.leaf ⟨4080,3147,-3091,1646,-2522⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030110 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4116,3189,-3355,1679,-2346⟩) (.leaf ⟨4118,3298,-3340,1594,-2351⟩) (.leaf ⟨4112,3206,-3317,1658,-2372⟩) (.leaf ⟨4114,3312,-3301,1576,-2378⟩)) (.branch (.leaf ⟨4120,3406,-3322,1513,-2357⟩) (.leaf ⟨4122,3515,-3301,1435,-2364⟩) (.leaf ⟨4115,3419,-3282,1499,-2384⟩) (.leaf ⟨4117,3526,-3261,1423,-2391⟩)) (.branch (.leaf ⟨4107,3219,-3278,1641,-2398⟩) (.leaf ⟨4109,3323,-3261,1561,-2404⟩) (.leaf ⟨4102,3229,-3238,1625,-2425⟩) (.leaf ⟨4104,3332,-3220,1548,-2431⟩)) (.branch (.leaf ⟨4110,3428,-3241,1486,-2411⟩) (.leaf ⟨4112,3533,-3219,1413,-2418⟩) (.leaf ⟨4105,3435,-3199,1475,-2437⟩) (.leaf ⟨4107,3538,-3176,1404,-2445⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030111 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4124,3623,-3278,1360,-2371⟩) (.leaf ⟨4126,3732,-3252,1287,-2379⟩) (.leaf ⟨4119,3632,-3236,1350,-2398⟩) (.leaf ⟨4121,3739,-3210,1279,-2406⟩)) (.branch (.leaf ⟨4128,3840,-3223,1216,-2388⟩) (.leaf ⟨4129,3949,-3192,1147,-2397⟩) (.leaf ⟨4123,3846,-3180,1210,-2415⟩) (.leaf ⟨4124,3953,-3148,1143,-2425⟩)) (.branch (.leaf ⟨4114,3638,-3194,1342,-2425⟩) (.leaf ⟨4116,3744,-3166,1272,-2434⟩) (.leaf ⟨4109,3642,-3150,1334,-2452⟩) (.leaf ⟨4111,3745,-3122,1267,-2461⟩)) (.branch (.leaf ⟨4117,3849,-3136,1205,-2443⟩) (.leaf ⟨4119,3955,-3103,1139,-2453⟩) (.leaf ⟨4112,3849,-3091,1201,-2470⟩) (.leaf ⟨4114,3954,-3058,1137,-2480⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030112 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4097,3236,-3197,1610,-2451⟩) (.leaf ⟨4098,3337,-3178,1537,-2457⟩) (.leaf ⟨4092,3241,-3156,1597,-2477⟩) (.leaf ⟨4093,3340,-3136,1526,-2483⟩)) (.branch (.leaf ⟨4100,3439,-3157,1465,-2464⟩) (.leaf ⟨4102,3540,-3133,1396,-2471⟩) (.leaf ⟨4095,3440,-3114,1456,-2490⟩) (.leaf ⟨4097,3540,-3089,1389,-2498⟩)) (.branch (.leaf ⟨4087,3243,-3114,1586,-2503⟩) (.leaf ⟨4088,3341,-3094,1516,-2509⟩) (.leaf ⟨4082,3244,-3072,1576,-2529⟩) (.leaf ⟨4083,3340,-3051,1508,-2535⟩)) (.branch (.leaf ⟨4090,3440,-3071,1449,-2516⟩) (.leaf ⟨4092,3538,-3046,1383,-2524⟩) (.leaf ⟨4085,3437,-3027,1442,-2543⟩) (.leaf ⟨4087,3534,-3002,1378,-2550⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030113 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4104,3642,-3107,1328,-2479⟩) (.leaf ⟨4105,3745,-3078,1263,-2488⟩) (.leaf ⟨4099,3641,-3062,1323,-2506⟩) (.leaf ⟨4100,3742,-3033,1259,-2515⟩)) (.branch (.leaf ⟨4107,3847,-3046,1198,-2497⟩) (.leaf ⟨4109,3950,-3012,1135,-2508⟩) (.leaf ⟨4102,3843,-3001,1196,-2524⟩) (.leaf ⟨4104,3944,-2966,1134,-2535⟩)) (.branch (.leaf ⟨4093,3637,-3018,1319,-2532⟩) (.leaf ⟨4095,3737,-2988,1256,-2541⟩) (.leaf ⟨4088,3632,-2973,1316,-2559⟩) (.leaf ⟨4090,3730,-2943,1254,-2568⟩)) (.branch (.leaf ⟨4097,3836,-2955,1195,-2551⟩) (.leaf ⟨4099,3936,-2920,1134,-2562⟩) (.leaf ⟨4092,3828,-2910,1194,-2578⟩) (.leaf ⟨4094,3927,-2874,1135,-2589⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030120 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4062,2493,-3124,2232,-2502⟩) (.leaf ⟨4064,2586,-3120,2129,-2510⟩) (.leaf ⟨4057,2503,-3088,2201,-2527⟩) (.leaf ⟨4059,2594,-3083,2102,-2535⟩)) (.branch (.leaf ⟨4066,2679,-3113,2033,-2517⟩) (.leaf ⟨4068,2772,-3105,1944,-2524⟩) (.leaf ⟨4061,2685,-3076,2010,-2542⟩) (.leaf ⟨4063,2777,-3066,1924,-2549⟩)) (.branch (.leaf ⟨4052,2511,-3052,2173,-2552⟩) (.leaf ⟨4054,2600,-3045,2077,-2560⟩) (.leaf ⟨4047,2517,-3015,2146,-2577⟩) (.leaf ⟨4049,2605,-3008,2054,-2585⟩)) (.branch (.leaf ⟨4056,2690,-3037,1988,-2567⟩) (.leaf ⟨4058,2780,-3027,1905,-2573⟩) (.leaf ⟨4051,2693,-2999,1969,-2592⟩) (.leaf ⟨4053,2782,-2988,1888,-2598⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030121 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4069,2866,-3094,1861,-2529⟩) (.leaf ⟨4071,2959,-3081,1782,-2535⟩) (.leaf ⟨4065,2869,-3055,1843,-2555⟩) (.leaf ⟨4066,2961,-3041,1767,-2561⟩)) (.branch (.leaf ⟨4073,3053,-3066,1707,-2541⟩) (.leaf ⟨4075,3148,-3049,1635,-2548⟩) (.leaf ⟨4068,3054,-3025,1695,-2567⟩) (.leaf ⟨4070,3146,-3007,1625,-2573⟩)) (.branch (.leaf ⟨4060,2870,-3015,1827,-2580⟩) (.leaf ⟨4061,2961,-3000,1754,-2586⟩) (.leaf ⟨4055,2870,-2975,1813,-2604⟩) (.leaf ⟨4056,2960,-2960,1742,-2610⟩)) (.branch (.leaf ⟨4063,3052,-2984,1684,-2592⟩) (.leaf ⟨4065,3144,-2965,1616,-2598⟩) (.leaf ⟨4058,3050,-2943,1674,-2617⟩) (.leaf ⟨4060,3140,-2924,1609,-2623⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030122 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4043,2521,-2978,2120,-2602⟩) (.leaf ⟨4044,2608,-2970,2033,-2609⟩) (.leaf ⟨4038,2524,-2940,2097,-2627⟩) (.leaf ⟨4039,2609,-2932,2014,-2634⟩)) (.branch (.leaf ⟨4046,2695,-2960,1951,-2616⟩) (.leaf ⟨4048,2782,-2948,1873,-2623⟩) (.leaf ⟨4041,2695,-2921,1934,-2641⟩) (.leaf ⟨4043,2781,-2909,1859,-2647⟩)) (.branch (.leaf ⟨4033,2526,-2903,2076,-2651⟩) (.leaf ⟨4035,2610,-2894,1994,-2658⟩) (.leaf ⟨4028,2527,-2866,2057,-2675⟩) (.leaf ⟨4030,2610,-2856,1978,-2682⟩)) (.branch (.leaf ⟨4036,2694,-2883,1919,-2665⟩) (.leaf ⟨4038,2779,-2870,1847,-2671⟩) (.leaf ⟨4031,2692,-2844,1905,-2689⟩) (.leaf ⟨4033,2776,-2831,1835,-2695⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030123 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4050,2869,-2935,1800,-2629⟩) (.leaf ⟨4051,2957,-2919,1732,-2635⟩) (.leaf ⟨4045,2867,-2895,1789,-2653⟩) (.leaf ⟨4046,2954,-2879,1722,-2659⟩)) (.branch (.leaf ⟨4053,3046,-2901,1666,-2641⟩) (.leaf ⟨4054,3135,-2882,1602,-2648⟩) (.leaf ⟨4048,3041,-2860,1658,-2666⟩) (.leaf ⟨4049,3129,-2840,1597,-2672⟩)) (.branch (.leaf ⟨4040,2864,-2855,1778,-2678⟩) (.leaf ⟨4041,2949,-2838,1714,-2684⟩) (.leaf ⟨4034,2884,-2822,1770,-2702⟩) (.leaf ⟨4036,2944,-2798,1706,-2708⟩)) (.branch (.leaf ⟨4043,3035,-2820,1651,-2690⟩) (.leaf ⟨4044,3122,-2799,1592,-2697⟩) (.leaf ⟨4038,3029,-2779,1646,-2714⟩) (.leaf ⟨4039,3114,-2758,1587,-2721⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030130 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4076,3243,-3030,1567,-2554⟩) (.leaf ⟨4078,3338,-3008,1501,-2561⟩) (.leaf ⟨4071,3240,-2987,1559,-2579⟩) (.leaf ⟨4073,3333,-2965,1495,-2587⟩)) (.branch (.leaf ⟨4080,3433,-2984,1437,-2568⟩) (.leaf ⟨4081,3529,-2957,1374,-2576⟩) (.leaf ⟨4075,3428,-2940,1432,-2594⟩) (.leaf ⟨4076,3522,-2913,1371,-2602⟩)) (.branch (.leaf ⟨4066,3236,-2945,1552,-2605⟩) (.leaf ⟨4068,3328,-2922,1489,-2612⟩) (.leaf ⟨4061,3230,-2902,1546,-2630⟩) (.leaf ⟨4063,3321,-2879,1485,-2637⟩)) (.branch (.leaf ⟨4070,3421,-2897,1428,-2619⟩) (.leaf ⟨4071,3514,-2869,1369,-2628⟩) (.leaf ⟨4064,3413,-2853,1425,-2645⟩) (.leaf ⟨4066,3505,-2826,1367,-2653⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030131 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4083,3625,-2929,1313,-2585⟩) (.leaf ⟨4085,3722,-2898,1253,-2594⟩) (.leaf ⟨4078,3617,-2884,1311,-2611⟩) (.leaf ⟨4080,3712,-2853,1253,-2620⟩)) (.branch (.leaf ⟨4087,3819,-2864,1194,-2604⟩) (.leaf ⟨4089,3916,-2828,1136,-2615⟩) (.leaf ⟨4082,3808,-2819,1195,-2630⟩) (.leaf ⟨4083,3904,-2783,1138,-2641⟩)) (.branch (.leaf ⟨4073,3608,-2840,1310,-2636⟩) (.leaf ⟨4075,3702,-2808,1253,-2646⟩) (.leaf ⟨4068,3597,-2796,1310,-2662⟩) (.leaf ⟨4070,3690,-2763,1253,-2672⟩)) (.branch (.leaf ⟨4077,3796,-2774,1196,-2656⟩) (.leaf ⟨4078,3891,-2737,1140,-2667⟩) (.leaf ⟨4071,3783,-2729,1197,-2682⟩) (.leaf ⟨4073,3877,-2692,1142,-2693⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030132 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4056,3224,-2860,1541,-2655⟩) (.leaf ⟨4058,3314,-2836,1481,-2662⟩) (.leaf ⟨4051,3217,-2818,1537,-2679⟩) (.leaf ⟨4053,3305,-2794,1478,-2687⟩)) (.branch (.leaf ⟨4059,3404,-2810,1423,-2670⟩) (.leaf ⟨4061,3495,-2782,1366,-2678⟩) (.leaf ⟨4054,3394,-2767,1421,-2695⟩) (.leaf ⟨4056,3484,-2739,1365,-2703⟩)) (.branch (.leaf ⟨4046,3208,-2776,1533,-2704⟩) (.leaf ⟨4048,3296,-2751,1476,-2711⟩) (.leaf ⟨4041,3200,-2735,1530,-2728⟩) (.leaf ⟨4043,3286,-2709,1474,-2736⟩)) (.branch (.leaf ⟨4049,3384,-2725,1420,-2719⟩) (.leaf ⟨4051,3472,-2696,1365,-2728⟩) (.leaf ⟨4044,3372,-2682,1420,-2744⟩) (.leaf ⟨4046,3460,-2653,1366,-2752⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030133 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4063,3586,-2752,1310,-2687⟩) (.leaf ⟨4065,3677,-2719,1254,-2697⟩) (.leaf ⟨4058,3574,-2708,1310,-2712⟩) (.leaf ⟨4059,3664,-2675,1256,-2722⟩)) (.branch (.leaf ⟨4066,3769,-2684,1199,-2707⟩) (.leaf ⟨4068,3861,-2647,1145,-2719⟩) (.leaf ⟨4061,3755,-2640,1202,-2733⟩) (.leaf ⟨4063,3846,-2602,1148,-2744⟩)) (.branch (.leaf ⟨4053,3561,-2665,1311,-2737⟩) (.leaf ⟨4054,3650,-2631,1258,-2747⟩) (.leaf ⟨4048,3547,-2622,1313,-2762⟩) (.leaf ⟨4049,3635,-2588,1260,-2772⟩)) (.branch (.leaf ⟨4056,3739,-2596,1205,-2758⟩) (.leaf ⟨4058,3829,-2558,1152,-2769⟩) (.leaf ⟨4051,3723,-2552,1208,-2782⟩) (.leaf ⟨4052,3812,-2514,1156,-2794⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030200 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3983,-534,-2032,2499,-2801⟩) (.leaf ⟨3989,-517,-2060,2461,-2794⟩) (.leaf ⟨3981,-520,-2023,2495,-2820⟩) (.leaf ⟨3987,-503,-2051,2458,-2813⟩)) (.branch (.leaf ⟨3994,1409,-2789,2424,-2787⟩) (.leaf ⟨3997,1490,-2804,2385,-2780⟩) (.leaf ⟨3990,1430,-2765,2420,-2806⟩) (.leaf ⟨3992,1508,-2779,2382,-2799⟩)) (.branch (.leaf ⟨3979,-506,-2015,2491,-2838⟩) (.leaf ⟨3983,1372,-2727,2454,-2831⟩) (.leaf ⟨3976,-492,-2007,2488,-2856⟩) (.leaf ⟨3979,1390,-2702,2451,-2850⟩)) (.branch (.leaf ⟨3986,1449,-2740,2417,-2824⟩) (.leaf ⟨3988,1525,-2752,2379,-2818⟩) (.leaf ⟨3981,1465,-2715,2414,-2843⟩) (.leaf ⟨3984,1540,-2726,2376,-2837⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030201 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3999,1570,-2817,3764,-2451⟩) (.leaf ⟨4001,1650,-2828,3536,-2490⟩) (.leaf ⟨3995,1587,-2790,3686,-2479⟩) (.leaf ⟨3997,1665,-2800,3463,-2519⟩)) (.branch (.leaf ⟨4004,1729,-2837,3319,-2528⟩) (.leaf ⟨4006,1809,-2844,3128,-2559⟩) (.leaf ⟨3999,1742,-2808,3258,-2554⟩) (.leaf ⟨4001,1820,-2814,3072,-2585⟩)) (.branch (.leaf ⟨3990,1601,-2763,3617,-2505⟩) (.leaf ⟨3992,1678,-2771,3399,-2545⟩) (.leaf ⟨3986,1615,-2735,3543,-2534⟩) (.leaf ⟨3988,1689,-2742,3331,-2573⟩)) (.branch (.leaf ⟨3995,1754,-2778,3194,-2582⟩) (.leaf ⟨3997,1830,-2783,3014,-2613⟩) (.leaf ⟨3990,1764,-2748,3138,-2608⟩) (.leaf ⟨3992,1838,-2752,2963,-2639⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030202 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3972,1334,-2665,2484,-2875⟩) (.leaf ⟨3974,1407,-2678,2448,-2868⟩) (.outside) (.leaf ⟨3970,1422,-2652,2444,-2886⟩)) (.branch (.leaf ⟨3977,1480,-2689,2411,-2862⟩) (.leaf ⟨3979,1553,-2699,3697,-2519⟩) (.leaf ⟨3972,1494,-2662,2408,-2880⟩) (.leaf ⟨3975,1565,-2671,3617,-2550⟩)) (.branch (.outside) (.leaf ⟨3966,1436,-2626,2441,-2905⟩) (.outside) (.leaf ⟨3961,1448,-2600,2438,-2923⟩)) (.branch (.leaf ⟨3968,1506,-2635,2405,-2899⟩) (.leaf ⟨3970,1576,-2643,3543,-2579⟩) (.leaf ⟨3964,1517,-2608,2402,-2917⟩) (.leaf ⟨3966,1585,-2615,3462,-2611⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030203 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3981,1626,-2707,3477,-2561⟩) (.leaf ⟨3983,1699,-2713,3271,-2600⟩) (.leaf ⟨3977,1637,-2678,3405,-2591⟩) (.leaf ⟨3979,1708,-2684,3207,-2629⟩)) (.branch (.leaf ⟨3985,1828,-2735,3084,-2635⟩) (.leaf ⟨3987,1895,-2736,2915,-2665⟩) (.leaf ⟨3981,1780,-2688,3027,-2663⟩) (.leaf ⟨3983,1852,-2690,2864,-2692⟩)) (.branch (.leaf ⟨3972,1646,-2649,3341,-2619⟩) (.leaf ⟨3974,1716,-2654,3151,-2656⟩) (.leaf ⟨3968,1654,-2620,3271,-2649⟩) (.leaf ⟨3970,1723,-2624,3091,-2685⟩)) (.branch (.leaf ⟨3976,1786,-2657,2977,-2689⟩) (.leaf ⟨3978,1857,-2659,2821,-2718⟩) (.leaf ⟨3972,1792,-2627,2925,-2717⟩) (.leaf ⟨3974,1861,-2628,2775,-2744⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030210 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4008,1888,-2849,2954,-2586⟩) (.leaf ⟨4010,1967,-2853,2796,-2609⟩) (.leaf ⟨4003,1898,-2818,2904,-2612⟩) (.leaf ⟨4005,1975,-2821,2752,-2635⟩)) (.branch (.leaf ⟨4012,2047,-2854,2654,-2629⟩) (.leaf ⟨4014,2126,-2854,2526,-2646⟩) (.leaf ⟨4007,2053,-2821,2615,-2654⟩) (.leaf ⟨4009,2131,-2821,2491,-2671⟩)) (.branch (.leaf ⟨3999,1906,-2786,2851,-2639⟩) (.leaf ⟨4001,1982,-2788,2705,-2661⟩) (.leaf ⟨3994,1913,-2755,2806,-2665⟩) (.leaf ⟨3996,1988,-2756,2665,-2687⟩)) (.branch (.leaf ⟨4003,2059,-2788,2574,-2680⟩) (.leaf ⟨4005,2135,-2787,2456,-2696⟩) (.leaf ⟨3998,2063,-2755,2539,-2705⟩) (.leaf ⟨4000,2139,-2753,2425,-2721⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030211 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4016,2206,-2853,2410,-2660⟩) (.leaf ⟨4018,2285,-2849,2304,-2672⟩) (.leaf ⟨4011,2209,-2818,2379,-2685⟩) (.leaf ⟨4013,2288,-2814,2278,-2697⟩)) (.branch (.leaf ⟨4019,2404,-2855,2210,-2682⟩) (.leaf ⟨4021,2446,-2837,2121,-2691⟩) (.leaf ⟨4015,2367,-2808,2185,-2707⟩) (.leaf ⟨4016,2446,-2801,2102,-2715⟩)) (.branch (.leaf ⟨4006,2212,-2784,2351,-2709⟩) (.leaf ⟨4008,2290,-2779,2254,-2721⟩) (.leaf ⟨4002,2214,-2749,2323,-2734⟩) (.leaf ⟨4003,2290,-2743,2231,-2745⟩)) (.branch (.leaf ⟨4010,2367,-2772,2165,-2731⟩) (.leaf ⟨4012,2445,-2764,2083,-2739⟩) (.leaf ⟨4005,2367,-2736,2145,-2754⟩) (.leaf ⟨4007,2444,-2728,2067,-2763⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030212 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3989,1919,-2723,2763,-2690⟩) (.leaf ⟨3991,1993,-2723,2628,-2712⟩) (.leaf ⟨3985,1924,-2691,2719,-2717⟩) (.leaf ⟨3987,1996,-2691,2589,-2738⟩)) (.branch (.leaf ⟨3993,2067,-2722,2506,-2730⟩) (.leaf ⟨3995,2141,-2719,2397,-2745⟩) (.leaf ⟨3988,2099,-2697,2475,-2754⟩) (.leaf ⟨3990,2142,-2685,2370,-2769⟩)) (.branch (.leaf ⟨3980,1928,-2659,2681,-2742⟩) (.leaf ⟨3982,1999,-2658,2556,-2762⟩) (.leaf ⟨3976,1931,-2628,2642,-2768⟩) (.leaf ⟨3977,2001,-2626,2525,-2787⟩)) (.branch (.leaf ⟨3984,2071,-2656,2444,-2779⟩) (.leaf ⟨3985,2166,-2657,2346,-2793⟩) (.leaf ⟨3979,2072,-2623,2418,-2804⟩) (.leaf ⟨3981,2143,-2618,2321,-2818⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030213 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3997,2215,-2714,2298,-2758⟩) (.leaf ⟨3998,2314,-2714,2210,-2769⟩) (.leaf ⟨3992,2216,-2680,2276,-2782⟩) (.leaf ⟨3994,2290,-2673,2189,-2792⟩)) (.branch (.leaf ⟨4000,2366,-2701,2128,-2778⟩) (.leaf ⟨4002,2442,-2692,2052,-2786⟩) (.leaf ⟨3995,2364,-2665,2112,-2801⟩) (.leaf ⟨3997,2439,-2656,2038,-2809⟩)) (.branch (.leaf ⟨3987,2215,-2646,2255,-2805⟩) (.leaf ⟨3989,2288,-2639,2172,-2816⟩) (.leaf ⟨3982,2232,-2616,2235,-2829⟩) (.leaf ⟨3984,2286,-2604,2155,-2839⟩)) (.branch (.leaf ⟨3991,2362,-2630,2095,-2825⟩) (.leaf ⟨3992,2436,-2620,2026,-2832⟩) (.leaf ⟨3986,2359,-2595,2082,-2848⟩) (.leaf ⟨3987,2432,-2584,2015,-2855⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030220 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3959,1526,-2581,3565,-2607⟩) (.leaf ⟨3961,1593,-2587,3388,-2642⟩) (.leaf ⟨3955,1535,-2553,3471,-2643⟩) (.leaf ⟨3957,1601,-2558,3308,-2675⟩)) (.outside) (.branch (.outside) (.leaf ⟨3952,1607,-2530,3235,-2707⟩) (.outside) (.leaf ⟨3948,1613,-2501,3159,-2742⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030221 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3963,1661,-2591,3209,-2678⟩) (.leaf ⟨3965,1729,-2594,3038,-2712⟩) (.leaf ⟨3959,1667,-2562,3142,-2709⟩) (.leaf ⟨3961,1734,-2565,2981,-2741⟩)) (.branch (.leaf ⟨3967,1797,-2596,2879,-2743⟩) (.leaf ⟨3969,1865,-2597,2736,-2770⟩) (.leaf ⟨3963,1801,-2566,2831,-2770⟩) (.leaf ⟨3964,1868,-2566,2699,-2795⟩)) (.branch (.leaf ⟨3954,1672,-2533,3081,-2738⟩) (.leaf ⟨3956,1738,-2535,2931,-2769⟩) (.leaf ⟨3950,1677,-2504,3018,-2770⟩) (.leaf ⟨3952,1741,-2505,2878,-2798⟩)) (.branch (.leaf ⟨3958,1804,-2535,2789,-2797⟩) (.leaf ⟨3960,1870,-2535,2660,-2822⟩) (.leaf ⟨3954,1806,-2505,2746,-2824⟩) (.leaf ⟨3955,1872,-2504,2626,-2847⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030222 : BoxCovered ⟨⟨-3072,-3008⟩,⟨2784,2816⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030223 : BoxCovered ⟨⟨-3008,-2944⟩,⟨2784,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3945,1681,-2475,2960,-2800⟩) (.leaf ⟨3947,1744,-2475,2831,-2826⟩) (.leaf ⟨3941,1684,-2446,2901,-2831⟩) (.leaf ⟨3943,1747,-2446,2782,-2855⟩)) (.branch (.leaf ⟨3949,1808,-2475,2707,-2850⟩) (.leaf ⟨3951,1873,-2473,2591,-2873⟩) (.leaf ⟨3944,1810,-2445,2669,-2877⟩) (.leaf ⟨3946,1873,-2443,2561,-2897⟩)) (.branch (.outside) (.leaf ⟨3938,1748,-2417,2738,-2883⟩) (.outside) (.leaf ⟨3934,1750,-2387,2694,-2912⟩)) (.branch (.leaf ⟨3940,1811,-2415,2631,-2904⟩) (.leaf ⟨3942,1874,-2413,2529,-2923⟩) (.leaf ⟨3935,1811,-2386,2597,-2930⟩) (.leaf ⟨3937,1873,-2382,2502,-2948⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030230 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3971,1934,-2596,2608,-2793⟩) (.leaf ⟨3973,2003,-2593,2493,-2812⟩) (.leaf ⟨3966,1936,-2564,2576,-2817⟩) (.leaf ⟨3968,2004,-2561,2466,-2836⟩)) (.branch (.leaf ⟨3974,2073,-2590,2393,-2827⟩) (.leaf ⟨3976,2143,-2585,2300,-2841⟩) (.leaf ⟨3970,2072,-2557,2367,-2852⟩) (.leaf ⟨3971,2142,-2551,2280,-2864⟩)) (.branch (.leaf ⟨3961,1956,-2537,2546,-2842⟩) (.leaf ⟨3963,2004,-2529,2440,-2860⟩) (.leaf ⟨3957,1938,-2501,2515,-2867⟩) (.leaf ⟨3959,2004,-2498,2415,-2884⟩)) (.branch (.leaf ⟨3965,2072,-2525,2346,-2875⟩) (.leaf ⟨3967,2140,-2519,2261,-2888⟩) (.leaf ⟨3960,2071,-2492,2326,-2898⟩) (.leaf ⟨3962,2138,-2486,2244,-2910⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030231 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3978,2213,-2578,2216,-2852⟩) (.leaf ⟨3979,2284,-2570,2140,-2862⟩) (.leaf ⟨3973,2211,-2544,2200,-2875⟩) (.leaf ⟨3975,2281,-2536,2126,-2885⟩)) (.branch (.leaf ⟨3981,2355,-2560,2070,-2870⟩) (.leaf ⟨3983,2427,-2549,2004,-2878⟩) (.leaf ⟨3976,2352,-2526,2058,-2893⟩) (.leaf ⟨3978,2423,-2514,1995,-2900⟩)) (.branch (.leaf ⟨3968,2209,-2511,2184,-2898⟩) (.leaf ⟨3970,2278,-2502,2113,-2907⟩) (.leaf ⟨3964,2206,-2478,2169,-2921⟩) (.leaf ⟨3965,2274,-2469,2102,-2929⟩)) (.branch (.leaf ⟨3971,2347,-2492,2048,-2915⟩) (.leaf ⟨3973,2418,-2480,1986,-2922⟩) (.leaf ⟨3967,2343,-2458,2038,-2937⟩) (.leaf ⟨3968,2412,-2446,1979,-2944⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030232 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2784,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3952,1938,-2470,2488,-2891⟩) (.leaf ⟨3954,2003,-2466,2392,-2908⟩) (.leaf ⟨3948,1938,-2439,2461,-2916⟩) (.leaf ⟨3949,2002,-2435,2372,-2931⟩)) (.branch (.leaf ⟨3956,2069,-2460,2306,-2922⟩) (.leaf ⟨3957,2136,-2453,2229,-2933⟩) (.leaf ⟨3951,2067,-2429,2289,-2944⟩) (.leaf ⟨3953,2133,-2421,2213,-2955⟩)) (.branch (.leaf ⟨3943,1937,-2409,2437,-2939⟩) (.leaf ⟨3945,2001,-2403,2350,-2954⟩) (.leaf ⟨3939,1936,-2378,2413,-2964⟩) (.leaf ⟨3940,1999,-2373,2332,-2977⟩)) (.branch (.leaf ⟨3946,2065,-2397,2273,-2967⟩) (.leaf ⟨3948,2130,-2389,2200,-2977⟩) (.leaf ⟨3942,2062,-2366,2257,-2989⟩) (.leaf ⟨3943,2126,-2358,2188,-2999⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030233 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2784,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3959,2203,-2445,2157,-2943⟩) (.leaf ⟨3960,2270,-2435,2092,-2951⟩) (.leaf ⟨3954,2199,-2412,2145,-2965⟩) (.leaf ⟨3956,2266,-2402,2081,-2973⟩)) (.branch (.leaf ⟨3962,2338,-2424,2030,-2959⟩) (.leaf ⟨3963,2406,-2412,1972,-2965⟩) (.leaf ⟨3957,2333,-2391,2022,-2980⟩) (.leaf ⟨3959,2400,-2378,1966,-2987⟩)) (.branch (.leaf ⟨3949,2195,-2380,2135,-2986⟩) (.leaf ⟨3951,2261,-2370,2073,-2995⟩) (.leaf ⟨3945,2191,-2348,2124,-3008⟩) (.leaf ⟨3946,2256,-2337,2065,-3016⟩)) (.branch (.leaf ⟨3952,2327,-2358,2016,-3002⟩) (.leaf ⟨3954,2394,-2345,1961,-3008⟩) (.leaf ⟨3948,2322,-2325,2009,-3023⟩) (.leaf ⟨3949,2388,-2312,1956,-3029⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030300 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4023,2527,-2828,2039,-2699⟩) (.leaf ⟨4025,2608,-2818,1963,-2706⟩) (.leaf ⟨4018,2526,-2791,2023,-2723⟩) (.leaf ⟨4020,2606,-2780,1949,-2730⟩)) (.branch (.leaf ⟨4026,2690,-2806,1893,-2713⟩) (.leaf ⟨4028,2772,-2792,1825,-2719⟩) (.leaf ⟨4021,2686,-2767,1881,-2737⟩) (.leaf ⟨4023,2767,-2753,1816,-2743⟩)) (.branch (.leaf ⟨4013,2524,-2754,2008,-2747⟩) (.leaf ⟨4015,2603,-2743,1937,-2754⟩) (.leaf ⟨4008,2521,-2717,1994,-2770⟩) (.leaf ⟨4010,2599,-2705,1926,-2777⟩)) (.branch (.leaf ⟨4016,2682,-2729,1871,-2760⟩) (.leaf ⟨4018,2762,-2714,1808,-2766⟩) (.leaf ⟨4012,2677,-2692,1861,-2784⟩) (.leaf ⟨4013,2756,-2676,1800,-2790⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030301 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4030,2855,-2776,1761,-2726⟩) (.leaf ⟨4031,2938,-2758,1700,-2732⟩) (.leaf ⟨4025,2849,-2737,1753,-2749⟩) (.leaf ⟨4026,2931,-2718,1694,-2755⟩)) (.branch (.leaf ⟨4033,3021,-2738,1641,-2738⟩) (.leaf ⟨4034,3105,-2717,1584,-2745⟩) (.leaf ⟨4028,3013,-2698,1636,-2762⟩) (.leaf ⟨4029,3096,-2676,1581,-2769⟩)) (.branch (.leaf ⟨4020,2843,-2698,1747,-2773⟩) (.leaf ⟨4021,2924,-2679,1689,-2779⟩) (.leaf ⟨4015,2836,-2659,1741,-2796⟩) (.leaf ⟨4016,2916,-2640,1685,-2802⟩)) (.branch (.leaf ⟨4023,3005,-2658,1633,-2786⟩) (.leaf ⟨4024,3087,-2636,1578,-2792⟩) (.leaf ⟨4018,2996,-2619,1630,-2809⟩) (.leaf ⟨4019,3077,-2596,1577,-2816⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030302 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4003,2535,-2685,1982,-2793⟩) (.leaf ⟨4005,2595,-2668,1916,-2800⟩) (.leaf ⟨3999,2514,-2644,1970,-2817⟩) (.leaf ⟨4000,2590,-2631,1907,-2823⟩)) (.branch (.leaf ⟨4007,2672,-2654,1853,-2807⟩) (.leaf ⟨4008,2750,-2638,1794,-2813⟩) (.leaf ⟨4002,2666,-2617,1846,-2830⟩) (.leaf ⟨4003,2743,-2600,1788,-2836⟩)) (.branch (.leaf ⟨3994,2510,-2608,1960,-2839⟩) (.leaf ⟨3995,2585,-2595,1898,-2846⟩) (.leaf ⟨3989,2505,-2572,1951,-2862⟩) (.leaf ⟨3990,2579,-2558,1891,-2868⟩)) (.branch (.leaf ⟨3997,2660,-2580,1839,-2852⟩) (.leaf ⟨3998,2736,-2563,1783,-2858⟩) (.leaf ⟨3992,2653,-2543,1834,-2875⟩) (.leaf ⟨3993,2728,-2526,1779,-2881⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030303 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4010,2828,-2620,1737,-2819⟩) (.leaf ⟨4011,2907,-2601,1682,-2825⟩) (.leaf ⟨4005,2821,-2582,1732,-2842⟩) (.leaf ⟨4006,2898,-2563,1679,-2848⟩)) (.branch (.leaf ⟨4013,2987,-2580,1628,-2832⟩) (.leaf ⟨4014,3066,-2557,1576,-2839⟩) (.leaf ⟨4008,2977,-2541,1626,-2855⟩) (.leaf ⟨4009,3056,-2518,1575,-2862⟩)) (.branch (.leaf ⟨4000,2812,-2545,1729,-2865⟩) (.leaf ⟨4001,2889,-2524,1676,-2871⟩) (.leaf ⟨3995,2804,-2507,1726,-2887⟩) (.leaf ⟨3996,2880,-2487,1674,-2893⟩)) (.branch (.leaf ⟨4003,2967,-2503,1625,-2878⟩) (.leaf ⟨4004,3050,-2480,1575,-2885⟩) (.leaf ⟨3998,2956,-2465,1624,-2900⟩) (.leaf ⟨4000,3033,-2441,1574,-2907⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030310 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4036,3190,-2693,1528,-2752⟩) (.leaf ⟨4037,3289,-2671,1473,-2760⟩) (.leaf ⟨4031,3180,-2652,1526,-2776⟩) (.leaf ⟨4033,3264,-2627,1472,-2784⟩)) (.branch (.leaf ⟨4039,3361,-2640,1420,-2768⟩) (.leaf ⟨4041,3447,-2611,1367,-2777⟩) (.leaf ⟨4034,3348,-2599,1420,-2792⟩) (.leaf ⟨4036,3433,-2569,1368,-2801⟩)) (.branch (.leaf ⟨4026,3169,-2612,1525,-2800⟩) (.leaf ⟨4028,3252,-2586,1472,-2807⟩) (.leaf ⟨4021,3158,-2572,1524,-2823⟩) (.leaf ⟨4023,3240,-2545,1473,-2831⟩)) (.branch (.leaf ⟨4029,3335,-2557,1421,-2816⟩) (.leaf ⟨4031,3419,-2527,1370,-2825⟩) (.leaf ⟨4024,3322,-2517,1422,-2839⟩) (.leaf ⟨4026,3405,-2486,1372,-2848⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030311 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2688,2720⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4043,3533,-2579,1314,-2786⟩) (.leaf ⟨4044,3620,-2545,1263,-2796⟩) (.leaf ⟨4037,3518,-2537,1317,-2810⟩) (.leaf ⟨4039,3604,-2503,1266,-2820⟩)) (.branch (.leaf ⟨4046,3707,-2509,1211,-2807⟩) (.leaf ⟨4047,3794,-2471,1160,-2819⟩) (.leaf ⟨4041,3690,-2466,1215,-2831⟩) (.leaf ⟨4042,3776,-2428,1165,-2843⟩)) (.branch (.leaf ⟨4032,3503,-2495,1319,-2834⟩) (.leaf ⟨4034,3588,-2461,1269,-2844⟩) (.leaf ⟨4027,3488,-2454,1322,-2858⟩) (.leaf ⟨4029,3571,-2419,1272,-2868⟩)) (.branch (.leaf ⟨4035,3673,-2424,1219,-2855⟩) (.leaf ⟨4037,3758,-2386,1169,-2867⟩) (.leaf ⟨4030,3655,-2382,1223,-2879⟩) (.leaf ⟨4032,3739,-2344,1174,-2891⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030312 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4016,3147,-2532,1524,-2846⟩) (.leaf ⟨4018,3227,-2505,1473,-2854⟩) (.leaf ⟨4011,3135,-2492,1524,-2869⟩) (.leaf ⟨4013,3215,-2465,1475,-2877⟩)) (.branch (.leaf ⟨4019,3309,-2476,1424,-2863⟩) (.leaf ⟨4021,3390,-2446,1374,-2872⟩) (.leaf ⟨4014,3295,-2436,1425,-2886⟩) (.leaf ⟨4016,3375,-2405,1377,-2895⟩)) (.branch (.leaf ⟨4006,3123,-2453,1525,-2892⟩) (.leaf ⟨4008,3201,-2426,1476,-2900⟩) (.leaf ⟨4001,3110,-2415,1526,-2915⟩) (.leaf ⟨4003,3188,-2387,1478,-2923⟩)) (.branch (.leaf ⟨4009,3281,-2397,1428,-2909⟩) (.leaf ⟨4011,3360,-2366,1380,-2918⟩) (.leaf ⟨4004,3266,-2358,1430,-2931⟩) (.leaf ⟨4006,3345,-2326,1383,-2941⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030313 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2720,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4022,3472,-2413,1325,-2881⟩) (.leaf ⟨4024,3555,-2378,1276,-2892⟩) (.leaf ⟨4017,3456,-2372,1328,-2905⟩) (.leaf ⟨4019,3538,-2337,1280,-2915⟩)) (.branch (.leaf ⟨4025,3637,-2341,1228,-2903⟩) (.leaf ⟨4027,3720,-2302,1179,-2915⟩) (.leaf ⟨4020,3619,-2300,1232,-2926⟩) (.leaf ⟨4022,3701,-2261,1184,-2938⟩)) (.branch (.leaf ⟨4012,3440,-2332,1332,-2928⟩) (.leaf ⟨4014,3520,-2297,1284,-2938⟩) (.leaf ⟨4007,3424,-2293,1336,-2951⟩) (.leaf ⟨4009,3503,-2257,1289,-2961⟩)) (.branch (.leaf ⟨4015,3601,-2260,1237,-2950⟩) (.leaf ⟨4016,3682,-2221,1190,-2962⟩) (.leaf ⟨4010,3582,-2220,1242,-2973⟩) (.leaf ⟨4011,3662,-2181,1195,-2985⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030320 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3984,2500,-2537,1943,-2884⟩) (.leaf ⟨3986,2573,-2522,1884,-2891⟩) (.leaf ⟨3979,2494,-2501,1935,-2907⟩) (.leaf ⟨3981,2566,-2487,1878,-2913⟩)) (.branch (.leaf ⟨3987,2646,-2507,1829,-2897⟩) (.leaf ⟨3988,2720,-2489,1775,-2903⟩) (.leaf ⟨3982,2639,-2471,1825,-2919⟩) (.leaf ⟨3984,2712,-2453,1772,-2925⟩)) (.branch (.leaf ⟨3974,2488,-2466,1929,-2928⟩) (.leaf ⟨3976,2560,-2452,1874,-2935⟩) (.leaf ⟨3970,2482,-2432,1923,-2950⟩) (.leaf ⟨3971,2552,-2417,1869,-2956⟩)) (.branch (.leaf ⟨3977,2631,-2435,1821,-2941⟩) (.leaf ⟨3979,2703,-2417,1770,-2947⟩) (.leaf ⟨3973,2623,-2400,1817,-2962⟩) (.leaf ⟨3974,2695,-2381,1768,-2969⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030321 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3990,2795,-2470,1723,-2909⟩) (.leaf ⟨3992,2870,-2449,1673,-2916⟩) (.leaf ⟨3985,2786,-2434,1722,-2931⟩) (.leaf ⟨3987,2860,-2412,1672,-2938⟩)) (.branch (.leaf ⟨3993,2945,-2427,1624,-2922⟩) (.leaf ⟨3995,3021,-2403,1575,-2930⟩) (.leaf ⟨3988,2934,-2390,1624,-2944⟩) (.leaf ⟨3990,3009,-2365,1576,-2952⟩)) (.branch (.leaf ⟨3980,2776,-2397,1720,-2953⟩) (.leaf ⟨3982,2849,-2376,1671,-2960⟩) (.leaf ⟨3976,2766,-2361,1719,-2975⟩) (.leaf ⟨3977,2839,-2340,1671,-2981⟩)) (.branch (.leaf ⟨3984,2923,-2353,1624,-2966⟩) (.leaf ⟨3985,2997,-2328,1577,-2974⟩) (.leaf ⟨3979,2911,-2316,1624,-2988⟩) (.leaf ⟨3980,2985,-2291,1578,-2995⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030322 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2784,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3965,2475,-2398,1918,-2972⟩) (.leaf ⟨3966,2545,-2382,1865,-2978⟩) (.leaf ⟨3960,2469,-2364,1913,-2993⟩) (.leaf ⟨3961,2537,-2348,1862,-2999⟩)) (.branch (.leaf ⟨3968,2615,-2365,1815,-2984⟩) (.leaf ⟨3969,2685,-2346,1766,-2990⟩) (.leaf ⟨3963,2607,-2330,1813,-3005⟩) (.leaf ⟨3965,2676,-2311,1765,-3011⟩)) (.branch (.leaf ⟨3955,2462,-2330,1909,-3014⟩) (.leaf ⟨3957,2529,-2314,1859,-3020⟩) (.leaf ⟨3950,2457,-2297,1906,-3035⟩) (.leaf ⟨3952,2521,-2280,1857,-3041⟩)) (.branch (.leaf ⟨3958,2598,-2296,1811,-3026⟩) (.leaf ⟨3960,2667,-2277,1764,-3032⟩) (.leaf ⟨3954,2589,-2262,1810,-3047⟩) (.leaf ⟨3955,2657,-2243,1764,-3053⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030323 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2784,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3971,2756,-2326,1718,-2996⟩) (.leaf ⟨3972,2828,-2304,1672,-3003⟩) (.leaf ⟨3966,2746,-2291,1718,-3017⟩) (.leaf ⟨3968,2817,-2269,1672,-3024⟩)) (.branch (.leaf ⟨3974,2900,-2280,1625,-3010⟩) (.leaf ⟨3975,2972,-2255,1580,-3017⟩) (.leaf ⟨3969,2888,-2245,1627,-3031⟩) (.leaf ⟨3970,2959,-2219,1582,-3038⟩)) (.branch (.leaf ⟨3961,2736,-2256,1718,-3038⟩) (.leaf ⟨3963,2806,-2234,1673,-3045⟩) (.leaf ⟨3957,2725,-2222,1718,-3059⟩) (.leaf ⟨3958,2794,-2199,1674,-3066⟩)) (.branch (.leaf ⟨3964,2876,-2210,1628,-3052⟩) (.leaf ⟨3966,2946,-2184,1584,-3059⟩) (.leaf ⟨3959,2864,-2175,1630,-3073⟩) (.leaf ⟨3961,2933,-2149,1586,-3080⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030330 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3996,3098,-2377,1527,-2937⟩) (.leaf ⟨3998,3174,-2349,1480,-2945⟩) (.leaf ⟨3991,3085,-2339,1529,-2959⟩) (.leaf ⟨3993,3160,-2311,1482,-2968⟩)) (.branch (.leaf ⟨3999,3251,-2319,1433,-2954⟩) (.leaf ⟨4001,3329,-2287,1386,-2963⟩) (.leaf ⟨3994,3237,-2281,1436,-2976⟩) (.leaf ⟨3996,3313,-2249,1389,-2986⟩)) (.branch (.leaf ⟨3987,3071,-2302,1530,-2981⟩) (.leaf ⟨3988,3146,-2273,1484,-2990⟩) (.leaf ⟨3982,3058,-2265,1533,-3003⟩) (.leaf ⟨3983,3132,-2236,1487,-3011⟩)) (.branch (.leaf ⟨3989,3222,-2243,1439,-2998⟩) (.leaf ⟨3991,3297,-2211,1393,-3008⟩) (.leaf ⟨3984,3206,-2206,1442,-3020⟩) (.leaf ⟨3986,3281,-2174,1397,-3030⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030331 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2752,2784⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4002,3407,-2254,1339,-2973⟩) (.leaf ⟨4004,3485,-2218,1293,-2984⟩) (.leaf ⟨3997,3390,-2215,1344,-2996⟩) (.leaf ⟨3999,3467,-2180,1298,-3007⟩)) (.branch (.leaf ⟨4005,3563,-2181,1247,-2995⟩) (.leaf ⟨4006,3642,-2141,1201,-3008⟩) (.leaf ⟨4000,3545,-2142,1252,-3018⟩) (.leaf ⟨4001,3622,-2102,1206,-3030⟩)) (.branch (.leaf ⟨3992,3373,-2177,1348,-3018⟩) (.leaf ⟨3993,3449,-2141,1303,-3029⟩) (.leaf ⟨3987,3356,-2139,1352,-3040⟩) (.leaf ⟨3988,3431,-2103,1307,-3051⟩)) (.branch (.leaf ⟨3995,3526,-2103,1257,-3040⟩) (.leaf ⟨3996,3602,-2064,1212,-3053⟩) (.leaf ⟨3990,3506,-2066,1263,-3063⟩) (.leaf ⟨3991,3582,-2026,1218,-3075⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030332 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2784,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3977,3045,-2228,1535,-3025⟩) (.leaf ⟨3978,3118,-2199,1490,-3033⟩) (.leaf ⟨3972,3031,-2192,1537,-3046⟩) (.leaf ⟨3973,3103,-2163,1493,-3055⟩)) (.branch (.leaf ⟨3980,3191,-2169,1445,-3042⟩) (.leaf ⟨3981,3265,-2137,1401,-3052⟩) (.leaf ⟨3975,3175,-2133,1449,-3064⟩) (.leaf ⟨3976,3248,-2100,1405,-3073⟩)) (.branch (.leaf ⟨3967,3017,-2157,1540,-3067⟩) (.leaf ⟨3968,3088,-2127,1496,-3076⟩) (.leaf ⟨3962,3003,-2121,1543,-3088⟩) (.leaf ⟨3964,3073,-2092,1500,-3097⟩)) (.branch (.leaf ⟨3970,3160,-2097,1453,-3085⟩) (.leaf ⟨3971,3232,-2064,1409,-3095⟩) (.leaf ⟨3965,3144,-2061,1457,-3106⟩) (.leaf ⟨3966,3215,-2028,1414,-3116⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030333 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2784,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3982,3339,-2102,1357,-3062⟩) (.leaf ⟨3983,3413,-2066,1312,-3073⟩) (.leaf ⟨3977,3321,-2066,1361,-3084⟩) (.leaf ⟨3978,3394,-2029,1318,-3095⟩)) (.branch (.leaf ⟨3985,3487,-2028,1268,-3085⟩) (.leaf ⟨3986,3562,-1988,1224,-3097⟩) (.leaf ⟨3980,3468,-1991,1274,-3106⟩) (.leaf ⟨3981,3541,-1951,1230,-3119⟩)) (.branch (.leaf ⟨3972,3304,-2029,1366,-3105⟩) (.leaf ⟨3973,3376,-1993,1323,-3116⟩) (.leaf ⟨3967,3286,-1994,1371,-3126⟩) (.leaf ⟨3969,3357,-1957,1328,-3137⟩)) (.branch (.leaf ⟨3975,3448,-1955,1279,-3128⟩) (.leaf ⟨3976,3521,-1915,1236,-3140⟩) (.leaf ⟨3970,3429,-1919,1285,-3149⟩) (.leaf ⟨3971,3501,-1879,1242,-3162⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031000 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4131,4057,-3157,1079,-2408⟩) (.leaf ⟨4133,4166,-3119,1012,-2419⟩) (.leaf ⟨4126,4060,-3112,1076,-2436⟩) (.leaf ⟨4128,4168,-3074,1011,-2448⟩)) (.branch (.leaf ⟨4135,4274,-3079,946,-2432⟩) (.leaf ⟨4137,4383,-3036,881,-2445⟩) (.leaf ⟨4130,4275,-3033,946,-2460⟩) (.leaf ⟨4132,4382,-2990,882,-2474⟩)) (.branch (.leaf ⟨4121,4061,-3067,1074,-2464⟩) (.leaf ⟨4123,4166,-3029,1010,-2476⟩) (.leaf ⟨4116,4058,-3021,1073,-2491⟩) (.leaf ⟨4118,4162,-2982,1010,-2503⟩)) (.branch (.leaf ⟨4125,4272,-2987,947,-2488⟩) (.leaf ⟨4127,4378,-2943,884,-2502⟩) (.leaf ⟨4120,4267,-2941,948,-2516⟩) (.leaf ⟨4122,4372,-2896,887,-2530⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031001 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4139,4491,-2989,817,-2460⟩) (.leaf ⟨4141,4599,-2940,753,-2475⟩) (.leaf ⟨4134,4489,-2943,819,-2488⟩) (.leaf ⟨4136,4596,-2893,757,-2504⟩)) (.branch (.leaf ⟨4142,4706,-2887,690,-2492⟩) (.leaf ⟨4144,4814,-2831,627,-2510⟩) (.leaf ⟨4137,4702,-2840,695,-2521⟩) (.leaf ⟨4139,4808,-2784,633,-2539⟩)) (.branch (.leaf ⟨4129,4484,-2896,822,-2517⟩) (.leaf ⟨4130,4590,-2846,761,-2533⟩) (.leaf ⟨4123,4476,-2848,826,-2545⟩) (.leaf ⟨4125,4581,-2798,766,-2561⟩)) (.branch (.leaf ⟨4132,4695,-2792,700,-2550⟩) (.leaf ⟨4134,4800,-2736,639,-2568⟩) (.leaf ⟨4127,4685,-2745,706,-2579⟩) (.leaf ⟨4129,4789,-2688,646,-2597⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031002 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4111,4053,-2975,1073,-2519⟩) (.leaf ⟨4113,4156,-2936,1011,-2531⟩) (.leaf ⟨4106,4046,-2929,1073,-2546⟩) (.leaf ⟨4108,4148,-2889,1013,-2559⟩)) (.branch (.leaf ⟨4115,4259,-2894,951,-2544⟩) (.leaf ⟨4116,4363,-2849,890,-2558⟩) (.leaf ⟨4109,4249,-2847,953,-2572⟩) (.leaf ⟨4111,4352,-2801,894,-2586⟩)) (.branch (.leaf ⟨4101,4037,-2883,1074,-2573⟩) (.leaf ⟨4102,4137,-2843,1015,-2586⟩) (.leaf ⟨4095,4026,-2836,1076,-2600⟩) (.leaf ⟨4097,4125,-2796,1018,-2613⟩)) (.branch (.leaf ⟨4104,4238,-2800,957,-2599⟩) (.leaf ⟨4106,4339,-2754,898,-2613⟩) (.leaf ⟨4099,4225,-2753,960,-2626⟩) (.leaf ⟨4101,4324,-2707,903,-2641⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031003 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4118,4466,-2801,831,-2573⟩) (.leaf ⟨4120,4569,-2750,771,-2590⟩) (.leaf ⟨4113,4454,-2753,835,-2601⟩) (.leaf ⟨4115,4556,-2702,777,-2617⟩)) (.branch (.leaf ⟨4122,4673,-2697,712,-2607⟩) (.leaf ⟨4123,4776,-2640,653,-2625⟩) (.leaf ⟨4116,4658,-2649,719,-2635⟩) (.leaf ⟨4118,4760,-2592,660,-2653⟩)) (.branch (.leaf ⟨4108,4440,-2706,840,-2629⟩) (.leaf ⟨4109,4540,-2655,783,-2645⟩) (.leaf ⟨4102,4424,-2658,846,-2656⟩) (.leaf ⟨4104,4523,-2607,789,-2672⟩)) (.branch (.leaf ⟨4111,4641,-2601,725,-2663⟩) (.leaf ⟨4113,4742,-2544,668,-2681⟩) (.leaf ⟨4106,4623,-2553,732,-2690⟩) (.leaf ⟨4107,4723,-2496,676,-2709⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031020 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4090,4014,-2790,1078,-2627⟩) (.leaf ⟨4092,4112,-2749,1021,-2639⟩) (.leaf ⟨4085,4000,-2744,1081,-2653⟩) (.leaf ⟨4087,4097,-2703,1025,-2666⟩)) (.branch (.leaf ⟨4094,4210,-2706,964,-2653⟩) (.leaf ⟨4095,4308,-2660,908,-2667⟩) (.leaf ⟨4089,4194,-2659,969,-2680⟩) (.leaf ⟨4090,4291,-2613,913,-2694⟩)) (.branch (.leaf ⟨4080,3986,-2698,1084,-2679⟩) (.leaf ⟨4082,4081,-2657,1029,-2692⟩) (.leaf ⟨4075,3970,-2653,1087,-2705⟩) (.leaf ⟨4076,4064,-2611,1033,-2718⟩)) (.branch (.leaf ⟨4083,4177,-2613,974,-2706⟩) (.leaf ⟨4085,4273,-2566,919,-2721⟩) (.leaf ⟨4078,4159,-2567,979,-2732⟩) (.leaf ⟨4080,4253,-2520,925,-2747⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031021 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2624,2656⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4097,4407,-2611,852,-2683⟩) (.leaf ⟨4099,4505,-2559,796,-2700⟩) (.leaf ⟨4092,4388,-2564,858,-2710⟩) (.leaf ⟨4093,4485,-2512,803,-2726⟩)) (.branch (.leaf ⟨4100,4603,-2505,740,-2717⟩) (.leaf ⟨4102,4702,-2448,684,-2736⟩) (.leaf ⟨4095,4583,-2458,748,-2744⟩) (.leaf ⟨4097,4680,-2401,693,-2763⟩)) (.branch (.leaf ⟨4087,4368,-2517,864,-2736⟩) (.leaf ⟨4088,4464,-2465,810,-2753⟩) (.leaf ⟨4081,4348,-2471,871,-2763⟩) (.leaf ⟨4083,4443,-2419,817,-2779⟩)) (.leaf ⟨4152,4597,-2359,730,-2793⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031022 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4070,3954,-2607,1091,-2731⟩) (.leaf ⟨4071,4047,-2565,1037,-2744⟩) (.leaf ⟨4064,3937,-2562,1095,-2756⟩) (.leaf ⟨4066,4029,-2520,1042,-2769⟩)) (.branch (.leaf ⟨4073,4140,-2521,984,-2758⟩) (.leaf ⟨4074,4233,-2474,931,-2773⟩) (.leaf ⟨4068,4120,-2476,990,-2783⟩) (.leaf ⟨4069,4212,-2429,937,-2798⟩)) (.branch (.leaf ⟨4059,3919,-2518,1100,-2781⟩) (.leaf ⟨4061,4010,-2476,1047,-2795⟩) (.leaf ⟨4054,3901,-2474,1104,-2806⟩) (.leaf ⟨4056,3990,-2431,1053,-2820⟩)) (.branch (.leaf ⟨4062,4100,-2431,996,-2809⟩) (.leaf ⟨4064,4191,-2383,944,-2824⟩) (.leaf ⟨4057,4080,-2386,1002,-2834⟩) (.leaf ⟨4059,4169,-2339,950,-2849⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031023 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2656,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4076,4327,-2424,878,-2789⟩) (.leaf ⟨4077,4420,-2372,825,-2805⟩) (.leaf ⟨4071,4305,-2379,885,-2814⟩) (.leaf ⟨4072,4397,-2327,832,-2831⟩)) (.leaf ⟨4141,4548,-2266,748,-2846⟩) (.leaf ⟨4129,4316,-2286,868,-2861⟩) (.leaf ⟨4131,4497,-2176,766,-2897⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032010 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2816,2848⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3934,1934,-2348,2392,-2987⟩) (.leaf ⟨3936,1997,-2342,2314,-3000⟩) (.leaf ⟨3929,1933,-2318,2372,-3010⟩) (.leaf ⟨3931,1994,-2312,2298,-3022⟩)) (.branch (.leaf ⟨3937,2059,-2335,2243,-3011⟩) (.leaf ⟨3939,2123,-2326,2176,-3021⟩) (.leaf ⟨3933,2056,-2304,2229,-3033⟩) (.leaf ⟨3934,2119,-2295,2166,-3042⟩)) (.branch (.leaf ⟨3925,1931,-2288,2352,-3034⟩) (.leaf ⟨3926,1991,-2282,2283,-3045⟩) (.leaf ⟨3920,1928,-2259,2335,-3056⟩) (.leaf ⟨3922,1988,-2252,2269,-3067⟩)) (.branch (.leaf ⟨3928,2053,-2274,2218,-3055⟩) (.leaf ⟨3929,2114,-2264,2157,-3063⟩) (.leaf ⟨3923,2049,-2243,2207,-3076⟩) (.leaf ⟨3925,2110,-2234,2148,-3085⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032011 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2816,2848⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3940,2187,-2317,2115,-3029⟩) (.leaf ⟨3942,2251,-2305,2058,-3037⟩) (.leaf ⟨3935,2182,-2285,2107,-3050⟩) (.leaf ⟨3937,2245,-2274,2051,-3058⟩)) (.branch (.leaf ⟨3943,2316,-2293,2004,-3044⟩) (.leaf ⟨3944,2381,-2279,1952,-3050⟩) (.leaf ⟨3938,2309,-2261,1999,-3064⟩) (.leaf ⟨3940,2374,-2247,1948,-3071⟩)) (.branch (.leaf ⟨3931,2177,-2254,2099,-3071⟩) (.leaf ⟨3932,2240,-2242,2046,-3078⟩) (.leaf ⟨3926,2172,-2223,2093,-3092⟩) (.leaf ⟨3927,2234,-2211,2041,-3099⟩)) (.branch (.leaf ⟨3934,2303,-2229,1994,-3085⟩) (.leaf ⟨3935,2367,-2215,1945,-3091⟩) (.leaf ⟨3929,2296,-2198,1991,-3105⟩) (.leaf ⟨3930,2360,-2183,1943,-3111⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032012 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2848,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3916,1926,-2229,2318,-3079⟩) (.leaf ⟨3917,1985,-2222,2256,-3089⟩) (.leaf ⟨3911,1923,-2201,2303,-3101⟩) (.leaf ⟨3913,1981,-2193,2243,-3110⟩)) (.branch (.leaf ⟨3919,2045,-2214,2196,-3097⟩) (.leaf ⟨3920,2105,-2204,2140,-3105⟩) (.leaf ⟨3914,2041,-2184,2187,-3118⟩) (.leaf ⟨3915,2103,-2174,2133,-3126⟩)) (.branch (.leaf ⟨3907,1920,-2172,2288,-3124⟩) (.leaf ⟨3908,1978,-2164,2232,-3132⟩) (.outside) (.leaf ⟨3904,1974,-2135,2221,-3153⟩)) (.branch (.leaf ⟨3910,2036,-2155,2178,-3139⟩) (.leaf ⟨3911,2095,-2144,2126,-3146⟩) (.leaf ⟨3905,2032,-2126,2170,-3160⟩) (.leaf ⟨3906,2090,-2115,2120,-3166⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032013 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2848,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3922,2166,-2193,2086,-3113⟩) (.leaf ⟨3923,2228,-2180,2036,-3119⟩) (.leaf ⟨3917,2161,-2163,2081,-3133⟩) (.leaf ⟨3918,2221,-2150,2032,-3139⟩)) (.branch (.leaf ⟨3924,2290,-2167,1987,-3125⟩) (.leaf ⟨3926,2352,-2152,1940,-3131⟩) (.leaf ⟨3920,2283,-2136,1984,-3145⟩) (.leaf ⟨3921,2344,-2121,1939,-3151⟩)) (.branch (.leaf ⟨3912,2155,-2133,2076,-3153⟩) (.leaf ⟨3914,2215,-2120,2028,-3159⟩) (.leaf ⟨3908,2149,-2103,2071,-3173⟩) (.leaf ⟨3909,2208,-2090,2025,-3179⟩)) (.branch (.leaf ⟨3915,2276,-2106,1982,-3165⟩) (.leaf ⟨3917,2337,-2090,1937,-3171⟩) (.leaf ⟨3911,2268,-2076,1980,-3184⟩) (.leaf ⟨3912,2329,-2060,1936,-3190⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032030 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2880,2912⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3899,1970,-2107,2212,-3173⟩) (.outside) (.outside)) (.branch (.leaf ⟨3900,2027,-2097,2163,-3180⟩) (.leaf ⟨3902,2085,-2086,2114,-3186⟩) (.leaf ⟨3896,2022,-2068,2156,-3200⟩) (.leaf ⟨3897,2079,-2057,2109,-3206⟩)) (.outside) (.branch (.leaf ⟨3891,2017,-2040,2150,-3220⟩) (.leaf ⟨3893,2073,-2029,2105,-3226⟩) (.outside) (.leaf ⟨3888,2067,-2001,2101,-3245⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032031 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2880,2912⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3903,2143,-2074,2067,-3192⟩) (.leaf ⟨3905,2202,-2060,2022,-3198⟩) (.leaf ⟨3899,2137,-2045,2064,-3212⟩) (.leaf ⟨3900,2195,-2031,2020,-3217⟩)) (.branch (.leaf ⟨3906,2261,-2046,1978,-3204⟩) (.leaf ⟨3908,2320,-2030,1935,-3209⟩) (.leaf ⟨3902,2253,-2016,1976,-3223⟩) (.leaf ⟨3903,2312,-2000,1935,-3228⟩)) (.branch (.leaf ⟨3894,2130,-2016,2061,-3231⟩) (.leaf ⟨3896,2188,-2002,2017,-3236⟩) (.leaf ⟨3890,2124,-1988,2058,-3250⟩) (.leaf ⟨3891,2181,-1974,2016,-3255⟩)) (.branch (.leaf ⟨3897,2246,-1987,1975,-3242⟩) (.leaf ⟨3899,2304,-1971,1934,-3247⟩) (.leaf ⟨3893,2238,-1958,1975,-3261⟩) (.leaf ⟨3894,2295,-1942,1934,-3266⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032032 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2912,2944⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨3884,2061,-1973,2097,-3264⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032033 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2912,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3885,2117,-1960,2055,-3269⟩) (.leaf ⟨3887,2173,-1946,2014,-3274⟩) (.leaf ⟨3881,2110,-1932,2053,-3288⟩) (.leaf ⟨3882,2166,-1918,2013,-3293⟩)) (.branch (.leaf ⟨3888,2230,-1930,1974,-3279⟩) (.leaf ⟨3890,2287,-1913,1934,-3285⟩) (.leaf ⟨3884,2222,-1902,1974,-3298⟩) (.leaf ⟨3885,2278,-1885,1935,-3303⟩)) (.branch (.leaf ⟨3877,2103,-1905,2052,-3306⟩) (.leaf ⟨3878,2158,-1890,2012,-3311⟩) (.outside) (.leaf ⟨3874,2151,-1863,2012,-3329⟩)) (.branch (.leaf ⟨3879,2214,-1874,1974,-3316⟩) (.leaf ⟨3881,2269,-1857,1935,-3321⟩) (.leaf ⟨3875,2205,-1846,1974,-3334⟩) (.leaf ⟨3876,2260,-1829,1936,-3339⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032100 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2816,2848⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3946,2447,-2264,1903,-3056⟩) (.leaf ⟨3947,2513,-2247,1855,-3062⟩) (.leaf ⟨3941,2439,-2231,1900,-3076⟩) (.leaf ⟨3943,2505,-2214,1854,-3082⟩)) (.branch (.leaf ⟨3949,2580,-2229,1809,-3068⟩) (.leaf ⟨3950,2647,-2209,1764,-3074⟩) (.leaf ⟨3944,2571,-2196,1808,-3088⟩) (.leaf ⟨3946,2637,-2176,1764,-3094⟩)) (.branch (.leaf ⟨3937,2431,-2199,1898,-3097⟩) (.leaf ⟨3938,2496,-2182,1853,-3103⟩) (.leaf ⟨3932,2423,-2167,1897,-3117⟩) (.leaf ⟨3933,2487,-2149,1852,-3123⟩)) (.branch (.leaf ⟨3940,2561,-2163,1808,-3108⟩) (.leaf ⟨3941,2627,-2143,1764,-3114⟩) (.leaf ⟨3935,2552,-2130,1808,-3129⟩) (.leaf ⟨3936,2616,-2110,1765,-3135⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032101 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2816,2848⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3952,2715,-2188,1719,-3080⟩) (.leaf ⟨3953,2783,-2165,1675,-3087⟩) (.leaf ⟨3947,2704,-2154,1720,-3101⟩) (.leaf ⟨3949,2771,-2131,1677,-3107⟩)) (.branch (.leaf ⟨3955,2851,-2140,1632,-3094⟩) (.leaf ⟨3956,2920,-2114,1589,-3101⟩) (.leaf ⟨3950,2839,-2106,1634,-3114⟩) (.leaf ⟨3951,2907,-2080,1591,-3122⟩)) (.branch (.leaf ⟨3942,2693,-2121,1721,-3121⟩) (.leaf ⟨3944,2759,-2098,1678,-3128⟩) (.leaf ⟨3938,2682,-2088,1722,-3141⟩) (.leaf ⟨3939,2747,-2065,1680,-3148⟩)) (.branch (.leaf ⟨3945,2826,-2073,1636,-3135⟩) (.leaf ⟨3946,2893,-2046,1594,-3142⟩) (.leaf ⟨3940,2813,-2040,1639,-3155⟩) (.leaf ⟨3942,2880,-2013,1597,-3163⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032102 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2848,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3927,2415,-2135,1895,-3137⟩) (.leaf ⟨3929,2478,-2118,1851,-3143⟩) (.leaf ⟨3923,2406,-2104,1894,-3157⟩) (.leaf ⟨3924,2469,-2086,1851,-3162⟩)) (.branch (.leaf ⟨3930,2542,-2098,1808,-3148⟩) (.leaf ⟨3932,2606,-2078,1766,-3155⟩) (.leaf ⟨3926,2532,-2067,1809,-3168⟩) (.leaf ⟨3927,2595,-2046,1767,-3174⟩)) (.branch (.leaf ⟨3918,2398,-2073,1894,-3176⟩) (.leaf ⟨3920,2460,-2055,1851,-3182⟩) (.leaf ⟨3914,2389,-2043,1893,-3196⟩) (.leaf ⟨3915,2450,-2024,1852,-3201⟩)) (.branch (.leaf ⟨3921,2522,-2035,1809,-3188⟩) (.leaf ⟨3922,2585,-2014,1768,-3194⟩) (.leaf ⟨3916,2512,-2004,1810,-3207⟩) (.leaf ⟨3918,2574,-1983,1770,-3213⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032103 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2848,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3933,2670,-2056,1724,-3161⟩) (.leaf ⟨3934,2735,-2032,1682,-3168⟩) (.leaf ⟨3928,2659,-2024,1726,-3181⟩) (.leaf ⟨3930,2723,-2000,1685,-3188⟩)) (.branch (.leaf ⟨3936,2800,-2007,1641,-3175⟩) (.leaf ⟨3937,2866,-1980,1600,-3183⟩) (.leaf ⟨3931,2788,-1974,1644,-3195⟩) (.leaf ⟨3932,2852,-1947,1603,-3203⟩)) (.branch (.leaf ⟨3924,2648,-1992,1727,-3200⟩) (.leaf ⟨3925,2711,-1968,1687,-3207⟩) (.leaf ⟨3919,2636,-1961,1730,-3220⟩) (.leaf ⟨3920,2699,-1936,1690,-3227⟩)) (.branch (.leaf ⟨3926,2774,-1942,1647,-3214⟩) (.leaf ⟨3927,2838,-1915,1607,-3222⟩) (.leaf ⟨3921,2761,-1911,1650,-3234⟩) (.leaf ⟨3923,2824,-1883,1610,-3242⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032110 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2816,2848⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3957,2989,-2087,1546,-3109⟩) (.leaf ⟨3959,3059,-2057,1503,-3118⟩) (.leaf ⟨3953,2975,-2052,1549,-3130⟩) (.leaf ⟨3954,3043,-2023,1507,-3139⟩)) (.branch (.leaf ⟨3960,3128,-2026,1461,-3127⟩) (.leaf ⟨3961,3198,-1993,1418,-3137⟩) (.leaf ⟨3955,3112,-1991,1465,-3148⟩) (.leaf ⟨3956,3181,-1958,1423,-3158⟩)) (.branch (.leaf ⟨3948,2961,-2018,1552,-3150⟩) (.leaf ⟨3949,3028,-1988,1511,-3159⟩) (.leaf ⟨3943,2946,-1985,1556,-3171⟩) (.leaf ⟨3944,3013,-1955,1515,-3180⟩)) (.branch (.leaf ⟨3950,3096,-1957,1469,-3168⟩) (.leaf ⟨3951,3165,-1924,1427,-3178⟩) (.leaf ⟨3945,3080,-1923,1473,-3189⟩) (.leaf ⟨3947,3148,-1890,1432,-3199⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032111 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2816,2848⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3962,3268,-1958,1376,-3147⟩) (.leaf ⟨3964,3339,-1922,1333,-3159⟩) (.leaf ⟨3958,3251,-1923,1381,-3168⟩) (.leaf ⟨3959,3320,-1887,1339,-3179⟩)) (.leaf ⟨4031,3435,-1846,1272,-3187⟩) (.branch (.leaf ⟨3953,3233,-1889,1386,-3189⟩) (.leaf ⟨3954,3301,-1852,1344,-3200⟩) (.leaf ⟨3948,3215,-1855,1391,-3209⟩) (.leaf ⟨3949,3283,-1818,1350,-3221⟩)) (.leaf ⟨4021,3394,-1777,1285,-3229⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032112 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2848,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3938,2932,-1952,1559,-3191⟩) (.leaf ⟨3939,2998,-1922,1518,-3200⟩) (.leaf ⟨3933,2917,-1919,1563,-3211⟩) (.leaf ⟨3935,2982,-1889,1523,-3220⟩)) (.branch (.leaf ⟨3940,3064,-1890,1478,-3209⟩) (.leaf ⟨3942,3131,-1856,1437,-3219⟩) (.leaf ⟨3936,3048,-1857,1482,-3229⟩) (.leaf ⟨3937,3113,-1823,1442,-3239⟩)) (.branch (.leaf ⟨3929,2903,-1887,1567,-3231⟩) (.leaf ⟨3930,2967,-1856,1527,-3240⟩) (.leaf ⟨3924,2888,-1855,1570,-3250⟩) (.leaf ⟨3925,2951,-1824,1531,-3259⟩)) (.branch (.leaf ⟨3931,3032,-1824,1487,-3249⟩) (.leaf ⟨3932,3096,-1791,1447,-3259⟩) (.leaf ⟨3926,3015,-1792,1491,-3269⟩) (.leaf ⟨3927,3079,-1759,1452,-3279⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032113 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2848,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3943,3197,-1821,1396,-3230⟩) (.leaf ⟨3944,3264,-1784,1355,-3241⟩) (.leaf ⟨3938,3179,-1788,1401,-3250⟩) (.leaf ⟨3939,3245,-1751,1361,-3261⟩)) (.leaf ⟨4011,3354,-1709,1297,-3270⟩) (.branch (.leaf ⟨3933,3161,-1756,1407,-3270⟩) (.leaf ⟨3934,3226,-1719,1367,-3281⟩) (.leaf ⟨3928,3143,-1723,1412,-3290⟩) (.leaf ⟨3929,3207,-1686,1372,-3301⟩)) (.leaf ⟨4001,3314,-1644,1310,-3310⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032120 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2880,2912⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3909,2380,-2013,1893,-3215⟩) (.leaf ⟨3910,2441,-1994,1852,-3220⟩) (.leaf ⟨3905,2372,-1983,1893,-3234⟩) (.leaf ⟨3906,2431,-1964,1853,-3239⟩)) (.branch (.leaf ⟨3912,2502,-1974,1812,-3226⟩) (.leaf ⟨3913,2563,-1952,1772,-3232⟩) (.leaf ⟨3907,2491,-1944,1813,-3245⟩) (.leaf ⟨3908,2552,-1922,1773,-3252⟩)) (.branch (.leaf ⟨3900,2363,-1953,1894,-3253⟩) (.leaf ⟨3901,2422,-1934,1854,-3258⟩) (.leaf ⟨3895,2353,-1924,1894,-3271⟩) (.leaf ⟨3897,2412,-1905,1855,-3277⟩)) (.branch (.leaf ⟨3903,2481,-1914,1814,-3264⟩) (.leaf ⟨3904,2541,-1892,1775,-3270⟩) (.leaf ⟨3898,2470,-1884,1816,-3283⟩) (.leaf ⟨3899,2529,-1862,1777,-3289⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032121 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2880,2912⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3914,2624,-1930,1732,-3239⟩) (.leaf ⟨3916,2686,-1905,1692,-3246⟩) (.leaf ⟨3910,2613,-1899,1734,-3258⟩) (.leaf ⟨3911,2674,-1874,1695,-3265⟩)) (.branch (.leaf ⟨3917,2748,-1879,1653,-3253⟩) (.leaf ⟨3918,2810,-1852,1614,-3261⟩) (.leaf ⟨3912,2735,-1848,1656,-3273⟩) (.leaf ⟨3913,2796,-1821,1617,-3281⟩)) (.branch (.leaf ⟨3905,2601,-1869,1737,-3277⟩) (.leaf ⟨3906,2661,-1844,1698,-3284⟩) (.leaf ⟨3901,2589,-1839,1739,-3296⟩) (.leaf ⟨3902,2648,-1814,1701,-3303⟩)) (.branch (.leaf ⟨3908,2722,-1818,1659,-3292⟩) (.leaf ⟨3909,2782,-1790,1621,-3300⟩) (.leaf ⟨3903,2708,-1788,1663,-3311⟩) (.leaf ⟨3904,2768,-1760,1624,-3319⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032122 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2912,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3891,2344,-1895,1895,-3290⟩) (.leaf ⟨3892,2402,-1876,1856,-3296⟩) (.leaf ⟨3887,2335,-1867,1896,-3308⟩) (.leaf ⟨3888,2392,-1847,1858,-3314⟩)) (.branch (.leaf ⟨3893,2460,-1855,1818,-3302⟩) (.leaf ⟨3895,2518,-1833,1780,-3308⟩) (.leaf ⟨3889,2449,-1826,1820,-3320⟩) (.leaf ⟨3890,2507,-1804,1782,-3326⟩)) (.branch (.leaf ⟨3882,2325,-1838,1897,-3327⟩) (.leaf ⟨3883,2382,-1819,1859,-3332⟩) (.leaf ⟨3878,2316,-1810,1898,-3345⟩) (.leaf ⟨3879,2371,-1790,1861,-3350⟩)) (.branch (.leaf ⟨3884,2438,-1797,1822,-3338⟩) (.leaf ⟨3885,2495,-1775,1785,-3345⟩) (.leaf ⟨3880,2427,-1769,1824,-3356⟩) (.leaf ⟨3881,2484,-1747,1787,-3363⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032123 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2912,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3896,2577,-1809,1742,-3315⟩) (.leaf ⟨3897,2636,-1784,1704,-3322⟩) (.leaf ⟨3891,2565,-1780,1744,-3333⟩) (.leaf ⟨3892,2623,-1755,1707,-3340⟩)) (.branch (.leaf ⟨3898,2695,-1758,1666,-3329⟩) (.leaf ⟨3899,2754,-1730,1628,-3337⟩) (.leaf ⟨3893,2681,-1729,1670,-3348⟩) (.leaf ⟨3895,2740,-1701,1632,-3356⟩)) (.branch (.leaf ⟨3887,2552,-1751,1747,-3351⟩) (.leaf ⟨3888,2610,-1726,1710,-3359⟩) (.leaf ⟨3882,2540,-1723,1750,-3370⟩) (.leaf ⟨3883,2597,-1698,1713,-3377⟩)) (.branch (.leaf ⟨3889,2667,-1700,1673,-3366⟩) (.leaf ⟨3890,2725,-1672,1636,-3374⟩) (.leaf ⟨3884,2654,-1671,1677,-3384⟩) (.leaf ⟨3885,2711,-1643,1640,-3393⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032300 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2944,2976⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3873,2306,-1783,1900,-3363⟩) (.leaf ⟨3874,2361,-1763,1863,-3368⟩) (.leaf ⟨3868,2296,-1756,1901,-3380⟩) (.leaf ⟨3870,2351,-1735,1865,-3386⟩)) (.branch (.leaf ⟨3875,2416,-1741,1826,-3374⟩) (.leaf ⟨3876,2472,-1719,1790,-3381⟩) (.leaf ⟨3871,2405,-1714,1829,-3392⟩) (.leaf ⟨3872,2460,-1691,1792,-3399⟩)) (.branch (.leaf ⟨3864,2287,-1729,1903,-3398⟩) (.leaf ⟨3865,2340,-1708,1867,-3404⟩) (.leaf ⟨3860,2277,-1702,1905,-3416⟩) (.leaf ⟨3861,2330,-1681,1869,-3421⟩)) (.branch (.leaf ⟨3866,2394,-1687,1831,-3410⟩) (.leaf ⟨3867,2449,-1664,1795,-3416⟩) (.leaf ⟨3862,2383,-1660,1833,-3427⟩) (.leaf ⟨3863,2437,-1637,1798,-3434⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032301 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2944,2976⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3878,2528,-1695,1753,-3388⟩) (.leaf ⟨3879,2584,-1669,1717,-3395⟩) (.leaf ⟨3873,2516,-1667,1756,-3405⟩) (.leaf ⟨3874,2571,-1641,1720,-3413⟩)) (.branch (.leaf ⟨3880,2640,-1643,1680,-3403⟩) (.leaf ⟨3881,2697,-1614,1644,-3411⟩) (.leaf ⟨3875,2626,-1615,1684,-3421⟩) (.leaf ⟨3876,2682,-1586,1648,-3429⟩)) (.branch (.leaf ⟨3868,2503,-1639,1759,-3423⟩) (.leaf ⟨3869,2558,-1614,1724,-3431⟩) (.leaf ⟨3864,2491,-1612,1763,-3441⟩) (.leaf ⟨3865,2545,-1587,1727,-3448⟩)) (.branch (.leaf ⟨3870,2613,-1587,1688,-3438⟩) (.leaf ⟨3871,2668,-1559,1652,-3447⟩) (.leaf ⟨3866,2599,-1560,1692,-3456⟩) (.leaf ⟨3867,2653,-1531,1656,-3464⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032302 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2976,3008⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3855,2267,-1676,1906,-3433⟩) (.leaf ⟨3856,2319,-1655,1871,-3439⟩) (.leaf ⟨3851,2257,-1650,1908,-3450⟩) (.leaf ⟨3852,2309,-1629,1874,-3456⟩)) (.branch (.leaf ⟨3857,2372,-1633,1836,-3445⟩) (.leaf ⟨3858,2425,-1610,1801,-3451⟩) (.leaf ⟨3853,2361,-1607,1839,-3462⟩) (.leaf ⟨3854,2413,-1584,1804,-3469⟩)) (.branch (.outside) (.leaf ⟨3847,2298,-1603,1876,-3473⟩) (.outside) (.leaf ⟨3843,2287,-1577,1878,-3490⟩)) (.branch (.leaf ⟨3848,2349,-1581,1841,-3479⟩) (.leaf ⟨3849,2401,-1558,1807,-3486⟩) (.leaf ⟨3844,2338,-1555,1844,-3496⟩) (.leaf ⟨3845,2389,-1532,1810,-3503⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032303 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2976,3008⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3859,2478,-1586,1766,-3458⟩) (.leaf ⟨3860,2531,-1560,1731,-3466⟩) (.leaf ⟨3855,2466,-1559,1769,-3476⟩) (.leaf ⟨3856,2518,-1533,1734,-3483⟩)) (.branch (.leaf ⟨3861,2585,-1533,1696,-3474⟩) (.leaf ⟨3862,2639,-1504,1660,-3482⟩) (.leaf ⟨3857,2571,-1506,1699,-3491⟩) (.leaf ⟨3857,2624,-1478,1665,-3500⟩)) (.branch (.leaf ⟨3850,2453,-1533,1772,-3493⟩) (.leaf ⟨3851,2505,-1507,1738,-3500⟩) (.leaf ⟨3846,2440,-1507,1776,-3510⟩) (.leaf ⟨3847,2492,-1481,1742,-3517⟩)) (.branch (.leaf ⟨3852,2557,-1480,1703,-3508⟩) (.leaf ⟨3853,2609,-1451,1669,-3517⟩) (.leaf ⟨3847,2543,-1454,1707,-3525⟩) (.leaf ⟨3848,2595,-1425,1673,-3534⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032320 : BoxCovered ⟨⟨-2816,-2752⟩,⟨3008,3040⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3840,2327,-1530,1847,-3513⟩) (.leaf ⟨3840,2377,-1506,1813,-3520⟩) (.leaf ⟨3835,2315,-1505,1850,-3530⟩) (.leaf ⟨3836,2365,-1481,1816,-3537⟩)) (.outside) (.branch (.outside) (.leaf ⟨3832,2353,-1457,1820,-3553⟩) (.outside) (.leaf ⟨3827,2341,-1432,1823,-3570⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032321 : BoxCovered ⟨⟨-2752,-2688⟩,⟨3008,3040⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3841,2428,-1482,1779,-3527⟩) (.leaf ⟨3842,2478,-1456,1745,-3534⟩) (.leaf ⟨3837,2415,-1457,1783,-3544⟩) (.leaf ⟨3838,2465,-1430,1749,-3551⟩)) (.branch (.leaf ⟨3843,2529,-1428,1711,-3542⟩) (.leaf ⟨3844,2580,-1400,1677,-3551⟩) (.leaf ⟨3838,2515,-1403,1715,-3559⟩) (.leaf ⟨3839,2566,-1374,1682,-3568⟩)) (.branch (.leaf ⟨3832,2402,-1432,1786,-3560⟩) (.leaf ⟨3833,2452,-1406,1753,-3568⟩) (.leaf ⟨3828,2390,-1407,1790,-3577⟩) (.leaf ⟨3829,2438,-1381,1757,-3585⟩)) (.branch (.leaf ⟨3834,2501,-1378,1719,-3576⟩) (.leaf ⟨3835,2551,-1350,1686,-3585⟩) (.leaf ⟨3829,2487,-1354,1724,-3593⟩) (.leaf ⟨3830,2536,-1325,1690,-3601⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032322 : BoxCovered ⟨⟨-2816,-2752⟩,⟨3040,3072⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032323 : BoxCovered ⟨⟨-2752,-2688⟩,⟨3040,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3823,2377,-1383,1793,-3593⟩) (.leaf ⟨3824,2425,-1357,1761,-3601⟩) (.leaf ⟨3819,2364,-1359,1797,-3610⟩) (.leaf ⟨3820,2412,-1333,1764,-3617⟩)) (.branch (.leaf ⟨3825,2473,-1329,1728,-3609⟩) (.leaf ⟨3826,2522,-1301,1695,-3618⟩) (.leaf ⟨3820,2459,-1305,1732,-3626⟩) (.leaf ⟨3821,2507,-1277,1699,-3634⟩)) (.branch (.outside) (.leaf ⟨3815,2398,-1309,1768,-3634⟩) (.outside) (.outside)) (.branch (.leaf ⟨3816,2445,-1282,1736,-3642⟩) (.leaf ⟨3816,2492,-1253,1704,-3651⟩) (.leaf ⟨3811,2431,-1258,1740,-3658⟩) (.leaf ⟨3812,2478,-1229,1708,-3667⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200100 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨4052,-2057,-19,7217,-3027⟩) (.outside) (.leaf ⟨4051,-2044,-40,7244,-2996⟩)) (.branch (.leaf ⟨4067,-2098,-43,7279,-3084⟩) (.leaf ⟨4081,-2140,-68,7344,-3144⟩) (.leaf ⟨4066,-2086,-64,7308,-3052⟩) (.leaf ⟨4080,-2128,-89,7374,-3110⟩)) (.branch (.outside) (.leaf ⟨4050,-2032,-60,7271,-2965⟩) (.outside) (.outside)) (.branch (.leaf ⟨4065,-2074,-85,7336,-3019⟩) (.leaf ⟨4080,-2115,-110,7404,-3076⟩) (.leaf ⟨4064,-2061,-105,7363,-2986⟩) (.leaf ⟨4079,-2103,-130,7432,-3041⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200101 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4095,-2182,-92,7413,-3206⟩) (.leaf ⟨4110,-2224,-117,7485,-3270⟩) (.leaf ⟨4095,-2170,-114,7444,-3170⟩) (.leaf ⟨4109,-2212,-139,7516,-3232⟩)) (.branch (.leaf ⟨4124,-2267,-142,7556,-3331⟩) (.leaf ⟨4138,-2310,-168,7620,-3381⟩) (.leaf ⟨4123,-2254,-164,7585,-3287⟩) (.leaf ⟨4137,-2297,-189,7640,-3324⟩)) (.branch (.leaf ⟨4094,-2157,-135,7475,-3134⟩) (.leaf ⟨4109,-2199,-160,7546,-3192⟩) (.leaf ⟨4094,-2145,-156,7504,-3097⟩) (.leaf ⟨4108,-2187,-181,7573,-3149⟩)) (.branch (.leaf ⟨4123,-2242,-185,7609,-3238⟩) (.leaf ⟨4137,-2284,-210,7649,-3259⟩) (.leaf ⟨4123,-2229,-206,7622,-3180⟩) (.leaf ⟨4135,-1984,-1706,7643,-3182⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200102 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨4063,-2049,-126,7390,-2952⟩) (.leaf ⟨4078,-2090,-151,7460,-3005⟩) (.leaf ⟨4063,-2036,-147,7415,-2918⟩) (.leaf ⟨4078,-2078,-172,7486,-2969⟩)) (.outside) (.branch (.leaf ⟨4062,-2024,-167,7440,-2883⟩) (.leaf ⟨4077,-2065,-193,7512,-2932⟩) (.outside) (.leaf ⟨4075,-1802,-1406,7487,-2872⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200103 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4093,-2132,-177,7531,-3059⟩) (.leaf ⟨4108,-2174,-202,7590,-3099⟩) (.leaf ⟨4093,-2119,-197,7553,-3016⟩) (.leaf ⟨4106,-1892,-1550,7589,-3036⟩)) (.branch (.leaf ⟨4120,-1938,-1626,7619,-3111⟩) (.leaf ⟨4130,-1942,-1708,7620,-3096⟩) (.leaf ⟨4115,-1897,-1629,7596,-3030⟩) (.leaf ⟨4125,-1901,-1709,7582,-3003⟩)) (.branch (.leaf ⟨4091,-1847,-1476,7552,-2957⟩) (.leaf ⟨4100,-1853,-1553,7562,-2956⟩) (.leaf ⟨4085,-1809,-1480,7507,-2872⟩) (.leaf ⟨4095,-1815,-1555,7510,-2866⟩)) (.branch (.leaf ⟨4110,-1858,-1631,7554,-2939⟩) (.leaf ⟨4120,-1861,-1711,7533,-2907⟩) (.leaf ⟨4105,-1819,-1633,7500,-2845⟩) (.leaf ⟨4114,-1821,-1711,7478,-2814⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200110 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4152,-2353,-193,7665,-3406⟩) (.leaf ⟨4165,-2396,-218,7685,-3399⟩) (.leaf ⟨4152,-2340,-214,7669,-3331⟩) (.leaf ⟨4164,-2077,-1874,7671,-3308⟩)) (.branch (.leaf ⟨4178,-2124,-1964,7678,-3361⟩) (.leaf ⟨4187,-2124,-2056,7651,-3302⟩) (.leaf ⟨4173,-2078,-1964,7651,-3259⟩) (.leaf ⟨4182,-2077,-2056,7613,-3192⟩)) (.branch (.leaf ⟨4150,-2030,-1788,7660,-3248⟩) (.leaf ⟨4159,-2033,-1875,7647,-3211⟩) (.leaf ⟨4144,-1987,-1790,7637,-3157⟩) (.leaf ⟨4154,-1989,-1876,7610,-3110⟩)) (.branch (.leaf ⟨4168,-2033,-1964,7614,-3153⟩) (.leaf ⟨4177,-2032,-2054,7567,-3083⟩) (.leaf ⟨4163,-1989,-1964,7568,-3048⟩) (.leaf ⟨4172,-1986,-2053,7515,-2977⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200111 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4196,-2122,-2151,7609,-3226⟩) (.leaf ⟨4204,-2118,-2247,7557,-3143⟩) (.leaf ⟨4191,-2075,-2149,7563,-3114⟩) (.leaf ⟨4199,-2070,-2244,7506,-3034⟩)) (.branch (.leaf ⟨4213,-2111,-2345,7497,-3057⟩) (.leaf ⟨4221,-2103,-2444,7426,-2963⟩) (.leaf ⟨4208,-2062,-2341,7448,-2957⟩) (.leaf ⟨4216,-2053,-2439,7379,-2872⟩)) (.branch (.leaf ⟨4186,-2028,-2147,7511,-3006⟩) (.leaf ⟨4194,-2022,-2241,7454,-2930⟩) (.leaf ⟨4180,-1982,-2144,7457,-2903⟩) (.leaf ⟨4189,-1975,-2237,7400,-2834⟩)) (.branch (.leaf ⟨4203,-2014,-2336,7405,-2870⟩) (.leaf ⟨4211,-2003,-2433,7335,-2791⟩) (.leaf ⟨4198,-1966,-2331,7383,-2812⟩) (.leaf ⟨4206,-1955,-2427,7272,-2696⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200112 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4139,-1945,-1791,7600,-3060⟩) (.leaf ⟨4148,-1946,-1876,7564,-3008⟩) (.leaf ⟨4134,-1903,-1792,7553,-2961⟩) (.leaf ⟨4143,-1903,-1876,7513,-2908⟩)) (.branch (.leaf ⟨4158,-1945,-1963,7516,-2944⟩) (.leaf ⟨4166,-1941,-2051,7462,-2876⟩) (.leaf ⟨4152,-1901,-1961,7463,-2847⟩) (.leaf ⟨4161,-1897,-2049,7406,-2781⟩)) (.branch (.leaf ⟨4129,-1862,-1792,7500,-2864⟩) (.leaf ⟨4138,-1861,-1875,7459,-2813⟩) (.leaf ⟨4124,-1821,-1792,7446,-2773⟩) (.leaf ⟨4133,-1819,-1874,7405,-2724⟩)) (.branch (.leaf ⟨4147,-1858,-1960,7409,-2755⟩) (.leaf ⟨4156,-1853,-2046,7352,-2693⟩) (.leaf ⟨4142,-1816,-1957,7356,-2670⟩) (.leaf ⟨4151,-1810,-2043,7299,-2611⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200113 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4175,-1936,-2141,7401,-2805⟩) (.leaf ⟨4184,-1928,-2233,7346,-2744⟩) (.leaf ⟨4170,-1891,-2138,7345,-2714⟩) (.leaf ⟨4179,-1882,-2228,7291,-2659⟩)) (.branch (.leaf ⟨4193,-1919,-2326,7607,-1496⟩) (.leaf ⟨4202,-1906,-2421,7173,-2572⟩) (.leaf ⟨4188,-1872,-2320,7269,-2640⟩) (.leaf ⟨4197,-1859,-2414,7094,-2477⟩)) (.branch (.leaf ⟨4165,-1846,-2134,7289,-2629⟩) (.leaf ⟨4174,-1837,-2223,7227,-2571⟩) (.leaf ⟨4160,-1802,-2130,7235,-2550⟩) (.leaf ⟨4169,-1792,-2218,7163,-2487⟩)) (.branch (.leaf ⟨4183,-1826,-2314,7138,-2491⟩) (.leaf ⟨4192,-1812,-2407,7032,-2404⟩) (.leaf ⟨4178,-1780,-2308,7074,-2414⟩) (.branch (.leaf ⟨4130,-1781,-2378,7075,-2396⟩) (.leaf ⟨4135,-1773,-2424,7025,-2357⟩) (.leaf ⟨4127,-1758,-2374,7045,-2361⟩) (.leaf ⟨4132,-1750,-2420,6997,-2325⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200130 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4118,-1780,-1791,7393,-2688⟩) (.leaf ⟨4128,-1778,-1872,7353,-2642⟩) (.leaf ⟨4113,-1741,-1790,7341,-2609⟩) (.leaf ⟨4123,-1737,-1870,7302,-2567⟩)) (.branch (.leaf ⟨4137,-1774,-1955,7304,-2592⟩) (.leaf ⟨4146,-1767,-2039,7247,-2537⟩) (.leaf ⟨4132,-1732,-1952,7255,-2519⟩) (.leaf ⟨4141,-1725,-2035,7198,-2468⟩)) (.branch (.leaf ⟨4108,-1701,-1789,7290,-2536⟩) (.leaf ⟨4117,-1697,-1868,7253,-2497⟩) (.leaf ⟨4103,-1662,-1787,7241,-2469⟩) (.leaf ⟨4112,-1657,-1865,7206,-2432⟩)) (.branch (.leaf ⟨4127,-1691,-1949,7207,-2452⟩) (.leaf ⟨4136,-1683,-2031,7150,-2404⟩) (.leaf ⟨4122,-1651,-1945,7160,-2391⟩) (.leaf ⟨4131,-1642,-2026,7105,-2345⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200131 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2001310 box2001311 box2001312 box2001313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200132 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4098,-1624,-1785,7194,-2410⟩) (.leaf ⟨4107,-1618,-1862,7160,-2372⟩) (.leaf ⟨4093,-1586,-1783,7146,-2365⟩) (.leaf ⟨4102,-1579,-1859,7115,-2319⟩)) (.branch (.leaf ⟨4117,-1611,-1941,7115,-2333⟩) (.leaf ⟨4126,-1601,-2021,7060,-2291⟩) (.leaf ⟨4111,-1571,-1937,7072,-2280⟩) (.leaf ⟨4121,-1561,-2016,7017,-2240⟩)) (.branch (.leaf ⟨4088,-1548,-1780,7096,-2343⟩) (.leaf ⟨4097,-1541,-1855,7070,-2277⟩) (.leaf ⟨4082,-1511,-1777,7043,-2342⟩) (.leaf ⟨4092,-1503,-1851,7023,-2252⟩)) (.branch (.leaf ⟨4106,-1532,-1932,7029,-2232⟩) (.branch (.leaf ⟨4055,-1534,-1992,7016,-2207⟩) (.leaf ⟨4060,-1528,-2031,6989,-2187⟩) (.leaf ⟨4052,-1515,-1989,6994,-2183⟩) (.leaf ⟨4057,-1509,-2028,6967,-2163⟩)) (.leaf ⟨4101,-1494,-1927,6987,-2192⟩) (.branch (.leaf ⟨4050,-1495,-1986,6972,-2161⟩) (.leaf ⟨4055,-1489,-2025,6946,-2141⟩) (.leaf ⟨4047,-1476,-1983,6950,-2141⟩) (.leaf ⟨4052,-1470,-2022,6924,-2120⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200133 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2001330 box2001331 box2001332 box2001333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200300 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2304,2368⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200301 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.leaf ⟨3993,-1495,-1613,7030,-2580⟩) (.leaf ⟨3998,-1493,-1648,7025,-2529⟩) (.leaf ⟨3990,-1478,-1612,7005,-2582⟩) (.leaf ⟨3996,-1476,-1647,7000,-2531⟩)) (.branch (.leaf ⟨4003,-1491,-1684,7020,-2477⟩) (.leaf ⟨4009,-1488,-1720,7014,-2425⟩) (.leaf ⟨4001,-1473,-1683,6994,-2480⟩) (.leaf ⟨4006,-1470,-1718,6988,-2428⟩)) (.branch (.outside) (.leaf ⟨3993,-1458,-1646,6974,-2534⟩) (.outside) (.leaf ⟨3990,-1441,-1645,6949,-2537⟩)) (.branch (.leaf ⟨3998,-1456,-1681,6969,-2483⟩) (.leaf ⟨4003,-1453,-1717,6962,-2432⟩) (.leaf ⟨3996,-1438,-1680,6943,-2486⟩) (.leaf ⟨4001,-1435,-1715,6936,-2435⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨3988,-1423,-1644,6924,-2540⟩) (.outside) (.outside)) (.branch (.leaf ⟨3993,-1421,-1678,6918,-2490⟩) (.leaf ⟨3998,-1417,-1713,6911,-2439⟩) (.leaf ⟨3990,-1403,-1677,6893,-2493⟩) (.leaf ⟨3996,-1400,-1712,6886,-2443⟩)) (.outside) (.branch (.leaf ⟨3988,-1386,-1675,6868,-2496⟩) (.leaf ⟨3993,-1382,-1710,6860,-2447⟩) (.leaf ⟨3985,-1369,-1673,6843,-2500⟩) (.leaf ⟨3990,-1365,-1708,6835,-2451⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200302 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2368,2432⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200303 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨3988,-1348,-1706,6811,-2455⟩) (.outside) (.leaf ⟨3985,-1331,-1704,6786,-2459⟩)) (.outside) (.branch (.outside) (.leaf ⟨3983,-1314,-1701,6762,-2463⟩) (.outside) (.outside))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200310 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2003100 box2003101 box2003102 box2003103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200311 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2003110 box2003111 box2003112 box2003113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200312 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2003120 box2003121 box2003122 box2003123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200313 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2003130 box2003131 box2003132 box2003133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200330 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2003300 box2003301 box2003302 box2003303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200331 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2003310 box2003311 box2003312 box2003313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200332 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.outside) (.leaf ⟨3980,-1042,-1852,6356,-2267⟩) (.outside) (.leaf ⟨3978,-1026,-1847,6333,-2275⟩)) (.branch (.leaf ⟨3985,-1032,-1884,6340,-2221⟩) (.leaf ⟨3991,-1023,-1917,6322,-2175⟩) (.leaf ⟨3983,-1016,-1879,6317,-2230⟩) (.leaf ⟨3988,-1006,-1912,6299,-2184⟩)) (.branch (.outside) (.leaf ⟨3975,-1010,-1843,6311,-2283⟩) (.outside) (.outside)) (.branch (.leaf ⟨3981,-1000,-1875,6294,-2238⟩) (.leaf ⟨3986,-990,-1907,6276,-2192⟩) (.leaf ⟨3978,-984,-1870,6271,-2247⟩) (.leaf ⟨3984,-974,-1901,6254,-2201⟩))) (.outside) (.branch (.outside) (.branch (.leaf ⟨3976,-968,-1865,6249,-2255⟩) (.leaf ⟨3981,-958,-1896,6231,-2211⟩) (.leaf ⟨3973,-953,-1860,6227,-2264⟩) (.leaf ⟨3979,-942,-1891,6209,-2220⟩)) (.outside) (.branch (.outside) (.leaf ⟨3976,-927,-1886,6187,-2229⟩) (.outside) (.leaf ⟨3974,-911,-1880,6165,-2238⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200333 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2003330 box2003331 box2003332 box2003333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201000 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4229,-2086,-2541,7319,-2836⟩) (.leaf ⟨4238,-2078,-2649,7192,-2696⟩) (.leaf ⟨4225,-2041,-2539,7252,-2732⟩) (.leaf ⟨4233,-2026,-2641,7124,-2601⟩)) (.branch (.leaf ⟨4246,-2041,-2738,7070,-2572⟩) (.branch (.leaf ⟨4201,-2027,-2809,7085,-2566⟩) (.leaf ⟨4206,-2006,-2855,7021,-2506⟩) (.leaf ⟨4199,-2004,-2808,7048,-2520⟩) (.leaf ⟨4203,-1983,-2854,6987,-2464⟩)) (.branch (.leaf ⟨4188,-2027,-2721,7137,-2593⟩) (.leaf ⟨4192,-1997,-2759,7076,-2534⟩) (.leaf ⟨4185,-1988,-2708,7103,-2547⟩) (.leaf ⟨4190,-1991,-2768,7040,-2490⟩)) (.branch (.leaf ⟨4197,-2008,-2826,7013,-2476⟩) (.leaf ⟨4201,-1960,-2853,6951,-2422⟩) (.leaf ⟨4194,-1957,-2804,6979,-2436⟩) (.leaf ⟨4199,-1971,-2874,6916,-2383⟩))) (.branch (.leaf ⟨4220,-1990,-2532,7182,-2632⟩) (.leaf ⟨4228,-1970,-2629,7058,-2515⟩) (.leaf ⟨4215,-1941,-2525,7112,-2540⟩) (.branch (.leaf ⟨4169,-1941,-2602,7121,-2529⟩) (.leaf ⟨4174,-1933,-2652,7058,-2472⟩) (.leaf ⟨4166,-1917,-2597,7086,-2485⟩) (.leaf ⟨4171,-1908,-2647,7025,-2433⟩))) (.branch (.branch (.leaf ⟨4183,-1975,-2712,7067,-2503⟩) (.leaf ⟨4187,-1950,-2753,7006,-2449⟩) (.leaf ⟨4181,-1949,-2707,7032,-2461⟩) (.leaf ⟨4185,-1939,-2759,6972,-2410⟩)) (.branch (.leaf ⟨4192,-1955,-2816,6944,-2397⟩) (.leaf ⟨4196,-1913,-2848,6883,-2347⟩) (.leaf ⟨4190,-1929,-2810,6910,-2360⟩) (.leaf ⟨4194,-1890,-2844,6848,-2312⟩)) (.branch (.leaf ⟨4178,-1924,-2702,6999,-2422⟩) (.leaf ⟨4183,-1914,-2754,6938,-2373⟩) (.leaf ⟨4176,-1898,-2698,6965,-2384⟩) (.leaf ⟨4180,-1888,-2748,6906,-2338⟩)) (.branch (.leaf ⟨4187,-1885,-2794,6878,-2326⟩) (.leaf ⟨4192,-1892,-2857,6814,-2279⟩) (.leaf ⟨4185,-1877,-2800,6845,-2292⟩) (.leaf ⟨4189,-1842,-2837,6782,-2248⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201001 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2048,2112⟩⟩ :=
  covered_branch box2010010 box2010011 box2010012 box2010013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201002 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2010020 box2010021 box2010022 box2010023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201003 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2010030 box2010031 box2010032 box2010033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201010 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2048,2112⟩⟩ :=
  covered_branch box2010100 box2010101 box2010102 box2010103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201011 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2048,2112⟩⟩ :=
  covered_branch box2010110 box2010111 box2010112 box2010113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201012 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2010120 box2010121 box2010122 box2010123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201013 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2010130 box2010131 box2010132 box2010133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201020 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2010200 box2010201 box2010202 box2010203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201021 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2010210 box2010211 box2010212 box2010213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201022 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2010220 box2010221 box2010222 box2010223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201023 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2010230 box2010231 box2010232 box2010233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201030 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2010300 box2010301 box2010302 box2010303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201031 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2010310 box2010311 box2010312 box2010313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201032 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2010320 box2010321 box2010322 box2010323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201033 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2010330 box2010331 box2010332 box2010333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201100 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2048,2112⟩⟩ :=
  covered_branch box2011000 box2011001 box2011002 box2011003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201101 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2048,2112⟩⟩ :=
  covered_branch box2011010 box2011011 box2011012 box2011013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201102 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2011020 box2011021 box2011022 box2011023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201103 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2011030 box2011031 box2011032 box2011033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201110 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2048,2112⟩⟩ :=
  covered_branch box2011100 box2011101 box2011102 box2011103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201111 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2048,2112⟩⟩ :=
  covered_branch box2011110 box2011111 box2011112 box2011113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201112 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2011120 box2011121 box2011122 box2011123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201113 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2112,2176⟩⟩ :=
  covered_branch box2011130 box2011131 box2011132 box2011133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201120 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2011200 box2011201 box2011202 box2011203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201121 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2011210 box2011211 box2011212 box2011213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201122 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2011220 box2011221 box2011222 box2011223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201123 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2011230 box2011231 box2011232 box2011233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201130 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2011300 box2011301 box2011302 box2011303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201131 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2176,2240⟩⟩ :=
  covered_branch box2011310 box2011311 box2011312 box2011313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201132 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2011320 box2011321 box2011322 box2011323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201133 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2240,2304⟩⟩ :=
  covered_branch box2011330 box2011331 box2011332 box2011333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201200 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2012000 box2012001 box2012002 box2012003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201201 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2012010 box2012011 box2012012 box2012013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201202 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2012020 box2012021 box2012022 box2012023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201203 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2012030 box2012031 box2012032 box2012033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201210 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2012100 box2012101 box2012102 box2012103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201211 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2012110 box2012111 box2012112 box2012113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201212 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2012120 box2012121 box2012122 box2012123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201213 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2012130 box2012131 box2012132 box2012133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201220 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2012200 box2012201 box2012202 box2012203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201221 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2012210 box2012211 box2012212 box2012213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201222 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2012220 box2012221 box2012222 box2012223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201223 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2012230 box2012231 box2012232 box2012233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201230 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2012300 box2012301 box2012302 box2012303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201231 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2012310 box2012311 box2012312 box2012313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201232 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2012320 box2012321 box2012322 box2012323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201233 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2012330 box2012331 box2012332 box2012333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201300 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2013000 box2013001 box2013002 box2013003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201301 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2013010 box2013011 box2013012 box2013013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201302 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2013020 box2013021 box2013022 box2013023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201303 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2013030 box2013031 box2013032 box2013033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201310 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2304,2368⟩⟩ :=
  covered_branch box2013100 box2013101 box2013102 box2013103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201311 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4295,4172,-2313,-646,-1962⟩) (.leaf ⟨4296,4250,-2203,-749,-2007⟩) (.leaf ⟨4292,4268,-2290,-675,-1993⟩) (.leaf ⟨4293,4344,-2179,-777,-2038⟩)) (.branch (.leaf ⟨4296,4324,-2088,-849,-2055⟩) (.leaf ⟨4297,4394,-1968,-950,-2105⟩) (.leaf ⟨4294,4416,-2063,-877,-2086⟩) (.leaf ⟨4294,4483,-1942,-974,-2136⟩)) (.branch (.leaf ⟨4289,4365,-2267,-700,-2025⟩) (.leaf ⟨4290,4438,-2155,-800,-2070⟩) (.leaf ⟨4286,4462,-2244,-721,-2058⟩) (.leaf ⟨4287,4532,-2131,-819,-2103⟩)) (.branch (.leaf ⟨4291,4507,-2038,-898,-2118⟩) (.leaf ⟨4292,4572,-1917,-995,-2168⟩) (.leaf ⟨4288,4599,-2013,-915,-2151⟩) (.leaf ⟨4289,4661,-1891,-1010,-2201⟩))) (.branch (.leaf ⟨4325,4534,-1766,-1162,-2189⟩) (.leaf ⟨4324,4645,-1497,-1349,-2307⟩) (.leaf ⟨4320,4704,-1713,-1188,-2256⟩) (.leaf ⟨4319,4805,-1443,-1369,-2373⟩)) (.branch (.branch (.leaf ⟨4283,4558,-2220,-738,-2091⟩) (.leaf ⟨4284,4627,-2107,-833,-2137⟩) (.leaf ⟨4280,4655,-2197,-751,-2125⟩) (.leaf ⟨4281,4720,-2082,-844,-2171⟩)) (.branch (.leaf ⟨4285,4691,-1988,-928,-2185⟩) (.leaf ⟨4286,4750,-1865,-1021,-2235⟩) (.leaf ⟨4282,4782,-1963,-937,-2219⟩) (.leaf ⟨4283,4839,-1839,-1029,-2269⟩)) (.branch (.leaf ⟨4277,4751,-2173,-760,-2160⟩) (.leaf ⟨4278,4814,-2057,-852,-2205⟩) (.leaf ⟨4274,4847,-2149,-767,-2194⟩) (.leaf ⟨4275,4907,-2032,-856,-2240⟩)) (.leaf ⟨4311,4945,-1863,-1021,-2289⟩)) (.branch (.leaf ⟨4315,4874,-1660,-1197,-2325⟩) (.leaf ⟨4314,4964,-1388,-1372,-2442⟩) (.leaf ⟨4310,5042,-1606,-1193,-2395⟩) (.leaf ⟨4308,5121,-1332,-1361,-2512⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201312 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2368,2432⟩⟩ :=
  covered_branch box2013120 box2013121 box2013122 box2013123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201313 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4305,5018,-2054,-842,-2264⟩) (.leaf ⟨4305,5123,-1811,-1011,-2360⟩) (.leaf ⟨4300,5203,-2004,-829,-2335⟩) (.leaf ⟨4299,5298,-1758,-991,-2432⟩)) (.branch (.leaf ⟨4304,5209,-1551,-1177,-2466⟩) (.leaf ⟨4303,5277,-1276,-1340,-2582⟩) (.leaf ⟨4298,5374,-1496,-1151,-2538⟩) (.leaf ⟨4297,5431,-1220,-1309,-2653⟩)) (.branch (.leaf ⟨4294,5383,-1952,-808,-2407⟩) (.leaf ⟨4293,5470,-1704,-964,-2504⟩) (.leaf ⟨4288,5556,-1899,-781,-2478⟩) (.leaf ⟨4287,5637,-1648,-932,-2574⟩)) (.branch (.leaf ⟨4292,5537,-1440,-1119,-2609⟩) (.leaf ⟨4290,5584,-1163,-1271,-2723⟩) (.leaf ⟨4285,5696,-1383,-1081,-2679⟩) (.leaf ⟨4284,5734,-1105,-1227,-2792⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201320 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2013200 box2013201 box2013202 box2013203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201321 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2013210 box2013211 box2013212 box2013213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201322 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2013220 box2013221 box2013222 box2013223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201323 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2013230 box2013231 box2013232 box2013233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201330 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4233,5124,-2760,-88,-2214⟩) (.leaf ⟨4235,5207,-2669,-168,-2244⟩) (.leaf ⟨4230,5206,-2736,-85,-2248⟩) (.leaf ⟨4231,5290,-2645,-163,-2279⟩)) (.branch (.leaf ⟨4236,5287,-2574,-246,-2277⟩) (.leaf ⟨4237,5361,-2475,-324,-2311⟩) (.leaf ⟨4232,5369,-2549,-240,-2311⟩) (.leaf ⟨4233,5443,-2449,-316,-2345⟩)) (.branch (.leaf ⟨4225,5284,-2710,-80,-2282⟩) (.leaf ⟨4227,5367,-2618,-157,-2313⟩) (.leaf ⟨4221,5356,-2683,-74,-2316⟩) (.leaf ⟨4223,5440,-2590,-149,-2347⟩)) (.branch (.leaf ⟨4228,5447,-2522,-232,-2345⟩) (.leaf ⟨4229,5521,-2422,-307,-2380⟩) (.leaf ⟨4224,5519,-2494,-223,-2379⟩) (.leaf ⟨4225,5594,-2394,-297,-2414⟩))) (.branch (.leaf ⟨4282,5505,-2305,-451,-2381⟩) (.leaf ⟨4282,5624,-2082,-600,-2461⟩) (.leaf ⟨4275,5661,-2250,-425,-2450⟩) (.leaf ⟨4275,5779,-2025,-570,-2530⟩)) (.branch (.branch (.leaf ⟨4217,5422,-2653,-67,-2349⟩) (.leaf ⟨4218,5506,-2561,-140,-2380⟩) (.leaf ⟨4213,5482,-2622,-59,-2383⟩) (.leaf ⟨4214,5567,-2530,-131,-2414⟩)) (.leaf ⟨4267,5656,-2399,-255,-2445⟩) (.leaf ⟨4259,5603,-2526,-90,-2446⟩) (.leaf ⟨4260,5768,-2333,-228,-2512⟩)) (.branch (.leaf ⟨4268,5798,-2190,-396,-2518⟩) (.leaf ⟨4267,5918,-1964,-536,-2598⟩) (.leaf ⟨4260,5913,-2124,-365,-2585⟩) (.leaf ⟨4260,6038,-1899,-500,-2664⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201331 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4281,5721,-1844,-748,-2548⟩) (.leaf ⟨4280,5797,-1591,-894,-2644⟩) (.leaf ⟨4274,5876,-1786,-713,-2617⟩) (.leaf ⟨4273,5948,-1532,-854,-2712⟩)) (.branch (.leaf ⟨4279,5850,-1325,-1039,-2748⟩) (.leaf ⟨4277,5880,-1046,-1180,-2860⟩) (.leaf ⟨4272,5998,-1265,-994,-2815⟩) (.leaf ⟨4270,6022,-986,-1131,-2927⟩)) (.branch (.leaf ⟨4267,6016,-1724,-675,-2685⟩) (.leaf ⟨4266,6089,-1470,-811,-2779⟩) (.leaf ⟨4259,6139,-1659,-635,-2751⟩) (.leaf ⟨4258,6215,-1405,-767,-2845⟩)) (.branch (.leaf ⟨4264,6137,-1203,-946,-2882⟩) (.leaf ⟨4263,6158,-924,-1079,-2992⟩) (.leaf ⟨4257,6264,-1139,-898,-2946⟩) (.leaf ⟨4255,6286,-861,-1026,-3055⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201332 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4251,5686,-2453,-65,-2512⟩) (.leaf ⟨4251,5855,-2261,-199,-2578⟩) (.leaf ⟨4242,5743,-2374,-38,-2576⟩) (.leaf ⟨4243,5917,-2183,-168,-2642⟩)) (.branch (.leaf ⟨4252,6005,-2052,-331,-2650⟩) (.leaf ⟨4252,6136,-1828,-463,-2729⟩) (.leaf ⟨4243,6073,-1976,-297,-2714⟩) (.leaf ⟨4243,6210,-1753,-425,-2793⟩)) (.branch (.leaf ⟨4233,5776,-2290,-11,-2639⟩) (.leaf ⟨4234,5954,-2100,-137,-2704⟩) (.leaf ⟨4223,5787,-2201,18,-2700⟩) (.leaf ⟨4224,5968,-2013,-105,-2765⟩)) (.branch (.leaf ⟨4234,6116,-1894,-262,-2776⟩) (.leaf ⟨4234,6260,-1674,-386,-2854⟩) (.leaf ⟨4224,6135,-1809,-226,-2837⟩) (.leaf ⟨4224,6286,-1590,-347,-2915⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201333 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4251,6243,-1590,-593,-2815⟩) (.leaf ⟨4250,6324,-1337,-722,-2908⟩) (.leaf ⟨4242,6324,-1516,-551,-2878⟩) (.leaf ⟨4242,6413,-1265,-676,-2971⟩)) (.branch (.leaf ⟨4249,6377,-1071,-849,-3009⟩) (.leaf ⟨4247,6402,-794,-973,-3117⟩) (.leaf ⟨4240,6474,-1001,-799,-3070⟩) (.leaf ⟨4239,6504,-725,-919,-3177⟩)) (.branch (.leaf ⟨4233,6382,-1438,-509,-2939⟩) (.leaf ⟨4233,6480,-1189,-630,-3031⟩) (.leaf ⟨4224,6416,-1358,-466,-2999⟩) (.leaf ⟨4224,6524,-1111,-584,-3090⟩)) (.branch (.leaf ⟨4232,6550,-927,-749,-3129⟩) (.leaf ⟨4230,6589,-654,-866,-3235⟩) (.leaf ⟨4222,6604,-851,-699,-3187⟩) (.leaf ⟨4221,6653,-580,-813,-3291⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202110 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2560,2624⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202111 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2021110 box2021111 box2021112 box2021113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202112 : BoxCovered ⟨⟨-3328,-3200⟩,⟨2624,2688⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202113 : BoxCovered ⟨⟨-3200,-3072⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.branch (.outside) (.leaf ⟨3974,-726,-1947,5877,-2163⟩) (.outside) (.leaf ⟨3972,-711,-1940,5850,-2175⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3980,-712,-1976,5842,-2125⟩) (.leaf ⟨3985,-698,-2006,5793,-2092⟩) (.leaf ⟨3977,-697,-1969,5814,-2137⟩) (.leaf ⟨3983,-683,-1999,5761,-2106⟩)) (.branch (.leaf ⟨3991,-683,-2036,5716,-2070⟩) (.leaf ⟨3996,-667,-2067,5603,-2063⟩) (.leaf ⟨3989,-668,-2029,5676,-2086⟩) (.leaf ⟨3994,-652,-2059,5553,-2081⟩)) (.branch (.leaf ⟨3975,-682,-1962,5783,-2151⟩) (.leaf ⟨3981,-668,-1992,5724,-2121⟩) (.leaf ⟨3973,-668,-1955,5746,-2165⟩) (.leaf ⟨3978,-653,-1984,5685,-2136⟩)) (.branch (.leaf ⟨3986,-653,-2021,5635,-2102⟩) (.leaf ⟨3992,-637,-2051,5498,-2101⟩) (.leaf ⟨3984,-638,-2014,5586,-2119⟩) (.leaf ⟨3989,-623,-2043,5442,-2120⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨3976,-639,-1977,5636,-2152⟩) (.outside) (.leaf ⟨3974,-624,-1969,2621,-2772⟩)) (.branch (.leaf ⟨3981,-623,-2006,2590,-2745⟩) (.leaf ⟨3987,-608,-2035,2553,-2735⟩) (.leaf ⟨3979,-609,-1998,2585,-2763⟩) (.leaf ⟨3985,-593,-2027,2548,-2754⟩)) (.branch (.outside) (.leaf ⟨3971,-610,-1962,2617,-2790⟩) (.outside) (.outside)) (.branch (.leaf ⟨3977,-595,-1991,2580,-2781⟩) (.leaf ⟨3982,-579,-2019,2544,-2773⟩) (.leaf ⟨3974,-580,-1983,2576,-2799⟩) (.leaf ⟨3980,-565,-2011,2539,-2791⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203000 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2030000 box2030001 box2030002 box2030003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203001 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2030010 box2030011 box2030012 box2030013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203002 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2624,2688⟩⟩ :=
  covered_branch box2030020 box2030021 box2030022 box2030023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203003 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2624,2688⟩⟩ :=
  covered_branch box2030030 box2030031 box2030032 box2030033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203010 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2030100 box2030101 box2030102 box2030103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203011 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2030110 box2030111 box2030112 box2030113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203012 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2624,2688⟩⟩ :=
  covered_branch box2030120 box2030121 box2030122 box2030123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203013 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2624,2688⟩⟩ :=
  covered_branch box2030130 box2030131 box2030132 box2030133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203020 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2688,2752⟩⟩ :=
  covered_branch box2030200 box2030201 box2030202 box2030203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203021 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2688,2752⟩⟩ :=
  covered_branch box2030210 box2030211 box2030212 box2030213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203022 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2752,2816⟩⟩ :=
  covered_branch box2030220 box2030221 box2030222 box2030223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203023 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2752,2816⟩⟩ :=
  covered_branch box2030230 box2030231 box2030232 box2030233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203030 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2688,2752⟩⟩ :=
  covered_branch box2030300 box2030301 box2030302 box2030303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203031 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2688,2752⟩⟩ :=
  covered_branch box2030310 box2030311 box2030312 box2030313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203032 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2752,2816⟩⟩ :=
  covered_branch box2030320 box2030321 box2030322 box2030323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203033 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2752,2816⟩⟩ :=
  covered_branch box2030330 box2030331 box2030332 box2030333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203100 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2031000 box2031001 box2031002 box2031003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203101 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4146,4920,-2772,565,-2529⟩) (.leaf ⟨4148,5026,-2710,502,-2550⟩) (.leaf ⟨4141,4914,-2725,571,-2559⟩) (.leaf ⟨4142,5019,-2662,510,-2579⟩)) (.branch (.leaf ⟨4149,5131,-2644,440,-2571⟩) (.leaf ⟨4151,5235,-2575,379,-2594⟩) (.leaf ⟨4144,5124,-2596,449,-2601⟩) (.leaf ⟨4146,5227,-2527,388,-2624⟩)) (.branch (.leaf ⟨4135,4905,-2677,579,-2588⟩) (.leaf ⟨4137,5009,-2614,518,-2608⟩) (.leaf ⟨4130,4893,-2629,586,-2616⟩) (.leaf ⟨4132,4996,-2566,527,-2637⟩)) (.leaf ⟨4199,5158,-2490,429,-2656⟩)) (.branch (.leaf ⟨4211,5385,-2441,288,-2646⟩) (.leaf ⟨4212,5585,-2283,167,-2700⟩) (.leaf ⟨4200,5361,-2346,311,-2705⟩) (.leaf ⟨4202,5559,-2188,194,-2759⟩)) (.branch (.branch (.leaf ⟨4125,4878,-2580,594,-2645⟩) (.leaf ⟨4127,4981,-2518,536,-2665⟩) (.leaf ⟨4120,4862,-2532,602,-2673⟩) (.leaf ⟨4121,4963,-2469,545,-2694⟩)) (.leaf ⟨4188,5124,-2394,450,-2713⟩) (.leaf ⟨4176,4883,-2429,584,-2725⟩) (.leaf ⟨4177,5081,-2297,472,-2769⟩)) (.branch (.leaf ⟨4190,5324,-2250,336,-2762⟩) (.leaf ⟨4191,5521,-2092,221,-2816⟩) (.leaf ⟨4179,5278,-2153,360,-2818⟩) (.leaf ⟨4180,5471,-1997,249,-2872⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203102 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2624,2688⟩⟩ :=
  covered_branch box2031020 box2031021 box2031022 box2031023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203103 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4165,4837,-2333,603,-2780⟩) (.leaf ⟨4167,5032,-2202,494,-2824⟩) (.leaf ⟨4154,4787,-2239,623,-2833⟩) (.leaf ⟨4156,4977,-2108,516,-2877⟩)) (.branch (.leaf ⟨4168,5224,-2058,385,-2873⟩) (.leaf ⟨4169,5414,-1903,276,-2927⟩) (.leaf ⟨4157,5165,-1965,410,-2926⟩) (.leaf ⟨4158,5351,-1810,304,-2980⟩)) (.branch (.leaf ⟨4143,4734,-2146,643,-2886⟩) (.leaf ⟨4144,4918,-2015,539,-2930⟩) (.leaf ⟨4132,4677,-2056,664,-2937⟩) (.leaf ⟨4133,4857,-1925,562,-2981⟩)) (.branch (.leaf ⟨4146,5102,-1873,435,-2979⟩) (.leaf ⟨4147,5283,-1718,331,-3032⟩) (.leaf ⟨4134,5036,-1783,460,-3030⟩) (.leaf ⟨4135,5212,-1629,359,-3083⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203110 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4213,5778,-2110,47,-2760⟩) (.leaf ⟨4214,5961,-1922,-72,-2825⟩) (.leaf ⟨4203,5752,-2016,77,-2818⟩) (.leaf ⟨4204,5936,-1830,-39,-2883⟩)) (.branch (.leaf ⟨4214,6132,-1721,-190,-2896⟩) (.leaf ⟨4215,6289,-1504,-308,-2974⟩) (.leaf ⟨4204,6110,-1631,-154,-2954⟩) (.leaf ⟨4204,6271,-1417,-268,-3031⟩)) (.branch (.leaf ⟨4192,5712,-1922,107,-2875⟩) (.leaf ⟨4193,5896,-1738,-6,-2940⟩) (.leaf ⟨4181,5660,-1828,138,-2931⟩) (.leaf ⟨4182,5843,-1645,27,-2995⟩)) (.branch (.leaf ⟨4194,6071,-1540,-118,-3010⟩) (.leaf ⟨4194,6235,-1328,-229,-3087⟩) (.leaf ⟨4183,6019,-1449,-82,-3065⟩) (.leaf ⟨4183,6184,-1239,-190,-3141⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203111 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4214,6427,-1274,-424,-3057⟩) (.leaf ⟨4214,6544,-1030,-538,-3147⟩) (.leaf ⟨4204,6416,-1188,-381,-3114⟩) (.leaf ⟨4204,6541,-947,-492,-3203⟩)) (.branch (.leaf ⟨4213,6635,-773,-650,-3243⟩) (.leaf ⟨4212,6696,-504,-760,-3346⟩) (.leaf ⟨4204,6642,-692,-601,-3298⟩) (.leaf ⟨4203,6716,-426,-707,-3399⟩)) (.branch (.leaf ⟨4194,6385,-1102,-339,-3169⟩) (.leaf ⟨4194,6517,-863,-447,-3257⟩) (.leaf ⟨4183,6337,-1016,-297,-3222⟩) (.leaf ⟨4183,6475,-780,-402,-3309⟩)) (.branch (.leaf ⟨4194,6628,-612,-552,-3351⟩) (.leaf ⟨4193,6713,-348,-656,-3451⟩) (.leaf ⟨4183,6593,-531,-504,-3402⟩) (.leaf ⟨4183,6688,-270,-604,-3501⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203112 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4170,5600,-1734,168,-2985⟩) (.leaf ⟨4171,5781,-1553,60,-3050⟩) (.leaf ⟨4159,5533,-1642,198,-3039⟩) (.leaf ⟨4160,5711,-1463,93,-3102⟩)) (.branch (.leaf ⟨4172,5955,-1359,-46,-3119⟩) (.leaf ⟨4172,6121,-1151,-152,-3194⟩) (.leaf ⟨4160,5883,-1270,-11,-3171⟩) (.leaf ⟨4161,6047,-1065,-113,-3245⟩)) (.branch (.leaf ⟨4147,5461,-1552,228,-3090⟩) (.leaf ⟨4148,5635,-1374,126,-3154⟩) (.leaf ⟨4136,5386,-1465,258,-3141⟩) (.leaf ⟨4137,5556,-1288,159,-3204⟩)) (.branch (.leaf ⟨4149,5804,-1183,25,-3222⟩) (.leaf ⟨4149,5966,-980,-75,-3296⟩) (.leaf ⟨4137,5721,-1099,60,-3272⟩) (.leaf ⟨4137,5880,-898,-37,-3344⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203113 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4172,6275,-931,-255,-3274⟩) (.leaf ⟨4172,6416,-697,-357,-3360⟩) (.leaf ⟨4161,6202,-846,-214,-3325⟩) (.leaf ⟨4161,6345,-615,-313,-3410⟩)) (.branch (.leaf ⟨4173,6541,-451,-457,-3452⟩) (.leaf ⟨4172,6644,-193,-554,-3550⟩) (.leaf ⟨4162,6473,-372,-410,-3501⟩) (.leaf ⟨4161,6583,-117,-504,-3597⟩)) (.branch (.leaf ⟨4149,6120,-764,-173,-3374⟩) (.leaf ⟨4150,6263,-536,-270,-3458⟩) (.leaf ⟨4138,6031,-684,-133,-3422⟩) (.leaf ⟨4138,6173,-459,-227,-3505⟩)) (.branch (.leaf ⟨4150,6393,-295,-364,-3548⟩) (.leaf ⟨4150,6508,-43,-455,-3643⟩) (.leaf ⟨4139,6304,-221,-318,-3593⟩) (.leaf ⟨4140,6421,28,-407,-3687⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203120 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4049,3882,-2430,1109,-2831⟩) (.leaf ⟨4050,3970,-2388,1058,-2844⟩) (.leaf ⟨4044,3863,-2387,1114,-2856⟩) (.leaf ⟨4045,3950,-2344,1064,-2869⟩)) (.branch (.leaf ⟨4052,4058,-2342,1008,-2859⟩) (.leaf ⟨4053,4147,-2295,957,-2874⟩) (.leaf ⟨4047,4037,-2299,1014,-2883⟩) (.leaf ⟨4048,4124,-2251,964,-2899⟩)) (.branch (.leaf ⟨4038,3843,-2345,1120,-2880⟩) (.leaf ⟨4040,3929,-2302,1070,-2893⟩) (.leaf ⟨4033,3824,-2303,1125,-2904⟩) (.leaf ⟨4035,3908,-2259,1076,-2917⟩)) (.branch (.leaf ⟨4041,4015,-2256,1021,-2908⟩) (.leaf ⟨4043,4101,-2208,971,-2923⟩) (.leaf ⟨4036,3993,-2214,1027,-2932⟩) (.leaf ⟨4038,4078,-2166,979,-2947⟩))) (.branch (.leaf ⟨4118,4267,-2197,884,-2911⟩) (.leaf ⟨4120,4443,-2087,784,-2947⟩) (.leaf ⟨4108,4218,-2111,900,-2960⟩) (.leaf ⟨4109,4389,-2001,803,-2996⟩)) (.branch (.branch (.leaf ⟨4028,3803,-2261,1131,-2928⟩) (.leaf ⟨4030,3887,-2218,1082,-2941⟩) (.leaf ⟨4023,3783,-2220,1136,-2951⟩) (.leaf ⟨4024,3865,-2176,1089,-2965⟩)) (.leaf ⟨4096,4001,-2127,1012,-2975⟩) (.branch (.leaf ⟨4018,3763,-2179,1142,-2975⟩) (.leaf ⟨4019,3844,-2136,1095,-2988⟩) (.leaf ⟨4013,3742,-2139,1148,-2998⟩) (.leaf ⟨4014,3822,-2095,1102,-3012⟩)) (.leaf ⟨4085,3954,-2046,1027,-3022⟩)) (.branch (.leaf ⟨4097,4167,-2027,917,-3008⟩) (.leaf ⟨4098,4334,-1917,821,-3044⟩) (.leaf ⟨4086,4116,-1945,934,-3055⟩) (.leaf ⟨4087,4278,-1835,840,-3091⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203121 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4121,4619,-1967,684,-2987⟩) (.leaf ⟨4122,4794,-1837,585,-3031⟩) (.leaf ⟨4110,4560,-1881,705,-3036⟩) (.leaf ⟨4111,4730,-1751,608,-3080⟩)) (.branch (.leaf ⟨4123,4968,-1695,485,-3080⟩) (.leaf ⟨4124,5139,-1543,387,-3133⟩) (.leaf ⟨4112,4898,-1610,511,-3129⟩) (.leaf ⟨4113,5065,-1459,414,-3182⟩)) (.branch (.leaf ⟨4099,4499,-1797,726,-3084⟩) (.leaf ⟨4100,4664,-1668,631,-3128⟩) (.leaf ⟨4088,4439,-1716,747,-3131⟩) (.leaf ⟨4089,4599,-1587,654,-3175⟩)) (.branch (.leaf ⟨4101,4828,-1528,536,-3177⟩) (.leaf ⟨4101,4990,-1377,441,-3229⟩) (.leaf ⟨4090,4757,-1447,561,-3223⟩) (.leaf ⟨4090,4914,-1298,469,-3276⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203122 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4073,3750,-2058,1133,-3039⟩) (.leaf ⟨4075,3907,-1966,1042,-3068⟩) (.leaf ⟨4063,3706,-1981,1147,-3084⟩) (.leaf ⟨4064,3859,-1889,1057,-3113⟩)) (.branch (.leaf ⟨4076,4064,-1866,951,-3101⟩) (.leaf ⟨4077,4221,-1756,859,-3137⟩) (.leaf ⟨4065,4012,-1788,968,-3146⟩) (.leaf ⟨4066,4165,-1679,878,-3183⟩)) (.branch (.leaf ⟨4053,3663,-1906,1160,-3128⟩) (.leaf ⟨4054,3812,-1814,1073,-3158⟩) (.leaf ⟨4042,3619,-1833,1174,-3171⟩) (.leaf ⟨4043,3764,-1740,1088,-3201⟩)) (.branch (.leaf ⟨4055,3960,-1713,985,-3191⟩) (.leaf ⟨4055,4108,-1604,897,-3227⟩) (.leaf ⟨4044,3908,-1640,1002,-3234⟩) (.leaf ⟨4045,4052,-1531,916,-3270⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203123 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4077,4378,-1637,768,-3177⟩) (.leaf ⟨4078,4533,-1508,676,-3221⟩) (.leaf ⟨4067,4317,-1560,788,-3223⟩) (.leaf ⟨4067,4467,-1432,699,-3266⟩)) (.branch (.leaf ⟨4078,4687,-1370,586,-3269⟩) (.leaf ⟨4079,4838,-1221,496,-3321⟩) (.leaf ⟨4067,4616,-1295,610,-3314⟩) (.leaf ⟨4067,4763,-1147,522,-3365⟩)) (.branch (.leaf ⟨4056,4256,-1486,809,-3267⟩) (.leaf ⟨4056,4402,-1358,722,-3310⟩) (.leaf ⟨4045,4195,-1413,830,-3310⟩) (.leaf ⟨4045,4336,-1287,745,-3353⟩)) (.branch (.leaf ⟨4056,4546,-1222,635,-3358⟩) (.leaf ⟨4056,4688,-1076,549,-3409⟩) (.leaf ⟨4045,4476,-1151,660,-3400⟩) (.leaf ⟨4045,4613,-1007,575,-3451⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203130 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4125,5308,-1379,288,-3191⟩) (.leaf ⟨4125,5473,-1204,191,-3253⟩) (.leaf ⟨4113,5229,-1296,318,-3239⟩) (.leaf ⟨4113,5389,-1122,223,-3301⟩)) (.branch (.leaf ⟨4125,5634,-1017,95,-3320⟩) (.leaf ⟨4126,5789,-818,0,-3392⟩) (.leaf ⟨4114,5545,-937,129,-3367⟩) (.leaf ⟨4114,5697,-740,37,-3438⟩)) (.branch (.leaf ⟨4102,5149,-1216,348,-3286⟩) (.leaf ⟨4102,5304,-1044,255,-3347⟩) (.leaf ⟨4090,5068,-1138,377,-3332⟩) (.leaf ⟨4090,5219,-968,287,-3393⟩)) (.branch (.leaf ⟨4102,5456,-860,164,-3413⟩) (.leaf ⟨4102,5602,-666,74,-3483⟩) (.leaf ⟨4090,5365,-786,197,-3458⟩) (.leaf ⟨4090,5507,-594,110,-3527⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203131 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4126,5938,-607,-93,-3469⟩) (.leaf ⟨4127,6078,-384,-184,-3551⟩) (.leaf ⟨4114,5841,-532,-54,-3514⟩) (.leaf ⟨4115,5978,-312,-142,-3595⟩)) (.branch (.leaf ⟨4127,6208,-149,-273,-3638⟩) (.leaf ⟨4130,6325,97,-359,-3730⟩) (.leaf ⟨4115,6106,-80,-228,-3681⟩) (.leaf ⟨4120,6223,163,-312,-3772⟩)) (.branch (.leaf ⟨4103,5743,-460,-15,-3559⟩) (.leaf ⟨4103,5876,-242,-101,-3638⟩) (.leaf ⟨4091,5643,-390,24,-3602⟩) (.leaf ⟨4091,5773,-176,-60,-3680⟩)) (.branch (.leaf ⟨4103,6001,-14,-185,-3723⟩) (.leaf ⟨4110,6116,226,-266,-3812⟩) (.leaf ⟨4093,5894,50,-142,-3764⟩) (.leaf ⟨4100,6007,286,-220,-3851⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203132 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4079,4987,-1063,406,-3377⟩) (.leaf ⟨4079,5133,-894,318,-3437⟩) (.leaf ⟨4067,4907,-990,435,-3421⟩) (.leaf ⟨4067,5048,-823,349,-3480⟩)) (.branch (.leaf ⟨4079,5275,-715,231,-3502⟩) (.leaf ⟨4079,5412,-524,145,-3570⟩) (.leaf ⟨4067,5185,-646,264,-3544⟩) (.leaf ⟨4067,5317,-458,181,-3612⟩)) (.branch (.leaf ⟨4056,4827,-920,464,-3464⟩) (.leaf ⟨4056,4963,-755,380,-3523⟩) (.leaf ⟨4045,4748,-852,492,-3506⟩) (.leaf ⟨4044,4879,-689,410,-3564⟩)) (.branch (.leaf ⟨4055,5095,-579,297,-3586⟩) (.leaf ⟨4055,5222,-394,216,-3653⟩) (.leaf ⟨4044,5006,-515,329,-3626⟩) (.leaf ⟨4043,5129,-332,250,-3692⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203133 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4079,5543,-324,62,-3644⟩) (.leaf ⟨4079,5669,-112,-20,-3721⟩) (.leaf ⟨4067,5444,-260,99,-3684⟩) (.leaf ⟨4067,5564,-51,20,-3761⟩)) (.branch (.leaf ⟨4083,5786,110,-99,-3803⟩) (.leaf ⟨4090,5895,343,-176,-3890⟩) (.leaf ⟨4073,5678,168,-57,-3842⟩) (.leaf ⟨4079,5783,398,-132,-3927⟩)) (.branch (.leaf ⟨4055,5345,-198,136,-3724⟩) (.leaf ⟨4056,5461,8,59,-3799⟩) (.leaf ⟨4043,5246,-139,173,-3763⟩) (.leaf ⟨4046,5358,64,97,-3837⟩)) (.branch (.leaf ⟨4062,5570,224,-16,-3879⟩) (.leaf ⟨4069,5671,449,-89,-3963⟩) (.leaf ⟨4052,5462,276,24,-3915⟩) (.leaf ⟨4059,5559,499,-46,-3998⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203200 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2816,2880⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3931,1811,-2356,2563,-2956⟩) (.leaf ⟨3932,1873,-2353,2476,-2972⟩) (.leaf ⟨3926,1811,-2327,2532,-2982⟩) (.leaf ⟨3928,1872,-2323,2449,-2997⟩)) (.outside) (.branch (.outside) (.leaf ⟨3923,1870,-2294,2426,-3021⟩) (.outside) (.leaf ⟨3919,1869,-2265,2403,-3045⟩))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203201 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2816,2880⟩⟩ :=
  covered_branch box2032010 box2032011 box2032012 box2032013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203202 : BoxCovered ⟨⟨-3072,-2944⟩,⟨2880,2944⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203203 : BoxCovered ⟨⟨-2944,-2816⟩,⟨2880,2944⟩⟩ :=
  covered_branch box2032030 box2032031 box2032032 box2032033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203210 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2816,2880⟩⟩ :=
  covered_branch box2032100 box2032101 box2032102 box2032103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203211 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2816,2880⟩⟩ :=
  covered_branch box2032110 box2032111 box2032112 box2032113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203212 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2880,2944⟩⟩ :=
  covered_branch box2032120 box2032121 box2032122 box2032123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203213 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2880,2944⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3919,2873,-1823,1574,-3270⟩) (.leaf ⟨3920,2936,-1793,1535,-3279⟩) (.leaf ⟨3914,2858,-1792,1578,-3289⟩) (.leaf ⟨3915,2920,-1761,1539,-3298⟩)) (.branch (.leaf ⟨3921,2999,-1761,1496,-3288⟩) (.leaf ⟨3922,3062,-1727,1457,-3299⟩) (.leaf ⟨3916,2982,-1729,1501,-3308⟩) (.leaf ⟨3918,3045,-1695,1462,-3318⟩)) (.branch (.leaf ⟨3910,2843,-1761,1582,-3308⟩) (.leaf ⟨3911,2905,-1731,1544,-3317⟩) (.leaf ⟨3905,2828,-1731,1586,-3327⟩) (.leaf ⟨3906,2889,-1700,1548,-3336⟩)) (.branch (.leaf ⟨3912,2966,-1698,1505,-3327⟩) (.leaf ⟨3913,3027,-1665,1467,-3337⟩) (.leaf ⟨3907,2949,-1668,1510,-3346⟩) (.leaf ⟨3908,3010,-1634,1472,-3356⟩))) (.branch (.leaf ⟨3990,3147,-1657,1400,-3325⟩) (.leaf ⟨3991,3273,-1580,1322,-3349⟩) (.leaf ⟨3980,3110,-1595,1412,-3363⟩) (.leaf ⟨3981,3233,-1518,1335,-3388⟩)) (.branch (.branch (.leaf ⟨3900,2813,-1701,1591,-3346⟩) (.leaf ⟨3901,2873,-1670,1553,-3355⟩) (.leaf ⟨3895,2798,-1671,1595,-3365⟩) (.leaf ⟨3896,2857,-1640,1557,-3374⟩)) (.branch (.leaf ⟨3902,2933,-1638,1515,-3365⟩) (.leaf ⟨3903,2993,-1604,1477,-3375⟩) (.leaf ⟨3897,2916,-1608,1520,-3384⟩) (.leaf ⟨3898,2975,-1574,1482,-3394⟩)) (.branch (.leaf ⟨3891,2783,-1642,1599,-3383⟩) (.leaf ⟨3892,2841,-1611,1562,-3392⟩) (.leaf ⟨3886,2768,-1613,1603,-3401⟩) (.leaf ⟨3887,2826,-1582,1566,-3411⟩)) (.branch (.leaf ⟨3893,2900,-1579,1525,-3402⟩) (.leaf ⟨3894,2958,-1545,1488,-3413⟩) (.leaf ⟨3888,2883,-1550,1530,-3421⟩) (.leaf ⟨3889,2941,-1516,1493,-3431⟩))) (.branch (.leaf ⟨3971,3073,-1535,1423,-3401⟩) (.leaf ⟨3971,3192,-1457,1348,-3426⟩) (.leaf ⟨3961,3036,-1476,1435,-3439⟩) (.leaf ⟨3961,3152,-1399,1361,-3463⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203230 : BoxCovered ⟨⟨-2816,-2688⟩,⟨2944,3008⟩⟩ :=
  covered_branch box2032300 box2032301 box2032302 box2032303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203231 : BoxCovered ⟨⟨-2688,-2560⟩,⟨2944,3008⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3881,2753,-1585,1608,-3420⟩) (.leaf ⟨3882,2810,-1554,1571,-3429⟩) (.leaf ⟨3877,2738,-1557,1612,-3438⟩) (.leaf ⟨3878,2794,-1526,1576,-3447⟩)) (.branch (.leaf ⟨3883,2866,-1521,1535,-3439⟩) (.leaf ⟨3884,2923,-1487,1498,-3449⟩) (.leaf ⟨3879,2850,-1493,1540,-3457⟩) (.leaf ⟨3879,2906,-1459,1503,-3467⟩)) (.branch (.leaf ⟨3872,2723,-1529,1616,-3456⟩) (.leaf ⟨3873,2778,-1498,1581,-3465⟩) (.leaf ⟨3867,2707,-1502,1621,-3473⟩) (.leaf ⟨3868,2762,-1470,1585,-3483⟩)) (.branch (.leaf ⟨3874,2833,-1465,1545,-3475⟩) (.leaf ⟨3874,2888,-1431,1509,-3485⟩) (.leaf ⟨3869,2816,-1438,1550,-3493⟩) (.leaf ⟨3870,2871,-1404,1514,-3503⟩))) (.branch (.leaf ⟨3951,2999,-1419,1446,-3475⟩) (.leaf ⟨3951,3112,-1342,1373,-3500⟩) (.leaf ⟨3941,2962,-1363,1458,-3511⟩) (.leaf ⟨3942,3072,-1286,1386,-3536⟩)) (.branch (.branch (.leaf ⟨3863,2692,-1475,1625,-3491⟩) (.leaf ⟨3864,2746,-1443,1590,-3500⟩) (.leaf ⟨3858,2677,-1448,1630,-3508⟩) (.leaf ⟨3859,2730,-1417,1595,-3518⟩)) (.leaf ⟨3932,2818,-1380,1540,-3524⟩) (.branch (.leaf ⟨3854,2662,-1422,1634,-3526⟩) (.leaf ⟨3854,2714,-1390,1600,-3535⟩) (.leaf ⟨3849,2646,-1396,1639,-3543⟩) (.leaf ⟨3850,2698,-1364,1604,-3553⟩)) (.leaf ⟨3922,2784,-1328,1550,-3559⟩)) (.branch (.leaf ⟨3932,2925,-1309,1469,-3547⟩) (.leaf ⟨3932,3032,-1232,1399,-3571⟩) (.leaf ⟨3922,2888,-1257,1481,-3582⟩) (.leaf ⟨3922,2992,-1180,1412,-3606⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203232 : BoxCovered ⟨⟨-2816,-2688⟩,⟨3008,3072⟩⟩ :=
  covered_branch box2032320 box2032321 box2032322 box2032323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203233 : BoxCovered ⟨⟨-2688,-2560⟩,⟨3008,3072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3844,2631,-1370,1643,-3560⟩) (.leaf ⟨3845,2682,-1339,1609,-3570⟩) (.leaf ⟨3840,2616,-1345,1648,-3577⟩) (.leaf ⟨3840,2666,-1313,1614,-3587⟩)) (.leaf ⟨3913,2750,-1276,1561,-3593⟩) (.branch (.leaf ⟨3835,2601,-1320,1653,-3594⟩) (.leaf ⟨3836,2650,-1288,1619,-3603⟩) (.leaf ⟨3831,2585,-1295,1657,-3610⟩) (.leaf ⟨3831,2634,-1264,1624,-3620⟩)) (.leaf ⟨3903,2716,-1226,1571,-3627⟩)) (.branch (.leaf ⟨3912,2851,-1206,1493,-3616⟩) (.leaf ⟨3912,2952,-1129,1425,-3640⟩) (.leaf ⟨3903,2814,-1156,1504,-3649⟩) (.leaf ⟨3902,2912,-1080,1438,-3674⟩)) (.branch (.branch (.leaf ⟨3826,2570,-1271,1662,-3627⟩) (.leaf ⟨3827,2618,-1239,1629,-3637⟩) (.leaf ⟨3822,2555,-1247,1666,-3643⟩) (.leaf ⟨3822,2602,-1215,1634,-3653⟩)) (.leaf ⟨3894,2682,-1178,1582,-3660⟩) (.branch (.leaf ⟨3817,2539,-1223,1671,-3660⟩) (.leaf ⟨3818,2586,-1192,1639,-3669⟩) (.leaf ⟨3813,2524,-1199,1676,-3676⟩) (.leaf ⟨3813,2570,-1168,1644,-3685⟩)) (.leaf ⟨3884,2648,-1131,1592,-3693⟩)) (.branch (.leaf ⟨3893,2778,-1107,1516,-3683⟩) (.leaf ⟨3893,2873,-1032,1450,-3707⟩) (.leaf ⟨3884,2741,-1060,1528,-3715⟩) (.leaf ⟨3883,2834,-985,1463,-3740⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203300 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2816,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4032,3575,-1761,1188,-3214⟩) (.leaf ⟨4033,3716,-1669,1103,-3244⟩) (.leaf ⟨4022,3531,-1692,1202,-3256⟩) (.leaf ⟨4023,3668,-1600,1119,-3285⟩)) (.branch (.leaf ⟨4034,3856,-1569,1019,-3277⟩) (.leaf ⟨4034,3996,-1460,935,-3313⟩) (.leaf ⟨4023,3804,-1500,1036,-3318⟩) (.leaf ⟨4023,3939,-1392,954,-3354⟩)) (.branch (.leaf ⟨4012,3487,-1625,1216,-3297⟩) (.leaf ⟨4012,3620,-1533,1135,-3326⟩) (.leaf ⟨4002,3443,-1559,1230,-3337⟩) (.leaf ⟨4002,3572,-1467,1150,-3367⟩)) (.branch (.leaf ⟨4013,3752,-1433,1053,-3359⟩) (.leaf ⟨4013,3884,-1325,972,-3395⟩) (.leaf ⟨4002,3701,-1368,1071,-3399⟩) (.leaf ⟨4002,3828,-1261,991,-3435⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203301 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2816,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4034,4134,-1343,851,-3352⟩) (.leaf ⟨4034,4271,-1218,767,-3395⟩) (.leaf ⟨4023,4074,-1275,871,-3394⟩) (.leaf ⟨4023,4207,-1151,789,-3437⟩)) (.branch (.leaf ⟨4034,4406,-1083,684,-3442⟩) (.leaf ⟨4034,4539,-940,602,-3492⟩) (.leaf ⟨4023,4337,-1017,708,-3483⟩) (.leaf ⟨4023,4466,-875,627,-3533⟩)) (.branch (.leaf ⟨4013,4014,-1210,892,-3435⟩) (.leaf ⟨4012,4142,-1086,812,-3477⟩) (.leaf ⟨4002,3954,-1146,912,-3474⟩) (.leaf ⟨4002,4079,-1023,834,-3517⟩)) (.branch (.leaf ⟨4012,4269,-953,732,-3523⟩) (.leaf ⟨4011,4393,-813,653,-3572⟩) (.leaf ⟨4001,4201,-892,756,-3562⟩) (.leaf ⟨4000,4321,-752,679,-3611⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203302 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2880,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3992,3399,-1495,1244,-3376⟩) (.leaf ⟨3992,3524,-1404,1166,-3406⟩) (.leaf ⟨3981,3355,-1433,1258,-3415⟩) (.leaf ⟨3982,3477,-1342,1181,-3445⟩)) (.branch (.leaf ⟨3992,3649,-1305,1088,-3439⟩) (.leaf ⟨3992,3773,-1198,1010,-3475⟩) (.leaf ⟨3981,3598,-1244,1105,-3477⟩) (.leaf ⟨3981,3718,-1138,1028,-3513⟩)) (.branch (.leaf ⟨3971,3311,-1373,1272,-3453⟩) (.leaf ⟨3971,3430,-1282,1197,-3483⟩) (.leaf ⟨3961,3268,-1315,1287,-3490⟩) (.leaf ⟨3961,3382,-1224,1213,-3520⟩)) (.branch (.leaf ⟨3971,3547,-1184,1122,-3515⟩) (.leaf ⟨3971,3663,-1079,1047,-3551⟩) (.leaf ⟨3961,3496,-1127,1139,-3552⟩) (.leaf ⟨3960,3609,-1022,1065,-3588⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203303 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2880,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3991,3895,-1084,932,-3513⟩) (.leaf ⟨3991,4015,-962,855,-3555⟩) (.leaf ⟨3981,3836,-1024,953,-3552⟩) (.leaf ⟨3980,3953,-904,877,-3593⟩)) (.branch (.leaf ⟨3990,4134,-832,779,-3601⟩) (.leaf ⟨3989,4249,-694,704,-3649⟩) (.leaf ⟨3979,4067,-775,802,-3638⟩) (.leaf ⟨3978,4179,-638,729,-3686⟩)) (.branch (.leaf ⟨3970,3778,-967,973,-3589⟩) (.leaf ⟨3969,3891,-847,899,-3630⟩) (.leaf ⟨3959,3720,-911,992,-3626⟩) (.leaf ⟨3958,3829,-792,920,-3667⟩)) (.branch (.leaf ⟨3968,4001,-719,826,-3675⟩) (.leaf ⟨3967,4109,-584,753,-3722⟩) (.leaf ⟨3957,3936,-666,848,-3711⟩) (.leaf ⟨3956,4040,-532,778,-3758⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203310 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2816,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4033,4669,-787,520,-3546⟩) (.leaf ⟨4033,4795,-625,440,-3604⟩) (.leaf ⟨4022,4591,-724,548,-3586⟩) (.leaf ⟨4021,4713,-564,470,-3643⟩)) (.branch (.leaf ⟨4032,4918,-454,361,-3666⟩) (.leaf ⟨4031,5036,-273,284,-3731⟩) (.leaf ⟨4021,4831,-395,393,-3704⟩) (.leaf ⟨4020,4944,-216,317,-3769⟩)) (.branch (.leaf ⟨4011,4514,-663,575,-3625⟩) (.leaf ⟨4010,4631,-505,499,-3682⟩) (.leaf ⟨3999,4437,-605,603,-3664⟩) (.leaf ⟨3999,4551,-448,528,-3719⟩)) (.branch (.leaf ⟨4009,4745,-338,424,-3742⟩) (.leaf ⟨4008,4854,-162,350,-3806⟩) (.leaf ⟨3998,4660,-283,454,-3779⟩) (.leaf ⟨3997,4764,-110,383,-3841⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203311 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2816,2880⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4031,5149,-83,208,-3800⟩) (.leaf ⟨4035,5256,117,135,-3874⟩) (.leaf ⟨4020,5052,-29,244,-3837⟩) (.leaf ⟨4025,5155,168,172,-3909⟩)) (.branch (.leaf ⟨4042,5356,327,64,-3951⟩) (.leaf ⟨4048,5449,545,-4,-4032⟩) (.leaf ⟨4032,5251,374,103,-3985⟩) (.leaf ⟨4038,5339,590,37,-4065⟩)) (.branch (.leaf ⟨4009,4957,23,279,-3873⟩) (.leaf ⟨4015,5055,217,209,-3944⟩) (.leaf ⟨3999,4864,73,313,-3908⟩) (.leaf ⟨4005,4957,264,245,-3978⟩)) (.branch (.leaf ⟨4022,5147,420,142,-4018⟩) (.leaf ⟨4028,5231,632,77,-4097⟩) (.leaf ⟨4012,5045,463,180,-4051⟩) (.leaf ⟨4018,5125,671,117,-4128⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203312 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2880,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3988,4362,-548,629,-3701⟩) (.leaf ⟨3987,4471,-394,556,-3756⟩) (.leaf ⟨3977,4287,-494,656,-3737⟩) (.leaf ⟨3976,4392,-341,585,-3792⟩)) (.branch (.leaf ⟨3986,4576,-231,485,-3815⟩) (.leaf ⟨3985,4676,-60,415,-3876⟩) (.leaf ⟨3975,4493,-180,515,-3850⟩) (.leaf ⟨3973,4589,-12,446,-3911⟩)) (.branch (.leaf ⟨3966,4213,-441,682,-3773⟩) (.leaf ⟨3965,4314,-291,612,-3827⟩) (.leaf ⟨3955,4140,-391,708,-3808⟩) (.leaf ⟨3953,4237,-242,640,-3861⟩)) (.branch (.leaf ⟨3963,4411,-132,544,-3884⟩) (.leaf ⟨3963,4503,34,477,-3944⟩) (.leaf ⟨3952,4330,-86,573,-3917⟩) (.leaf ⟨3954,4419,78,508,-3976⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203313 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2880,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3989,4771,120,347,-3942⟩) (.leaf ⟨3995,4861,308,281,-4010⟩) (.leaf ⟨3979,4680,165,380,-3975⟩) (.leaf ⟨3985,4765,350,316,-4043⟩)) (.branch (.leaf ⟨4001,4944,504,217,-4083⟩) (.leaf ⟨4008,5020,709,156,-4158⟩) (.leaf ⟨3992,4845,543,254,-4113⟩) (.leaf ⟨3997,4917,744,194,-4188⟩)) (.branch (.leaf ⟨3969,4590,208,413,-4007⟩) (.leaf ⟨3976,4672,391,350,-4074⟩) (.leaf ⟨3960,4502,250,445,-4039⟩) (.leaf ⟨3966,4580,429,384,-4104⟩)) (.branch (.leaf ⟨3981,4747,580,289,-4143⟩) (.leaf ⟨3987,4816,778,232,-4216⟩) (.leaf ⟨3972,4651,616,325,-4173⟩) (.leaf ⟨3977,4716,810,268,-4244⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203320 : BoxCovered ⟨⟨-2560,-2432⟩,⟨2944,3008⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3951,3224,-1258,1301,-3527⟩) (.leaf ⟨3951,3336,-1168,1228,-3557⟩) (.leaf ⟨3941,3181,-1203,1315,-3563⟩) (.leaf ⟨3941,3289,-1113,1244,-3592⟩)) (.branch (.leaf ⟨3950,3446,-1071,1156,-3589⟩) (.leaf ⟨3950,3555,-967,1084,-3624⟩) (.leaf ⟨3940,3396,-1017,1172,-3625⟩) (.leaf ⟨3939,3502,-914,1102,-3659⟩)) (.branch (.leaf ⟨3931,3137,-1149,1329,-3598⟩) (.leaf ⟨3931,3243,-1060,1259,-3628⟩) (.leaf ⟨3921,3094,-1097,1343,-3633⟩) (.leaf ⟨3921,3196,-1008,1274,-3662⟩)) (.branch (.leaf ⟨3930,3347,-964,1189,-3660⟩) (.leaf ⟨3929,3449,-862,1120,-3694⟩) (.leaf ⟨3920,3297,-913,1206,-3694⟩) (.leaf ⟨3919,3397,-812,1138,-3729⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203321 : BoxCovered ⟨⟨-2432,-2304⟩,⟨2944,3008⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3949,3663,-857,1012,-3662⟩) (.leaf ⟨3948,3768,-739,941,-3702⟩) (.leaf ⟨3938,3606,-804,1032,-3697⟩) (.leaf ⟨3937,3708,-688,962,-3737⟩)) (.branch (.leaf ⟨3946,3871,-614,871,-3746⟩) (.leaf ⟨3945,3971,-482,802,-3792⟩) (.leaf ⟨3936,3807,-564,893,-3780⟩) (.leaf ⟨3934,3904,-433,826,-3826⟩)) (.branch (.leaf ⟨3928,3550,-753,1051,-3732⟩) (.leaf ⟨3926,3648,-638,983,-3772⟩) (.leaf ⟨3917,3494,-704,1070,-3766⟩) (.leaf ⟨3916,3589,-590,1003,-3805⟩)) (.branch (.leaf ⟨3925,3744,-516,916,-3814⟩) (.leaf ⟨3923,3837,-387,849,-3860⟩) (.leaf ⟨3914,3682,-469,937,-3847⟩) (.leaf ⟨3913,3772,-342,873,-3892⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203322 : BoxCovered ⟨⟨-2560,-2432⟩,⟨3008,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3912,3052,-1047,1357,-3667⟩) (.leaf ⟨3911,3151,-959,1289,-3696⟩) (.leaf ⟨3902,3009,-998,1371,-3701⟩) (.leaf ⟨3901,3105,-910,1305,-3730⟩)) (.branch (.leaf ⟨3910,3248,-864,1222,-3728⟩) (.leaf ⟨3908,3344,-764,1155,-3762⟩) (.leaf ⟨3900,3200,-817,1239,-3761⟩) (.leaf ⟨3898,3293,-717,1173,-3795⟩)) (.branch (.leaf ⟨3892,2967,-950,1385,-3734⟩) (.leaf ⟨3891,3060,-863,1320,-3763⟩) (.leaf ⟨3882,2925,-904,1399,-3766⟩) (.leaf ⟨3881,3015,-818,1335,-3795⟩)) (.branch (.leaf ⟨3890,3152,-770,1255,-3794⟩) (.leaf ⟨3888,3242,-672,1190,-3827⟩) (.leaf ⟨3879,3104,-726,1271,-3826⟩) (.leaf ⟨3878,3191,-628,1208,-3859⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203323 : BoxCovered ⟨⟨-2432,-2304⟩,⟨3008,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3907,3439,-657,1089,-3799⟩) (.leaf ⟨3905,3531,-544,1024,-3838⟩) (.leaf ⟨3897,3384,-611,1108,-3831⟩) (.leaf ⟨3895,3473,-499,1044,-3870⟩)) (.branch (.leaf ⟨3904,3620,-425,959,-3880⟩) (.leaf ⟨3902,3707,-299,896,-3924⟩) (.leaf ⟨3893,3559,-381,981,-3911⟩) (.leaf ⟨3891,3642,-257,918,-3955⟩)) (.branch (.leaf ⟨3886,3330,-567,1127,-3863⟩) (.leaf ⟨3885,3416,-456,1064,-3902⟩) (.leaf ⟨3876,3276,-524,1145,-3895⟩) (.leaf ⟨3874,3359,-415,1083,-3933⟩)) (.branch (.leaf ⟨3883,3499,-340,1002,-3943⟩) (.leaf ⟨3880,3579,-217,941,-3986⟩) (.leaf ⟨3872,3439,-300,1023,-3973⟩) (.leaf ⟨3870,3516,-178,963,-4016⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203330 : BoxCovered ⟨⟨-2304,-2176⟩,⟨2944,3008⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3944,4068,-342,734,-3842⟩) (.leaf ⟨3942,4162,-196,667,-3894⟩) (.leaf ⟨3933,3997,-296,759,-3875⟩) (.leaf ⟨3931,4087,-151,694,-3927⟩)) (.branch (.leaf ⟨3941,4251,-41,602,-3950⟩) (.leaf ⟨3944,4335,120,538,-4008⟩) (.leaf ⟨3929,4173,1,630,-3982⟩) (.leaf ⟨3934,4253,160,568,-4039⟩)) (.branch (.leaf ⟨3922,3927,-251,784,-3908⟩) (.leaf ⟨3920,4013,-108,720,-3959⟩) (.leaf ⟨3911,3858,-208,809,-3940⟩) (.leaf ⟨3909,3941,-67,746,-3990⟩)) (.branch (.leaf ⟨3920,4095,42,658,-4013⟩) (.leaf ⟨3925,4173,199,597,-4069⟩) (.leaf ⟨3911,4019,81,685,-4043⟩) (.leaf ⟨3915,4093,235,626,-4099⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203331 : BoxCovered ⟨⟨-2176,-2048⟩,⟨2944,3008⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3950,4415,289,477,-4069⟩) (.leaf ⟨3956,4489,465,417,-4134⟩) (.leaf ⟨3940,4329,327,508,-4099⟩) (.leaf ⟨3946,4400,500,450,-4163⟩)) (.branch (.leaf ⟨3962,4557,649,360,-4201⟩) (.leaf ⟨3967,4618,840,305,-4271⟩) (.leaf ⟨3952,4464,680,394,-4229⟩) (.leaf ⟨3957,4522,868,340,-4298⟩)) (.branch (.leaf ⟨3931,4245,362,538,-4129⟩) (.leaf ⟨3936,4312,533,482,-4191⟩) (.leaf ⟨3921,4162,396,569,-4157⟩) (.leaf ⟨3927,4226,564,513,-4218⟩)) (.leaf ⟨4043,4355,815,418,-4302⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203332 : BoxCovered ⟨⟨-2304,-2176⟩,⟨3008,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3900,3790,-166,833,-3971⟩) (.leaf ⟨3898,3869,-27,772,-4021⟩) (.leaf ⟨3889,3722,-126,857,-4002⟩) (.leaf ⟨3887,3798,11,797,-4050⟩)) (.branch (.leaf ⟨3901,3944,118,712,-4073⟩) (.leaf ⟨3906,4015,270,654,-4128⟩) (.leaf ⟨3892,3871,154,739,-4102⟩) (.leaf ⟨3897,3938,304,682,-4156⟩)) (.branch (.leaf ⟨3878,3656,-88,881,-4032⟩) (.leaf ⟨3878,3729,47,822,-4080⟩) (.leaf ⟨3867,3590,-51,904,-4061⟩) (.leaf ⟨3869,3660,82,847,-4108⟩)) (.branch (.leaf ⟨3883,3798,188,765,-4130⟩) (.leaf ⟨3887,3862,335,710,-4184⟩) (.leaf ⟨3874,3726,221,791,-4158⟩) (.leaf ⟨3878,3788,366,737,-4210⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203333 : BoxCovered ⟨⟨-2176,-2048⟩,⟨3008,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3912,4081,429,598,-4185⟩) (.leaf ⟨3917,4141,594,544,-4245⟩) (.leaf ⟨3902,4001,460,627,-4212⟩) (.leaf ⟨3907,4058,622,575,-4271⟩)) (.leaf ⟨4024,4176,864,483,-4353⟩) (.branch (.leaf ⟨3893,3922,489,656,-4239⟩) (.leaf ⟨3898,3976,648,604,-4297⟩) (.leaf ⟨3883,3844,516,684,-4265⟩) (.leaf ⟨3888,3896,673,634,-4322⟩)) (.leaf ⟨4006,4004,908,547,-4400⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2048,2176⟩⟩ :=
  covered_branch box200100 box200101 box200102 box200103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20011 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2048,2176⟩⟩ :=
  covered_branch box200110 box200111 box200112 box200113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20012 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.branch (.outside) (.leaf ⟨4070,-1765,-1410,7433,-2867⟩) (.outside) (.leaf ⟨4065,-1730,-1413,7382,-2860⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨4080,-1772,-1483,7444,-2783⟩) (.leaf ⟨4090,-1777,-1557,7451,-2775⟩) (.leaf ⟨4075,-1735,-1485,7386,-2757⟩) (.leaf ⟨4085,-1739,-1559,7392,-2692⟩)) (.branch (.leaf ⟨4100,-1780,-1634,7443,-2756⟩) (.leaf ⟨4109,-1781,-1712,7423,-2726⟩) (.leaf ⟨4094,-1741,-1635,7387,-2672⟩) (.leaf ⟨4104,-1742,-1712,7369,-2645⟩)) (.branch (.leaf ⟨4070,-1699,-1488,7333,-2755⟩) (.leaf ⟨4079,-1702,-1561,7335,-2649⟩) (.leaf ⟨4064,-1663,-1489,7280,-2753⟩) (.leaf ⟨4074,-1665,-1562,7281,-2647⟩)) (.branch (.leaf ⟨4089,-1704,-1635,7332,-2598⟩) (.leaf ⟨4099,-1703,-1711,7317,-2570⟩) (.leaf ⟨4084,-1666,-1635,7279,-2550⟩) (.leaf ⟨4094,-1665,-1711,7266,-2503⟩))) (.outside) (.branch (.branch (.leaf ⟨4059,-1627,-1491,7228,-2752⟩) (.leaf ⟨4069,-1629,-1562,7228,-2648⟩) (.outside) (.leaf ⟨4064,-1593,-1562,7176,-2649⟩)) (.branch (.leaf ⟨4079,-1629,-1635,7225,-2542⟩) (.leaf ⟨4088,-1627,-1709,7216,-2456⟩) (.leaf ⟨4074,-1592,-1634,7171,-2544⟩) (.leaf ⟨4083,-1590,-1708,7163,-2440⟩)) (.branch (.outside) (.leaf ⟨4059,-1558,-1562,7124,-2651⟩) (.outside) (.leaf ⟨4054,-1523,-1562,7073,-2654⟩)) (.branch (.leaf ⟨4068,-1556,-1633,7118,-2547⟩) (.leaf ⟨4078,-1553,-1706,7110,-2442⟩) (.leaf ⟨4063,-1521,-1632,7066,-2551⟩) (.leaf ⟨4073,-1517,-1704,7057,-2447⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20013 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2176,2304⟩⟩ :=
  covered_branch box200130 box200131 box200132 box200133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20030 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2304,2432⟩⟩ :=
  covered_branch box200300 box200301 box200302 box200303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20031 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2304,2432⟩⟩ :=
  covered_branch box200310 box200311 box200312 box200313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20032 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2432,2560⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20033 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2432,2560⟩⟩ :=
  covered_branch box200330 box200331 box200332 box200333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20100 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2048,2176⟩⟩ :=
  covered_branch box201000 box201001 box201002 box201003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20101 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2048,2176⟩⟩ :=
  covered_branch box201010 box201011 box201012 box201013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20102 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2176,2304⟩⟩ :=
  covered_branch box201020 box201021 box201022 box201023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20103 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2176,2304⟩⟩ :=
  covered_branch box201030 box201031 box201032 box201033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20110 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2048,2176⟩⟩ :=
  covered_branch box201100 box201101 box201102 box201103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20111 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2048,2176⟩⟩ :=
  covered_branch box201110 box201111 box201112 box201113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20112 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2176,2304⟩⟩ :=
  covered_branch box201120 box201121 box201122 box201123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20113 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2176,2304⟩⟩ :=
  covered_branch box201130 box201131 box201132 box201133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20120 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2304,2432⟩⟩ :=
  covered_branch box201200 box201201 box201202 box201203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20121 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2304,2432⟩⟩ :=
  covered_branch box201210 box201211 box201212 box201213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20122 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2432,2560⟩⟩ :=
  covered_branch box201220 box201221 box201222 box201223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20123 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2432,2560⟩⟩ :=
  covered_branch box201230 box201231 box201232 box201233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20130 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2304,2432⟩⟩ :=
  covered_branch box201300 box201301 box201302 box201303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20131 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2304,2432⟩⟩ :=
  covered_branch box201310 box201311 box201312 box201313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20132 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2432,2560⟩⟩ :=
  covered_branch box201320 box201321 box201322 box201323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20133 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2432,2560⟩⟩ :=
  covered_branch box201330 box201331 box201332 box201333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20210 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2560,2688⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20211 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2560,2688⟩⟩ :=
  covered_branch box202110 box202111 box202112 box202113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20212 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2688,2816⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20213 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3972,-566,-1975,2572,-2818⟩) (.leaf ⟨3978,-550,-2003,2535,-2809⟩) (.outside) (.leaf ⟨3975,-536,-1995,2531,-2827⟩)) (.outside) (.branch (.outside) (.leaf ⟨3973,-522,-1987,2528,-2846⟩) (.outside) (.outside))) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20300 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2560,2688⟩⟩ :=
  covered_branch box203000 box203001 box203002 box203003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20301 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2560,2688⟩⟩ :=
  covered_branch box203010 box203011 box203012 box203013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20302 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2688,2816⟩⟩ :=
  covered_branch box203020 box203021 box203022 box203023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20303 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2688,2816⟩⟩ :=
  covered_branch box203030 box203031 box203032 box203033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20310 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2560,2688⟩⟩ :=
  covered_branch box203100 box203101 box203102 box203103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20311 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2560,2688⟩⟩ :=
  covered_branch box203110 box203111 box203112 box203113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20312 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2688,2816⟩⟩ :=
  covered_branch box203120 box203121 box203122 box203123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20313 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2688,2816⟩⟩ :=
  covered_branch box203130 box203131 box203132 box203133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20320 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2816,2944⟩⟩ :=
  covered_branch box203200 box203201 box203202 box203203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20321 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2816,2944⟩⟩ :=
  covered_branch box203210 box203211 box203212 box203213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3870,2197,-1819,1974,-3352⟩) (.leaf ⟨3872,2251,-1802,1937,-3357⟩) (.leaf ⟨3866,2189,-1792,1974,-3370⟩) (.leaf ⟨3867,2242,-1775,1938,-3375⟩)) (.outside) (.branch (.outside) (.leaf ⟨3863,2233,-1748,1939,-3393⟩) (.outside) (.leaf ⟨3858,2224,-1721,1940,-3410⟩))) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20323 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2944,3072⟩⟩ :=
  covered_branch box203230 box203231 box203232 box203233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20330 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2816,2944⟩⟩ :=
  covered_branch box203300 box203301 box203302 box203303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20331 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2816,2944⟩⟩ :=
  covered_branch box203310 box203311 box203312 box203313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20332 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2944,3072⟩⟩ :=
  covered_branch box203320 box203321 box203322 box203323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20333 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2944,3072⟩⟩ :=
  covered_branch box203330 box203331 box203332 box203333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2000 : BoxCovered ⟨⟨-4096,-3584⟩,⟨2048,2304⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20010 box20011 box20012 box20013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2002 : BoxCovered ⟨⟨-4096,-3584⟩,⟨2304,2560⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20030 box20031 box20032 box20033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20100 box20101 box20102 box20103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20110 box20111 box20112 box20113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20120 box20121 box20122 box20123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20130 box20131 box20132 box20133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2020 : BoxCovered ⟨⟨-4096,-3584⟩,⟨2560,2816⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2021 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20210 box20211 box20212 box20213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2022 : BoxCovered ⟨⟨-4096,-3584⟩,⟨2816,3072⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2023 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2816,3072⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20300 box20301 box20302 box20303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20310 box20311 box20312 box20313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2816,3072⟩⟩ :=
  covered_branch box20320 box20321 box20322 box20323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2033 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2816,3072⟩⟩ :=
  covered_branch box20330 box20331 box20332 box20333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200 : BoxCovered ⟨⟨-4096,-3072⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2000 box2001 box2002 box2003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201 : BoxCovered ⟨⟨-3072,-2048⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2010 box2011 box2012 box2013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202 : BoxCovered ⟨⟨-4096,-3072⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2020 box2021 box2022 box2023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203 : BoxCovered ⟨⟨-3072,-2048⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2030 box2031 box2032 box2033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20 : BoxCovered ⟨⟨-4096,-2048⟩,⟨2048,3072⟩⟩ :=
  covered_branch box200 box201 box202 box203

end EHP.Certificates.SepticCriticalPairs.SmallTop
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticCriticalPairs.SmallTop.caps j := by unfold EHP.Certificates.SepticCriticalPairs.SmallTop.caps; split <;> norm_num
  have inside : (⟨⟨-4096,-2048⟩,⟨2048,3072⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    simp only [IntRectangle.Contains,IntSpan.Contains,base, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, zero_add, add_zero, Int.cast_ofNat, Int.cast_neg]
    exact ⟨⟨by simpa only [Nat.cast_ofNat, Int.cast_zero] using xlo, by simpa only [Nat.cast_ofNat, Int.cast_zero] using xhi⟩, ⟨by simpa only [Nat.cast_ofNat, Int.cast_zero] using ylo, by simpa only [Nat.cast_ofNat, Int.cast_zero] using yhi⟩⟩
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticCriticalPairs.SmallTop.box20
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticCriticalPairs.SmallTop.caps, Finset.sum_range_succ] at h ⊢
  exact h

