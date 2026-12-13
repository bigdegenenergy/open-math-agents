import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib


noncomputable section
namespace EHP
open Polynomial Complex Finset Metric Set
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1)=0
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree  ≤  p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree  ≤  p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree  ≤  1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def rotatedHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) : ℂ[X] :=
  C ((p.natDegree.choose d : ℂ)⁻¹) * hasseDeriv d (p.comp (C u * X))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def realHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (taylor ((h:ℂ)*I) (rotatedHasseSlice p d u))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    (rotatedHasseSlice p d u).coeff j =
      ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) * p.coeff (j+d) * u^(j+d) := by
  simp only [rotatedHasseSlice,coeff_C_mul,hasseDeriv_coeff,comp_C_mul_X_coeff]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem rotatedHasseSlice_natDegree_le (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    (rotatedHasseSlice p d u).natDegree  ≤  p.natDegree-d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d)]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_coeff_sum (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) (j M : ℕ)
    (hM : p.natDegree  ≤  j+M+d) :
    (realHasseSlice p d u h).coeff j =
      (∑ l ∈ range (M+1), (((l+j).choose j:ℂ)*(rotatedHasseSlice p d u).coeff (l+j)) *
        ((h:ℂ)*I)^l).im := by
  have hdeg := natDegree_hasseDeriv_le (rotatedHasseSlice p d u) j
  have hrot := rotatedHasseSlice_natDegree_le p d u
  rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff, Polynomial.eval_eq_sum_range' (by omega :
    (hasseDeriv j (rotatedHasseSlice p d u)).natDegree < M+1)]
  simp only [hasseDeriv_coeff]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem source_rotation_pow (θ : ℝ) (n : ℕ) :
    exp ((θ:ℂ)*I)^n = exp (((n:ℝ)*θ:ℝ)*I) := by
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_absolute_sine_phase (z : ℂ) :
    ∃ γ ∈ Set.Icc (0:ℝ) Real.pi, ∀ θ : ℝ,
      |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+γ)| := by
  have eqn (θ : ℝ) : |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+z.arg)| := by
    have he : z*Complex.exp ((θ:ℂ)*I) =
        (‖z‖:ℂ)*Complex.exp (((θ+z.arg:ℝ):ℂ)*I) := by
      conv_lhs => lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
      rw [Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.exp_ofReal_mul_I_im,abs_mul,abs_of_nonneg (norm_nonneg _)]
  by_cases hs : 0  ≤  z.arg
  · exact ⟨z.arg, ⟨hs,Complex.arg_le_pi z⟩, eqn⟩
  · refine ⟨z.arg+Real.pi, ⟨by linarith only [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    intro θ
    rw [eqn, ←add_assoc θ, Real.sin_add_pi, abs_neg]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP

namespace EHP.Certificates


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripAngleMargin (N start width : ℕ) : ℕ :=
  min (start % N) (N - start % N - width)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSineLower (N d : ℕ) : ℚ :=
  let t := (d:ℚ)/N
  max (2*t) (3*t-(3*t)^3/6)

end EHP.Certificates

namespace EHP.Certificates



set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSineLower_nonneg (N d : ℕ) : 0  ≤  stripSineLower N d :=
  (by positivity : 0  ≤  2*((d:ℚ)/N)).trans (le_max_left ..)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem sine_margin {x t : ℝ} (ht : 0  ≤  t)
    (hlo : Real.pi*t  ≤  x) (hhi : x  ≤  Real.pi-Real.pi*t) :
    max (2*t) (3*t-(3*t)^3/6)  ≤  |Real.sin x| := by
  let y := min x (Real.pi-x)
  have hmin : Real.pi*t  ≤  y := le_min hlo (by linarith)
  have hy0 : 0  ≤  y := (mul_nonneg Real.pi_pos.le ht).trans hmin
  have hyπ : y  ≤  Real.pi/2 := by
    rcases le_total x (Real.pi/2) with h|h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  have hsin : Real.sin y = Real.sin x := by
    rcases le_total x (Real.pi-x) with h|h
    · simp only [y,min_eq_left h]
    · simp only [y,min_eq_right h,Real.sin_pi_sub]
  rw [←hsin, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith only [hyπ,Real.pi_pos]))]
  refine max_le ?_ ?_
  · apply le_trans _ (Real.mul_le_sin hy0 hyπ)
    have := mul_le_mul_of_nonneg_left hmin (by positivity : 0  ≤  2/Real.pi)
    convert this using 1 <;> field_simp <;> ring
  · have h3 : 3*t  ≤  y := (mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht).trans hmin
    exact (Real.sin_ge_sub_cube (mul_nonneg (by norm_num) ht)).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht,Real.pi_pos]) hyπ h3)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSineLower_le {N start width d : ℕ} (hN : 0 < N)
    (hd : d  ≤  stripAngleMargin N start width) (θ : ℝ)
    (hlo : start*(Real.pi/(N:ℝ))  ≤  θ)
    (hhi : θ  ≤  (start+width:ℕ)*(Real.pi/(N:ℝ))) :
    (stripSineLower N d : ℝ)  ≤  |Real.sin θ| := by
  by_cases hd0 : d=0
  · simp [hd0,stripSineLower, abs_nonneg]
  have hNat := Nat.mod_add_div start N
  have hr := Nat.mod_lt start hN
  have h₁ := hd.trans (min_le_left (start%N) (N-start%N-width))
  have h₂ := hd.trans (min_le_right (start%N) (N-start%N-width))
  have hsum : d + start%N + width  ≤  N := by omega
  have hlowNat : N*(start/N)+d  ≤  start := by omega
  have hhighNat : start+width+d  ≤  N*(start/N)+N := by omega
  let a := Real.pi/(N:ℝ)
  let k := start/N
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp only [a]; field_simp
  have hk : (N*k:ℕ)*a = (k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have h₃ := mul_le_mul_of_nonneg_right (show ((N*k+d:ℕ):ℝ)  ≤  start by exact_mod_cast hlowNat) ha.le
  have h₄ := mul_le_mul_of_nonneg_right (show ((start+width+d:ℕ):ℝ)  ≤  (N*k+N:ℕ) by exact_mod_cast hhighNat) ha.le
  simp only [Nat.cast_add, add_mul, hk, hNa] at h₃ h₄
  change (start:ℝ)*a  ≤  θ at hlo
  change θ  ≤  (start+width:ℕ)*a at hhi
  push_cast at hhi
  have he : Real.pi*((d:ℝ)/N) = d*a := by dsimp only [a]; ring
  have h := sine_margin (x := θ-(k:ℝ)*Real.pi) (t := (d:ℝ)/N) (by positivity)
    (by rw [he]; linarith only [h₃,hlo]) (by rw [he]; linarith only [h₄,hhi])
  have hperiod : |Real.sin θ| = |Real.sin (θ-(k:ℝ)*Real.pi)| := by
    have hx := Real.sin_add_nat_mul_pi (θ-(k:ℝ)*Real.pi) k
    rw [sub_add_cancel] at hx
    rw [hx,abs_mul,abs_pow]; norm_num
  rw [hperiod]
  simpa only [stripSineLower,Rat.cast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_natCast] using h

end EHP.Certificates

namespace EHP.Certificates


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSignedBin (N P Q i start width : ℕ) : ℕ :=
  if (i/P)%2=(start/N)%2 ∧ start%N+width ≤ N then
    1+(2*Q*stripAngleMargin N start width)/N else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSignedUpper {K : Type*} [Field K] (Q bin : ℕ) (B b₀ b₁ X : K) : K :=
  if bin=0 then 2*B*b₁ else -(2*B*b₀*X*((bin-1:ℕ):K)/(Q:K))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem signed_sine_on_strip {N start width : ℕ} (hN : 0<N)
    (cover : start%N+width ≤ N) (t : ℝ)
    (hl : start*(Real.pi/N) ≤ t) (hr : t ≤ (start+width:ℕ)*(Real.pi/N)) :
    Real.sin t=(-1:ℝ)^((start/N)%2)*|Real.sin t| := by
  let k := start/N
  let a := Real.pi/(N:ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hNa : (N:ℝ)*a=Real.pi := by dsimp [a]; field_simp
  have hk : ((N*k:ℕ):ℝ)*a=(k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have rem := Nat.mod_add_div start N
  have hlo : N*k ≤ start := by dsimp only [k]; omega
  have hhi : start+width ≤ N*k+N := by dsimp only [k]; omega
  have l := mul_le_mul_of_nonneg_right (show ((N*k:ℕ):ℝ) ≤ (start:ℝ) by exact_mod_cast hlo) ha
  have r := mul_le_mul_of_nonneg_right
    (show ((start+width:ℕ):ℝ) ≤ ((N*k+N:ℕ):ℝ) by exact_mod_cast hhi) ha
  change (start:ℝ)*a ≤ t at hl
  change t ≤ ((start+width:ℕ):ℝ)*a at hr
  rw [hk] at l
  have rkey : ((N*k+N:ℕ):ℝ)*a=(k:ℝ)*Real.pi+Real.pi := by rw [Nat.cast_add,add_mul,hk,hNa]
  rw [rkey] at r
  have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t-k*Real.pi by linarith only [hl,l])
    (show t-k*Real.pi ≤ Real.pi by linarith only [hr,r])
  have eqn := Real.sin_add_nat_mul_pi (t-(k:ℝ)*Real.pi) k
  rw [sub_add_cancel] at eqn
  have mag : |Real.sin t|=Real.sin (t-k*Real.pi) := by
    rw [eqn,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nonneg]
  rw [mag,eqn,neg_one_pow_eq_pow_mod_two k]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSignedBin_le (N P Q i start width : ℕ) (hN : 0<N) :
    stripSignedBin N P Q i start width  ≤  Q+1 := by
  unfold stripSignedBin
  split_ifs
  · have h := Nat.mod_lt start hN
    have h₁ := min_le_left (start%N) (N-start%N-width)
    have h₂ := min_le_right (start%N) (N-start%N-width)
    have hmin : 2*stripAngleMargin N start width ≤ N := by
      unfold stripAngleMargin; omega
    have num : 2*Q*stripAngleMargin N start width ≤ Q*N := by
      calc _=Q*(2*stripAngleMargin N start width) := by ring
           _ ≤ _ := Nat.mul_le_mul_left Q hmin
    have hb := Nat.div_le_div_right (c:=N) num
    rw [Nat.mul_div_cancel _ hN] at hb
    omega
  · omega


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSignedUpper_sound {N P Q i start width : ℕ} (hN : 0<N) (hP : 0<P) (hQ : 0<Q)
    (t v X B b₀ b b₁ : ℝ)
    (hl : (i:ℝ)*(Real.pi/P) ≤ t) (hr : t ≤ (i+1:ℕ)*(Real.pi/P))
    (vl : (start:ℝ)*(Real.pi/N) ≤ v) (vr : v ≤ (start+width:ℕ)*(Real.pi/N))
    (hX : 0 ≤ X) (hx : X ≤ |Real.sin t|) (hB : 0 ≤ B) (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hb₁ : b ≤ b₁) :
    -(2*Real.sin t*(B*(b*Real.sin v)))  ≤ 
      stripSignedUpper Q (stripSignedBin N P Q i start width) B b₀ b₁ X := by
  have bpos := hb₀.trans hb
  have b₁pos := bpos.trans hb₁
  by_cases ok : (i/P)%2=(start/N)%2 ∧ start%N+width ≤ N
  · let M := stripAngleMargin N start width
    let J := 2*Q*M/N
    have nonnegSin := stripSineLower_le (start:=start) (width:=width) hN le_rfl v vl vr
    have l : 2*((M:ℚ)/N)  ≤  stripSineLower N M := le_max_left ..
    have lr : ((2*((M:ℚ)/N):ℚ):ℝ)  ≤  (stripSineLower N M:ℝ) := Rat.cast_le.mpr l
    push_cast at lr
    have l' : 2*((M:ℝ)/N)  ≤  |Real.sin v| := lr.trans nonnegSin
    have jj : J*N ≤ 2*Q*M := Nat.div_mul_le_self _ _
    have jy : (J:ℝ)/Q  ≤  2*((M:ℝ)/N) := by
      have jj' : (J:ℝ)*N ≤ 2*Q*M := by exact_mod_cast jj
      rw [div_le_iff₀ (by exact_mod_cast hQ : (0:ℝ)<Q)]
      field_simp [show (0:ℝ)<N by exact_mod_cast hN] at jj' ⊢
      linarith only [jj']
    have tphase := signed_sine_on_strip (start:=i) (width:=1) hP (by have := Nat.mod_lt i hP; omega) t hl hr
    have vphase := signed_sine_on_strip hN ok.2 v vl vr
    have product : Real.sin t*Real.sin v=|Real.sin t| * |Real.sin v| := by
      conv_lhs => rw [tphase,vphase,ok.1]
      calc _=((-1:ℝ)^((start/N)%2))^2*(|Real.sin t| * |Real.sin v|) := by ring
           _=_ := by rw [pow_right_comm]; norm_num
    have ordered : 2*B*b₀*X*((J:ℝ)/Q)  ≤  2*B*b*(|Real.sin t| * |Real.sin v|) := by
      rw [←mul_assoc]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*B)) hx hX
        (mul_nonneg (by positivity) bpos)) (jy.trans l') (by positivity) (by positivity)
    simp only [stripSignedBin,if_pos ok,stripSignedUpper,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,false_and,if_false,Nat.add_sub_cancel_left] 
    change -(2*Real.sin t*(B*(b*Real.sin v)))  ≤  -(2*B*b₀*X*(J:ℝ)/Q)
    calc _ = -(2*B*b*(Real.sin t*Real.sin v)) := by ring
         _  ≤  _ := by rw [product,mul_div_assoc]; linarith only [ordered]
  · simp only [stripSignedBin,if_neg ok,stripSignedUpper,if_pos rfl]
    have absprod : |2*Real.sin t*(B*(b*Real.sin v))|  ≤  2*B*b₁ := by
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hB,abs_of_nonneg bpos,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have ht : |Real.sin t| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩
      have hv : |Real.sin v| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin v,Real.sin_le_one v⟩
      calc _  ≤  2*1*(B*(b₁*1)) := by gcongr
           _ = _ := by ring
    exact (neg_le_abs _).trans absprod

end EHP.Certificates


noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem normalized_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    let P : ℝ[X] := ∏ i ∈ s, (1 - C (r i) * X)
    P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = ∑ i ∈ s, r i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [prod_insert hi, sum_insert hi]
    let P : ℝ[X] := ∏ j ∈ s, (1 - C (r j) * X)
    change P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = _ at ih
    change ((1 - C (r i) * X) * P).coeff 0 = 1 ∧
      ((1 - C (r i) * X) * P).coeff 1 ^ 2 - 2 * ((1 - C (r i) * X) * P).coeff 2 = _
    simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
      coeff_X_mul, ih.1, mul_zero, sub_zero, mul_one, true_and]
    linarith only [ih.2]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem scaled_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (q : ℝ[X]) (a : ℝ) (he : q = C a * ∏ i ∈ s, (1 - C (r i) * X)) :
    q.coeff 1 ^ 2 - 2 * a * q.coeff 2 = a ^ 2 * ∑ i ∈ s, r i ^ 2 := by
  have h := (normalized_product_moment s r).2
  rw [he, coeff_C_mul, coeff_C_mul, ← h]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem reverse_linear_product {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (X - C (r i))).reverse = ∏ i ∈ s, (1 - C (r i) * X) := by
  classical
  have h1 : (1 : ℝ[X]).reverse = 1 := by simpa only [C_1] using reverse_C (1 : ℝ)
  have hX : (X : ℝ[X]).reverse = 1 := by
    simpa only [one_mul] using ((reverse_mul_X (1 : ℝ[X])).trans h1)
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using h1
  | @insert i s hi ih =>
    simp only [prod_insert hi, reverse_mul_of_domain, ih]
    congr 1
    rw [sub_eq_add_neg, ← map_neg, reverse_add_C, hX, natDegree_X, pow_one, map_neg, neg_mul]
    rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem enumerate_split_real_roots (q : ℝ[X]) (hs : q.Splits) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots := by
  classical
  let L := q.roots.toList
  have hl : L.length = q.natDegree := by simp only [L, Multiset.length_toList, hs.natDegree_eq_card_roots]
  let r (i : Fin q.natDegree) := L.get (Fin.cast hl.symm i)
  have hlist : List.ofFn r = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [r, List.get_eq_getElem]
  have hr : (List.ofFn r : Multiset ℝ) = q.roots := by rw [hlist]; exact Multiset.coe_toList _
  exact ⟨r,hr⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem split_real_root_factorization (q : ℝ[X]) (hs : q.Splits) (r : Fin q.natDegree → ℝ)
    (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q = C q.leadingCoeff * ∏ i, (X - C (r i)) := by
  have hfac := hs.eq_prod_roots
  rw [← hr] at hfac
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply] at hfac
  exact hfac

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem split_forward_sum_numerator (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree)
    (r : Fin q.natDegree → ℝ) (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q.coeff (q.natDegree-1)^2 - 2*q.leadingCoeff*q.coeff (q.natDegree-2) =
      q.leadingCoeff^2 * ∑ i, r i^2 := by
  have hfac := split_real_root_factorization q hs r hr
  have hrq : q.reverse = C q.leadingCoeff * ∏ i, (1 - C (r i) * X) := by
    calc q.reverse = _ := congrArg Polynomial.reverse hfac
         _ = _ := by rw [reverse_mul_of_domain, reverse_C, reverse_linear_product]
  have h := scaled_product_moment univ r q.reverse q.leadingCoeff hrq
  rw [coeff_reverse, revAt_le (by omega : 1  ≤  q.natDegree),
    coeff_reverse, revAt_le hm] at h
  exact h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_centered_sum_nonneg (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree) :
    q.coeff (q.natDegree-1)^2  ≤  (q.natDegree:ℝ)*
      (q.coeff (q.natDegree-1)^2-2*q.leadingCoeff*q.coeff (q.natDegree-2)) := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have h₁ := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by omega),←hr] at h₁
  simp only [Multiset.sum_coe,List.sum_ofFn] at h₁
  rw [split_forward_sum_numerator q hs hm r hr,h₁]
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin q.natDegree => (1:ℝ)) r
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  calc
    _ = q.leadingCoeff^2 * (∑ i, r i)^2 := by ring
    _  ≤  q.leadingCoeff^2 * ((q.natDegree:ℝ) * ∑ i, r i^2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_root_moments (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree)
    (hzero : q.coeff 0  ≠  0) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots ∧
      (∀ i, r i  ≠  0) ∧ q.coeff 0 = q.leadingCoeff * ∏ i, -r i ∧
      (∑ i, r i ^ 2) =
        (q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
          2 * q.coeff (q.natDegree - 2) / q.leadingCoeff ∧
      (∑ i, (r i)⁻¹ ^ 2) = (q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0 := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have hnz (i) : r i  ≠  0 := by
    intro h
    apply hzero
    have hmroot : r i ∈ q.roots := by
      rw [← hr]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa only [IsRoot, coeff_zero_eq_eval_zero, h] using isRoot_of_mem_roots hmroot
  have hfac := split_real_root_factorization q hs r hr
  have hconst := hs.eval_eq_prod_roots 0
  rw [← hr, ← coeff_zero_eq_eval_zero] at hconst
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply, zero_sub] at hconst
  refine ⟨r, hr, hnz, hconst, ?_, ?_⟩
  · have h := split_forward_sum_numerator q hs hm r hr
    have hlc : q.leadingCoeff  ≠  0 := leadingCoeff_ne_zero.mpr (fun hq => hzero (by simp [hq]))
    field_simp [hlc]
    linarith only [h]
  · have factor (i) : (X - C (r i) : ℝ[X]) = C (-r i) * (1 - C (r i)⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hnz i)]
      simp [sub_eq_add_neg, add_comm]
    have hq : q = C (q.coeff 0) * ∏ i, (1 - C (r i)⁻¹ * X) := by
      calc q = _ := hfac
           _ = _ := by simp_rw [factor]; rw [prod_mul_distrib, ← map_prod, hconst, map_mul, mul_assoc]
    have h := scaled_product_moment univ (fun i => (r i)⁻¹) q (q.coeff 0) hq
    calc
      _ = (q.coeff 1^2 - 2*q.coeff 0*q.coeff 2) / q.coeff 0^2 :=
        (eq_div_iff (pow_ne_zero _ hzero)).mpr (by linarith only [h])
      _ = _ := by field_simp [hzero]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_reciprocal_moment_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ) ^ 2  ≤ 
      ((q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
        2 * q.coeff (q.natDegree - 2) / q.leadingCoeff) *
      ((q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0) := by
  obtain ⟨r, _, hnz, _, h₂, hneg⟩ := split_real_root_moments q hs hm hzero
  rw [← h₂, ← hneg]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ r (fun i => (r i)⁻¹)
  simpa only [mul_inv_cancel₀ (hnz _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem real_root_count_add_two_le_of_not_splits (q : ℝ[X]) (hs : ¬q.Splits) :
    q.roots.toFinset.card + 2  ≤  q.natDegree := by
  classical
  obtain ⟨g, he, hd, _⟩ := q.exists_prod_multiset_X_sub_C_mul
  have hg : 2  ≤  g.natDegree := by
    by_contra! hh
    apply hs
    rw [← he]
    apply Splits.mul _ (Splits.of_natDegree_le_one (by omega))
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have := Multiset.toFinset_card_le q.roots
  omega

end EHP

noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem inverse_moment_upper (q : ℝ[X]) {D A B : ℝ} (hD : 0 < D)
    (hd : D  ≤  |q.coeff 0|) (ha : |q.coeff 1|  ≤  A) (hb : 2 * |q.coeff 2|  ≤  B) :
    (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0  ≤  (A/D)^2 + B/D := by
  have hzero := hD.trans_le hd
  have h1 : |q.coeff 1 / q.coeff 0|  ≤  A/D := by
    rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans ha) ha hD hd
  have h2 : -(2 * q.coeff 2 / q.coeff 0)  ≤  B/D := by
    apply (neg_le_abs _).trans
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
    exact div_le_div₀ ((mul_nonneg (by norm_num) (abs_nonneg _)).trans hb) hb hD hd
  have hp := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hp
  linarith only [hp, h2]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_reciprocal_moment_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    (D A B T : ℝ) (hD : 0 < D) (hd : D  ≤  |q.coeff 0|)
    (ha : |q.coeff 1|  ≤  A) (hb : 2 * |q.coeff 2|  ≤  B) (hT : 0  ≤  T)
    (htop : (q.coeff (q.natDegree-1) / q.leadingCoeff)^2 -
      2 * q.coeff (q.natDegree-2) / q.leadingCoeff  ≤  T)
    (htest : T * (A^2 + D*B) < (q.natDegree : ℝ)^2 * D^2) : ¬q.Splits := by
  intro hs
  have hzero := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r, _, _, _, _, he⟩ := split_real_root_moments q hs hm hzero
  have hnn : 0  ≤  (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0 := by
    rw [← he]
    positivity
  have h := (split_real_reciprocal_moment_bound q hs hm hzero).trans
    (mul_le_mul htop (inverse_moment_upper q hD hd ha hb) hnn hT)
  have heq : T * ((A/D)^2 + B/D) = T * (A^2 + D*B) / D^2 := by
    field_simp
  rw [heq] at h
  exact (not_lt_of_ge ((le_div_iff₀ (sq_pos_of_pos hD)).mp h)) htest


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_reciprocal_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ)^q.natDegree * (q.leadingCoeff / q.coeff 0)^2  ≤ 
      ((q.coeff 1 / q.coeff 0)^2 - 2*q.coeff 2 / q.coeff 0)^q.natDegree := by
  classical
  obtain ⟨r, _, hnz, hconst, _, hsecond⟩ := split_real_root_moments q hs hm hzero
  have hdeg : 0 < q.natDegree := by omega
  have hdeg' : (0:ℝ) < q.natDegree := by exact_mod_cast hdeg
  have hp : ∏ i, (r i)⁻¹ ^ 2 = (q.leadingCoeff / q.coeff 0)^2 := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hzero)).mpr
    calc (∏ i, (r i)⁻¹ ^ 2) * q.coeff 0^2 =
        q.leadingCoeff^2 * ((∏ i, (r i)⁻¹ ^ 2) * ∏ i, (-r i)^2) := by
          simp only [hconst, mul_pow, prod_pow]
          ring
      _ = _ := by
        rw [← prod_mul_distrib]
        simp only [neg_sq, ←mul_pow, inv_mul_cancel₀ (hnz _), one_pow, prod_const_one, mul_one]
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => (r i)⁻¹ ^ 2) (fun _ _ => zero_le_one) (by simpa using hdeg')
    (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) h q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hdeg.ne',
    div_pow] at hpow
  rw [← hp, ← hsecond, mul_comm]
  exact (le_div_iff₀ (pow_pos hdeg' _)).mp hpow

end EHP

noncomputable section

open Polynomial

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_reciprocal_product_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    {X D A B : ℝ} (hX : 0  ≤  X) (hl : X  ≤  |q.leadingCoeff|) (hD : 0 < D)
    (hd : D  ≤  |q.coeff 0|) (ha : |q.coeff 1|  ≤  A) (hb : 2*|q.coeff 2|  ≤  B)
    (htest : (A^2/D+B)^q.natDegree <
      (q.natDegree : ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)) :
    ¬ q.Splits := by
  intro hs
  let s := |q.coeff 0|
  let v := (q.coeff 1/q.coeff 0)^2 - 2*q.coeff 2/q.coeff 0
  have hpos : 0 < s := hD.trans_le hd
  have hz := abs_pos.mp hpos
  have hprod := split_real_reciprocal_product_bound q hs hm hz
  change _  ≤  v^q.natDegree at hprod
  obtain ⟨r, _, _, _, _, hv⟩ := split_real_root_moments q hs hm hz
  have hnn : 0  ≤  v := by dsimp [v]; rw [←hv]; positivity
  have hsquare : (q.coeff 0)^2 = s^2 := (sq_abs _).symm
  have hratio : (q.leadingCoeff/q.coeff 0)^2 * s^2 = |q.leadingCoeff|^2 := by
    rw [div_pow, ←hsquare, sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  have hmain : (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2)
         ≤  (s*v)^q.natDegree := by
    calc
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) *
          (s^(q.natDegree-2)*s^2) := by rw [←hratio]; ring
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) * s^q.natDegree := by
        rw [←pow_add, Nat.sub_add_cancel hm]
      _  ≤  _ := by rw [mul_pow, mul_comm (s^q.natDegree)]; gcongr
  have h1 : s*(q.coeff 1/q.coeff 0)^2 = |q.coeff 1|^2/s := by
    rw [div_pow, hsquare, sq_abs]
    field_simp [hpos.ne'] <;> simp only [s, sq_abs] <;> ring
  have h2 : s* (-(2*q.coeff 2/q.coeff 0))  ≤  2*|q.coeff 2| := by
    calc
      _  ≤  s*|2*q.coeff 2/q.coeff 0| := mul_le_mul_of_nonneg_left (neg_le_abs _) hpos.le
      _ = _ := by rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
                  change s * (2*|q.coeff 2|/s) = _; field_simp
  have hbound : s*v  ≤  A^2/D+B := by
    dsimp only [v]
    rw [sub_eq_add_neg, mul_add, h1]
    exact add_le_add (div_le_div₀ (sq_nonneg A)
      (pow_le_pow_left₀ (abs_nonneg _) ha 2) hD hd) (h2.trans hb)
  have hex := pow_le_pow_left₀ (mul_nonneg hpos.le hnn) hbound q.natDegree
  have hlower : (q.natDegree:ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)  ≤ 
      (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2) := by
    gcongr
  exact (not_lt_of_ge (hlower.trans (hmain.trans hex))) htest

end EHP

noncomputable section
open Polynomial Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_forward_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ)^q.natDegree * (q.coeff 0 / q.leadingCoeff)^2  ≤ 
      ((q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
        2*q.coeff (q.natDegree-2)/q.leadingCoeff)^q.natDegree := by
  classical
  obtain ⟨r, _, _, hconst, hsums, _⟩ := split_real_root_moments q hs hm hzero
  have hm' : 0 < q.natDegree := by omega
  have hlc : q.leadingCoeff  ≠  0 := leadingCoeff_ne_zero.mpr (fun e => hzero (by simp [e]))
  have hp : (∏ i, r i ^ 2) = (q.coeff 0 / q.leadingCoeff)^2 := by
    rw [hconst, mul_div_cancel_left₀ _ hlc, ← prod_pow]
    simp only [neg_sq]
  have hg := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => r i ^ 2) (fun _ _ => zero_le_one)
    (by simpa using (show (0:ℝ)<q.natDegree by exact_mod_cast hm')) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hg
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) hg q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hm'.ne',
    div_pow,hp,hsums] at hpow
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos (by exact_mod_cast hm' : (0:ℝ)<q.natDegree) _)).mp hpow


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_forward_product_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    {X D T : ℝ} (hX : 0<X) (hx : X ≤ |q.leadingCoeff|) (hD : 0<D)
    (hd : D ≤ |q.coeff 0|)
    (htop : |q.leadingCoeff| * ((q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
      2*q.coeff (q.natDegree-2)/q.leadingCoeff)  ≤  T)
    (htest : T^q.natDegree < (q.natDegree:ℝ)^q.natDegree * X^(q.natDegree-2) * D^2) :
    ¬q.Splits := by
  intro hs
  let a := |q.leadingCoeff|
  let v := (q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
    2*q.coeff (q.natDegree-2)/q.leadingCoeff
  have ha : 0<a := hX.trans_le hx
  have hz := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r,_,_,_,hr,_⟩ := split_real_root_moments q hs hm hz
  have hv : 0 ≤ v := by dsimp only [v]; rw [←hr]; positivity
  have he := split_real_forward_product_bound q hs hm hz
  change _  ≤  v^q.natDegree at he
  have hqa : q.leadingCoeff^2=a^2 := (sq_abs _).symm
  have hpow : a^(q.natDegree-2)*a^2=a^q.natDegree := by rw [←pow_add,Nat.sub_add_cancel hm]
  have hcancel : (q.coeff 0/q.leadingCoeff)^2 * a^2 = |q.coeff 0|^2 := by
    rw [div_pow,hqa,div_mul_cancel₀ _ (pow_ne_zero _ ha.ne'),sq_abs]
  have hid : ((q.natDegree:ℝ)^q.natDegree*(q.coeff 0/q.leadingCoeff)^2) * a^q.natDegree =
      (q.natDegree:ℝ)^q.natDegree * a^(q.natDegree-2) * |q.coeff 0|^2 := by
    rw [←hpow,←hcancel]
    ring
  have hscl := mul_le_mul_of_nonneg_right he (pow_nonneg ha.le q.natDegree)
  rw [hid,←mul_pow,mul_comm v a] at hscl
  have hb := hscl.trans (pow_le_pow_left₀ (mul_nonneg ha.le hv) htop _)
  have hlow : (q.natDegree:ℝ)^q.natDegree*X^(q.natDegree-2)*D^2  ≤ 
      (q.natDegree:ℝ)^q.natDegree*a^(q.natDegree-2)*|q.coeff 0|^2 := by gcongr
  exact (not_lt_of_ge (hlow.trans hb)) htest

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_top (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (h : ℝ) :
    let q := realHasseSlice p d u h
    let E := u^(m+d)
    let G := rotatedHasseSlice p d u
    q.coeff m=E.im ∧ q.coeff (m-1)=(m:ℝ)*h*E.re ∧
      q.coeff (m-2)=(G.coeff (m-2)).im-((m:ℝ)*((m:ℝ)-1)/2)*h^2*E.im := by
  dsimp only
  let G := rotatedHasseSlice p d u
  have hmd : 1 ≤ m := by omega
  have hmₙ : p.coeff (m+d)=1 := hd ▸ hp.coeff_natDegree
  have hc₁ : p.coeff (m-1+d)=0 := by
    rw [show m-1+d=p.natDegree-1 by omega]
    exact hc
  have htop : G.coeff m=u^(m+d) := by
    dsimp only [G]
    rw [rotatedHasseSlice_coeff,hd,hmₙ,div_self (by exact_mod_cast (Nat.choose_pos (by omega : d ≤ m+d)).ne')]
    simp
  have hzero : G.coeff (m-1)=0 := by
    dsimp only [G]
    rw [rotatedHasseSlice_coeff,hc₁]
    ring
  have top := realHasseSlice_coeff_sum p d u h m 0 (by omega)
  have sub := realHasseSlice_coeff_sum p d u h (m-1) 1 (by omega)
  have third := realHasseSlice_coeff_sum p d u h (m-2) 2 (by omega)
  change (realHasseSlice p d u h).coeff _ =
    (∑ l ∈ range _, (((l+_).choose _ : ℂ)*G.coeff (l+_))*((h:ℂ)*I)^l).im at top sub third
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_self,Nat.cast_one,
    one_mul,pow_zero,mul_one,htop] at top
  have e₁ : 1+(m-1)=m := by omega
  have e₂ : 1+(m-2)=m-1 := by omega
  have e₃ : 2+(m-2)=m := by omega
  have ch₁ : m.choose (m-1)=m := by rw [Nat.choose_symm hmd]; simp
  have ch₂ : (m.choose (m-2):ℂ)=(m:ℂ)*((m:ℂ)-1)/2 := by
    rw [Nat.choose_symm hm,Nat.cast_choose_two]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.choose_self,
    Nat.cast_one,one_mul,mul_one,e₁,e₂,e₃,ch₁,ch₂,htop,hzero,mul_zero,zero_mul,
    add_zero,zero_add] at sub third
  refine ⟨top, ?_, ?_⟩
  · rw [sub]
    simp [Complex.mul_im,Complex.mul_re]
    ring
  · rw [third]
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow]
    simp [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.div_ofNat_im,Complex.div_ofNat_re]
    simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,G]
    ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_natDegree_of_im_ne_zero (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (h : ℝ)
    (ha : (u^(m+d)).im ≠ 0) : (realHasseSlice p d u h).natDegree=m := by
  have ht := (realHasseSlice_top p hp hm hd hc u h).1
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero (ht ▸ ha))
  intro j hj
  rw [realHasseSlice_coeff_sum p d u h j 0 (by omega)]
  simp only [zero_add,sum_range_one,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,
    rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d),mul_zero,
    zero_mul,Complex.zero_im]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_moment (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ) :
    let q := realHasseSlice p d u h
    let a := (u^(m+d)).im
    q.coeff (m-1)^2-2*a*q.coeff (m-2) =
      (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*((rotatedHasseSlice p d u).coeff (m-2)).im := by
  obtain ⟨_,hb,he⟩ := realHasseSlice_top p hp hm hd hc u h
  dsimp only at hb he ⊢
  have hunit := Complex.sq_norm_sub_sq_im (u^(m+d))
  rw [norm_pow,hu,one_pow,one_pow] at hunit
  rw [hb,he,mul_pow,mul_pow,←hunit]
  ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_centered_moment_nonneg_of_hasse_splits (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ)
    (ha : (u^(m+d)).im ≠ 0) (hs : (realHasseSlice p d u h).Splits) :
    0 ≤ (m:ℝ)*((m:ℝ)-1)*h^2-2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im := by
  obtain ⟨ha',hb,_⟩ := realHasseSlice_top p hp hm hd hc u h
  have moment := realHasseSlice_moment p hp hm hd hc u hu h
  have deg := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have hv := split_real_centered_sum_nonneg _ hs (by omega)
  dsimp only at ha' hb moment
  rw [deg,leadingCoeff,deg,ha',moment,hb] at hv
  have unit := Complex.sq_norm_sub_sq_im (u^(m+d))
  rw [norm_pow,hu,one_pow,one_pow] at unit
  rw [mul_pow,mul_pow,←unit] at hv
  have hp₀ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  apply (mul_nonneg_iff_of_pos_left hp₀).mp
  linarith only [hv]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_signed_product (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (h X D T : ℝ) (hx : 0<X) (hXa : X ≤ |(u^(m+d)).im|) (hD : 0<D)
    (hDq : D ≤ |(realHasseSlice p d u h).coeff 0|)
    (hT : (m:ℝ)*h^2*((m:ℝ)-(u^(m+d)).im^2)-2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im  ≤  T)
    (test : T^m < (m:ℝ)^m * X^(2*m-2) * D^2) : ¬(realHasseSlice p d u h).Splits := by
  intro hs
  let q := realHasseSlice p d u h
  let a := (u^(m+d)).im
  have ha : a ≠ 0 := abs_pos.mp (hx.trans_le hXa)
  have deg : q.natDegree=m := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have top : q.leadingCoeff=a := (show q.leadingCoeff=q.coeff m by rw [leadingCoeff,deg]).trans
    (realHasseSlice_top p hp hm hd hc u h).1
  let V := (q.coeff (m-1)/a)^2 - 2*q.coeff (m-2)/a
  have hV : 0 ≤ V := by
    obtain ⟨r,_,_,_,hsum,_⟩ := split_real_root_moments q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
    have hpos : 0 ≤ (q.coeff (q.natDegree-1)/q.leadingCoeff)^2-
        2*q.coeff (q.natDegree-2)/q.leadingCoeff := hsum ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simpa only [deg,top,V] using hpos
  have hVT : a^2*V ≤ T := by
    calc a^2*V = q.coeff (m-1)^2-2*a*q.coeff (m-2) := by dsimp [V]; field_simp [ha]
         _  ≤  T := (realHasseSlice_moment p hp hm hd hc u hu h).le.trans hT
  have hprod := split_real_forward_product_bound q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
  rw [deg,top] at hprod
  change (m:ℝ)^m*(q.coeff 0/a)^2  ≤  V^m at hprod
  have hscaled := mul_le_mul_of_nonneg_left hprod (pow_nonneg (sq_nonneg a) m)
  have hexp : 2*m=2*m-2+2 := by omega
  have heq : (a^2)^m*((m:ℝ)^m*(q.coeff 0/a)^2) =
      (m:ℝ)^m * |a|^(2*m-2) * |q.coeff 0|^2 := by
    rw [←pow_mul,←pow_abs_two_mul (n:=m) a]
    conv_lhs => rw [hexp,pow_add]
    rw [sq_abs,sq_abs,div_pow]
    field_simp [ha]
  have hlow : (m:ℝ)^m*X^(2*m-2)*D^2  ≤  (m:ℝ)^m*|a|^(2*m-2)*|q.coeff 0|^2 := by gcongr
  rw [heq,←mul_pow] at hscaled
  exact (not_lt_of_ge (hlow.trans (hscaled.trans (pow_le_pow_left₀
    (mul_nonneg (sq_nonneg a) hV) hVT m)))) test

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def evenSliceTail {K : Type*} [CommSemiring K] (m : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ i ∈ range m, if Even (i+1) then B (i+1)*H^(i+1) else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem even_average (m : ℕ) (a : ℕ → ℂ) (t : ℂ) :
    ((∑ j ∈ range (m+1), a j*t^j)+(∑ j ∈ range (m+1), a j*(-t)^j))/2-a 0 =
      ∑ j ∈ range m, if Even (j+1) then a (j+1)*t^(j+1) else 0 := by
  have split : (∑ j ∈ range m, if Even (j+1) then a (j+1)*t^(j+1) else 0) =
      ((∑ j ∈ range m, a (j+1)*t^(j+1))+(∑ j ∈ range m, a (j+1)*(-t)^(j+1)))/2 := by
    rw [←sum_add_distrib,Finset.sum_div]
    apply sum_congr rfl
    intro j _
    by_cases h : Even (j+1)
    · rw [if_pos h,h.neg_pow]
      ring
    · rw [if_neg h,(Nat.not_even_iff_odd.mp h).neg_pow]
      ring
  rw [split,sum_range_succ',sum_range_succ' (f:=fun j => a j*(-t)^j)]
  simp only [pow_zero,mul_one]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem realHasseSlice_constant_sum (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d)
    (u : ℂ) (h : ℝ) :
    (realHasseSlice p d u h).coeff 0 =
      (∑ j ∈ range (m+1), (rotatedHasseSlice p d u).coeff j*((h:ℂ)*I)^j).im := by
  simpa only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] using
    realHasseSlice_coeff_sum p d u h 0 m (by omega)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_constant_im (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    ((rotatedHasseSlice p d u).coeff 0).im = (p.coeff d*u^d).im/(p.natDegree.choose d:ℝ) := by
  rw [rotatedHasseSlice_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_div,mul_assoc,
    ←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_eval_tail_bound (P : ℂ[X]) (k j : ℕ) (hp : P.natDegree < k) (hj : j < k)
    (H : ℝ) (w : ℂ) (hw : ‖w‖ ≤ H) (B : ℕ → ℝ)
    (hB : ∀ t, j < t → t < k → ‖P.coeff t‖ ≤ B t) :
    ‖(hasseDeriv j P).eval w-P.coeff j‖  ≤ 
      ∑ l∈range (k-1-j), ((l+1+j).choose j:ℝ)*B (l+1+j)*H^(l+1) := by
  let b := k-1-j
  have hn : (hasseDeriv j P).natDegree  <  b+1 :=
    (natDegree_hasseDeriv_le P j).trans_lt (by dsimp [b]; omega)
  rw [Polynomial.eval_eq_sum_range' hn w,sum_range_succ']
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,
    mul_one,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  have ht := hB (l+1+j) (by omega) (by have := mem_range.mp hl; dsimp [b] at this; omega)
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have hpos := (norm_nonneg _).trans ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _) (by positivity)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_constant_lower (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d) (u : ℂ)
    (h H : ℝ) (hh : |h| ≤ H) (B : ℕ → ℝ)
    (hB : ∀ j, 0<j → j ≤ m → ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j) :
    |(p.coeff d*u^d).im| / (p.natDegree.choose d:ℝ) -
      (∑ j ∈ range m, B (j+1)*H^(j+1))  ≤  |(realHasseSlice p d u h).coeff 0| := by
  let G := rotatedHasseSlice p d u
  let t : ℂ := (h:ℂ)*I
  have ht : ‖t‖ ≤ H := by simpa [t] using hh
  have hbound := hasse_eval_tail_bound G (m+1) 0 (by
    have e := natDegree_hasseDeriv_le (p.comp (C u*X)) d
    apply lt_of_le_of_lt (natDegree_C_mul_le ..)
    apply lt_of_le_of_lt e
    have hrot : (p.comp (C u*X)).natDegree  ≤  p.natDegree := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [comp_C_mul_X_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
    omega) (by omega) H t ht B (fun j hj hj' => hB j hj (by omega))
  simp only [hasseDeriv_zero,LinearMap.id_apply,Nat.add_one_sub_one,Nat.sub_zero,
    Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at hbound
  have hn := (abs_im_le_norm _).trans hbound
  rw [Complex.sub_im] at hn
  have hs : (realHasseSlice p d u h).coeff 0=(G.eval t).im := by
    rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff_zero]
  have hg := rotatedHasseSlice_constant_im p d u
  change (G.coeff 0).im=_ at hg
  have hgabs := congrArg abs hg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ p.natDegree.choose d)] at hgabs
  rw [hs,←hgabs]
  have hab := abs_sub_abs_le_abs_sub (G.coeff 0).im (G.eval t).im
  rw [abs_sub_comm] at hab
  linarith only [hab,hn]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_opposite_constant_lower (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d)
    (u : ℂ) (h H : ℝ) (hh : |h| ≤ H) (B : ℕ → ℝ)
    (hB : ∀ j, 0<j → j ≤ m → ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j) :
    |(p.coeff d*u^d).im|/(p.natDegree.choose d:ℝ)-evenSliceTail m B H  ≤ 
      max |(realHasseSlice p d u h).coeff 0| |(realHasseSlice p d u (-h)).coeff 0| := by
  let G := rotatedHasseSlice p d u
  let t : ℂ := (h:ℂ)*I
  let A := ∑ j ∈ range (m+1), G.coeff j*t^j
  let B' := ∑ j ∈ range (m+1), G.coeff j*(-t)^j
  have ha : (realHasseSlice p d u h).coeff 0=A.im := realHasseSlice_constant_sum p d m hd u h
  have hb : (realHasseSlice p d u (-h)).coeff 0=B'.im := by
    simpa only [B',t,G,Complex.ofReal_neg,neg_mul] using realHasseSlice_constant_sum p d m hd u (-h)
  have ht : ‖t‖ ≤ H := by simpa [t] using hh
  have bound : ‖(A+B')/2-G.coeff 0‖  ≤  evenSliceTail m B H := by
    rw [show (A+B')/2-G.coeff 0=_ from even_average m G.coeff t]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro j hj
    by_cases he : Even (j+1)
    · simp only [if_pos he,norm_mul,norm_pow]
      apply mul_le_mul (hB _ (by omega) (by have := mem_range.mp hj; omega))
        (pow_le_pow_left₀ (norm_nonneg t) ht _)
        (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hB _ (by omega) (by have := mem_range.mp hj; omega)))
    · simp [he]
  have hdiff := (abs_im_le_norm _).trans bound
  rw [Complex.sub_im,Complex.div_ofNat_im,Complex.add_im] at hdiff
  have hsum : |(A.im+B'.im)/2|  ≤  max |A.im| |B'.im| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    linarith only [abs_add_le A.im B'.im,le_max_left |A.im| |B'.im|,le_max_right |A.im| |B'.im|]
  have he := abs_sub_abs_le_abs_sub (G.coeff 0).im ((A.im+B'.im)/2)
  rw [abs_sub_comm] at he
  have hg := rotatedHasseSlice_constant_im p d u
  change (G.coeff 0).im=_ at hg
  have hgabs := congrArg abs hg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ p.natDegree.choose d)] at hgabs
  rw [ha,hb,←hgabs]
  linarith only [hdiff,hsum,he]

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseHeightCoefficient {K : Type*} [CommSemiring K] (m j : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ l ∈ range (m-j+1), ((l+j).choose j:K)*B (l+j)*H^l

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_abs_coeff_le (p : ℂ[X]) {d m j : ℕ} (hd : p.natDegree=m+d)
    (hj : 1 ≤ j) (hm : j ≤ m) (u : ℂ) {h H : ℝ} (hh : |h| ≤ H) (B : ℕ→ℝ)
    (hB : ∀ k, 0<k → k ≤ m → ‖(rotatedHasseSlice p d u).coeff k‖ ≤ B k) :
    |(realHasseSlice p d u h).coeff j|  ≤  hasseHeightCoefficient m j B H := by
  rw [realHasseSlice_coeff_sum p d u h j (m-j) (by omega)]
  refine (abs_im_le_norm _).trans ((norm_sum_le ..).trans (sum_le_sum ?_))
  intro l hl
  have hk : l+j ≤ m := by have := mem_range.mp hl; omega
  simp only [norm_mul,norm_natCast,norm_pow,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _ (by omega) hk) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (abs_nonneg h) hh l) (pow_nonneg (abs_nonneg _) _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB _ (by omega) hk)))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def signedHasseStripTest {K : Type*} [Field K] [LinearOrder K] (m : ℕ)
    (H X A D W Z : K) : Prop :=
  let T := (m:K)*H^2*((m:K)-X^2)+A
  0<X ∧ ((m:K)*((m:K)-1)*H^2+A<0 ∨ (0<D ∧
    ((W^2/D+Z)^m<(m:K)^m*X^2*D^(m-2) ∨
     T^m<(m:K)^m*X^(2*m-2)*D^2 ∨
     (T/X^2)*(W^2+D*Z)<(m:K)^2*D^2)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signedHasseStripTest_cast (m : ℕ) (H X A D W Z : ℚ)
    (ht : signedHasseStripTest m H X A D W Z) :
    signedHasseStripTest m (H:ℝ) X A D W Z := by
  unfold signedHasseStripTest at ht ⊢
  dsimp only at ht ⊢
  exact_mod_cast ht


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_strip_test (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    {h H X A D W Z : ℝ} (hh : |h| ≤ H) (hX : X ≤ |(u^(m+d)).im|)
    (hA : -(2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤  A)
    (hDq : D ≤ |(realHasseSlice p d u h).coeff 0|)
    (hW : |(realHasseSlice p d u h).coeff 1| ≤ W)
    (hZ : 2*|(realHasseSlice p d u h).coeff 2| ≤ Z)
    (test : signedHasseStripTest m H X A D W Z) : ¬(realHasseSlice p d u h).Splits := by
  let a := (u^(m+d)).im
  let b := ((rotatedHasseSlice p d u).coeff (m-2)).im
  let q := realHasseSlice p d u h
  let T := (m:ℝ)*H^2*((m:ℝ)-X^2)+A
  obtain ⟨hx,criteria⟩ := test
  change (m:ℝ)*((m:ℝ)-1)*H^2+A<0 ∨ 0<D ∧
    ((W^2/D+Z)^m<(m:ℝ)^m*X^2*D^(m-2) ∨ T^m<(m:ℝ)^m*X^(2*m-2)*D^2 ∨
     T/X^2*(W^2+D*Z)<(m:ℝ)^2*D^2) at criteria
  have hapos : 0 < |a| := hx.trans_le hX
  have ha := abs_pos.mp hapos
  have hh₂ : h^2 ≤ H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hA' : -(2*a*b) ≤ A := hA
  rcases criteria with center|⟨hD,tests⟩
  · intro hs
    have v := signed_centered_moment_nonneg_of_hasse_splits p hp hm hd hc u hu h ha hs
    change 0 ≤ (m:ℝ)*((m:ℝ)-1)*h^2-2*a*b at v
    have hh' := mul_le_mul_of_nonneg_left hh₂ (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hm₁))
    linarith only [v,hA',hh',center]
  have deg : q.natDegree=m := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have top : q.leadingCoeff=a := (show q.leadingCoeff=q.coeff m by rw [leadingCoeff,deg]).trans
    (realHasseSlice_top p hp hm hd hc u h).1
  have xa : X^2 ≤ a^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hx.le hX 2
  have aunit : |a| ≤ 1 := (abs_im_le_norm _).trans (by rw [norm_pow,hu,one_pow])
  have a₂ : a^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg a) aunit 2
  have prod := mul_le_mul (mul_le_mul_of_nonneg_left hh₂ (Nat.cast_nonneg m))
    (sub_le_sub_left xa (m:ℝ)) (sub_nonneg.mpr (a₂.trans hm₁))
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg H))
  have hT : (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*b  ≤  T := by
    dsimp only [T]; linarith only [prod,hA']
  rcases tests with hr|hf|hM
  · apply not_splits_of_reciprocal_product_test q (by omega) hx.le (top ▸ hX) hD hDq hW hZ
    simpa only [deg] using hr
  · exact nonsplit_hasse_of_signed_product p hp hm hd hc u hu h X D T hx hX hD hDq hT hf
  · intro hs
    let V := (q.coeff (m-1)/a)^2-2*q.coeff (m-2)/a
    obtain ⟨r,_,_,_,hv,_⟩ := split_real_root_moments q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
    have vnonneg : 0 ≤ V := by
      have hn : 0  ≤  (q.coeff (q.natDegree-1)/q.leadingCoeff)^2-
          2*q.coeff (q.natDegree-2)/q.leadingCoeff := hv ▸ sum_nonneg (fun _ _ => sq_nonneg _)
      simpa only [deg,top,V] using hn
    have raw := realHasseSlice_moment p hp hm hd hc u hu h
    have vT : a^2*V ≤ T := by
      calc a^2*V=q.coeff (m-1)^2-2*a*q.coeff (m-2) := by dsimp only [V]; field_simp [ha]
           _  ≤  T := raw.le.trans hT
    have vbound : V ≤ T/X^2 := (le_div_iff₀ (sq_pos_of_pos hx)).mpr
      ((mul_le_mul_of_nonneg_left xa vnonneg).trans ((mul_comm V (a^2)).le.trans vT))
    apply not_splits_of_reciprocal_moment_test q (by omega) D W Z (T/X^2) hD hDq hW hZ
      (vnonneg.trans vbound) _ _ hs
    · simpa only [deg,top] using vbound
    · simpa only [deg] using hM


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_coefficient_envelope {x X X₁ b b₀ b₁ j j₀ B : ℝ}
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hx : X ≤ x) (hx₁ : x ≤ X₁)
    (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hb₁ : b ≤ b₁) (hj : j₀ ≤ j) :
    -(2*B*b*x*j)  ≤  if 0 ≤ j₀ then -(2*B*b₀*X*j₀) else -(2*B*b₁*X₁*j₀) := by
  have hb' : 0 ≤ b := hb₀.trans hb
  have hx' : 0 ≤ x := hX.trans hx
  have base := mul_le_mul_of_nonneg_left hj (mul_nonneg (mul_nonneg (by positivity) hb') hx')
  split_ifs with hz
  · have v : 2*B*b₀*X*j₀  ≤  2*B*b*x*j₀ := by gcongr
    linarith only [base,v]
  · have v := mul_le_mul_of_nonpos_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hb₁ (by positivity : 0 ≤ 2*B)) hx₁ hx'
        (mul_nonneg (by positivity) (hb'.trans hb₁))) (le_of_not_ge hz)
    linarith only [base,v]

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseRatio (K : Type*) [DivisionSemiring K] (n d k : ℕ) : K :=
  (k.choose d:K)/(n.choose d:K)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseCoeffBound {K : Type*} [DivisionSemiring K] (n d : ℕ) (cap : ℕ→K) (j : ℕ) : K :=
  hasseRatio K n d (j+d) * cap (j+d)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff_im (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    ((rotatedHasseSlice p d u).coeff j).im =
      hasseRatio ℝ p.natDegree d (j+d)*(p.coeff (j+d)*u^(j+d)).im := by
  rw [rotatedHasseSlice_coeff,mul_assoc]
  have scalar : ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) =
      (hasseRatio ℝ p.natDegree d (j+d):ℂ) := by simp [hasseRatio]
  rw [scalar,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff_norm (p : ℂ[X]) (d : ℕ) (u : ℂ) (hu : ‖u‖=1) (j : ℕ) :
    ‖(rotatedHasseSlice p d u).coeff j‖ =
      hasseRatio ℝ p.natDegree d (j+d)*‖p.coeff (j+d)‖ := by
  simp [rotatedHasseSlice_coeff,hasseRatio,norm_mul,norm_div,norm_pow,hu]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseStripConstant {K : Type*} [Field K] (m n d : ℕ) (B : ℕ→K) (H S : K) (pair : Bool) : K :=
  S/(n.choose d:K) - if pair then evenSliceTail m B H else ∑ j ∈ range m, B (j+1)*H^(j+1)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseGridTest {K : Type*} [Field K] [LinearOrder K] (m d : ℕ) (cap : ℕ→K)
    (H X S A : K) (pair : Bool) : Prop :=
  let B := hasseCoeffBound (m+d) d cap
  signedHasseStripTest m H X A (hasseStripConstant m (m+d) d B H S pair)
    (hasseHeightCoefficient m 1 B H) (2*hasseHeightCoefficient m 2 B H)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasseGridTest_cast (m d : ℕ) (cap : ℕ→ℚ) (H X S A : ℚ) (pair : Bool)
    (ht : hasseGridTest m d cap H X S A pair) :
    hasseGridTest m d (fun j => (cap j:ℝ)) (H:ℝ) X S A pair := by
  let B := hasseCoeffBound (m+d) d cap
  have hB : hasseCoeffBound (m+d) d (fun j => (cap j:ℝ)) = fun j => (B j:ℝ) := by
    funext j
    simp [B,hasseCoeffBound,hasseRatio]
  have hcoef (j : ℕ) : hasseHeightCoefficient m j (fun k => (B k:ℝ)) (H:ℝ) =
      (hasseHeightCoefficient m j B H:ℚ) := by
    simp [hasseHeightCoefficient,Rat.cast_sum]
  have hconst : hasseStripConstant m (m+d) d (fun k => (B k:ℝ)) H S pair =
      (hasseStripConstant m (m+d) d B H S pair:ℚ) := by
    cases pair <;> simp [hasseStripConstant,evenSliceTail,Rat.cast_sum,apply_ite]
  unfold hasseGridTest
  dsimp only
  rw [hB,hcoef,hcoef,hconst]
  have ht' := signedHasseStripTest_cast m _ _ _ _ _ _ ht
  push_cast only [Rat.cast_mul,Rat.cast_ofNat] at ht'
  exact ht'

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_grid_test (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (cap : ℕ→ℝ)
    (hcap : ∀ j, d<j → j ≤ m+d → ‖p.coeff j‖ ≤ cap j)
    {h H X S A : ℝ} (hh : |h| ≤ H) (hX : X ≤ |(u^(m+d)).im|) (hS : S ≤ |(p.coeff d*u^d).im|)
    (hA : -(2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im) ≤ A)
    (pair : Bool) (test : hasseGridTest m d cap H X S A pair) :
    if pair then (¬(realHasseSlice p d u h).Splits ∨ ¬(realHasseSlice p d u (-h)).Splits)
    else ¬(realHasseSlice p d u h).Splits := by
  let B := hasseCoeffBound (m+d) d cap
  have bounds (j : ℕ) (hj : 0<j) (hjm : j ≤ m) : ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j := by
    rw [rotatedHasseSlice_coeff_norm p d u hu j,hd]
    exact mul_le_mul_of_nonneg_left (hcap _ (by omega) (by omega)) (by unfold hasseRatio; positivity)
  let D := hasseStripConstant m (m+d) d B H S pair
  have bad (t : ℝ) (ht : |t| ≤ H) (hD : D ≤ |(realHasseSlice p d u t).coeff 0|) :
      ¬(realHasseSlice p d u t).Splits :=
    nonsplit_hasse_of_strip_test p hp hm hd hc u hu ht hX hA hD
      (realHasseSlice_abs_coeff_le p hd (by decide : 1 ≤ 1) (by omega) u ht B bounds)
      (mul_le_mul_of_nonneg_left (realHasseSlice_abs_coeff_le p hd (by decide : 1 ≤ 2) hm u ht B bounds)
        (by norm_num : (0:ℝ) ≤ 2)) test
  have hdiv := div_le_div_of_nonneg_right hS (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ _)
  cases pair with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    apply bad h hh
    have e := hasse_constant_lower p d m hd u h H hh B bounds
    exact (sub_le_sub_right (hd ▸ hdiv) _).trans (hd ▸ e)
  | true =>
    simp only [if_true]
    have e := hasse_opposite_constant_lower p d m hd u h H hh B bounds
    have choice : D  ≤  max |(realHasseSlice p d u h).coeff 0| |(realHasseSlice p d u (-h)).coeff 0| :=
      (sub_le_sub_right (hd ▸ hdiv) _).trans (hd ▸ e)
    rcases le_max_iff.mp choice with yes|yes
    · left; exact bad h hh yes
    · right; exact bad (-h) (by simpa only [abs_neg] using hh) yes

end EHP

open Finset

/-! Draft verifier for the outward-rounded midpoint screen. Not kernel checked. -/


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


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired


namespace EHP
open Polynomial Complex
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem coefficient_phase_projection (z : ℂ) (k : ℕ) (θ φ : ℝ)
    (hz : z=(‖z‖:ℂ)*exp ((φ:ℂ)*I)) :
    (z*exp ((θ:ℂ)*I)^k).im=‖z‖*Real.sin ((k:ℝ)*θ+φ) := by
  rw [source_rotation_pow]
  conv_lhs => rw [hz,mul_assoc,←Complex.exp_add,←add_mul,
    ←Complex.ofReal_add,add_comm φ]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.exp_ofReal_mul_I_im]


end EHP

namespace EHP.Certificates
namespace FineStrip

/- Index of the sine sample nearest the midpoint. Soundness only uses
the distances to that sample at the two ends of the angular interval. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def center (N l w : ℕ) := ((2*l+w)*512+N)/(2*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def gap (a b : ℕ) := (a-b)+(b-a)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def reach (N l w k : ℕ) := max (gap (512*l) (N*k)) (gap (512*(l+w)) (N*k))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def padding (N e : ℕ) := 3 + 2816*e/(7*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sinBox (N l w : ℕ) : IntSpan :=
  let k := center N l w
  let p : ℤ := padding N (reach N l w k)
  let v := QuinticSineGrid.sample QuinticPaired.quarter k
  ⟨max (-65536) (v-p), min 65536 (v+p)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_gap (a b : ℕ) : |(a:ℝ)-(b:ℝ)|=(gap a b:ℝ) := by
  rcases le_total b a with h|h
  · simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (b:ℝ) ≤ a by exact_mod_cast h))]
  · rw [abs_sub_comm]
    simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast h))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem endpoint_distance (N j k : ℕ) (hN : 0 < N) :
    |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| =
      (gap (512*j) (N*k):ℝ)*(Real.pi/(512*(N:ℝ))) := by
  rw [←cast_gap,←abs_of_nonneg (by positivity : 0 ≤ Real.pi/(512*(N:ℝ))),←abs_mul]
  congr 1
  unfold QuinticSineGrid.angle
  push_cast
  field_simp

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem pad_ge (N e : ℕ) (hN : 0 < N) :
    2+65536*((e:ℝ)*(Real.pi/(512*(N:ℝ))))  ≤  (padding N e:ℝ) := by
  have hd : 0 < 7*N := by omega
  have hmod := Nat.mod_lt (2816*e) hd
  have heq := Nat.mod_add_div (2816*e) (7*N)
  have hint : 2816*e ≤ (7*N)*(2816*e/(7*N)+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hrat : (2816:ℝ)*e  ≤  (7*(N:ℝ))*((2816*e/(7*N):ℕ)+1) := by exact_mod_cast hint
  have hπ : Real.pi  ≤  22/7 := by linarith only [Real.pi_lt_d4]
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg e : 0 ≤ (e:ℝ))
  simp only [padding,Nat.cast_add,Nat.cast_ofNat]
  field_simp [hN'.ne']
  nlinarith only [hrat,hh]

/- A rational enclosure for sine on the entire closed cell in units of π/N. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sinBox_mem (N l w : ℕ) (hN : 0 < N) (t : ℝ)
    (hl : (l:ℝ)*(Real.pi/N) ≤ t) (hu : t ≤ ((l+w:ℕ):ℝ)*(Real.pi/N)) :
    (sinBox N l w).Contains (65536*Real.sin t) := by
  let k := center N l w
  let e := reach N l w k
  let d := (e:ℝ)*(Real.pi/(512*(N:ℝ)))
  have dist (j : ℕ) (le : gap (512*j) (N*k) ≤ e) :
      |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| ≤ d := by
    rw [endpoint_distance N j k hN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have L := (abs_le.mp (dist l (le_max_left ..))).1
  have U := (abs_le.mp (dist (l+w) (le_max_right ..))).2
  have hd : |t-QuinticSineGrid.angle k| ≤ d := abs_le.mpr ⟨by linarith only [hl,L],by linarith only [hu,U]⟩
  have hsin := (Real.abs_sin_sub_sin_le t (QuinticSineGrid.angle k)).trans hd
  have old := QuinticSineGrid.sample_correct _ QuinticPaired.quarter_valid k
  have near := abs_le.mp hsin
  have sample := abs_le.mp old
  have pad : 2+65536*d ≤ (padding N e:ℝ) := pad_ge N e hN
  have lower := Real.neg_one_le_sin t
  have upper := Real.sin_le_one t
  change ((max (-65536) (QuinticSineGrid.sample QuinticPaired.quarter k-(padding N e:ℤ)):ℤ):ℝ) ≤ _ ∧
    _ ≤ ((min 65536 (QuinticSineGrid.sample QuinticPaired.quarter k+(padding N e:ℤ)):ℤ):ℝ)
  push_cast
  constructor
  · apply max_le <;> linarith only [near.1,sample.1,pad,lower]
  · apply le_min <;> linarith only [near.2,sample.2,pad,upper]

end FineStrip
end EHP.Certificates


namespace EHP.Certificates.FineStrip

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def magBin (Q : ℕ) (s : IntSpan) : ℕ := s.absLo.toNat*Q/65536
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def productBin (Q : ℕ) (s t : IntSpan) : ℤ := ((s.mul t).lo*(Q:ℤ))/4294967296

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem magBin_le (Q : ℕ) (hQ : 0 < Q) (s : IntSpan) (x : ℝ)
    (hx : s.Contains (65536*x)) :
    (magBin Q s:ℝ)/Q  ≤  |x| := by
  have hn : 0 ≤ s.absLo := le_max_left ..
  have habs : (s.absLo:ℝ)  ≤  |65536*x| := by
    simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 65536)] at habs
  have hin : magBin Q s * 65536  ≤  s.absLo.toNat*Q := Nat.div_mul_le_self _ _
  have hr : (magBin Q s:ℝ)*65536  ≤  ((s.absLo.toNat:ℕ):ℝ)*Q := by exact_mod_cast hin
  rw [show ((s.absLo.toNat:ℕ):ℝ)=(s.absLo:ℝ) by exact_mod_cast Int.toNat_of_nonneg hn] at hr
  apply (div_le_iff₀ (show 0 < (Q:ℝ) by exact_mod_cast hQ)).mpr
  linarith only [hr,mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem productBin_le (Q : ℕ) (hQ : 0 < Q) (s t : IntSpan) (x y : ℝ)
    (hx : s.Contains (65536*x)) (hy : t.Contains (65536*y)) :
    (productBin Q s t:ℝ)/Q  ≤  x*y := by
  have hm := (IntSpan.mul_mem hx hy).1
  have hi : productBin Q s t*4294967296  ≤  (s.mul t).lo*(Q:ℤ) := by
    unfold productBin
    omega
  have hr : (productBin Q s t:ℝ)*4294967296  ≤  ((s.mul t).lo:ℝ)*(Q:ℝ) := by exact_mod_cast hi
  apply (div_le_iff₀ (show 0 < (Q:ℝ) by exact_mod_cast hQ)).mpr
  linarith only [hr,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

structure Grid where
  count : ℕ
  xDen : ℕ
  yDen : ℕ
  prodDen : ℕ
  heightDen : ℕ

/- Endpoints of both closed phase intervals in units of π/count. -/
structure Phase where
  topStart : ℕ
  topWidth : ℕ
  lowStart : ℕ
  lowWidth : ℕ

structure Bin where
  x : ℕ
  y : ℕ
  prod : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.bin (g : Grid) (n d : ℕ) (b : Phase) (i : ℕ) : Bin :=
  let X := sinBox g.count (n*i) n
  let Y := sinBox g.count (d*i+b.lowStart) (d+b.lowWidth)
  let T := sinBox g.count ((n-2)*i+b.topStart) (n-2+b.topWidth)
  ⟨magBin g.xDen X,magBin g.yDen Y,productBin g.prodDen X T⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def correction {K : Type*} [Field K] [LinearOrder K] (b lo hi A : K) : K :=
  -(2*b*((if 0 ≤ A then lo else hi)*A))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem correction_bound (b lo v hi A actual : ℝ) (hb : 0 ≤ b) (hlo : 0 ≤ lo)
    (hlo' : lo ≤ v) (hv : v ≤ hi) (ha : A ≤ actual) :
    -(2*b*(v*actual)) ≤ correction b lo hi A := by
  have pos := hlo.trans hlo'
  have hvA := mul_le_mul_of_nonneg_left ha pos
  unfold correction
  split_ifs with hA
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hlo' hA).trans hvA) (by positivity))
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonpos_right hv (le_of_not_ge hA)).trans hvA) (by positivity))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.test (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ) (pair : Bool) : Prop :=
  let B := hasseRatio ℚ (m+d) d (m+d-2)
  hasseGridTest m d caps ((h:ℚ)/g.heightDen) ((s.x:ℚ)/g.xDen)
    (lower*((s.y:ℚ)/g.yDen)) (correction B top (caps (m+d-2)) ((s.prod:ℚ)/g.prodDen)) pair

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ) (pair : Bool) : Decidable (g.test m d caps lower top s h pair) := by
  unfold Grid.test hasseGridTest signedHasseStripTest
  infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.valid (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ×ℕ) : Prop :=
  h.1 ≤ h.2 ∧ (0 < h.1 → g.test m d caps lower top s h.1 false) ∧
    (0 < h.2 → g.test m d caps lower top s h.2 true)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ×ℕ) : Decidable (g.valid m d caps lower top s h) := by
  unfold Grid.valid
  infer_instance

end EHP.Certificates.FineStrip


noncomputable section
open Polynomial Complex Set Finset
open EHP.Certificates EHP.Certificates.FineStrip

namespace EHP.Certificates.FineStrip

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Phase.Contains (b : Phase) (step φ γ : ℝ) : Prop :=
  φ∈Icc ((b.topStart:ℝ)*step) ((b.topStart+b.topWidth:ℕ)*step) ∧
  γ∈Icc ((b.lowStart:ℝ)*step) ((b.lowStart+b.lowWidth:ℕ)*step)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.mass (g : Grid) (n d : ℕ) (height : Bin → ℕ×ℕ) (b : Phase) : ℕ :=
  ∑ i ∈ range g.count, let h := height (g.bin n d b i); h.1+h.2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem phase_bounds (k i l w : ℕ) (a θ φ : ℝ)
    (hθ : θ∈Icc ((i:ℝ)*a) ((i+1:ℕ)*a))
    (hφ : φ∈Icc ((l:ℝ)*a) ((l+w:ℕ)*a)) :
    (k:ℝ)*θ+φ∈Icc ((k*i+l:ℕ)*a) ((k*i+l+(k+w):ℕ)*a) := by
  have hl := add_le_add (mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg k)) hφ.1
  have hr := add_le_add (mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg k)) hφ.2
  constructor
  · convert hl using 1 <;> push_cast <;> ring
  · convert hr using 1 <;> push_cast <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Grid.slice_of_test (g : Grid) (gN : 0 < g.count) (gx : 0 < g.xDen)
    (gy : 0 < g.yDen) (ga : 0 < g.prodDen) (p : ℂ[X]) (hp : p.Monic) (m d : ℕ)
    (hm : 3 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (caps : ℕ→ℚ)
    (v top : ℚ) (htop₀ : 0 ≤ top)
    (hcap : ∀j,d < j → j ≤ m+d → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff d‖) (htop : (top:ℝ) ≤ ‖p.coeff (m+d-2)‖)
    (φ γ θ : ℝ) (phase : p.coeff (m+d-2)=(‖p.coeff (m+d-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ t : ℝ, |(p.coeff d*exp ((t:ℂ)*I)).im|=‖p.coeff d‖*|Real.sin (t+γ)|)
    (b : Phase) (phasebox : b.Contains (Real.pi/g.count) φ γ) (i : ℕ)
    (hθ : θ∈Icc ((i:ℝ)*(Real.pi/g.count)) ((i+1:ℕ)*(Real.pi/g.count)))
    (t : ℕ) (pa : Bool) (test : g.test m d caps v top (g.bin (m+d) d b i) t pa)
    (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.heightDen) :
    if pa then (¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits ∨
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) (-h)).Splits)
    else ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits := by
  let n := m+d
  let u := exp ((θ:ℂ)*I)
  let s := g.bin n d b i
  let B := hasseRatio ℚ n d (n-2)
  let magX : ℚ := s.x/g.xDen
  let Y : ℚ := s.y/g.yDen
  let A : ℚ := s.prod/g.prodDen
  have bnd (k start width : ℕ) (β : ℝ)
      (hm' : β∈Icc ((start:ℝ)*(Real.pi/g.count)) ((start+width:ℕ)*(Real.pi/g.count))) :=
    phase_bounds k i start width _ θ β hθ hm'
  have θ₀ := bnd n 0 0 0 (by simp)
  simp only [add_zero] at θ₀
  have tX := sinBox_mem g.count (n*i) n gN _ θ₀.1 θ₀.2
  have tl := bnd d _ _ γ phasebox.2
  have tY := sinBox_mem g.count _ _ gN _ tl.1 tl.2
  have tt := bnd (n-2) _ _ φ phasebox.1
  have tT := sinBox_mem g.count _ _ gN _ tt.1 tt.2
  have castX : (magX:ℝ)=(s.x:ℝ)/g.xDen := by simp [magX]
  have castY : (Y:ℝ)=(s.y:ℝ)/g.yDen := by simp [Y]
  have castA : (A:ℝ)=(s.prod:ℝ)/g.prodDen := by simp [A]
  have lead : (u^n).im=Real.sin ((n:ℝ)*θ) := by
    rw [show u^n=_ from source_rotation_pow θ n,exp_ofReal_mul_I_im]
  have hx : (magX:ℝ) ≤ |(u^n).im| := by rw [lead,castX]; exact magBin_le _ gx _ _ tX
  have hy : (Y:ℝ) ≤ |Real.sin ((d:ℝ)*θ+γ)| := by rw [castY]; exact magBin_le _ gy _ _ tY
  have hY : 0 ≤ (Y:ℝ) := by rw [castY]; positivity
  have hS : ((v*Y:ℚ):ℝ) ≤ |(p.coeff d*u^d).im| := by
    rw [show u^d=_ from source_rotation_pow θ d,low,Rat.cast_mul]
    exact mul_le_mul hlin hy hY (norm_nonneg _)
  have prod : (A:ℝ) ≤ Real.sin ((n:ℝ)*θ)*Real.sin ((n-2:ℕ)*θ+φ) := by
    rw [castA]; exact productBin_le _ ga _ _ _ _ tX tT
  have hB : (B:ℝ)=hasseRatio ℝ n d (n-2) := by simp [B,hasseRatio]
  have subcoeff : ((rotatedHasseSlice p d u).coeff (m-2)).im=
      (B:ℝ)*(‖p.coeff (n-2)‖*Real.sin ((n-2:ℕ)*θ+φ)) := by
    rw [rotatedHasseSlice_coeff_im,show m-2+d=n-2 by dsimp only [n]; omega,hd,hB,
      show (p.coeff (n-2)*u^(n-2)).im = _ from coefficient_phase_projection _ (n-2) θ φ phase]
  have hcorr : -(2*(u^n).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤ 
      ((correction B top (caps (n-2)) A:ℚ):ℝ) := by
    have cast : ((correction B top (caps (n-2)) A:ℚ):ℝ)=
        correction (B:ℝ) (top:ℝ) (caps (n-2):ℝ) (A:ℝ) := by
      unfold correction
      split_ifs <;> push_cast at * <;> first | rfl | norm_cast at *
    rw [cast,lead,subcoeff]
    convert correction_bound (B:ℝ) (top:ℝ) ‖p.coeff (n-2)‖ _ (A:ℝ) _
      (by rw [hB]; unfold hasseRatio; positivity) (by exact_mod_cast htop₀) htop
      (hcap _ (by dsimp [n]; omega) (by dsimp [n]; omega)) prod using 1 <;> ring
  have ok := hasseGridTest_cast m d caps ((t:ℚ)/g.heightDen) magX (v*Y)
    (correction B top (caps (n-2)) A) pa test
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at ok
  exact nonsplit_hasse_of_grid_test p hp (by omega) hd hc u (norm_exp_ofReal_mul_I _) _ hcap hh hx hS hcorr pa ok

end EHP.Certificates.FineStrip


namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section

def localCheck (g : Grid) (m : ℕ) (caps : ℕ → ℚ) (v top : ℚ) (b : Phase)
    (heights : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  g.valid m 1 caps v top (g.bin (m+1) 1 b i) (heights i)

instance (g : Grid) (m : ℕ) (caps : ℕ → ℚ) (v top : ℚ) (b : Phase)
    (heights : ℕ → ℕ × ℕ) (i : ℕ) : Decidable (localCheck g m caps v top b heights i) := by
  unfold localCheck
  infer_instance

theorem localWitness (g : Grid) (gN : 0 < g.count) (gx : 0 < g.xDen)
    (gy : 0 < g.yDen) (ga : 0 < g.prodDen) (gh : 0 < g.heightDen)
    (m : ℕ) (hm : 3 ≤ m) (caps : ℕ → ℚ) (v top : ℚ) (htop : 0 ≤ top)
    (b : Phase) (heights : ℕ → ℕ × ℕ) (units : ℕ)
    (checked : ∀ i < g.count, localCheck g m caps v top b heights i)
    (mass : units ≤ ∑ i ∈ range g.count, ((heights i).1+(heights i).2))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=m+1) (hc : IsCentered p)
    (hcap : ∀ j, 1 < j → j ≤ m+1 → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff 1‖) (hsmall : (top:ℝ) ≤ ‖p.coeff (m+1-2)‖)
    (φ γ : ℝ) (phase : p.coeff (m+1-2)=(‖p.coeff (m+1-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ t : ℝ, |(p.coeff 1*exp ((t:ℂ)*I)).im|=‖p.coeff 1‖*|Real.sin (t+γ)|)
    (hb : b.Contains (Real.pi/g.count) φ γ) :
    ∃ A C : ℕ → ℝ,
      (∀ i < g.count, 0 ≤ A i ∧ A i ≤ C i) ∧
      (let bad := fun θ h : ℝ => ¬(realHasseSlice p 1 (exp ((θ:ℂ)*I)) h).Splits
       ∀ i < g.count, ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/g.count)) ((i+1:ℕ)*(Real.pi/g.count)),
         (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
         (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
      (Real.pi/g.count)*((units:ℝ)/g.heightDen) ≤
        (Real.pi/g.count)*∑ i ∈ range g.count,(A i+C i) := by
  let A (i : ℕ) := ((heights i).1:ℝ)/g.heightDen
  let C (i : ℕ) := ((heights i).2:ℝ)/g.heightDen
  have pos (i : ℕ) (hi : i < g.count) : 0 ≤ A i ∧ A i ≤ C i := by
    have h : (heights i).1 ≤ (heights i).2 := (checked i hi).1
    exact ⟨by dsimp [A]; positivity,div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)⟩
  refine ⟨A,C,pos,?_,?_⟩
  · dsimp only
    intro i hi θ hθ
    have useTest (t : ℕ) (pair : Bool)
        (ht : g.test m 1 caps v top (g.bin (m+1) 1 b i) t pair)
        (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.heightDen) :=
      g.slice_of_test gN gx gy ga p hp m 1 hm hd hc caps v top htop hcap hlin hsmall
        φ γ θ phase low b hb i hθ t pair ht h hh
    constructor
    · intro h hh
      have ht : 0 < (heights i).1 := by
        by_contra! hz
        have he : A i=0 := by simp [A,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hh.1)
      have y : |h| ≤ A i := by rw [abs_of_pos hh.1]; exact hh.2
      exact ⟨useTest _ false ((checked i hi).2.1 ht) h y,
        useTest _ false ((checked i hi).2.1 ht) (-h) (by simpa only [abs_neg] using y)⟩
    · intro h hh
      have hpos : 0 < h := (pos i hi).1.trans_lt hh.1
      have ht : 0 < (heights i).2 := by
        by_contra! hz
        have he : C i=0 := by simp [C,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hpos)
      have y : |h| ≤ C i := by rw [abs_of_pos hpos]; exact hh.2
      exact useTest _ true ((checked i hi).2.2 ht) h y
  · have sum : (units:ℝ) ≤ ∑ i ∈ range g.count,(((heights i).1:ℝ)+(heights i).2) := by exact_mod_cast mass
    have h := div_le_div_of_nonneg_right sum (Nat.cast_nonneg g.heightDen : (0:ℝ) ≤ g.heightDen)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [A,C,←add_div,sum_div] using h
end
end EHP.Certificates.FineStrip

namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section
def localGrid : Grid := ⟨1024,32,32,24,1024⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1b00,0x401b00,0xe000e401b01,0x190019401b02,0x240023401b03,0x2d002d401b04,0x2e002d401c04,0x370036401c05,0x40003f401c06,0x490047401c07,0x570055411c08,0x5f005c411c09,0x670064411c0a,0x73006f421c0b,0x7b0076421c0c,0x83007d421c0d,0x860080431c0d,0x8d0086431c0e,0x95008d431c0f,0x980090441c0f,0x9f0096441c10,0xa9009f451c11,0xb100a5451c12,0xbb00ae461c13,0xc200b4461c14,0xc500b7471d14,0xcd00bd471d15,0xcf00bf481d15,0xd600c5481d16,0xe000cc491d17,0xe900d44a1d18,0xf200db4b1d19,0xfb00e24c1d1a,0x10400e84d1d1b,0x10600ea4e1d1b,0x10e00ef4e1d1c,0x10f00f04f1d1c,0x11700f54f1d1d,0x11800f6501d1d,0x12000fa501d1e,0x12100fc511d1e,0x12300fd521d1e,0x12a0101521d1f,0x12c0104521e1f,0x12d0105531e1f,0x12f0106541e1f,0x1300108551e1f,0x1270102541e1e,0x1290104551e1e,0x12000fe541e1d,0x11900f9541e1c,0x11700f8531e1c,0x11000f3531e1b,0x10700ed521e1a,0x10000e8521e19,0xfe00e7511e19,0xf700e2511e18,0xf500e0501e18,0xee00db501e17,0xe500d44f1e16,0xdf00cf4f1e15,0xdc00cd4e1e15,0xd600c74e1e14,0xd300c54d1e14]
  | 1 => #[0xcc00c04d1e13,0xc300b84c1e12,0xba00b04b1e11,0xb100a84a1e10,0xaa00a24a1e0f,0xa7009f491e0f,0xa00099491e0e,0x990093491e0d,0x970091481f0d,0x90008b481f0c,0x8d0088471f0c,0x860082471f0b,0x7c0078461f0a,0x71006e451f09,0x6a0068451f08,0x660064441f08,0x5f005d441f07,0x580056441f06,0x530051431f06,0x4c004b431f05,0x3e003e421f04,0x2f002e411f03,0x270027411f02,0xe000e401f01,0x401f00,0x3f1f00,0x3e1f01,0x3e1f02,0x3d1f03,0x800063d1f04,0x13000e3c1f05,0x1c00153c1f06,0x23001b3b1f07,0x2a00203b1f08,0x2f00293b1f09,0x2f00243a1f09,0x35002c3a1f0a,0x3f003b3a1f0b,0x4d00483a1f0c,0x5900543a1f0d,0x51004c391f0d,0x5d0057391f0e,0x680062391f0f,0x73006b391f10,0x7d0075391f11,0x87007e391f12,0x910086391f13,0x9a008f391f14,0x99008d391e14,0xa30095391e15,0xb000a13a1e16,0xb900a83a1e17,0xc100af3a1e18,0xc500b33b1e18,0xcd00b93b1e19,0xd600c03b1e1a,0xd900c33c1e1a,0xe200ca3c1e1b,0xe500cc3d1e1b,0xed00d33d1e1c,0xf000d53e1e1c,0xf800db3e1e1d,0xfb00de3f1e1d,0x10600e6401e1e]
  | 2 => #[0x10800e7411e1e,0x11000ed411e1f,0x11200ee421e1f,0x11300f0431e1f,0x11500f1441e1f,0x11700f3451e1f,0x11800f4461e1f,0x11a00f5471e1f,0x11200f0471e1e,0x11400f2481e1e,0x11600f3491e1e,0x10e00ee491e1d,0x11000f04a1e1d,0x10800eb4a1e1c,0x10700e94a1d1c,0xff00e34a1d1b,0x10100e54b1d1b,0xfa00e04b1d1a,0xeb00d64b1d18,0xe400d04b1d17,0xdc00cb4b1d16,0xd500c54b1d15,0xce00c04b1d14,0xc500b84a1d13,0xbe00b24a1d12,0xb700ad4a1d11,0xb400aa491d11,0xad00a4491d10,0xa6009e491d0f,0x9d0096481d0e,0x95008f481c0d,0x8b0086471c0c,0x850080471c0b,0x7a0077461c0a,0x740071461c09,0x70006d451c09,0x690066451c08,0x620060451c07,0x5e005c441c07,0x570056441c06,0x4b004a431c05,0x440044431c04,0x370036421c03,0x270026411c02,0x200020411c01,0x401c00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3d1b02,0x3c1b03,0x3c1b04,0x3b1b05,0x400033a1b06,0xc0008391b07,0x12000d391b08,0x180012381b09,0x1e0015371b0a,0x220019361b0b,0x27001c361b0c,0x27001c351b0c,0x2b001f351b0d,0x2e0021341b0e]
  | 3 => #[0x320026331b0f,0x35002e321b10,0x46003d321a11,0x4d0043311a12,0x540049301a13,0x620056301a14,0x5b004f2f1a14,0x69005c2f1a15,0x7000612e1a16,0x7c006c2e1a17,0x8300722d1a18,0x8f007c2d1a19,0x9a00852d1a1a,0x9800822d191a,0xa2008b2d191b,0x9e00872c191b,0xa900902c191c,0xb7009c2d191d,0xb300982c191d,0xc100a32d191e,0xc500a72e191e,0xcc00ab2e181f,0xd000ae2f181f,0xd300b130181f,0xd600b431181f,0xda00b732181f,0xdb00b633171f,0xd200b033171e,0xd500b334171e,0xd800b635171e,0xd000b035171d,0xd300b336171d,0xd600b637171d,0xce00b037171c,0xd100b338171c,0xc900ad38171b,0xca00ad39161b,0xc500aa3a161a,0xc100a83b1619,0xb800a23b1618,0xbc00a53c1618,0xb4009f3c1617,0xb800a33d1617,0xb0009d3d1616,0xac009a3e1615,0xa300923e1514,0xa700963f1514,0x9f00903f1513,0x97008a3f1512,0x940088401511,0x8d0082401510,0x85007b40150f,0x81007841150e,0x79007241150d,0x71006a41140c,0x69006441140b,0x62005d41140a,0x5a0056411409,0x530050411408,0x4b0049411407,0x430041411406,0x3c003a411405,0x340033411404,0x220021401403]
  | 4 => #[0x210021401303,0x180017401302,0xd000d401301,0x401300,0x3f1300,0x3f1301,0x3e1302,0x3d1303,0x3d1204,0x3c1205,0x3c1206,0x3b1207,0x3b1208,0x3a1208,0x3a1209,0x39120a,0x38120b,0x1f001938120c,0x20001937110d,0x25001e36110e,0x38002f36110f,0x2b002335110f,0x3d0033351110,0x310027341110,0x420037341111,0x48003b331112,0x4d003f321113,0x4f0040311014,0x550044301015,0x5b00482f1016,0x60004c2e1017,0x6600502d1018,0x6c00552c1019,0x6800502c0f19,0x6e00542b0f1a,0x7400582a0f1b,0x8000612a0f1c,0x7b005c290f1c,0x860064290f1d,0x81005f290e1d,0x870062280e1e,0x92006a280e1f,0x8d0064280d1f,0x88005d280c1f,0x7d0056280c1e,0x770052290c1d,0x71004c290b1d,0x650043290b1c,0x6c00492a0b1c,0x5f00402a0b1b,0x6600462b0b1b,0x5a003c2b0b1a,0x6100422c0b1a,0x5b003b2c0a1a,0x5500382d0a19,0x5000352e0a18,0x4b00332f0a17,0x460030300a16,0x42002d310a15,0x360023320914,0x320020330913,0x2e001e340912,0x2a001c350911,0x100006350910]
  | 5 => #[0x27001a360910,0x8000236090f,0x1d001137080f,0x37080e,0x37080d,0x38080d,0x38080c,0x39080c,0x39080b,0x3a080a,0x3b0809,0x3b0808,0x3c0707,0x3c0706,0x3d0705,0x3d0704,0x3e0704,0x3e0703,0x3e0702,0x3f0701,0x3f0600,0x400600,0xb000b400601,0x130013400602,0x1c001a400603,0x230021400604,0x290025400505,0x30002b400506,0x370030400507,0x3d0034400508,0x430038400509,0x4a003c40050a,0x50003f40050b,0x4d003840040b,0x52003a40040c,0x58003c40040d,0x5600393f040e,0x5c003b3f040f,0x62003c3f0410,0x5c00393e0410,0x62003b3e0411,0x68003c3e0412,0x5a002d3d0312,0x60002e3d0313,0x66002f3d0314,0x66002d3c0315,0x6b002e3c0316,0x65002c3b0316,0x6b002d3b0317,0x58001d3a0217,0x5e001e3a0218,0x57001c390218,0x5d001d390219,0x5d001c38021a,0x56001a37021a,0x5d001b37021b,0x38000936011b,0x3e000a36011c,0x35000835011c,0x3d000935011d,0x33000734011d,0x28000433011d,0x32000633011e,0x32001e]
  | 6 => #[0x31001e,0x31001f,0x30001f,0x2f001f,0x2e001f,0x2d001f,0x2c001f,0x2c001e,0x2b001e,0x2b001d,0x2b001c,0x2b001b,0x2b011b,0x2c011a,0x2c0119,0x2c0118,0x2d0118,0x2d0117,0x2e0216,0x2e0215,0x2f0215,0x2f0214,0x300214,0x300213,0x310212,0x320311,0x320310,0x33030f,0x34030e,0x35030d,0x35030c,0x36030c,0x36040b,0x37040a,0x380409,0x390408,0x390407,0x3a0406,0x3b0405,0x3c0404,0x3c0503,0x3d0502,0x3e0501,0x3e0500,0x3f0500,0x400500,0x200020410501,0x230022410602,0x320030420603,0x360034420604,0x42003e430605,0x4d0047440606,0x51004a440607,0x5b0051450608,0x610056450709,0x6a005d46070a,0x6f005f46070b,0x78006447070c,0x7c006547070d,0x81006647070e,0x85006848070e,0x8c007148080f,0x910072480810,0x990075490811]
  | 7 => #[0x9e0076490812,0xa30076490813,0xa80077490814,0xb000784a0815,0xb10081490915,0xb800834a0916,0xbe00834a0917,0xc300844a0918,0xc10083490918,0xc60084490919,0xcf008e490a1a,0xd5008f490a1b,0xd9008f480a1c,0xde008f480a1d,0xdc008f470a1d,0xe00098470b1d,0xe60099470b1e,0xe40098460b1e,0xe20098450b1e,0xe80099450b1f,0xe60098440b1f,0xea00a1440c1f,0xe800a0430c1f,0xe6009f420c1f,0xe4009e410c1f,0xe3009d400c1f,0xe300a33f0d1f,0xd9009f3e0d1e,0xd6009d3d0d1e,0xcf009b3d0d1d,0xcc00983c0d1d,0xcf009e3c0e1d,0xcc009c3b0e1d,0xc500983b0e1c,0xba00923a0e1b,0xb2008e3a0e1a,0xae008a390e1a,0xa70086390e19,0xa9008a390f19,0x9d0081380f18,0x95007b380f17,0x8c0075380f16,0x84006f380f15,0x7b0068380f14,0x7d006b381014,0x740064381013,0x6b005c381012,0x600054381011,0x56004a381010,0x4a004038100f,0x3d003538100e,0x2e002638100d,0x3c003539110d,0x2d002739110c,0x17001239110b,0x39110a,0x3a1109,0x3a1108,0x3b1107,0x3b1106,0x3c1105,0x3c1204,0x3d1203,0x3d1202]
  | 8 => #[0x3e1201,0x3f1200,0x401200,0xd000d401201,0x260025411202,0x350035421303,0x3c003b421304,0x480047431305,0x4f004d431306,0x540052441306,0x5a0058441307,0x650062451308,0x6f006b461309,0x75007046130a,0x79007447130a,0x80007a47140b,0x89008248140c,0x90008748140d,0x93008a49140d,0x99008f49140e,0xa200974a140f,0xab009e4b1410,0xb100a34b1411,0xb300a54c1411,0xba00aa4c1412,0xc200b04d1413,0xc300b24d1513,0xcc00b94e1514,0xd200bd4e1515,0xd400bf4f1515,0xdb00c34f1516,0xe300c9501517,0xea00cc501518,0xec00ce511518,0xf200d2511519,0xf400d3521519,0xfc00da52161a,0x10400df53161b,0x10b00e253161c,0x11200e553161d,0x11300e654161d,0x11a00e954161e,0x11c00ed54171e,0x12300f054171f,0x12100ef53171f,0x11f00ed52171f,0x12100f152181f,0x12000f051181f,0x11700ec50181e,0x11600ea4f181e,0x10f00e74f181d,0x10d00e54e181d,0x10b00e44d181d,0x10400e04d181c,0x10600e34d191c,0x10400e14c191c,0xfd00dd4c191b,0xfb00dc4b191b,0xf400d74b191a,0xf200d54a191a,0xeb00d14a1919,0xe900cf491919,0xe200ca491918,0xe000c8481918]
  | 9 => #[0xd900c3481917,0xd600c1471917,0xcf00bc471916,0xcd00ba461916,0xc600b5461915,0xc700b6461a15,0xbd00ae451a14,0xb600a9451a13,0xb400a6441a13,0xac00a0441a12,0xa20098431a11,0x9b0091431a10,0x900088421a0f,0x890081421a0e,0x81007b421a0d,0x7e0077411a0d,0x760070411a0c,0x6e0069411a0b,0x660062411a0a,0x62005e401a0a,0x5a0057401b09,0x51004f401b08,0x490047401b07,0x40003e401b06,0x370036401b05,0x1c001b3f1b04,0x3f1b03,0x3f1b02,0x3f1b01,0xe000e401c01,0x190019401c02,0x240023401c03,0x74006f421d0b,0x7b0076421d0c,0x83007d421d0d,0x870081431d0d,0x8e0087431d0e,0x96008e431d0f,0x990091441d0f,0xa00097441d10,0xaa00a0451d11,0xb200a7451d12,0xbc00af461d13,0xc300b5461d14,0x10600ea4d1e1b,0x10800ec4e1e1b,0x10f00f14e1e1c,0x11100f24f1e1c,0x11800f74f1e1d,0x11a00f8501e1d,0x12100fd501e1e,0x12300fe511e1e,0x1240100521e1e,0xe600d54f1f16,0xdf00d04f1f15,0xdd00ce4e1f15,0xd600c84e1f14,0xd400c64d1f14,0xcd00c14d1f13,0xc400b94c1f12,0xbb00b14b1f11,0xb100a94a1f10,0xaa00a34a1f0f,0xa800a0491f0f]
  | 10 => #[0xa1009a491f0e,0x9a0094491f0d,0x3e003a3a1e0b,0x4c00473a1e0c,0x5800523a1e0d,0x50004b391e0d,0x5c0056391e0e,0x670060391e0f,0x72006a391e10,0x7c0074391e11,0x86007c391e12,0x900085391e13,0x11700f1461d1f,0x11800f3471d1f,0x11100ee471d1e,0x11200ef481d1e,0x11400f1491d1e,0x10c00ec491d1d,0x10e00ed4a1d1d,0xdb00c94b1c16,0xd400c44b1c15,0xcd00be4b1c14,0xc400b74a1c13,0xbd00b14a1c12,0xb600ab4a1c11,0xb400a9491c11,0xad00a3491c10,0xa6009e491c0f,0x9c0095481c0e,0x5e005b441b07,0x570055441b06,0x4b004a431b05,0x440043431b04,0x370036421b03,0x270026411b02,0x200020411b01,0x3e1b00,0x3e1b01,0x3a1a06,0x50003391a07,0xc0008391a08,0x12000c381a09,0x170010371a0a,0x1c0014361a0b,0x200017361a0c,0x200017351a0c,0x24001a351a0d,0x28001c341a0e,0x2b0023331a0f,0x33002b321a10,0x520047301913,0x600054301914,0x59004d2f1914,0x6700592f1915,0x6e005f2e1916,0x7a006a2e1917,0x81006f2d1918,0x8c00792d1919,0xa000882d181b,0x9c00842c181b,0xa6008d2c181c,0xb500992d181d,0xb100952c181d,0xbf00a02d181e]
  | 11 => #[0xc200a32e181e,0xca00a72e171f,0xcd00aa2f171f,0xd100ad30171f,0xd400b031171f,0xd700b332171f,0xd800b333161f,0xcf00ad33161e,0xd300b034161e,0xd600b335161e,0xcd00ad35161d,0xd100b036161d,0xd400b337161d,0xcc00ad37161c,0xcf00b038161c,0xc700aa38161b,0xc800aa39151b,0xc300a73a151a,0xbf00a53b1519,0xb7009f3b1518,0xba00a33c1518,0xb2009d3c1517,0xb600a03d1517,0xae009a3d1516,0xa900963e1415,0xa100903e1414,0xa500943f1414,0x9e008e3f1413,0x9600883f1412,0x930086401411,0x8b0080401410,0x84007a40140f,0x80007741140e,0x77006f41130d,0x70006941130c,0x69006341130b,0x61005c41130a,0x5a0056411309,0x52004f411308,0x4b0048411307,0x430041411306,0x420040411206,0x3b0039411205,0x330032411204,0x210021401203,0x180017401202,0x3f1201,0x3e1202,0x3e1102,0x3d1103,0x3d1104,0x3c1106,0x3b1108,0x39100a,0x38100b,0x16001138100c,0x1c001537100d,0x21001a36100e,0x35002c36100f,0x27001e35100f,0x3a0030351010,0x2d0023341010,0x3f0033341011,0x410033330f12]
  | 12 => #[0x460037320f13,0x4b003b310f14,0x510040300f15,0x5700442f0f16,0x5d00482e0f17,0x5e00472d0e18,0x64004b2c0e19,0x6a004f2b0e1a,0x7000522a0e1b,0x7c005b2a0e1c,0x7700562a0d1c,0x710050290d1c,0x7d0059290d1d,0x82005c280d1e,0x820056280b1f,0x77004e280b1e,0x700047280a1e,0x6b0044290a1d,0x5e003b290a1c,0x6500412a0a1c,0x5900382a0a1b,0x5900362b091b,0x4b002c2b091a,0x5300342c091a,0x4e00312d0919,0x49002e2e0918,0x3c00232f0817,0x370020300816,0x32001d310815,0x2e001b320814,0x2a0018330813,0x260016340812,0x16000a350711,0x350710,0x130008360710,0x36070f,0x12000737070f,0x37070e,0x37070d,0x38070d,0x38070c,0x39070c,0x39060b,0x3a060a,0x3b0609,0x3b0608,0x3c0607,0x3c0606,0x3d0605,0x3d0504,0x3e0504,0x3e0503,0x3e0502,0x3f0501,0xa000a400401,0x120011400402,0x1a0018400403,0x21001e400404,0x280023400405,0x2e0028400406,0x34002c400407,0x3b0030400408,0x3e002c400309,0x43002e40030a]
  | 13 => #[0x49002f40030b,0x4e003040030c,0x54003040030d,0x51002e3f030e,0x57002f3f030f,0x5000213f020f,0x5500213f0210,0x4d001f3e0210,0x5200203e0211,0x5800203e0212,0x50001f3d0212,0x56001f3d0213,0x5b00203d0214,0x47000f3c0115,0x4c000f3c0116,0x44000e3b0116,0x49000e3b0117,0x41000d3a0117,0x47000e3a0118,0x3f000c390118,0x44000d390119,0x390019,0x38001a,0x37001a,0x37001b,0x36001b,0x36001c,0x35001c,0x35001d,0x34001d,0x33001d,0x33001e,0x2c011e,0x2b011e,0x2b011d,0x2b021c,0x2b021b,0x2c021a,0x2c0219,0x2c0319,0x2c0318,0x2d0318,0x2d0317,0x2e0316,0x2e0315,0x2f0315,0x2f0414,0x300414,0x300413,0x310412,0x320411,0x320410,0x33040f,0x34040e,0x34050e,0x35050d,0x35050c,0x36050c,0x36050b,0x37050a,0x380509,0x390508,0x390607,0x3a0606]
  | 14 => #[0x3b0605,0x3c0604,0x3c0603,0x3d0602,0x3e0601,0x3e0700,0x3f0700,0x400700,0x200020410701,0x230023410702,0x320031420703,0x370035420704,0x440041430805,0x4e004a440806,0x53004e440807,0x5d0056450808,0x620059450809,0x6b006046080a,0x71006346080b,0x79006947080c,0x7b006c47090c,0x80006f47090d,0x85007247090e,0x89007448090e,0x8e007748090f,0x930079480910,0x9b007c490911,0xa1007e490912,0xa30084490a12,0xa80086490a13,0xae0088490a14,0xb6008b4a0a15,0xb30089490a15,0xbb008c4a0a16,0xc1008d4a0a17,0xc6008d4a0a18,0xc70095490b18,0xcd0096490b19,0xd30097490b1a,0xd80098490b1b,0xdc0098480b1c,0xe000a0480c1c,0xe600a2480c1d,0xe400a1470c1d,0xea00a2470c1e,0xe800a1460c1e,0xe600a0450c1e,0xe900a8450d1e,0xf000a9450d1f,0xee00a9440d1f,0xec00a8430d1f,0xea00a7420d1f,0xed00ae420e1f,0xeb00ad410e1f,0xea00ac400e1f,0xe700aa3f0e1f,0xdd00a63e0e1e,0xdd00a93d0f1e,0xd600a63d0f1d,0xd200a43c0f1d,0xcf00a13b0f1d,0xc8009d3b0f1c,0xbd00973a0f1b,0xc0009b3a101b]
  | 15 => #[0xb800963a101a,0xb4009339101a,0xac008e391019,0xa00085381018,0x97007f381017,0x8f0079381016,0x91007c381116,0x890075381115,0x80006e381114,0x760067381113,0x6d005f381112,0x630056381111,0x58004d381110,0x4e004538120f,0x42003a38120e,0x33002c38120d,0x3e003739120d,0x2f002939120c,0x1b001639120b,0x3b1306,0x3c1305,0x3c1304,0x3d1302,0x3e1301,0x401400,0xd000d401401,0x260025411402,0x350035421403,0x3c003b421404,0x490047431405,0x4f004d431406,0x540052441406,0x5b0058441407,0x660062451408,0x70006c461409,0x77007246150a,0x7a007547150a,0x81007b47150b,0x8a008348150c,0x90008948150d,0x93008b49150d,0x9a009149150e,0xa300984a150f,0xac00a04b1510,0xb200a44b1511,0xb400a74c1511,0xbb00ab4c1512,0xbc00ad4c1612,0xc500b44d1613,0xcd00bb4e1614,0xd400bf4e1615,0xd600c14f1615,0xdc00c54f1616,0xe500cb501617,0xeb00cf501618,0xed00d1511618,0xf400d5511619,0xf500d6521619,0xfe00dd52171a,0x10600e253171b,0x10d00e553171c,0x11300e853171d,0x11500ea54171d,0x11e00f054181e]
  | 16 => #[0x12400f354181f,0x12300f253181f,0x12300f552191f,0x12200f451191f,0x11900ef50191e,0x11700ee4f191e,0x11000ea4f191d,0x10f00e84e191d,0x10d00e74d191d,0xfe00e04c1a1b,0xfd00de4b1a1b,0xf500d94b1a1a,0xf300d84a1a1a,0xec00d34a1a19,0xea00d1491a19,0xe300cc491a18,0xe100ca481a18,0xda00c5481a17,0xd800c3471a17,0xd100be471a16,0xce00bc461a16,0xb500a8441b13,0xad00a2441b12,0xa30099431b11,0x9c0092431b10,0x910089421b0f,0x890082421b0e,0x82007c421b0d,0x7e0078411b0d,0x760071411b0c,0x6f006a411b0b,0x670063411b0a,0x62005f401b0a,0x1c001b3f1c04,0x200013f1c03,0x3f1c02,0x3f1c01,0x3f1d00,0x401d00,0xe000e401d01,0x1a0019401d02,0x240024401d03,0x2e002d401d04,0x370036401d05,0x41003f401d06,0x4a0048401d07,0x570055411d08,0x60005d411d09,0x680064411d0a,0x97008f431e0f,0x990092441e0f,0xa10098441e10,0xab00a1451e11,0xb300a8451e12,0xbd00b0461e13,0xc400b6461e14,0xc600b9471e14,0xce00bf471e15,0xd000c1481e15,0xd700c6481e16,0xe100ce491e17,0xea00d54a1e18,0xf300dd4b1e19,0xfd00e44c1e1a]
  | 17 => #[0x12d0107521f1f,0x12f0108531f1f,0x1300109541f1f,0x132010a551f1f,0x1290105541f1e,0x12a0106551f1e,0x1220100541f1d,0x11a00fc541f1c,0x11900fa531f1c,0x11100f6531f1b,0x10800ef521f1a,0x10100ea521f19,0x10000e9511f19,0xf800e3511f18,0xf700e2501f18,0xef00dc501f17,0xa40097391f15,0xb100a23a1f16,0xe200ce4b1c17,0x690066451b08,0x620060451b07,0x3c1a04,0x3b1a05,0x43003b321911,0x4b0041311912,0x8a00762d1819,0x9500802d181a,0xbc009d2d171e,0xc000a02e171e,0xd100ad31161f,0xd500b032161f,0xce00ac36151d,0xd200af37151d,0xc900aa37151c,0xcd00ad38151c,0xc400a738151b,0xbd00a23b1419,0xb5009c3b1418,0xb800a03c1418,0xb1009a3c1417,0xb4009e3d1417,0xad00983d1416,0x9500863f1312,0x920084401311,0x8a007f401310,0x83007840130f,0x7f007641130e,0x60005b41120a,0x590055411209,0x51004e411208,0x4a0047411207,0xd000d401101,0x401100,0x3f1100,0x3f1101,0x3c1005,0x3c1006,0x3b1007,0x3b1008,0x3a1008,0x3a1009,0x160010370f0d,0x1c0015360f0e,0x320029360f0f]
  | 18 => #[0x23001a350f0f,0x37002c350f10,0x29001f340f10,0x3c0030340f11,0x470037310e14,0x4d003b300e15,0x53003f2f0e16,0x5800432e0e17,0x5f00452c0d19,0x6500492b0d1a,0x6b004d2a0d1b,0x7b004e280a1f,0x63003c29091d,0x56003329091c,0x5e00392a091c,0x5100302a091b,0x4100232b081a,0x4b002b2c081a,0x4600282d0819,0x4100252e0818,0x280013310715,0x230011320714,0x1e000e330713,0x1a000c340712,0x360610,0x36060f,0x37060f,0x37060e,0x37060d,0x38060d,0x38060c,0x39060c,0x3a050a,0x3b0509,0x3b0508,0x3c0507,0x3c0506,0x3d0505,0x3e0403,0x3e0402,0x3f0401,0x3f0400,0x400400,0x180016400303,0x1f001b400304,0x260020400305,0x2c0024400306,0x320027400307,0x38002a400308,0x3f002140020a,0x44002140020b,0x49002140020c,0x4d002140020d,0x4a00203f020e,0x3f00103e0110,0x4400103e0111,0x4800103e0112,0x40000f3d0112,0x45000f3d0113,0x4a00103d0114,0x3c0016,0x3b0016,0x3b0017,0x3a0017]
  | 19 => #[0x3a0018,0x390018,0xf000030011f,0x2f011f,0x2e011f,0x2d011f,0x2900062d021f,0x1600022c021f,0x2c021e,0x2b021e,0x2600072b031e,0x2b031d,0x2b031c,0x2b041b,0x2c041a,0x2c0419,0x2c0418,0x2d0418,0x2d0417,0x2e0516,0x2e0515,0x2f0515,0x2f0514,0x300514,0x300513,0x310512,0x320611,0x320610,0x33060f,0x34060e,0x35060d,0x35060c,0x36060c,0x36070b,0x37070a,0x380709,0x390708,0x390707,0x3a0706,0x3b0705,0x3b0805,0x3c0804,0x3c0803,0x3d0802,0x3e0801,0x3e0800,0x3f0800,0x400800,0x200020410801,0x240023410902,0x330032420903,0x380036420904,0x440041430905,0x4f004b440906,0x54004f440907,0x5e0058450908,0x64005d450a09,0x6e0065460a0a,0x730068460a0b,0x7c006f470a0c,0x820072470a0d,0x870076470a0e,0x8a0078480a0e,0x91007f480b0f]
  | 20 => #[0x970082480b10,0x9f0087490b11,0xa50089490b12,0xaa008c490b13,0xb0008e490b14,0xb800914a0b15,0xb80096490c15,0xc000994a0c16,0xc6009b4a0c17,0xcc009d4a0c18,0xca009c490c18,0xd0009d490c19,0xd800a6490d1a,0xde00a7490d1b,0xe300a8480d1c,0xe900a9480d1d,0xe700a8470d1d,0xea00af470e1d,0xf000b1470e1e,0xee00b0460e1e,0xed00af450e1e,0xf300b1450e1f,0xf100b0440e1f,0xef00af430e1f,0xf200b5430f1f,0xf100b4420f1f,0xef00b3410f1f,0xed00b2400f1f,0xea00b03f0f1f,0xed00b63f101f,0xe300b13e101e,0xe000af3d101e,0xd900ab3d101d,0xd500a93c101d,0xd200a63b101d,0xcb00a23b101c,0xcd00a63b111c,0xc2009f3a111b,0xba009a3a111a,0xb7009739111a,0xaf0092391119,0xa20088381118,0x9c0085381217,0x93007f381216,0x8b0078381215,0x820071381214,0x780069381213,0x6f0061381212,0x67005b381311,0x5c0052381310,0x50004738130f,0x44003c38130e,0x35002e38130d,0x40003939130d,0x32002c39130c,0x1e001939130b,0x39130a,0x3a1309,0x3a1409,0x3a1408,0x3b1407,0x3b1406,0x3c1405,0x3c1404]
  | 21 => #[0x3d1403,0x3d1402,0x3e1401,0x3f1400,0x3f1500,0x401500,0xd000d401501,0x260026411502,0x360035421503,0x3c003b421504,0x490048431505,0x50004e431506,0x550053441506,0x5b0059441507,0x660063451508,0x660063451608,0x71006d461609,0x77007346160a,0x7b007647160a,0x81007c47160b,0x8b008448160c,0x91008a48160d,0x94008d49160d,0x9b009249160e,0xa4009a4a160f,0xad00a14b1610,0xb300a64b1611,0xb600aa4c1711,0xbd00af4c1712,0xc600b64d1713,0xce00bc4e1714,0xd500c14e1715,0xd700c34f1715,0xde00c74f1716,0xe600ce501717,0xed00d2501718,0xef00d3511718,0xf500d7511719,0xf700da511819,0xf800db521819,0xff00df52181a,0x10800e553181b,0x10e00e853181c,0x11500ec53181d,0x11700ed54181d,0x11f00f454191e,0x12600f754191f,0x12500f653191f,0x12500f8521a1f,0x12300f7511a1f,0x11b00f2501a1e,0x11900f14f1a1e,0x11200ed4f1a1d,0x11000eb4e1a1d,0x10f00ea4d1a1d,0x10700e64d1a1c,0x10600e44c1a1c,0x10000e24c1b1b,0xfe00e14b1b1b,0xf700dc4b1b1a,0xf500da4a1b1a,0xee00d54a1b19,0xec00d3491b19,0xe400ce491b18]
  | 22 => #[0xe200cc481b18,0xdb00c7481b17,0xd900c5471b17,0xd200c0471b16,0xd000be461b16,0xc800b8461b15,0xbf00b0451b14,0xb700aa451b13,0xb600a9441c13,0xae00a3441c12,0xa4009a431c11,0x9d0094431c10,0x92008a421c0f,0x8a0083421c0e,0x7f0079411c0d,0x770072411c0c,0x6f006b411c0b,0x63005f401c0a,0x5a0057401c09,0x52004f401c08,0x3f1d02,0x3f1d01,0x680065411e0a,0x740070421e0b,0x7c0077421e0c,0x84007e421e0d,0x870081431e0d,0x8f0088431e0e,0x11b00fb501f1d,0x12300ff501f1e,0x1240101511f1e,0x1260102521f1e,0x11300ee441d1f,0x11500f0451d1f,0xf800de4b1c1a,0xf100d94b1c19,0xea00d44b1c18,0x95008e481b0d,0x8b0085471b0c,0x84007f471b0b,0x7a0076461b0a,0x730070461b09,0x6f006c451b09,0x401a00,0x3f1a00,0x3e1a00,0x3e1a01,0x3d1a02,0x3c1a03,0x19001236190c,0x19001235190c,0x1d001435190d,0x21001734190e,0x27002033190f,0x300028321910,0x6500572f1815,0x6b005c2e1816,0x7800672e1817,0x7e006c2d1818,0xa4008a2c171c,0xb200952d171d,0xae00922c171d,0xc700a42e161f,0xcb00a72f161f]
  | 23 => #[0xce00aa30161f,0xd600af33151f,0xcd00a933151e,0xd000ac34151e,0xd400af35151e,0xcb00a935151d,0xca00a938141c,0xc200a438141b,0xc600a739141b,0xc100a43a141a,0xab00953d1316,0xa700933e1315,0x9f008e3e1314,0xa400923f1314,0x9c008c3f1313,0x82007740120f,0x7e007441120e,0x76006e41120d,0x6f006841120c,0x68006241120b,0x490047411107,0x420040411106,0x3a0039411105,0x330032411104,0x210020401103,0x170017401102,0x3f1000,0x3f1001,0x3e1002,0x3d1003,0x3d1004,0x3b0f08,0x3a0f08,0x3a0f09,0x390f0a,0x380f0b,0x11000b380f0c,0x1d0014350e0f,0x330028350e10,0x240019340e10,0x38002b340e11,0x3d002f330e12,0x420033320e13,0x4e003a2f0d16,0x54003e2e0d17,0x5900412d0d18,0x6500462a0c1b,0x72004f2a0c1c,0x6b004a290c1c,0x74004628091f,0x68003e28091e,0x5a003329081d,0x4d002a29081c,0x5500302a081c,0x4700262a081b,0x50002d2b081b,0x3b001e2d0719,0x36001b2e0718,0x3100192f0717,0x2c0016300716,0xf0003320614,0x60000330613,0x340612,0x350611]
  | 24 => #[0x350610,0x37050f,0x37050e,0x37050d,0x38050d,0x38050c,0x39050c,0x39050b,0x3b0408,0x3c0407,0x3c0406,0x3d0405,0x3d0404,0x3e0404,0x3f0300,0x400300,0xa0009400301,0x110010400302,0x23001b400205,0x29001d400206,0x2f001f400207,0x340020400208,0x390021400209,0x3b001140010b,0x40001140010c,0x44001140010d,0x3f00113f010e,0x4300113f010f,0x4800113f0110,0x3e0011,0x3e0012,0x3d0012,0x3d0013,0x3d0014,0x3c0015,0x26000432011e,0x13000131011e,0x23000331011f,0x40000e2f021f,0x36000a2e021f,0x4a00162d031f,0x4100122c031f,0x34000d2c031e,0x33000f2b041d,0x1e00062b041c,0x1d00072c051a,0x2c0519,0x2c0518,0x2d0518,0x2d0517,0x2e0615,0x2f0615,0x2f0614,0x300614,0x300613,0x310612,0x320710,0x33070f,0x34070e,0x35070d,0x35070c,0x36070c,0x37080a,0x380809]
  | 25 => #[0x390808,0x390807,0x3a0806,0x3d0902,0x3e0901,0x3e0900,0x3f0900,0x400900,0x200020410901,0x330032420a03,0x380037420a04,0x450042430a05,0x50004c440a06,0x550050440a07,0x5f0059450a08,0x6f0067460b0a,0x74006b460b0b,0x7d0072470b0c,0x830075470b0d,0x890079470b0e,0x8c007c480b0e,0xa1008b490c11,0xa7008e490c12,0xac0090490c13,0xb20093490c14,0xba00974a0c15,0xc2009f4a0d16,0xc800a14a0d17,0xce00a34a0d18,0xcc00a2490d18,0xd200a4490d19,0xe100ae490e1b,0xe500af480e1c,0xec00b0480e1d,0xf100b7460f1e,0xef00b5450f1e,0xf600b7450f1f,0xf400b6440f1f,0xf400ba42101f,0xf200b941101f,0xf000b840101f,0xe300b33d111e,0xdb00b03d111d,0xd800ad3c111d,0xd500ab3b111d,0xc500a33a121b,0xbd009e3a121a,0xb9009b39121a,0xb10095391219,0xa5008c381218,0x960082381316,0x8d007b381315,0x840073381314,0x7a006c381313,0x710064381312,0x46003e38140e,0x37003138140d,0x42003b39140d,0x34002e39140c,0x21001c39140b,0x39140a,0x3c1505,0x3c1504,0x3d1503]
  | 26 => #[0x3d1502,0x3e1501,0x360035421603,0x3c003b421604,0x490048431605,0x50004e431606,0x550053441606,0x5c0059441607,0x8b008548170c,0x92008b48170d,0x95008e49170d,0x9b009349170e,0xa5009b4a170f,0xae00a24b1710,0xb400a74b1711,0xd800c54f1815,0xdf00c94f1816,0xe700d0501817,0xee00d4501818,0xf000d6511818,0x11000eb53191c,0x11700ef53191d,0x11900f054191d,0x12700f9531a1f,0x11b00f44f1b1e,0x11400ef4f1b1d,0x11200ee4e1b1d,0x11000ed4d1b1d,0x10900e84d1b1c,0x10700e74c1b1c,0xda00c7471c17,0xd300c1471c16,0xd100bf461c16,0xc900b9461c15,0xc000b1451c14,0xb800ab451c13,0x520050401d08,0x1c001c3f1d04,0x400043f1d03,0x71006e451e09,0x6a0067451e08,0x660063441e08,0x5f005d441e07,0x580056441e06,0x530051431e06,0x4b004a431e05,0x3e003d421e04,0x2f002e411e03,0x270027411e02,0xe000e401e01,0x401e00,0x3f1e00,0x3e1e01,0x3e1e02,0x3d1e03,0x200013d1e04,0xd000a3c1e05,0x1600113c1e06,0x1e00163b1e07,0x24001b3b1e08,0x2b00283b1e09,0x2a00203a1e09,0x2f002b3a1e0a,0xcc00b83b1d19]
  | 27 => #[0xd500be3b1d1a,0xd800c13c1d1a,0xe000c73c1d1b,0xe300ca3d1d1b,0xec00d03d1d1c,0xef00d33e1d1c,0xf700d93e1d1d,0xfa00db3f1d1d,0x10400e3401d1e,0x10600e5411d1e,0x10e00ea411d1f,0x11000ec421d1f,0x11200ed431d1f,0x11500ef461c1f,0x11700f0471c1f,0x10f00eb471c1e,0x11100ed481c1e,0x11200ee491c1e,0x10b00e9491c1d,0x10d00eb4a1c1d,0x10500e64a1c1c,0xfe00e14a1c1b,0x10000e34b1c1b,0xf000d74b1b19,0xe800d24b1b18,0xe100cd4b1b17,0xda00c74b1b16,0xd300c24b1b15,0xcc00bd4b1b14,0xc300b54a1b13,0xbc00b04a1b12,0xb500aa4a1b11,0xb300a8491b11,0xac00a2491b10,0xa5009d491b0f,0x9b0094481b0e,0x94008d481a0d,0x8a0085471a0c,0x84007f471a0b,0x790075461a0a,0x73006f461a09,0x6f006c451a09,0x680066451a08,0x620060451a07,0x5d005b441a07,0x560055441a06,0x4a0049431a05,0x440043431a04,0x360036421a03,0x260026411a02,0x200020411a01,0x401900,0x3f1900,0x3e1900,0x3e1901,0x3d1902,0x3c1903,0x3c1904,0x3b1905,0x3a1906,0x391907,0x40003391908,0xa0007381909,0x10000b37190a]
  | 28 => #[0x8000637180a,0xd000936180b,0x12000c36180c,0x12000c35180c,0x16000f35180d,0x1a001234180e,0x23001c33180f,0x2d0025321810,0x410038321811,0x48003e311812,0x4f0044301813,0x5c004f301714,0x5400472f1714,0x6200542f1715,0x6900592e1716,0x7500652e1717,0x7c00692d1718,0x8800732d1719,0x93007d2d171a,0x9e00852d171b,0x9b00822d161b,0x96007e2c161b,0xa100862c161c,0xb000922d161d,0xac008e2c161d,0xba00992d161e,0xbd009d2e161e,0xc400a02e151f,0xc800a32f151f,0xcb00a630151f,0xcf00a931151f,0xd000a832141f,0xd300ab33141f,0xca00a533141e,0xce00a834141e,0xd100ab35141e,0xc800a635141d,0xcc00a936141d,0xcf00ac37141d,0xc500a337131c,0xc800a638131c,0xc000a038131b,0xc300a339131b,0xbf00a13a131a,0xbb009f3b1319,0xb3009a3b1318,0xb4009a3c1218,0xad00943c1217,0xb100983d1217,0xa900933d1216,0xa500913e1215,0x9e008b3e1214,0xa2008f3f1214,0x9b008a3f1213,0x9300843f1212,0x900083401211,0x8f0080401111,0x88007b401110,0x80007540110f,0x7c007341110e,0x75006d41110d,0x6e006741110c,0x67006041110b,0x5f005a41110a]
  | 29 => #[0x5f005941100a,0x570053411009,0x50004c411008,0x490046411007,0x41003f411006,0x3a0038411005,0x330032411004,0x210020401003,0x170017401002,0xd000c400f01,0x400f00,0x3f0f00,0x3f0f01,0x3e0f02,0x3d0f03,0x3d0f04,0x3c0e05,0x3c0e06,0x3b0e07,0x3b0e08,0x3a0e08,0x3a0e09,0x390e0a,0x380e0b,0x60002380e0c,0x370d0d,0xd0006360d0e,0x2a0020360d0f,0x16000d350d0f,0x2f0023350d10,0x1d0013340d10,0x330027340d11,0x38002a330d12,0x380029320c13,0x3e002c310c14,0x430030300c15,0x4900342f0c16,0x4e00382e0c17,0x54003c2d0c18,0x4e00352d0b18,0x5400392c0b19,0x6c003c28081f,0x60003528081e,0x55002b28071e,0x50002829071d,0x41001f29071c,0x4b00262a071c,0x3b001c2a071b,0x3800182b061b,0x24000c2b061a,0x3300152c061a,0x2e00122d0619,0x2800102e0618,0x2f0517,0x300516,0x310515,0x320514,0x330513,0x340412,0x350411,0x350410,0x360410,0x36040f,0x37040f]
  | 30 => #[0x37040e,0x37040d,0x38040d,0x38040c,0x39040c,0x39030b,0x3a030a,0x3b0309,0x3b0308,0x3c0307,0x3c0306,0x3d0305,0x3d0204,0x3e0204,0x3e0203,0x3e0202,0x3f0201,0x3f0200,0x400200,0x80007400101,0xe000c400102,0x14000e400103,0x1a0010400104,0x1f0011400105,0x240011400106,0x290011400107,0x400007,0x400008,0x400009,0x40000a,0x40000b,0x40000c,0x40000d,0x3f000e,0x3f000f,0x3f0010,0x3e0010,0x4f001432021e,0x48001131021e,0x50001431021f,0x48001130021f,0x59001d2f031f,0x52001a2e031f,0x5600202c041f,0x4b001b2c041e,0x4200162b041e,0x3800152b051c,0x24000a2b051b,0x1b00082c0619,0x2c0618,0x1100032d0618,0x2d0617,0x2e0616,0x2f0714,0x300714,0x300713,0x310712,0x320711,0x33080f,0x34080e,0x35080d,0x35080c,0x36080c,0x36080b]
  | 31 => #[0x390907,0x3a0906,0x3b0905,0x3c0904,0x3c0903,0x3e0a00,0x3f0a00,0x400a00,0x200020410a01,0x240024410a02,0x50004d440b06,0x560052440b07,0x60005b450b08,0x65005f450b09,0x7f0074470c0c,0x840078470c0d,0x8a007b470c0e,0x8d007e480c0e,0x930082480c0f,0x980085480c10,0xae0095490d13,0xb40098490d14,0xbd009c4a0d15,0xba009a490d15,0xcf00a7490e18,0xd500aa490e19,0xdb00ac490e1a,0xe800b5480f1c,0xef00b7480f1d,0xed00b6470f1d,0xf300b8470f1e,0xf700bd44101f,0xf500bb43101f,0xf300bd40111f,0xf000bb3f111f,0xe600b63e111e,0xdb00b23c121d,0xd700af3b121d,0xd000ab3b121c,0xa7008f381318,0x9e0088381317,0x720066381412,0x68005d381411,0x5e0054381410,0x52004a38140f,0x39150a,0x3a1509,0x3a1508,0x3b1507,0x3b1506,0x3e1601,0x3f1600,0x401600,0xd000d401601,0x260026411602,0x670064451708,0x71006e461709,0x78007346170a,0x7b007747170a,0x82007d47170b,0xbe00b04c1812,0xc700b74d1813,0xcf00be4e1814,0xd600c34e1815]
  | 32 => #[0x10100e252191a,0x10900e853191b,0x12100f7541a1e,0x12800fb541a1f,0x11c00f5501b1e,0xe400ce481c18,0xdc00c9481c17,0x5b0058401d09,0x1a0019401e02,0x240024401e03,0x2e002d401e04,0x380037401e05,0x410040401e06,0x4a0048401e07,0x580056411e08,0x60005d411e09,0x970091481e0d,0x90008b481e0c,0x8d0088471e0c,0x860081471e0b,0x7b0078461e0a,0x85007b391d12,0x8f0083391d13,0x98008c391d14,0xa10093391d15,0xae009f3a1d16,0xb700a63a1d17,0xc000ad3a1d18,0xc300b13b1d18,0x10300e1401c1e,0x10500e2411c1e,0x10c00e7411c1f,0x10e00e9421c1f,0x11000ea431c1f,0x11200ec441c1f,0x11300ed451c1f,0x11100eb491b1e,0x10900e7491b1d,0x10b00e84a1b1d,0x10400e44a1b1c,0xfc00df4a1b1b,0xd900c64b1a16,0xd200c14b1a15,0xcb00bb4b1a14,0xc200b44a1a13,0xbb00af4a1a12,0xb400a94a1a11,0xb200a7491a11,0xab00a1491a10,0xa4009c491a0f,0x9b0093481a0e,0x83007e47190b,0x79007546190a,0x72006f461909,0x6f006b451909,0x680065451908,0x61005f451907,0x5d005b441907,0x560054441906,0x4a0049431905,0x440043431904,0x360036421903,0x260026411902,0x200020411901]
  | 33 => #[0x3f1800,0x3e1800,0x3e1801,0x3d1802,0x3c1803,0x3c1804,0x3b1805,0x3a1806,0x391807,0x391808,0x30002381809,0x37170a,0x5000336170b,0xa000636170c,0xa000635170c,0xe000935170d,0x12000c34170e,0x1f001833170f,0x290022321710,0x3e0035321711,0x46003b311712,0x4d0041301713,0x59004c301614,0x5100442f1614,0x6000512f1615,0x6600572e1616,0x7300622e1617,0x7900662d1618,0x8500702d1619,0x9000792d161a,0x98007f2d151b,0x94007b2c151b,0x9e00832c151c,0xad008f2d151d,0xa9008b2c151d,0xb700962d151e,0xb400922d141e,0xb800962e141e,0xc1009c2e141f,0xc5009f2f141f,0xc900a230141f,0xcc00a531141f,0xc900a131131f,0xcd00a432131f,0xd000a733131f,0xc700a233131e,0xcb00a534131e,0xce00a735131e,0xc600a235131d,0xc700a136121d,0xca00a437121d,0xc2009f37121c,0xc600a238121c,0xbd009d38121b,0xc100a039121b,0xb8009c3b1219,0xb600983b1119,0xae00933b1118,0xb200973c1118,0xab00913c1117,0xaf00953d1117,0xa700903d1116,0xa4008e3e1115,0x9c00893e1114]
  | 34 => #[0xa0008d3f1114,0x9700853f1013,0x90007f3f1012,0x8d007e401011,0x860079401010,0x7f007340100f,0x7b007141100e,0x74006b41100d,0x6c0064410f0c,0x65005e410f0b,0x5e0058410f0a,0x560052410f09,0x4f004b410f08,0x480045410f07,0x41003e410f06,0x3a0038410f05,0x320031410e04,0x20001f400e03,0x170016400e02,0xc000c400e01,0x400e00,0x3f0e00,0x3f0e01,0x3e0e02,0x3e0d02,0x3d0d03,0x3d0d04,0x3c0d05,0x3c0d06,0x3b0d07,0x3b0d08,0x3a0d08,0x3a0c09,0x390c0a,0x380c0b,0x380c0c,0x370c0d,0x360c0e,0x25001b360c0f,0x90003350c0f,0x2a001e350c10,0x340b10,0x28001b340b11,0x2d001f330b12,0x330023320b13,0x380026310b14,0x3d002a300b15,0x3c00272f0a16,0x42002a2e0a17,0x47002e2d0a18,0x4d00312c0a19,0x5300352b0a1a,0x62003228071f,0x56002728061f,0x48001f28061e,0x43001d29061d,0x31001029051d,0x16000429051c,0x2b000d2a051c,0x500002a051b,0x2b051a,0x2d0419,0x2e0418,0x2f0417]
  | 35 => #[0x300416,0x310415,0x320314,0x330313,0x340312,0x350311,0x350310,0x360310,0x36030f,0x37020f,0x37020e,0x37020d,0x38020d,0x38020c,0x39020c,0x39020b,0x3a020a,0x3b0209,0x3b0108,0x3c0107,0x3c0106,0x3d0105,0x3d0104,0x3e0104,0x3e0103,0x3e0102,0x3e0002,0x3f0001,0x3f0000,0x400000,0x400001,0x400002,0x400003,0x400004,0x400005,0x400006,0x56001936021b,0x5c001a36021c,0x56001835021c,0x6f002935031d,0x69002634031d,0x63002433031d,0x6a002633031e,0x65002332031e,0x5e002031031e,0x75003131041f,0x70002e30041f,0x6a002b2f041f,0x6400282e041f,0x5d00242d041f,0x6b00312d051f,0x65002d2c051f,0x5b00282c051e,0x5300242b051e,0x60002f2b061e,0x5500292b061d,0x4800212b061c,0x4600232b071b,0x4100212c071a,0x2f00152c0719,0x1200042c0718,0x2800112d0718,0x1f000c2d0817,0x1400062e0816]
  | 36 => #[0x2e0815,0x2f0815,0x2f0814,0x300814,0x300813,0x310812,0x320911,0x320910,0x33090f,0x34090e,0x35090d,0x35090c,0x36090c,0x360a0b,0x370a0a,0x380a09,0x390a08,0x390a07,0x3a0a06,0x3b0a05,0x3c0a04,0x3c0b03,0x3d0b02,0x3e0b01,0x3e0b00,0x3f0b00,0x400b00,0x200020410b01,0x250024410c02,0x340033420c03,0x390038420c04,0x460044430c05,0x51004e440c06,0x560053440c07,0x61005c450c08,0x660060450c09,0x71006a460d0a,0x77006e460d0b,0x800076470d0c,0x86007a470d0d,0x8b007e470d0e,0x8e0081480d0e,0x940085480d0f,0x9a0088480d10,0x9b008b480e10,0xa40091490e11,0xaa0095490e12,0xb00098490e13,0xb6009b490e14,0xbf00a04a0e15,0xbc009f490e15,0xc500a34a0e16,0xc700a74a0f16,0xcd00ab4a0f17,0xd300ad4a0f18,0xd100ac490f18,0xd700af490f19,0xdd00b1490f1a,0xe400b4490f1b,0xe600b949101b,0xeb00ba48101c,0xf100bc48101d,0xef00bb47101d,0xf600be47101e]
  | 37 => #[0xf400bc46101e,0xf700c246111e,0xf500c145111e,0xfc00c345111f,0xfa00c244111f,0xf800c143111f,0xf600c042111f,0xf900c542121f,0xf700c341121f,0xf500c240121f,0xf300c03f121f,0xe800ba3e121e,0xe500b83d121e,0xe000b83d131d,0xdd00b63c131d,0xda00b33b131d,0xd200ae3b131c,0xc700a63a131b,0xbe00a139141a,0xb5009b391419,0xa90092381418,0xa0008b381417,0x980084381416,0x8f007d381415,0x860076381414,0x870078381514,0x7e0070381513,0x740068381512,0x6a005f381511,0x5f0056381510,0x54004c38150f,0x48004038150e,0x39003338150d,0x44003d39150d,0x35003039150c,0x25002139160b,0x39160a,0x3a1609,0x3a1608,0x3b1607,0x3b1606,0x3c1605,0x3c1604,0x3d1603,0x3d1602,0x3e1701,0x3f1700,0x401700,0xe000d401701,0x260026411702,0x360035421703,0x3d003c421704,0x4a0048431705,0x50004f431706,0x560054441706,0x5c005a441707,0x670065451808,0x72006e461809,0x78007446180a,0x7c007847180a,0x82007d47180b,0x8c008648180c,0x93008c48180d,0x96008f49180d]
  | 38 => #[0x9c009449180e,0xa5009c4a180f,0xae00a44b1810,0xb500a94b1811,0xb700ab4c1811,0xbf00b24c1912,0xc800b94d1913,0xd100c04e1914,0xd700c54e1915,0xd900c74f1915,0xe000cb4f1916,0xe900d2501917,0xef00d6501918,0xf100d8511918,0xf800dc511919,0xfa00de521919,0x10200e5521a1a,0x10b00ea531a1b,0x11200ee531a1c,0x11900f2531a1d,0x11a00f3541a1d,0x12800fd531b1f,0x12700fb521b1f,0x12500fa511b1f,0x11300f14e1c1d,0x11200ef4d1c1d,0x10a00eb4d1c1c,0x10900e94c1c1c,0x10100e44c1c1b,0xf600dc4a1c1a,0xef00d74a1c19,0xed00d5491c19,0xe600d0491c18,0xb700aa441d13,0xaf00a4441d12,0xa5009b431d11,0x9d0095431d10,0x93008b421d0f,0x8b0084421d0e,0x80007a411d0d,0x780073411d0c,0x70006c411d0b,0x630060401d0a,0xfe00e64c1f1a,0x10700ec4d1f1b,0x10900ee4e1f1b,0x11000f34e1f1c,0x11200f44f1f1c,0x11900f94f1f1d,0x1f00173b1d08,0x2a00273b1d09,0x25001b3a1d09,0x2d002a3a1d0a,0x3d00393a1d0b,0x4b00463a1d0c,0x5700513a1d0d,0x4f0049391d0d,0x5b0055391d0e,0x66005f391d0f,0x710069391d10,0x7b0072391d11,0xcb00b63b1c19,0xd300bc3b1c1a,0xd600bf3c1c1a]
  | 39 => #[0xdf00c53c1c1b,0xe200c83d1c1b,0xea00ce3d1c1c,0xed00d13e1c1c,0xf500d63e1c1d,0xf800d93f1c1d,0x11000e9441b1f,0x11200ea451b1f,0x11300ec461b1f,0x11500ed471b1f,0x10d00e9471b1e,0x10f00ea481b1e,0x10200e14a1a1c,0xfb00dd4a1a1b,0xee00d54b1a19,0xe700d04b1a18,0xe000cb4b1a17,0xca00ba4b1914,0xc100b24a1913,0xba00ad4a1912,0xb300a84a1911,0xb100a5491911,0xaa00a0491910,0xa3009a49190f,0x9a009248190e,0x93008d48190d,0x8a008447190c,0x6e006a451809,0x61005f451807,0x5c005a441807,0x560054441806,0x4a0049431805,0x430043431804,0x360036421803,0x260026411802,0x200020411801,0x401800,0x3e1700,0x3d1702,0x3c1703,0x3c1704,0x3b1705,0x3a1706,0x391707,0x391708,0x381709,0x37160a,0x36160b,0x1000036160c,0x1000035160c,0x5000335160d,0xa000634160e,0x1b001433160f,0x26001e321610,0x3c0032321611,0x430038311612,0x4a003e301613,0x560049301514,0x4e00412f1514,0x5d004e2f1515,0x6300532e1516,0x70005f2e1517,0x7700632d1518,0x82006d2d1519]
  | 40 => #[0x8e00762d151a,0x8b00732d141a,0x96007b2d141b,0x9100772c141b,0x9c007f2c141c,0xaa008b2d141d,0xa600872c141d,0xb1008e2d131e,0xb500922e131e,0xbe00982e131f,0xc2009b2f131f,0xc6009e30131f,0xc3009a30121f,0xc6009d31121f,0xca00a032121f,0xcd00a333121f,0xc5009e33121e,0xc800a034121e,0xc9009f35111e,0xc0009a35111d,0xc4009d36111d,0xc700a037111d,0xbf009b37111c,0xc3009e38111c,0xbb009938111b,0xbf009c39111b,0xb400953b1019,0xac00903b1018,0xb000933c1018,0xa8008e3c1017,0xac00923d1017,0xa5008d3d1016,0xa000883e0f15,0x9800833e0f14,0x9d00873f0f14,0x9500823f0f13,0x8e007d3f0f12,0x8c007c400f11,0x850077400f10,0x7d0071400f0f,0x7c006f400e0f,0x79006d410e0e,0x720068410e0d,0x6b0062410e0c,0x64005c410e0b,0x5d0057410e0a,0x560051410e09,0x4e004a410e08,0x470044410e07,0x470043410d07,0x40003d410d06,0x390037410d05,0x320030410d04,0x1f001f400d03,0x160016400d02,0xc000c400d01,0x400c00,0x3f0c00,0x3f0c01,0x3e0c02,0x3d0c03,0x3d0c04,0x3c0c05,0x3c0c06]
  | 41 => #[0x3c0b06,0x3b0b07,0x3b0b08,0x3a0b08,0x3a0b09,0x390b0a,0x380b0b,0x380b0c,0x370a0d,0x360a0e,0x17000d360a0f,0x350a0f,0x1c0010350a10,0x340a10,0x210014340a11,0x260018330a12,0x2c001b320a13,0x280017310914,0x2e001b300915,0x34001e2f0916,0x3a00222e0917,0x3f00262d0918,0x36001c2d0818,0x3b00202c0819,0x46001a28051f,0x36001228051e,0x15000328041e,0x5000029041d,0x29041c,0x2a041c,0x2a041b,0x2b031b,0x2b031a,0x2c031a,0x2d0319,0x2e0318,0x2f0217,0x300216,0x310215,0x320214,0x330213,0x340112,0x350111,0x350110,0x360110,0x36010f,0x37010f,0x37010e,0x37010d,0x38010d,0x38000c,0x39000c,0x39000b,0x3a000a,0x3b0009,0x3b0008,0x3c0007,0x3c0006,0x3d0005,0x3d0004,0x3e0004,0x3e0003,0x5a001f3c0215,0x5f001f3c0216]
  | 42 => #[0x59001e3b0216,0x65002b3a0317,0x6b002c3a0318,0x66002a390318,0x6c002b390319,0x6c002b38031a,0x67002837031a,0x79003737041b,0x74003536041b,0x7a003736041c,0x75003435041c,0x7c003635041d,0x77003434041d,0x71003133041d,0x79003433041e,0x7f003e32051e,0x79003b31051e,0x81003d31051f,0x7c003b30051f,0x7700382f051f,0x8100432f061f,0x7c00402e061f,0x76003d2d061f,0x7100392c061f,0x7a00442c071f,0x71003e2c071e,0x6a003a2b071e,0x5f00342b071d,0x68003d2b081d,0x5d00362b081c,0x4500292c0919,0x34001c2c0918,0x2d00172d0917,0x2500122e0916,0x2e0915,0x1c000d2f0915,0x2f0a14,0x210011300a14,0x300a13,0x310a12,0x320a11,0x320a10,0x330a0f,0x340a0e,0x340b0e,0x350b0d,0x350b0c,0x360b0c,0x360b0b,0x370b0a,0x380b09,0x390b08,0x390c07,0x3a0c06,0x3b0c05,0x3c0c04,0x3c0c03,0x3d0c02,0x3e0c01,0x3e0c00,0x3f0d00,0x400d00,0x200020410d01,0x250024410d02]
  | 43 => #[0x340033420d03,0x3a0038420d04,0x460044430d05,0x52004f440e06,0x580054440e07,0x62005e450e08,0x680062450e09,0x72006b460e0a,0x780070460e0b,0x810077470e0c,0x87007c470e0d,0x8e0082470f0e,0x910085480f0e,0x970089480f0f,0x9d008d480f10,0xa60094490f11,0xac0098490f12,0xb2009b490f13,0xb8009f490f14,0xba00a2491014,0xc200a84a1015,0xc000a6491015,0xc800ab4a1016,0xcf00af4a1017,0xd500b24a1018,0xd300b0491018,0xd900b3491019,0xe200ba49111a,0xe800bd49111b,0xed00bf48111c,0xf400c248111d,0xf200c047111d,0xf400c547121d,0xfb00c847121e,0xf900c746121e,0xf800c645121e,0xfe00c845121f,0xfd00c744121f,0xfb00c643121f,0xfc00c942131f,0xfa00c841131f,0xf800c740131f,0xf500c53f131f,0xeb00bf3e131e,0xed00c33e141e,0xea00c03d141e,0xe300bc3d141d,0xe000b93c141d,0xdc00b73b141d,0xd500b23b141c,0xc900aa3a141b,0xcb00ad3a151b,0xc000a439151a,0xb7009e391519,0xab0094381518,0xa2008e381517,0x990087381516,0x910080381515,0x920082381615,0x89007a381614,0x800072381613,0x76006a381612,0x6c0061381611,0x610058381610]
  | 44 => #[0x56004d38160f,0x49004238160e,0x3b003538160d,0x45003f39160d,0x37003239160c,0x27002339170b,0x39170a,0x3a1709,0x3a1708,0x3b1707,0x3b1706,0x3c1705,0x3d1703,0xe000e401801,0x3d003c421804,0x51004f431806,0x7c007847190a,0x8d008748190c,0x96008f49190d,0x9d009549190e,0xa6009d4a190f,0xaf00a54b1910,0xb600aa4b1911,0xb800ad4c1911,0xc900ba4d1a13,0xd200c24e1a14,0xd800c74e1a15,0xda00c84f1a15,0xe100cd4f1a16,0xea00d4501a17,0xf100d8501a18,0xf300da511a18,0xf900df511a19,0xfb00e0521a19,0x11300f1531b1c,0x11a00f5531b1d,0x11c00f6541b1d,0x12300fa541b1e,0x12a00fe541b1f,0x12a0100531c1f,0x12800fe521c1f,0x12700fd511c1f,0x11e00f8501c1e,0x11c00f64f1c1e,0x11500f24f1c1d,0xf800de4a1d1a,0xf000d94a1d19,0xee00d7491d19,0xe700d2491d18,0xe500d0481d18,0xde00cb481d17,0xdb00c9471d17,0xd400c3471d16,0xd200c1461d16,0xca00bb461d15,0xc100b3451d14,0xb900ad451d13,0x5b0059401e09,0x530050401e08,0x1d001c3f1e04,0x600053f1e03,0x3f1e02,0x3f1e01,0xb300a9451f12]
  | 45 => #[0xbd00b2461f13,0xc500b8461f14,0xc700ba471f14,0xcf00c0471f15,0xd100c2481f15,0xd800c8481f16,0xe200d0491f17,0xeb00d74a1f18,0xf500de4b1f19,0x3e1d01,0x3e1d02,0x3d1d03,0x3d1d04,0x700053c1d05,0x11000c3c1d06,0x1800123b1d07,0x84007a391c12,0x8d0082391c13,0x97008a391c14,0xa00092391c15,0xad009d3a1c16,0xb600a43a1c17,0xbe00ab3a1c18,0xc200af3b1c18,0xf300d43e1b1d,0xf600d63f1b1d,0x10100de401b1e,0x10300e0411b1e,0x10b00e5411b1f,0x10c00e6421b1f,0x10e00e8431b1f,0x11100e9461a1f,0x11300ea471a1f,0x10c00e6471a1e,0x10d00e7481a1e,0x10f00e9491a1e,0x10800e4491a1d,0x10900e64a1a1d,0xed00d24b1919,0xe600ce4b1918,0xdf00c94b1917,0xd800c44b1916,0xd100bf4b1915,0xc000b14a1813,0xb900ac4a1812,0xb200a64a1811,0xb000a4491811,0xa9009f491810,0xa3009949180f,0x99009148180e,0x89008347180c,0x6d006a451709,0x61005e451707,0x430042431704,0x200020411701,0x3e1600,0x3c1603,0x3b1605,0x3a1606,0x391607,0x391608,0x381609,0x37150a,0x36150b]
  | 46 => #[0x36150c,0x35150c,0x35150d,0x34150e,0x15000e33150f,0x210019321510,0x39002f321511,0x400035311512,0x440038301413,0x540046301414,0x4b003e2f1414,0x5a004b2f1415,0x6100502e1416,0x6e005b2e1417,0x7400602d1418,0x80006a2d1419,0x7d00662d1319,0x88006f2d131a,0x9300782d131b,0x8e00732c131b,0x99007b2c131c,0xa700872d131d,0xa300832c131d,0xa400832d121d,0xae008a2d121e,0xb2008d2e121e,0xbb00942e121f,0xbf00972f121f,0xbc00922f111f,0xbf009530111f,0xc3009831111f,0xc7009b32111f,0xca009e33111f,0xbe009433101e,0xc2009734101e,0xc6009a35101e,0xbd009535101d,0xc1009836101d,0xc5009b37101d,0xbd009737101c,0xc0009a38101c,0xbd0095380f1c,0xb50090380f1b,0xb90094390f1b,0xb500923a0f1a,0xb100913b0f19,0xaa008c3b0f18,0xae008f3c0f18,0xa6008a3c0f17,0xa8008a3d0e17,0xa000863d0e16,0x9d00853e0e15,0x9600803e0e14,0x9b00843f0e14,0x93007f3f0e13,0x8c007a3f0e12,0x8a0079400e11,0x880077400d11,0x810072400d10,0x7a006d400d0f,0x77006b410d0e,0x700066410d0d,0x690060410d0c,0x63005b410d0b]
  | 47 => #[0x610059410c0b,0x5a0054410c0a,0x54004e410c09,0x4d0048410c08,0x460042410c07,0x3f003c410c06,0x380036410c05,0x310030410c04,0x1f001e400c03,0x1f001e400b03,0x160015400b02,0xc000c400b01,0x3f0b01,0x3e0b02,0x3e0a02,0x3d0a03,0x3d0a04,0x3c0a05,0x3c0a06,0x3b0a07,0x3b0a08,0x3a0a08,0x3a0a09,0x390a0a,0x39090a,0x38090b,0x38090c,0x37090d,0x36090e,0x35090f,0x340810,0x340811,0xb0003330812,0x150008320813,0x1c000c310814,0x230011300815,0x2900152f0816,0x21000d2e0717,0x3500182b071a,0x2b000f2a061b,0x3e001a2a061c,0x32001329061c,0x2f000c28041f,0x28031f,0x28031e,0x29031d,0x29021d,0x29021c,0x2a021c,0x2a021b,0x2b021a,0x2d0119,0x2e0118,0x2f0117,0x300116,0x310015,0x320014,0x330013,0x340012,0x350011,0x350010,0x360010,0x36000f,0x37000f]
  | 48 => #[0x37000e,0x37000d,0x38000d,0x5c00303f0310,0x55002d3e0310,0x5b002e3e0311,0x61002f3e0312,0x6e003c3d0414,0x6e003a3c0415,0x74003c3c0416,0x6e00393b0416,0x75003b3b0417,0x6f00383a0417,0x75003a3a0418,0x700037390418,0x760039390419,0x7f0045390519,0x80004438051a,0x7b004237051a,0x82004437051b,0x7d004136051b,0x84004336051c,0x7f004135051c,0x8f004e35061d,0x8a004c34061d,0x85004933061d,0x8d004c33061e,0x88004932061e,0x83004631061e,0x93005431071f,0x8e005130071f,0x8a004e2f071f,0x85004b2e071f,0x8c00542e081f,0x8800512d081f,0x82004d2c081f,0x7900482c081e,0x7300442b081e,0x7b004c2b091e,0x7000462b091d,0x65003f2b091c,0x60003e2b0a1b,0x3d00252c0a18,0x3700212d0a17,0x3800242e0b16,0x2100112e0b15,0x31001f2f0b15,0x1600092f0b14,0x2a001a300b14,0x300b13,0x310b12,0x320c11,0x320c10,0x330c0f,0x340c0e,0x350c0d,0x350c0c,0x360c0c,0x360c0b,0x370c0a,0x370d0a,0x380d09,0x390d08,0x390d07]
  | 49 => #[0x3a0d06,0x3b0d05,0x3c0d04,0x3c0e03,0x3d0e02,0x3e0e01,0x3e0e00,0x200020410e01,0x250025410e02,0x340033420e03,0x340034420f03,0x3a0039420f04,0x470045430f05,0x520050440f06,0x580055440f07,0x63005f450f08,0x690064450f09,0x72006c460f0a,0x780071460f0b,0x79007246100b,0x83007a47100c,0x89007f47100d,0x8f008447100e,0x92008748100e,0x98008b48100f,0x9e008f481010,0xa70096491011,0xad009a491012,0xaf009d491112,0xb500a1491113,0xbb00a5491114,0xc400ab4a1115,0xc200a9491115,0xca00af4a1116,0xd100b24a1117,0xd700b64a1118,0xd700b7491218,0xdd00bb491219,0xe400be49121a,0xeb00c249121b,0xef00c348121c,0xf600c648121d,0xf700ca47131d,0xfe00cd47131e,0xfc00cb46131e,0xfa00ca45131e,0x10100cd45131f,0xff00cc44131f,0x10200d044141f,0x10000cf43141f,0xfe00ce42141f,0xfc00cc41141f,0xfa00cb40141f,0xf800c93f141f,0xfa00cd3f151f,0xef00c63e151e,0xed00c43d151e,0xe500c03d151d,0xe200bd3c151d,0xdf00ba3b151d,0xd700b53b151c,0xcd00b03a161b,0xc200a739161a,0xb900a1391619]
  | 50 => #[0xad0097381618,0xa40090381617,0x9b0089381616,0x940084381715,0x8b007c381714,0x810074381713,0x77006c381712,0x6d0063381711,0x63005a381710,0x57004f38170f,0x4b004438170e,0x3d003738170d,0x47004139170d,0x39003439170c,0x29002539180b,0xb000839180a,0x300023a1809,0x3a1808,0x3b1807,0x3b1806,0x3c1805,0x3d1803,0xe000e401901,0x3d003c421904,0x51004f431906,0x7d0079471a0a,0x8d0088481a0c,0x970090491a0d,0x9e0096491a0e,0xa7009e4a1a0f,0xb000a64b1a10,0xb700ab4b1a11,0xb900ae4c1a11,0xc000b34c1a12,0xdb00ca4f1b15,0xe200cf4f1b16,0xeb00d6501b17,0xf200da501b18,0xf400dc511b18,0xfb00e1511b19,0xfc00e2521b19,0x10300e7521b1a,0x10c00ed531b1b,0x11d00f9541c1d,0x12400fd541c1e,0x12c0101541c1f,0x11e00f94f1d1e,0x11500f34e1d1d,0x11300f24d1d1d,0x10c00ed4d1d1c,0x10a00ec4c1d1c,0x10300e74c1d1b,0xb800ac441e13,0xb000a5441e12,0xa6009c431e11,0x9e0096431e10,0x94008c421e0f,0x8c0085421e0e,0x81007b411e0d,0x790074411e0c,0x70006c411e0b,0x640061401e0a,0x460045411b06,0x4e004c411b07]
  | 51 => #[0x570054411b08,0x630060421b09,0x6b0067421b0a,0x760072431b0b,0x7e0078431b0c,0x7e0079431c0c,0x890083441c0d,0x900089441c0e,0x9b0093451c0f,0xa20099451c10,0xa5009c461c10,0xac00a2461c11,0xb300a8461c12,0xb600aa471c12,0xbd00b0471c13,0xc700b8481c14,0xd000c0491c15,0xd700c5491c16,0xd900c74a1c16,0xe000cd4a1c17,0xec00d54c1c18,0xf300db4c1c19,0xf500dc4d1c19,0xfc00e14d1c1a,0xfe00e34e1c1a,0x10500e84e1c1b,0x10800eb4f1d1b,0x11100f1501d1c,0x11a00f7511d1d,0x12400fe531d1e,0x12c0102531d1f,0x12d0104541d1f,0x12f0105551d1f,0x1270101551d1e,0x11f00fb541d1d,0x11800f7541d1c,0x11600f6531d1c,0x10f00f1531d1b,0xed00d94f1e17,0xca00be4c1e13,0xc100b64b1e12,0xb800ae4a1e11,0x82007e461e0b,0x780074451e0a,0x450044421e05,0x3e1e03,0xd000a3d1e05,0x1e00163c1e07,0x2800263c1e08,0x3b00373b1e0a,0x4800443b1e0b,0x54004f3b1e0c,0x5f005a3b1e0d,0x63005d3a1e0e,0x6e00673a1e0f,0x7800703a1e10,0x8200793a1e11,0x9000863b1e12,0x99008e3b1e13,0xa200963b1e14,0xab009d3b1e15,0xb400a43b1e16,0xb700a83c1e16,0xc000af3c1e17]
  | 52 => #[0xc800b63c1e18,0xcc00b93d1e18,0xd400c03d1e19,0xd300be3d1d19,0xde00c73e1d1a,0xe600cd3e1d1b,0xe900d03f1d1b,0xf100d63f1d1c,0xf400d8401d1c,0xfc00de401d1d,0xfe00e0411d1d,0x10000e1421d1d,0x10800e6421d1e,0x10a00e8431d1e,0x11a00f4481d1f,0x11c00f5491d1f,0x11d00f74a1d1f,0x11600f24a1d1e,0x11700f44b1d1e,0x11000ef4b1d1d,0x11200f04c1d1d,0xfa00e04c1c1a,0xe400d04c1c17,0xdd00cb4c1c16,0xd600c64c1c15,0xcf00c04c1c14,0xc600b94b1c13,0xbf00b34b1c12,0xaf00a64a1c10,0x9e0097491b0e,0x8e0088481b0c,0x50004f441b05,0x5a004f311913,0x6d0060301915,0x7400652f1916,0x80006f2f1917,0x8b00792f1918,0x8600742e1918,0x8f007b2e1819,0x9a00842e181a,0xa4008c2e181b,0xaf00942e181c,0xb9009c2e181d,0xc600a72f181e,0xc400a42f171e,0xc700a730171e,0xdb00b534161f,0xdf00b835161f,0xd900b536161e,0xdc00b837161e,0xd700b538161d,0xdb00b839161d,0xd300b23a151c,0xcf00b03b151b,0xd200b33c151b,0xca00ae3c151a,0xce00b13d151a,0xc600ab3d1519,0xc200a93e1518,0xba00a43e1517,0xbc00a43f1417,0xb4009f3f1416,0xb1009d401415,0xa90098401414]
  | 53 => #[0xa50095411413,0x9d008f411412,0x960089411411,0x8f0083411410,0x8d0082411310,0x89007f42130f,0x82007942130e,0x7b007342130d,0x74006d42130c,0x6d006742130b,0x66006142130a,0x5e005a421309,0x570054421308,0x50004d421307,0x50004d421207,0x2c002c411203,0x3e1101,0x3c1104,0x391009,0x38100a,0x37100c,0x36100d,0x35100e,0xf000834100f,0x13000b330f10,0x2f0024330f11,0x350029320f12,0x3c002e310f13,0x420032300f14,0x4800372f0f15,0x4f003c2e0f16,0x50003b2d0e17,0x5700402c0e18,0x76004c290a1e,0x7100492a0a1d,0x6c00472b0a1c,0x60003c2c091b,0x5b003a2d091a,0x5700382e0919,0x5200352f0918,0x5a003c300918,0x46002b300817,0x4f0032310817,0x420029310816,0x3e0027320815,0x3b0025330814,0x370024340813,0x2d001a350712,0x2a001a360711,0x29001a370710,0x28001a38070f,0x11000838070e,0x13000a39070d,0x16000d3a070c,0x3a060b,0x3b060a,0x3c0608,0x3d0606,0x3f0502,0x3200243f0309,0x3900273f030a,0x3f00293f030b,0x46002c3f030c,0x4c002d3f030d]
  | 54 => #[0x4300283e030d,0x49002a3e030e,0x4f002c3e030f,0x47001f3e020f,0x44001d3d0210,0x4b001e3d0211,0x42001a3c0211,0x48001c3c0212,0x46001a3b0213,0x4d001c3b0214,0x35000b3a0115,0x3b000c3a0116,0x310009390116,0x38000b390117,0x2d0008380117,0x350009380118,0x2a0006370118,0x320008370119,0x370019,0x36001a,0x35001a,0x35001b,0x34001b,0x33001c,0x32001d,0x31001d,0x30001e,0x2f001e,0x2b001f,0x2a001f,0x2a001e,0x2a001d,0x2a001c,0x2a001b,0x2b011a,0x2b0119,0x36030b,0x37030a,0x280027410603,0x470041430606,0x56004c440608,0x66005945070a,0x74006146070c,0x86006847070f,0x8b0069470710,0x8e0070470810,0x960073480811,0x9b0075480812,0xa10075480813,0xa60076480814,0xab0077480815,0xae0080480915,0xb40081480916,0xb90082480917,0xbf0083480918,0xc40083480919,0xc20082470919,0xcb008d470a1a,0xd1008d470a1b,0xcf008d460a1b,0xd5008e460a1c,0xd8008e450a1d,0xda0096440b1d,0xe00097440b1e]
  | 55 => #[0xde0096430b1e,0xe20096420b1f,0xe10096410b1f,0xe0009c3f0c1f,0xdd009a3e0c1f,0xd900983d0c1f,0xdd00a03d0d1f,0xda009e3c0d1f,0xd3009b3c0d1e,0xd000993b0d1e,0xcd00973a0d1e,0xc500943a0d1d,0xc20091390d1d,0xc50097390e1d,0xbe0093390e1c,0xba0090380e1c,0xb2008c380e1b,0xae0089370e1b,0xa60084370e1a,0x9e007f370e19,0x940079360f18,0x8c0073360f17,0x82006c360f16,0x790065360f15,0x6f005d360f14,0x650055360f13,0x5d004f361012,0x510045361011,0x4e0043371010,0x41003737100f,0x31002937100e,0x38110b,0x391109,0x3a1107,0x3b1105,0x3c1203,0x350034421203,0x3b003a421204,0x420041431304,0x5f005c451307,0x7f007947130b,0x89008148130c,0x92008949130d,0x9c00924a140e,0xa500994b140f,0xbc00ac4d1412,0xcb00b64e1414,0xd100bb4e1415,0xfa00d752151a,0x10100da52151b,0x10300dd52161b,0x10900e052161c,0x11800e853161e,0x11d00e952161f,0x11e00ec51171f,0x11c00eb50171f,0x11b00ea4f171f,0x11d00ee4f181f,0x11400e94e181e,0x11200e84d181e,0x10900e34c181d,0x10100dd4b181c,0xff00dc4a181c,0xf800d74a181b]
  | 56 => #[0xf600d649181b,0xef00d149181a,0xf000d449191a,0xee00d248191a,0xe700cd481919,0xe500cb471919,0xde00c6471918,0xdc00c5461918,0xd400bf461917,0xcb00b8451916,0xc100b0441915,0xba00ab441914,0xb700a8431914,0xb000a2431913,0xa6009a421912,0x9e0094421911,0x98008e421a10,0x95008c411a10,0x8d0085411a0f,0x85007e411a0e,0x7a0074401a0d,0x72006d401a0c,0x6a0065401a0b,0x5b00573f1a0a,0x52004e3f1a09,0x4800463f1a08,0x3f003d3f1a07,0x3400333f1a06,0x2900283f1a05,0x1b001a3f1a04,0x470045411d06,0x4f004d411d07,0x640061421d09,0x6c0068421d0a,0x770073431d0b,0x7f007a431d0c,0x8a0084441d0d,0x91008a441d0e,0x9c0094451d0f,0xa3009a451d10,0xa6009d461d10,0xad00a3461d11,0xb400a9461d12,0xb700ab471d12,0xbe00b1471d13,0xc800b9481d14,0xc900bb481e14,0xd200c3491e15,0xd900c8491e16,0xdb00ca4a1e16,0xe300d04a1e17,0xe500d24b1e17,0xec00d74b1e18,0xee00d94c1e18,0xf500de4c1e19,0xf700e04d1e19,0xfe00e54d1e1a,0x10000e74e1e1a,0x10900ed4f1e1b,0x11200f4501e1c,0x11b00fa511e1d,0x1260101531e1e,0xee00db4f1f17,0xcb00bf4c1f13]
  | 57 => #[0xc200b74b1f12,0xb800af4a1f11,0x83007f461f0b,0x780075451f0a,0x460045421f05,0xe000c93e1e1a,0xe800cf3e1e1b,0xeb00d23f1e1b,0xf300d83f1e1c,0xf600da401e1c,0xfe00e0401e1d,0x10000e2411e1d,0x10200e3421e1d,0x10a00e9421e1e,0xae00a54a1b10,0x15000e36190b,0x5e0052301814,0x6b005d301815,0x7100622f1816,0x7d006d2f1817,0x8900762f1818,0x8400712e1818,0xa200892e171b,0xac00912e171c,0xb600992e171d,0xdc00b535151f,0xd700b236151e,0xda00b537151e,0xd500b238151d,0xd800b539151d,0xd100af3a141c,0xcd00ad3b141b,0xd000b03c141b,0xc800ab3c141a,0xcc00ae3d141a,0xc400a83d1419,0xc000a63e1418,0xb800a13e1417,0xb3009c3f1316,0xaf009b401315,0xa80095401314,0xa30092411313,0x9c008d411312,0x950087411311,0x8c0080411210,0x88007d42120f,0x81007742120e,0x7a007242120d,0x73006c42120c,0x6c006642120b,0x65006042120a,0x5e0059421209,0x570053421208,0x4f004c421107,0x2c002b411103,0x3e1001,0x3c1004,0x3b1006,0x390f09,0x380f0a,0x370f0c,0x360f0d,0x350f0e,0x340e0f]
  | 58 => #[0x330e10,0x2a001f330e11,0x310024320e12,0x370029310e13,0x3d002d300e14,0x4400322f0e15,0x4500312e0d16,0x4b00362d0d17,0x51003a2c0d18,0x6000432b0c1a,0x6f004329091e,0x6200382a081d,0x5800342c081b,0x5300322d081a,0x4f002f2e0819,0x4600262e0719,0x4100242f0718,0x4b002b300718,0x3d0022300717,0x47002a310717,0x390020310716,0x36001e320715,0x270013330614,0x240011340613,0x220011350612,0x200010360611,0x200011370610,0x12000738050f,0x38050e,0x39050d,0x3a050c,0x3a050b,0x3b050a,0x3c0408,0x3d0406,0x3f0402,0x2d001b3f0209,0x33001d3f020a,0x3a001e3f020b,0x3000103f010b,0x3500103f010c,0x3a00103f010d,0x2f000e3e010d,0x35000f3e010e,0x3a000f3e010f,0x35000d3d0110,0x3b000e3d0111,0x3c0011,0x3c0012,0x3b0013,0x3b0014,0x3a0015,0x3a0016,0x390016,0x390017,0x380017,0x380018,0x370018,0x2c011f,0x2b011f,0x2b021f,0x2a021f,0x2a021e,0xd00002a031e]
  | 59 => #[0x2a031d,0x2a031c,0x2b041a,0x2b0419,0x2a0028410903,0x490046430906,0x590053440908,0x6a0061450a0a,0x79006c460a0c,0x8d0078470a0f,0x92007b470a10,0x94007f470b10,0x9c0085480b11,0xa20087480b12,0xa8008a480b13,0xae008c480b14,0xb3008e480b15,0xb60094480c15,0xbc0096480c16,0xc20098480c17,0xc8009a480c18,0xce009c480c19,0xcb009b470c19,0xd1009d470c1a,0xda00a5470d1b,0xd800a4460d1b,0xdf00a6460d1c,0xe300a6450d1d,0xe400ac440e1d,0xeb00ae440e1e,0xe900ad430e1e,0xe700ae3e0f1f,0xe400ac3d0f1f,0xe100aa3c0f1f,0xe400b03c101f,0xdd00ac3c101e,0xda00aa3b101e,0xd600a83a101e,0xcf00a43a101d,0xcb00a139101d,0xc4009d39101c,0xb7009637111b,0xaf009037111a,0xa7008a371119,0x9a0080361118,0x93007d361217,0x8a0076361216,0x81006e361215,0x770067361214,0x6d005e361213,0x620055361212,0x56004b361211,0x54004a371310,0x48003f37130f,0x39003237130e,0x27002037130d,0x22001c38130c,0x38130b,0x391309,0x391409,0x3a1407,0x3b1405,0x3c1403,0x430042431504]
  | 60 => #[0x60005d451507,0x9d00944a160e,0xa6009c4b160f,0xb500a84c1611,0xbf00b14d1712,0x10600e352181b,0x10d00e752181c,0x11c00ef53181e,0x11e00f353191e,0x12000f250191f,0x12200f6501a1f,0x12000f54f1a1f,0x11700ef4e1a1e,0x11600ee4d1a1e,0x10d00e94c1a1d,0x10400e34b1a1c,0xf900db491a1b,0xf200d6491a1a,0xf300d8491b1a,0xf100d7481b1a,0xea00d2481b19,0xe800d0471b19,0xe000cb471b18,0xde00c9461b18,0xd700c3461b17,0xcd00bc451b16,0xc400b4441b15,0xbc00ae441b14,0xba00ab431b14,0xb200a5431b13,0xa8009d421b12,0xa00096421b11,0x990090421b10,0x96008d411b10,0x8f0087411c0f,0x870080411c0e,0x7c0076401c0d,0x73006e401c0c,0x6b0067401c0b,0x5c00583f1c0a,0x5300503f1c09,0x4900473f1c08,0x40003e3f1c07,0x3500343f1c06,0x2a00293f1c05,0x470046411e06,0x50004e411e07,0x650062421e09,0x6c0069421e0a,0x780074431e0b,0x80007b431e0c,0x8a0085441e0d,0x92008b441e0e,0x9c0095451e0f,0xa4009b451e10,0xa6009e461e10,0xae00a4461e11,0xb500aa461e12,0xb800ad471e12,0xbf00b3471e13,0x10b00ef4f1f1b,0x11400f6501f1c,0x11d00fc511f1d,0x1270103531f1e]
  | 61 => #[0x3e1f03,0x13000e3d1f05,0x23001b3c1f07,0x2a00273c1f08,0x3c00383b1f0a,0x4900453b1f0b,0x5500503b1f0c,0x60005b3b1f0d,0x10b00ea431e1e,0x11000ee4c1c1d,0xbe00b24b1b12,0x50004f441a05,0x57004c311813,0x8d00782e1719,0x9700812e171a,0xc100a02f161e,0xc500a330161e,0xd200ac32151f,0xd900b234151f,0xd800b137141e,0xd300af38141d,0xd600b139141d,0xc900aa3d131a,0xc200a53d1319,0xbe00a33e1318,0xb6009e3e1317,0xba00a23f1317,0xa20090411213,0x9a008b411212,0x930085411211,0x72006a42110c,0x6b006542110b,0x64005f42110a,0x5d0058421109,0x560052421108,0x2c002b411003,0xd000d401001,0x401000,0x3c0f04,0x3c0f05,0x3b0f06,0x3b0f07,0x380e0a,0x370e0c,0x360e0d,0x350e0e,0x2b001e320d12,0x320023310d13,0x380028300d14,0x3e002d2f0d15,0x4c00342c0c18,0x5a003f2c0c19,0x67003a29081e,0x53002c2b071c,0x4f002a2c071b,0x4a00282d071a,0x3600192f0618,0x410022300618,0x320018300617,0x3e0020310617,0x2e0016310616,0x2a0014320615,0x120005340513,0x100004350512]
  | 62 => #[0xf0004360511,0x360510,0x100005370510,0x39040d,0x3a040c,0x3a040b,0x3b040a,0x3b0409,0x3d0306,0x3e0304,0x3e0303,0x3e0302,0x3f0302,0x3f0301,0x90008400201,0x10000f400202,0x170014400203,0x1d0018400204,0x2e0011400108,0x24000e3f0109,0x2a000f3f010a,0x3f000d,0x3e000d,0x3e000e,0x3e000f,0x3d0010,0x3d0011,0x1f000334011b,0x1b000233011c,0x17000132011d,0x31011d,0x30011e,0x3f000e30021e,0x35000a2f021e,0x37000d2b031f,0x4500172a041f,0x3700112a041e,0x2400082a041d,0x2b0519,0x2a0029410a03,0x450043430b05,0x4b0048430b06,0x5b0056440b08,0x6b0063450b0a,0x7a006e460b0c,0x7b0071460c0c,0x90007f470c0f,0x960083470c10,0x9e0088480c11,0xa4008c480c12,0xa6008f480d12,0xac0092480d13,0xb20096480d14,0xb80099480d15,0xbe009b480d16,0xc4009e480d17,0xca00a0480d18,0xcc00a6480e18,0xd300a8480e19,0xd100a7470e19,0xd700a9470e1a,0xdd00ab470e1b,0xdb00aa460e1b,0xe200ac460e1c]
  | 63 => #[0xe400b2460f1c,0xe900b3450f1d,0xe700b2440f1d,0xee00b4440f1e,0xec00b3430f1e,0xea00b43e101f,0xed00b93e111f,0xea00b73d111f,0xe700b53c111f,0xe000b13c111e,0xdc00af3b111e,0xd900ac3a111e,0xd200a83a111d,0xd100aa39121d,0xc900a539121c,0xba009a37121b,0xb1009437121a,0xa9008e371219,0xab0091371319,0x9e0087361318,0x950080361317,0x8c0079361316,0x830071361315,0x790069361314,0x6f0061361313,0x66005a361412,0x5b0050361411,0x56004d371410,0x4a004137140f,0x3b003437140e,0x2a002337140d,0x25001f38140c,0x38140b,0x391509,0x3a1507,0x3b1505,0x3c1503,0x430042431604,0x9e00964a170e,0xa7009d4b170f,0xc000b24d1812,0x10700e652191b,0x10e00ea52191c,0x12000f6531a1e,0x12400f9501b1f,0x12200f84f1b1f,0x11900f24e1b1e,0x11700f14d1b1e,0x10e00eb4c1b1d,0x10500e54b1b1c,0xfa00dd491b1b,0xf400db491c1a,0xf300d9481c1a,0xeb00d4481c19,0xe900d2471c19,0xe200cc471c18,0xe000cb461c18,0xd800c5461c17,0xcf00bd451c16,0xc500b5441c15,0xbd00af441c14,0xbb00ad431c14,0xb300a7431c13,0xa9009e421c12]
  | 64 => #[0xa10097421c11,0x9a0091421c10,0x97008e411c10,0x7c0077401d0d,0x74006f401d0c,0x6c0068401d0b,0x5d00593f1d0a,0x5300513f1d09,0x4a00483f1d08,0x40003e3f1d07,0x3600343f1d06,0x2a00293f1d05,0xef00db4c1f18,0xf600e04c1f19,0xf800e24d1f19,0x10000e74d1f1a,0x10100e94e1f1a,0x11400f04a1c1e,0x11600f14b1c1e,0x10e00ec4b1c1d,0xdc00c94c1b16,0xd500c44c1b15,0xce00bf4c1b14,0xc500b84b1b13,0x69005b301715,0x6f00602f1716,0x7b006a2f1717,0x8700742f1718,0x81006f2e1718,0xaa008e2e161c,0xb400962e161d,0xd600ae34141f,0xd900b135141f,0xd400ae36141e,0xcf00ac3a131c,0xca00a93b131b,0xce00ac3c131b,0xc600a73c131a,0xb8009f3f1217,0xb1009a3f1216,0xad0098401215,0xa60093401214,0x920083411111,0x8b007e411110,0x87007b42110f,0x80007642110e,0x79007042110d,0x63005d42100a,0x5c0058421009,0x550052421008,0x4e004b421007,0x3e0f01,0x3b0e06,0x390e09,0x360d0d,0x350d0e,0x340d0f,0x330d10,0x240019330d11,0x320022300c14,0x3800262f0c15,0x3f002b2e0c16,0x4500302d0c17,0x45002d2c0b18]
  | 65 => #[0x5d003029071e,0x58002e2a071d,0x43001f2c061b,0x3f001d2d061a,0x3a001b2e0619,0x21000b300517,0x310015310517,0x1d0009310516,0x190007320515,0x150006330514,0x350412,0x360411,0x370410,0x38040f,0x38040e,0x3a030b,0x3b030a,0x3c0308,0x3f0202,0x3f0009,0x3f000a,0x3f000b,0x3f000c,0x30000736011a,0x22000435011a,0x2d000635011b,0x47001233021c,0x47001232021d,0x3e000f31021d,0x50001a2f031e,0x4e001c2b041f,0x4b001e2a051e,0x3d00172a051d,0x2b0619,0x2d0717,0x2e0716,0x2e0715,0x2f0715,0x320811,0x320810,0x36090b,0x37090a,0x380909,0x390908,0x3c0a03,0x3d0a02,0x3e0a01,0x240024410b02,0x2a0029410b03,0x330033420b03,0x390037420b04,0x5c0057440c08,0x6c0065450c0a,0x76006c460c0b,0x910082470d0f,0x970086470d10,0xa0008c480d11,0xb40099480e14,0xba009d480e15,0xc000a0480e16,0xc600a3480e17,0xd900ae470f1a,0xe000b1470f1b,0xde00b0460f1b]
  | 66 => #[0xea00b744101d,0xf000ba44101e,0xef00b943101e,0xea00ba3c121f,0xe200b63c121e,0xdf00b33b121e,0xdc00b13a121e,0xd400ac3a121d,0xbc009d37131b,0xb4009737131a,0x980083361417,0x8e007c361416,0x850074361415,0x7b006c361414,0x710063361413,0x4c004337150f,0x3e003637150e,0x2c002637150d,0x27002238150c,0x38150b,0x9f00974a180e,0xa8009f4b180f,0x11000ed521a1c,0x10700e84b1c1c,0xfc00e0491c1b,0xaa009f421d12,0xa20099421d11,0x9b0092421d10,0x98008f411d10,0x900088411d0f,0x880081411d0e,0x8f00853b1d12,0x98008c3b1d13,0xa100943b1d14,0xaa009b3b1d15,0xb200a33b1d16,0xb600a63c1d16,0xbf00ad3c1d17,0xc700b43c1d18,0xca00b73d1d18,0x10800e5431c1e,0x11800f1481c1f,0x11a00f3491c1f,0x11c00f44a1c1f,0x11400ee4b1b1e,0x10d00ea4b1b1d,0xf900dd4c1b1a,0xf300da4d1b19,0xf100d94c1b19,0xea00d44c1b18,0xe300cf4c1b17,0xdb00c84c1a16,0xd400c34c1a15,0xcd00bd4c1a14,0xc400b64b1a13,0xbd00b14b1a12,0xae00a44a1a10,0x50004f441905,0x55004a311713,0x660058301615,0x6d005d2f1616,0x7900672f1617,0x8400712f1618,0x7f006c2e1618]
  | 67 => #[0x8a00752e1619,0x95007e2e161a,0x9f00862e161b,0x9d00832e151b,0xa7008b2e151c,0xb100922e151d,0xbe009d2f151e,0xbc00992f141e,0xbf009c30141e,0xd300aa34131f,0xd700ad35131f,0xd200aa36131e,0xd500ad37131e,0xd000ab38131d,0xce00a738121d,0xcc00a83a121c,0xc800a63b121b,0xcb00a93c121b,0xc400a43c121a,0xc700a73d121a,0xc000a23d1219,0xbe009f3d1119,0xba009d3e1118,0xb200983e1117,0xb6009c3f1117,0xaf00973f1116,0xac0095401115,0xa40090401114,0x9e008b411013,0x970086411012,0x900081411011,0x89007c411010,0x86007a42100f,0x7f007442100e,0x78006f42100d,0x700068420f0c,0x690062420f0b,0x62005c420f0a,0x5b0056420f09,0x550051420f08,0x4e004b420f07,0x2b002a410e03,0x3b0d06,0x390c09,0x380c0a,0x370c0c,0x360c0d,0x350c0e,0x340c0f,0x14000b340c10,0x330b10,0x120008330b11,0x1b000f320b12,0x230015310b13,0x30001c2e0a16,0x51002529061e,0x3300132c051b,0x2f00112d051a,0xf00022d041a,0x2e0419,0x2f0418,0x200008300418,0x300417,0x1d0007310417]
  | 68 => #[0x310416,0x320415,0x330314,0x340313,0x350312,0x360311,0x370310,0x37030f,0x38020f,0x38020e,0x39020d,0x3a020c,0x3a020b,0x3b020a,0x3c0108,0x3d0106,0x3f0002,0x4f0018370219,0x4f001736021a,0x47001435021a,0x4f001635021b,0x47001334021b,0x5d002132031d,0x56001e31031d,0x57001d30031e,0x5e00292b051f,0x5700252a051f,0x59002b2a061e,0x4c00232a061d,0x1e00092b0719,0x2b002a410c03,0x4b0048430c06,0x6d0066450d0a,0x7c0072460d0c,0x990088470e10,0xa1008f480e11,0xa80092480e12,0xae0096480e13,0xc200a4480f16,0xc800a7480f17,0xcf00aa480f18,0xd500ad480f19,0xd300ac470f19,0xe000b546101b,0xe700b746101c,0xec00b945101d,0xf100be43111e,0xf400be41111f,0xf000be3e121f,0xed00bc3d121f,0xd700b03a131d,0xd400ae39131d,0xcc00a939131c,0xb6009b37141a,0xae0094371419,0xa1008a361418,0x7d006e361514,0x730065361513,0x68005c361512,0x5d0052361511,0x58004f371510,0xa000638160b,0x391609,0x3a1607]
  | 69 => #[0xc100b44d1912,0x10900e9521a1b,0xb400a8431d13,0x2700253c1d08,0x3a00363b1d0a,0x4700433b1d0b,0x53004e3b1d0c,0x5e00593b1d0d,0x62005c3a1d0e,0x6c00653a1d0f,0x77006f3a1d10,0x8000773a1d11,0xd100bc3d1c19,0xdd00c53e1c1a,0xe500cb3e1c1b,0xe800ce3f1c1b,0xf000d33f1c1c,0xf300d6401c1c,0xfb00db401c1d,0xfd00dd411c1d,0xfe00df421c1d,0x10600e4421c1e,0x11700ef481b1f,0x11800f0491b1f,0x11a00f14a1b1f,0x11200ed4a1b1e,0xf700db4c1a1a,0xf200d84d1a19,0xf000d64c1a19,0xe900d24c1a18,0xe200cd4c1a17,0xcc00bc4c1914,0xc300b54b1913,0xbd00af4b1912,0xad00a24a1910,0x50004e441805,0x530047311613,0x640055301515,0x6a005a2f1516,0x7600642f1517,0x82006e2f1518,0x7c00692e1518,0x8800722e1519,0x92007b2e151a,0x9000772e141a,0x9a00802e141b,0xa400872e141c,0xae008f2e141d,0xb900952f131e,0xbd009830131e,0xd100a634121f,0xd400a835121f,0xcf00a636121e,0xd200a937121e,0xcf00a537111e,0xcb00a338111d,0xce00a539111d,0xca00a43a111c,0xc600a23b111b,0xc900a53c111b,0xbf009c3c101a,0xc3009f3d101a,0xbb009b3d1019,0xb8009a3e1018]
  | 70 => #[0xb000953e1017,0xb400983f1017,0xad00943f1016,0xa8008f400f15,0xa1008b400f14,0x9d0089410f13,0x960084410f12,0x8f007f410f11,0x88007a410f10,0x840078420f0f,0x830075420e0f,0x7c0070420e0e,0x75006b420e0d,0x6f0066420e0c,0x680061420e0b,0x61005b420e0a,0x5b0055420e09,0x540050420e08,0x4d004a420e07,0x4c0049420d07,0x2b002a410d03,0x3b0c06,0x3b0b06,0x390b09,0x380b0a,0x370b0c,0x360a0d,0x350a0e,0x340a0f,0x330a10,0x330a11,0xc0003320a12,0x18000b310a13,0x120006300914,0x2700112c0818,0x2a000a29041e,0x2c031b,0x2d031a,0x2e0319,0x2f0318,0x300318,0x300217,0x310217,0x310216,0x320215,0x330214,0x340213,0x350112,0x360111,0x370110,0x38010f,0x38010e,0x39010d,0x3a000c,0x3a000b,0x3b000a,0x3c0008,0x3d0006,0x4b001a3a0215,0x52001c3a0216,0x4a0019390216,0x5f0029390317,0x580026380317,0x5f0028380318]
  | 71 => #[0x590024370318,0x600027370319,0x60002636031a,0x5a002335031a,0x6e003235041b,0x68002f34041b,0x6a002f33041c,0x6c002e32041d,0x66002b31041d,0x68002b30041e,0x74003830051e,0x6e00342f051e,0x7100352e051f,0x6b00352b061f,0x6f003c2a071f,0x6400352a071e,0x2f00162b0819,0x4c004a430e06,0x5e0059440e08,0x6e0067450e0a,0x7d0074460e0c,0x940086470f0f,0x9a008b470f10,0xa30091480f11,0xa90095480f12,0xaf0099480f13,0xb5009d480f14,0xb700a0481014,0xbe00a4481015,0xc400a7481016,0xca00ab481017,0xd100ae481018,0xd700b2481019,0xd500b0471019,0xde00b747111a,0xe500bb47111b,0xe300b946111b,0xe900bc46111c,0xee00be45111d,0xef00c144121d,0xf600c444121e,0xf400c343121e,0xf200c23e131f,0xef00c03d131f,0xec00be3c131f,0xe500ba3c131e,0xe400bb3b141e,0xe100b93a141e,0xd900b43a141d,0xce00ac39141c,0xc100a437151b,0xb8009e37151a,0xb00097371519,0xa3008d361518,0x9a0086361517,0x90007e361516,0x870076361515,0x890079361615,0x7f0070361614,0x750068361613,0x6a005e361612,0x5e0054361611,0x5a0051371610,0x4e004537160f]
  | 72 => #[0x40003937160e,0x2f002937160d,0x2a002538160c,0x10000c38170b,0x391709,0x3a1707,0xa000984a190e,0xa900a04b190f,0x11100ef521b1c,0x12100f9531b1e,0x12500fc501c1f,0x12400fb4f1c1f,0x11b00f54e1c1e,0x11900f44d1c1e,0xf600dd491d1a,0xf400db481d1a,0xec00d6481d19,0xea00d4471d19,0xe300ce471d18,0xe100cc461d18,0xd900c7461d17,0xd000bf451d16,0xc600b7441d15,0xbe00b1441d14,0xbc00ae431d14,0x5400513f1e09,0x4a00483f1e08,0x41003f3f1e07,0x3600353f1e06,0x2a00293f1e05,0xb800ae471f12,0xc000b4471f13,0xc900bc481f14,0xd300c4491f15,0xda00ca491f16,0xdc00cc4a1f16,0xe400d24a1f17,0xe600d34b1f17,0xed00d94b1f18,0x3e1d03,0x700053d1d05,0x1800123c1d07,0x8e00833b1c12,0x97008b3b1c13,0x9f00923b1c14,0xa8009a3b1c15,0xb100a13b1c16,0xb500a53c1c16,0xbd00ac3c1c17,0xc600b23c1c18,0xc900b53d1c18,0xfb00db411b1d,0xfd00dc421b1d,0x10500e1421b1e,0x10600e3431b1e,0x11500ec481a1f,0x11700ed491a1f,0x11800ee4a1a1f,0x11100ea4a1a1e,0x11200eb4b1a1e,0x10b00e74b1a1d,0xf600d94c191a,0xf100d64d1919,0xef00d44c1919]
  | 73 => #[0xe800cf4c1918,0xe100cb4c1917,0xda00c64c1916,0xd300c14c1915,0xc200b34b1813,0xbc00ae4b1812,0xac00a14a1810,0x4f004e441705,0x4d0041311413,0x610052301415,0x6700572f1416,0x7400612f1417,0x7f006b2f1418,0x7a00652e1418,0x85006f2e1419,0x82006b2e1319,0x8d00742e131a,0x97007c2e131b,0xa100842e131c,0xab008b2e131d,0xa800872e121d,0xb600912f121e,0xba009430121e,0xce00a134111f,0xd100a435111f,0xc9009d36101e,0xcc00a037101e,0xc8009e38101d,0xc7009f3a101c,0xc4009b3a0f1c,0xc000993b0f1b,0xc4009c3c0f1b,0xbc00983c0f1a,0xc0009b3d0f1a,0xb900973d0f19,0xb500963e0f18,0xae00913e0f17,0xb000913f0e17,0xa9008d3f0e16,0xa6008c400e15,0x9f0087400e14,0x9b0086410e13,0x940081410e12,0x8d007c410e11,0x8b0079410d11,0x850075410d10,0x810073420d0f,0x7b006e420d0e,0x740069420d0d,0x6d0064420d0c,0x67005f420d0b,0x66005d420c0b,0x5f0058420c0a,0x590053420c09,0x52004d420c08,0x4c0048420c07,0x3b0a06,0x390a09,0x38090a,0x37090c,0x36090d,0x35090e,0x34090f,0x340910]
  | 74 => #[0x330810,0x330811,0x320812,0x310813,0x29031e,0x2a021d,0x2c021b,0x2d021a,0x2d011a,0x2e0119,0x2f0118,0x300118,0x300117,0x310117,0x310116,0x320015,0x330014,0x340013,0x350012,0x360011,0x370010,0x38000f,0x38000e,0x39000d,0x3f001f3f020c,0x4500203f020d,0x3b001c3e020d,0x4e002a3d0310,0x54002b3d0311,0x4c00273c0311,0x5300293c0312,0x5200283b0313,0x6100363b0414,0x6200343a0415,0x6800373a0416,0x620033390416,0x690035390417,0x630032380417,0x6a0034380418,0x640031370418,0x6b0034370419,0x74003f370519,0x76003f36051a,0x70003c35051a,0x78003e35051b,0x72003b34051b,0x75003b33051c,0x80004632061d,0x7b004331061d,0x7e004330061e,0x7900402f061e,0x8000472d071f,0x7d00492b081f,0x7800452a081f,0x6d003f2a081e,0x7500482a091e,0x6a00412a091d,0x4400292b0a19,0x4d004b430f06,0x5e005a440f08,0x6f0068450f0a,0x7f007746100c,0x95008847100f,0x9b008d471010]
  | 75 => #[0xa40094481011,0xab0098481012,0xac009a481112,0xb2009f481113,0xb900a3481114,0xbf00a7481115,0xc600ab481116,0xcc00af481117,0xd300b2481118,0xd500b6481218,0xdb00b9481219,0xd900b8471219,0xe000bb47121a,0xe700bf47121b,0xe500bd46121b,0xec00c146121c,0xf100c245121d,0xf300c745131d,0xf100c544131d,0xf800c944131e,0xf600c743131e,0xf500c73e141f,0xf200c53d141f,0xef00c23c141f,0xf100c63c151f,0xea00c23c151e,0xe700bf3b151e,0xe400bd3a151e,0xdb00b83a151d,0xd000b039151c,0xc300a737161b,0xba00a037161a,0xb2009a371619,0xa5008f361618,0x9c0088361617,0x920081361616,0x8a007b361715,0x810073361714,0x76006a361713,0x6c0060361712,0x600056361711,0x5c0053371710,0x4f004737170f,0x41003b37170e,0x31002b37170d,0x2c002738170c,0x14001038180b,0x30002391809,0x3a1807,0xa000994a1a0e,0xaa00a14b1a0f,0xc200b54d1a12,0x10a00eb521b1b,0x11c00f8531c1d,0x12300fc531c1e,0x11c00f84e1d1e,0x11b00f64d1d1e,0x10800ea4b1d1c,0xfd00e2491d1b,0xb500a9431e13,0xab00a0421e12,0xa3009a421e11,0x9b0093421e10,0x980090411e10]
  | 76 => #[0x910089411e0f,0x890082411e0e,0x7d0077401e0d,0x750070401e0c,0x6c0068401e0b,0x5d005a3f1e0a]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (470/1000) (500/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 4870 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
instance (phase : Phase) (a : Array ℕ) (i : ℕ) : Decidable (refOK phase a i) := by
  unfold refOK
  infer_instance
theorem bin_eq (s t : Bin) (x : s.x=t.x) (y : s.y=t.y) (z : s.prod=t.prod) : s=t := by
  cases s
  cases t
  simp_all

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_0 : ∀ i : Fin 32, validPacked (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_32 : ∀ i : Fin 32, validPacked (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_64 : ∀ i : Fin 32, validPacked (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_96 : ∀ i : Fin 32, validPacked (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_128 : ∀ i : Fin 32, validPacked (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_160 : ∀ i : Fin 32, validPacked (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_192 : ∀ i : Fin 32, validPacked (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_224 : ∀ i : Fin 32, validPacked (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_256 : ∀ i : Fin 32, validPacked (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_288 : ∀ i : Fin 32, validPacked (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_320 : ∀ i : Fin 32, validPacked (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_352 : ∀ i : Fin 32, validPacked (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_384 : ∀ i : Fin 32, validPacked (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_416 : ∀ i : Fin 32, validPacked (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_448 : ∀ i : Fin 32, validPacked (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_480 : ∀ i : Fin 32, validPacked (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_512 : ∀ i : Fin 32, validPacked (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_544 : ∀ i : Fin 32, validPacked (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_576 : ∀ i : Fin 32, validPacked (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_608 : ∀ i : Fin 32, validPacked (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_640 : ∀ i : Fin 32, validPacked (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_672 : ∀ i : Fin 32, validPacked (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_704 : ∀ i : Fin 32, validPacked (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_736 : ∀ i : Fin 32, validPacked (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_768 : ∀ i : Fin 32, validPacked (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_800 : ∀ i : Fin 32, validPacked (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_832 : ∀ i : Fin 32, validPacked (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_864 : ∀ i : Fin 32, validPacked (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_896 : ∀ i : Fin 32, validPacked (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_928 : ∀ i : Fin 32, validPacked (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_960 : ∀ i : Fin 32, validPacked (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_992 : ∀ i : Fin 32, validPacked (992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1024 : ∀ i : Fin 32, validPacked (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1056 : ∀ i : Fin 32, validPacked (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1088 : ∀ i : Fin 32, validPacked (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1120 : ∀ i : Fin 32, validPacked (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1152 : ∀ i : Fin 32, validPacked (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1184 : ∀ i : Fin 32, validPacked (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1216 : ∀ i : Fin 32, validPacked (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1248 : ∀ i : Fin 32, validPacked (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1280 : ∀ i : Fin 32, validPacked (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1312 : ∀ i : Fin 32, validPacked (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1344 : ∀ i : Fin 32, validPacked (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1376 : ∀ i : Fin 32, validPacked (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1408 : ∀ i : Fin 32, validPacked (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1440 : ∀ i : Fin 32, validPacked (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1472 : ∀ i : Fin 32, validPacked (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1504 : ∀ i : Fin 32, validPacked (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1536 : ∀ i : Fin 32, validPacked (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1568 : ∀ i : Fin 32, validPacked (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1600 : ∀ i : Fin 32, validPacked (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1632 : ∀ i : Fin 32, validPacked (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1664 : ∀ i : Fin 32, validPacked (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1696 : ∀ i : Fin 32, validPacked (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1728 : ∀ i : Fin 32, validPacked (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1760 : ∀ i : Fin 32, validPacked (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1792 : ∀ i : Fin 32, validPacked (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1824 : ∀ i : Fin 32, validPacked (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1856 : ∀ i : Fin 32, validPacked (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1888 : ∀ i : Fin 32, validPacked (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1920 : ∀ i : Fin 32, validPacked (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1952 : ∀ i : Fin 32, validPacked (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1984 : ∀ i : Fin 32, validPacked (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2016 : ∀ i : Fin 32, validPacked (2016+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2048 : ∀ i : Fin 32, validPacked (2048+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2080 : ∀ i : Fin 32, validPacked (2080+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2112 : ∀ i : Fin 32, validPacked (2112+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2144 : ∀ i : Fin 32, validPacked (2144+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2176 : ∀ i : Fin 32, validPacked (2176+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2208 : ∀ i : Fin 32, validPacked (2208+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2240 : ∀ i : Fin 32, validPacked (2240+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2272 : ∀ i : Fin 32, validPacked (2272+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2304 : ∀ i : Fin 32, validPacked (2304+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2336 : ∀ i : Fin 32, validPacked (2336+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2368 : ∀ i : Fin 32, validPacked (2368+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2400 : ∀ i : Fin 32, validPacked (2400+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2432 : ∀ i : Fin 32, validPacked (2432+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2464 : ∀ i : Fin 32, validPacked (2464+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2496 : ∀ i : Fin 32, validPacked (2496+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2528 : ∀ i : Fin 32, validPacked (2528+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2560 : ∀ i : Fin 32, validPacked (2560+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2592 : ∀ i : Fin 32, validPacked (2592+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2624 : ∀ i : Fin 32, validPacked (2624+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2656 : ∀ i : Fin 32, validPacked (2656+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2688 : ∀ i : Fin 32, validPacked (2688+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2720 : ∀ i : Fin 32, validPacked (2720+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2752 : ∀ i : Fin 32, validPacked (2752+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2784 : ∀ i : Fin 32, validPacked (2784+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2816 : ∀ i : Fin 32, validPacked (2816+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2848 : ∀ i : Fin 32, validPacked (2848+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2880 : ∀ i : Fin 32, validPacked (2880+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2912 : ∀ i : Fin 32, validPacked (2912+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2944 : ∀ i : Fin 32, validPacked (2944+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2976 : ∀ i : Fin 32, validPacked (2976+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3008 : ∀ i : Fin 32, validPacked (3008+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3040 : ∀ i : Fin 32, validPacked (3040+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3072 : ∀ i : Fin 32, validPacked (3072+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3104 : ∀ i : Fin 32, validPacked (3104+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3136 : ∀ i : Fin 32, validPacked (3136+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3168 : ∀ i : Fin 32, validPacked (3168+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3200 : ∀ i : Fin 32, validPacked (3200+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3232 : ∀ i : Fin 32, validPacked (3232+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3264 : ∀ i : Fin 32, validPacked (3264+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3296 : ∀ i : Fin 32, validPacked (3296+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3328 : ∀ i : Fin 32, validPacked (3328+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3360 : ∀ i : Fin 32, validPacked (3360+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3392 : ∀ i : Fin 32, validPacked (3392+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3424 : ∀ i : Fin 32, validPacked (3424+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3456 : ∀ i : Fin 32, validPacked (3456+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3488 : ∀ i : Fin 32, validPacked (3488+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3520 : ∀ i : Fin 32, validPacked (3520+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3552 : ∀ i : Fin 32, validPacked (3552+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3584 : ∀ i : Fin 32, validPacked (3584+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3616 : ∀ i : Fin 32, validPacked (3616+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3648 : ∀ i : Fin 32, validPacked (3648+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3680 : ∀ i : Fin 32, validPacked (3680+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3712 : ∀ i : Fin 32, validPacked (3712+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3744 : ∀ i : Fin 32, validPacked (3744+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3776 : ∀ i : Fin 32, validPacked (3776+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3808 : ∀ i : Fin 32, validPacked (3808+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3840 : ∀ i : Fin 32, validPacked (3840+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3872 : ∀ i : Fin 32, validPacked (3872+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3904 : ∀ i : Fin 32, validPacked (3904+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3936 : ∀ i : Fin 32, validPacked (3936+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3968 : ∀ i : Fin 32, validPacked (3968+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4000 : ∀ i : Fin 32, validPacked (4000+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4032 : ∀ i : Fin 32, validPacked (4032+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4064 : ∀ i : Fin 32, validPacked (4064+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4096 : ∀ i : Fin 32, validPacked (4096+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4128 : ∀ i : Fin 32, validPacked (4128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4160 : ∀ i : Fin 32, validPacked (4160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4192 : ∀ i : Fin 32, validPacked (4192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4224 : ∀ i : Fin 32, validPacked (4224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4256 : ∀ i : Fin 32, validPacked (4256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4288 : ∀ i : Fin 32, validPacked (4288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4320 : ∀ i : Fin 32, validPacked (4320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4352 : ∀ i : Fin 32, validPacked (4352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4384 : ∀ i : Fin 32, validPacked (4384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4416 : ∀ i : Fin 32, validPacked (4416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4448 : ∀ i : Fin 32, validPacked (4448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4480 : ∀ i : Fin 32, validPacked (4480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4512 : ∀ i : Fin 32, validPacked (4512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4544 : ∀ i : Fin 32, validPacked (4544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4576 : ∀ i : Fin 32, validPacked (4576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4608 : ∀ i : Fin 32, validPacked (4608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4640 : ∀ i : Fin 32, validPacked (4640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4672 : ∀ i : Fin 32, validPacked (4672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4704 : ∀ i : Fin 32, validPacked (4704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4736 : ∀ i : Fin 32, validPacked (4736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4768 : ∀ i : Fin 32, validPacked (4768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4800 : ∀ i : Fin 32, validPacked (4800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4832 : ∀ i : Fin 32, validPacked (4832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4864 : ∀ i : Fin 6, validPacked (4864+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4870) : validPacked i := by
  by_cases h0 : i < 32
  · have hh := validCert_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := validCert_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := validCert_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := validCert_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := validCert_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := validCert_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := validCert_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := validCert_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := validCert_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := validCert_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := validCert_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := validCert_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := validCert_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := validCert_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := validCert_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := validCert_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := validCert_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := validCert_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := validCert_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := validCert_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := validCert_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := validCert_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := validCert_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := validCert_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := validCert_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := validCert_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := validCert_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := validCert_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := validCert_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := validCert_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := validCert_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h992 : i < 1024
  · have hh := validCert_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := validCert_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := validCert_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := validCert_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := validCert_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := validCert_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := validCert_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := validCert_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := validCert_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := validCert_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := validCert_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := validCert_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := validCert_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := validCert_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := validCert_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := validCert_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := validCert_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := validCert_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := validCert_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := validCert_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := validCert_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := validCert_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := validCert_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := validCert_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := validCert_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := validCert_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := validCert_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := validCert_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := validCert_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := validCert_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := validCert_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := validCert_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2016 : i < 2048
  · have hh := validCert_2016 ⟨i-2016,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2048 : i < 2080
  · have hh := validCert_2048 ⟨i-2048,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2080 : i < 2112
  · have hh := validCert_2080 ⟨i-2080,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2112 : i < 2144
  · have hh := validCert_2112 ⟨i-2112,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2144 : i < 2176
  · have hh := validCert_2144 ⟨i-2144,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2176 : i < 2208
  · have hh := validCert_2176 ⟨i-2176,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2208 : i < 2240
  · have hh := validCert_2208 ⟨i-2208,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2240 : i < 2272
  · have hh := validCert_2240 ⟨i-2240,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2272 : i < 2304
  · have hh := validCert_2272 ⟨i-2272,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2304 : i < 2336
  · have hh := validCert_2304 ⟨i-2304,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2336 : i < 2368
  · have hh := validCert_2336 ⟨i-2336,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2368 : i < 2400
  · have hh := validCert_2368 ⟨i-2368,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2400 : i < 2432
  · have hh := validCert_2400 ⟨i-2400,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2432 : i < 2464
  · have hh := validCert_2432 ⟨i-2432,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2464 : i < 2496
  · have hh := validCert_2464 ⟨i-2464,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2496 : i < 2528
  · have hh := validCert_2496 ⟨i-2496,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2528 : i < 2560
  · have hh := validCert_2528 ⟨i-2528,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2560 : i < 2592
  · have hh := validCert_2560 ⟨i-2560,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2592 : i < 2624
  · have hh := validCert_2592 ⟨i-2592,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2624 : i < 2656
  · have hh := validCert_2624 ⟨i-2624,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2656 : i < 2688
  · have hh := validCert_2656 ⟨i-2656,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2688 : i < 2720
  · have hh := validCert_2688 ⟨i-2688,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2720 : i < 2752
  · have hh := validCert_2720 ⟨i-2720,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2752 : i < 2784
  · have hh := validCert_2752 ⟨i-2752,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2784 : i < 2816
  · have hh := validCert_2784 ⟨i-2784,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2816 : i < 2848
  · have hh := validCert_2816 ⟨i-2816,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2848 : i < 2880
  · have hh := validCert_2848 ⟨i-2848,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2880 : i < 2912
  · have hh := validCert_2880 ⟨i-2880,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2912 : i < 2944
  · have hh := validCert_2912 ⟨i-2912,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2944 : i < 2976
  · have hh := validCert_2944 ⟨i-2944,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2976 : i < 3008
  · have hh := validCert_2976 ⟨i-2976,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3008 : i < 3040
  · have hh := validCert_3008 ⟨i-3008,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3040 : i < 3072
  · have hh := validCert_3040 ⟨i-3040,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3072 : i < 3104
  · have hh := validCert_3072 ⟨i-3072,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3104 : i < 3136
  · have hh := validCert_3104 ⟨i-3104,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3136 : i < 3168
  · have hh := validCert_3136 ⟨i-3136,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3168 : i < 3200
  · have hh := validCert_3168 ⟨i-3168,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3200 : i < 3232
  · have hh := validCert_3200 ⟨i-3200,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3232 : i < 3264
  · have hh := validCert_3232 ⟨i-3232,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3264 : i < 3296
  · have hh := validCert_3264 ⟨i-3264,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3296 : i < 3328
  · have hh := validCert_3296 ⟨i-3296,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3328 : i < 3360
  · have hh := validCert_3328 ⟨i-3328,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3360 : i < 3392
  · have hh := validCert_3360 ⟨i-3360,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3392 : i < 3424
  · have hh := validCert_3392 ⟨i-3392,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3424 : i < 3456
  · have hh := validCert_3424 ⟨i-3424,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3456 : i < 3488
  · have hh := validCert_3456 ⟨i-3456,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3488 : i < 3520
  · have hh := validCert_3488 ⟨i-3488,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3520 : i < 3552
  · have hh := validCert_3520 ⟨i-3520,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3552 : i < 3584
  · have hh := validCert_3552 ⟨i-3552,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3584 : i < 3616
  · have hh := validCert_3584 ⟨i-3584,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3616 : i < 3648
  · have hh := validCert_3616 ⟨i-3616,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3648 : i < 3680
  · have hh := validCert_3648 ⟨i-3648,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3680 : i < 3712
  · have hh := validCert_3680 ⟨i-3680,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3712 : i < 3744
  · have hh := validCert_3712 ⟨i-3712,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3744 : i < 3776
  · have hh := validCert_3744 ⟨i-3744,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3776 : i < 3808
  · have hh := validCert_3776 ⟨i-3776,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3808 : i < 3840
  · have hh := validCert_3808 ⟨i-3808,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3840 : i < 3872
  · have hh := validCert_3840 ⟨i-3840,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3872 : i < 3904
  · have hh := validCert_3872 ⟨i-3872,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3904 : i < 3936
  · have hh := validCert_3904 ⟨i-3904,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3936 : i < 3968
  · have hh := validCert_3936 ⟨i-3936,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3968 : i < 4000
  · have hh := validCert_3968 ⟨i-3968,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4000 : i < 4032
  · have hh := validCert_4000 ⟨i-4000,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4032 : i < 4064
  · have hh := validCert_4032 ⟨i-4032,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4064 : i < 4096
  · have hh := validCert_4064 ⟨i-4064,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4096 : i < 4128
  · have hh := validCert_4096 ⟨i-4096,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4128 : i < 4160
  · have hh := validCert_4128 ⟨i-4128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4160 : i < 4192
  · have hh := validCert_4160 ⟨i-4160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4192 : i < 4224
  · have hh := validCert_4192 ⟨i-4192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4224 : i < 4256
  · have hh := validCert_4224 ⟨i-4224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4256 : i < 4288
  · have hh := validCert_4256 ⟨i-4256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4288 : i < 4320
  · have hh := validCert_4288 ⟨i-4288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4320 : i < 4352
  · have hh := validCert_4320 ⟨i-4320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4352 : i < 4384
  · have hh := validCert_4352 ⟨i-4352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4384 : i < 4416
  · have hh := validCert_4384 ⟨i-4384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4416 : i < 4448
  · have hh := validCert_4416 ⟨i-4416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4448 : i < 4480
  · have hh := validCert_4448 ⟨i-4448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4480 : i < 4512
  · have hh := validCert_4480 ⟨i-4480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4512 : i < 4544
  · have hh := validCert_4512 ⟨i-4512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4544 : i < 4576
  · have hh := validCert_4544 ⟨i-4544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4576 : i < 4608
  · have hh := validCert_4576 ⟨i-4576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4608 : i < 4640
  · have hh := validCert_4608 ⟨i-4608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4640 : i < 4672
  · have hh := validCert_4640 ⟨i-4640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4672 : i < 4704
  · have hh := validCert_4672 ⟨i-4672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4704 : i < 4736
  · have hh := validCert_4704 ⟨i-4704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4736 : i < 4768
  · have hh := validCert_4736 ⟨i-4736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4768 : i < 4800
  · have hh := validCert_4768 ⟨i-4768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4800 : i < 4832
  · have hh := validCert_4800 ⟨i-4800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4832 : i < 4864
  · have hh := validCert_4832 ⟨i-4832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_4864 ⟨i-4864,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,36,352,16⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080008000700060005000400030002000200010000,0x170017001600160015001400140013001200110010000f000e000e000d000c,0x2000200020001f001f001e001e001e001d001d001c001c001b001a00190018,0x29002900280028002800270026002600250025002400230023002200210021,0x2d002d002d002d002d002d002d002d002d002c002c002c002c002c002b002a,0x330033003200320031003100310031002f002f002f002f0030002f002e002d,0x3d003c003b003b003a003a0039003800370037003600350035003500340034,0x4a0049004800470046004500440043004200420041004100400040003f003e,0x57005600560055005400540053005200510050004f004e004d004c004c004b,0x6100600060005f005e005e005d005c005c005b005a005a0059005900580058,0x6d006c006c006b006b006a0069006900680067006600650065006400630062,0x76007600760075007400730073007300720072007100710070006f006e006d,0x7f007f007f007e007e007d007d007d007c007b007b007a0079007900780077,0x86008600850085008500840084008300830083008200820082008100800080,0x8e008d008c008b008b008b008a008a00890089008900880087008700870086,0x9400940093009300920092001f001f001f0091009100900090008f008e008e,0x9e009d009d009c009b009b009a009900980098009700970096009600950095,0xaa00aa00a900a800a800a700a600a500a400a300a200a100a000a0009f009f,0xb600b600b500b500b400b300b200b100b000af00ae00ae00ad00ad00ac00ab,0xc200c100c000c000bf00bf00be00bd00bc00bb00ba00ba00b900b900b800b7,0xcb00ca00ca00c900c900c800c800c700c700c600c500c400c400c300c300c2,0xd300d100d100d200d100d000d000d000d000cf00ce00ce00cd00cc00cb00cb,0xd800d700d700d700d600d600d600d600d500d500d500d400d300d300d300d3,0xdf00df00df00de00dd00dc00dc00dc00db00da00da00d900d900d800d800d8,0xea00e900e800e700e600e600e500e500e500e400e400e300e200e200e100e0,0xf300f300f200f200f100f100f000f000ef00ee00ed00ec00ec00eb00eb00ea,0xfe00fd00fc00fc00fb00fb00fa00f900f800f800f700f700f600f500f500f4,0x1090108010801070106010601050104010401040103010201020101010000ff,0x1150114011301120112011101110110010f010f010e010d010c010b010a010a,0x11f011e011e011d011d011c011c011b011b011a011a01190119011801170116,0x1270126012601250124012401230123012301220122012201210120011f011f,0x12a012a012a012a012a01290129012901290128012801280128012801280127,0x12d012c012c012c012c012c012c012b012b012b012b012a012a012a012a012a,0x13701370136013601350134013301320132013101300130012f012e012e012d,0x140013f013e013d013d013c013c013b013b013a013a01390139013801380137,0x14d014d014c014b014b014a0149014901480147014601450144014301420141,0x1580158015701560156015501540154015401530152015201510150014f014e,0x16401630163016201610160015f015f015e015d015c015c015b015b015a0159,0x170016f016e016d016d016c016c016b016a0169016801680167016601650165,0x17b017a017a0179017801770177017601750175017401740173017201710170,0x18301830183018201820182018101800180017f017f017e017d017d017c017c,0x188018801880187018701860186018601850185018501850184018401840183,0x18e018e018d018d018c018b018b018a018a018a018a01890189018901890188,0x1990198019801970197019601950194019301920192019101910190018f018e,0x1a401a301a201a201a101a101a0019f019e019d019c019c019b019b019a0199,0x1af01ae01ad01ad01ac01ac01ab01aa01a901a901a801a701a601a601a501a5,0x1b901b901b801b801b701b601b601b501b401b401b301b201b201b101b001b0,0x1c401c301c201c201c101c101c001c001bf01bf01be01be01bd01bc01bb01ba,0x1cc01cc01cb01cb01cb01ca01ca01c901c901c901c801c701c601c601c501c5,0x1d501d401d401d301d201d201d101d101d101d001cf01ce01ce01cd01cc01cc,0x1db01db01da01da01da01d901d901d801d801d801d701d701d701d601d601d6,0x1e401e301e201e201e201e101e101e101e001df01df01de01dd01dc01dc01db,0x1ee01ed01ec01eb01ea01ea01e901e901e801e801e801e701e701e601e601e5,0x1f801f801f701f601f601f501f401f301f201f201f101f001f001ef01ef01ee,0x2020202020102010200020001ff01fe01fe01fd010901fc01fb01fa01fa01f9,0x20f020e020d020c020b020b020a020902080207020602060205020402040203,0x21b021b021a0219021802180217021602150214021402130212021102100210,0x225022502240224022402230222022202210220021f021f021e021e021d021c,0x22b022b022a022a022a02290229022902280228022702270226022602260226,0x22f022f022f022e022e022d022d022d022c022c022c022c022c022c022c022b,0x239023802380237023602350234023302330232023102310231023002300230,0x2460246024502440243024202410240023f023f023e023d023c023b023b023a,0x252025102500250024f024e024d024c024c024b024b024a0249024902480247,0x25c025c025b025a0259025902580257025702560255025502540253]
def localHeights0 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs0 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_0 : ∀ i : Fin 32, refOK localPhase0 refs0 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_32 : ∀ i : Fin 32, refOK localPhase0 refs0 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_64 : ∀ i : Fin 32, refOK localPhase0 refs0 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_96 : ∀ i : Fin 32, refOK localPhase0 refs0 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_128 : ∀ i : Fin 32, refOK localPhase0 refs0 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_160 : ∀ i : Fin 32, refOK localPhase0 refs0 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_192 : ∀ i : Fin 32, refOK localPhase0 refs0 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_224 : ∀ i : Fin 32, refOK localPhase0 refs0 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_256 : ∀ i : Fin 32, refOK localPhase0 refs0 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_288 : ∀ i : Fin 32, refOK localPhase0 refs0 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_320 : ∀ i : Fin 32, refOK localPhase0 refs0 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_352 : ∀ i : Fin 32, refOK localPhase0 refs0 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_384 : ∀ i : Fin 32, refOK localPhase0 refs0 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_416 : ∀ i : Fin 32, refOK localPhase0 refs0 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_448 : ∀ i : Fin 32, refOK localPhase0 refs0 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_480 : ∀ i : Fin 32, refOK localPhase0 refs0 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_512 : ∀ i : Fin 32, refOK localPhase0 refs0 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_544 : ∀ i : Fin 32, refOK localPhase0 refs0 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_576 : ∀ i : Fin 32, refOK localPhase0 refs0 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_608 : ∀ i : Fin 32, refOK localPhase0 refs0 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_640 : ∀ i : Fin 32, refOK localPhase0 refs0 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_672 : ∀ i : Fin 32, refOK localPhase0 refs0 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_704 : ∀ i : Fin 32, refOK localPhase0 refs0 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_736 : ∀ i : Fin 32, refOK localPhase0 refs0 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_768 : ∀ i : Fin 32, refOK localPhase0 refs0 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_800 : ∀ i : Fin 32, refOK localPhase0 refs0 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_832 : ∀ i : Fin 32, refOK localPhase0 refs0 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_864 : ∀ i : Fin 32, refOK localPhase0 refs0 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_896 : ∀ i : Fin 32, refOK localPhase0 refs0 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_928 : ∀ i : Fin 32, refOK localPhase0 refs0 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_960 : ∀ i : Fin 32, refOK localPhase0 refs0 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_992 : ∀ i : Fin 32, refOK localPhase0 refs0 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 1024) : refOK localPhase0 refs0 i := by
  by_cases h0 : i < 32
  · have hh := refChecked0_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked0_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked0_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked0_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked0_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked0_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked0_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked0_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked0_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked0_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked0_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked0_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked0_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked0_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked0_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked0_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked0_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked0_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked0_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked0_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked0_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked0_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked0_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked0_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked0_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked0_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked0_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked0_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked0_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked0_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked0_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨0,36,368,16⟩
def refs1 : Array ℕ := #[0xc000b000a000a000900080008000700060006025f025e025d025d00ad00ae,0x26a026a0269026902680267026702660265026402630262026102610260000c,0x2000200020001f001f001e001e001e001d001d001c001c001b001a0019026b,0x274027402730273027302720271027102700270026f026e026e026d026c0021,0x2d002d002d002d002d002d002d002d002d002c002c002c002c002c002b002b,0x330033003200320031003100310031002f002f002f002f0030002f002e002d,0x27702760275003b003a003a0039003800370037003600350035003500340034,0x4a0049004802810280027f027e027d027c027c027b027b027a027a02790278,0x57005600560055005400540053005200510050004f004e004d004c004c004b,0x6100600060005f005e005e005d005c005c005b005a005a0059005900580058,0x28a028902890288028802870286028602850284028302820282006400630062,0x760076007600750074007300730073007200720071007100700070028b028a,0x7f007f007f007e007e007d007d007d007c007b007b007a0079007900780077,0x28c008600850085008500840084008300830083008200820082008100800080,0x8e008e029202910291029102900290028f028f028f028e028d028d028d028c,0x29300940093009300920092001f001f001f0091009100900090008f008e008e,0x9e029c029c029b029a029a0299029802970297029602960295029502940294,0x2a102a102a0029f029f029e029d00a500a400a300a200a100a000a0009f009f,0x2a600b600b500b500b400b300b200b202a502a4000000000001000102a302a2,0xc202b102b002b002af02af02ae02ad02ac02ab02aa02aa02a902a902a802a7,0x2b902b802b802b702b702b602b602b502b502b402b302b202b200c300c300c2,0x2bf02bd02bd02be02bd02bc02bc02bc02bc02bb02ba00ce00cd00cd02b902b9,0x2c402c302c302c302c202c202c202c202c102c102c102c002bf02bf02bf02bf,0x2cb02cb02cb02ca02c902c802c802c802c702c602c602c502c502c402c402c4,0x2d602d502d402d302d202d202d102d102d102d002d002cf02ce02ce02cd02cc,0x2df02df02de02de02dd02dd02dc02dc02db02da02d902d802d802d702d702d6,0x2eb02ea02e902e802e702e702e602e502e402e402e302e302e202e102e102e0,0x1fc02f202f202f102f002ef02ee02010201020102020203020302ed02ec02ec,0x2fb02fa02f902f802f802f702f702f602f501f701f801f902f401fa02f302f3,0x305030403040303030303020302030103010300030002ff02ff02fe02fd02fc,0x30c030c030c030b030a03090308030803080307030703070306030603050305,0x12b012b012b012b012b012b012b012b012b012c012c030d030d030d030d030c,0x3110310031003100310030f030f030e030e030e030e030e030e030e030e012b,0x319031903180318031703170316031503150314031303130312031103110311,0x32203210320031f031f031e031e031d031d031c031c031b031b031a031a0319,0x32f032f032e032d032d032c032b032b032a0329032803270326032503240323,0x338033803370336033601ad01ac01ac01ac0335033403340333033203310330,0x34303420342034103400340033f033f033e033d033c033c033b033b033a0339,0x350034f034e034d034d034c034c034b034a0349034803480347034603450344,0x35c035b035b035a035903580358035703560356035503540353035203510350,0x18301830183018201820182018101800180017f017f035f035e035e035d035d,0x361036103610360036001860186018601850185018501850184018401840183,0x367036603650365036403640364036303630363036303620362036203620361,0x3720371037103700370036f036e036d036c036b036b036a036a036903680367,0x37e037d037c037c037b037b037a037903780377037603750374037403730372,0x3890388038703870386038603850384038303830382038103800380037f037f,0x394039303920392039103900390038f038e038e038d038c038c038b038a038a,0x3a0039f039e039e039d039d039c039b039a039a039903990398039703960395,0x3a903a803a703a703a703a603a603a503a503a503a403a303a203a203a103a1,0x3b103b103b103b003af03ae03ad03ad03ad03ac03ab03ab03ab03aa03a903a9,0x3b803b803b703b703b703b603b603b503b503b503b403b303b303b203b203b2,0x3c103c003bf03be03be03bd03bd03bd03bc03bb03bb03bb03ba03b903b903b8,0x3ca03c903c803c803c703c703c603c503c403c403c403c303c303c203c203c2,0x10e010e010f03d203d203d103d003cf03ce03ce03cd03cc03cc03cb03cb03ca,0x3d801030104010403d703d703d60107010703d503d403d403d3010b010b010d,0x3e503e403e303e203e103e103e003df03de03dd03dc03dc03db03da03da03d9,0x3f103f103f003f003ef03ee03ed03ec03eb03ea03ea03e903e803e703e603e6,0x3fb03fb03fa03fa03fa03f903f803f803f703f603f503f503f403f403f303f2,0x400040003ff03ff03ff022a022a022a03fe03fe03fd03fd03fc03fc03fc03fc,0x4030403040304020402022e022e022e04010401040104010401040104010400,0x40a040904090237023602360408040704070406040504050405040404040404,0x246024602450245041404130412041104100410040f040e040d040c040c040b,0x41f041e041d041d041c041b041a041904190418041804170416041604150247,0xae00ae04240424042304220421042100070257025702560255025502540420]
def localHeights1 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs1 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_0 : ∀ i : Fin 32, refOK localPhase1 refs1 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_32 : ∀ i : Fin 32, refOK localPhase1 refs1 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_64 : ∀ i : Fin 32, refOK localPhase1 refs1 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_96 : ∀ i : Fin 32, refOK localPhase1 refs1 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_128 : ∀ i : Fin 32, refOK localPhase1 refs1 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_160 : ∀ i : Fin 32, refOK localPhase1 refs1 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_192 : ∀ i : Fin 32, refOK localPhase1 refs1 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_224 : ∀ i : Fin 32, refOK localPhase1 refs1 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_256 : ∀ i : Fin 32, refOK localPhase1 refs1 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_288 : ∀ i : Fin 32, refOK localPhase1 refs1 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_320 : ∀ i : Fin 32, refOK localPhase1 refs1 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_352 : ∀ i : Fin 32, refOK localPhase1 refs1 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_384 : ∀ i : Fin 32, refOK localPhase1 refs1 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_416 : ∀ i : Fin 32, refOK localPhase1 refs1 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_448 : ∀ i : Fin 32, refOK localPhase1 refs1 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_480 : ∀ i : Fin 32, refOK localPhase1 refs1 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_512 : ∀ i : Fin 32, refOK localPhase1 refs1 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_544 : ∀ i : Fin 32, refOK localPhase1 refs1 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_576 : ∀ i : Fin 32, refOK localPhase1 refs1 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_608 : ∀ i : Fin 32, refOK localPhase1 refs1 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_640 : ∀ i : Fin 32, refOK localPhase1 refs1 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_672 : ∀ i : Fin 32, refOK localPhase1 refs1 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_704 : ∀ i : Fin 32, refOK localPhase1 refs1 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_736 : ∀ i : Fin 32, refOK localPhase1 refs1 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_768 : ∀ i : Fin 32, refOK localPhase1 refs1 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_800 : ∀ i : Fin 32, refOK localPhase1 refs1 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_832 : ∀ i : Fin 32, refOK localPhase1 refs1 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_864 : ∀ i : Fin 32, refOK localPhase1 refs1 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_896 : ∀ i : Fin 32, refOK localPhase1 refs1 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_928 : ∀ i : Fin 32, refOK localPhase1 refs1 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_960 : ∀ i : Fin 32, refOK localPhase1 refs1 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_992 : ∀ i : Fin 32, refOK localPhase1 refs1 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 1024) : refOK localPhase1 refs1 i := by
  by_cases h0 : i < 32
  · have hh := refChecked1_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked1_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked1_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked1_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked1_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked1_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked1_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked1_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked1_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked1_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked1_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked1_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked1_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked1_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked1_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked1_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked1_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked1_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked1_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked1_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked1_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked1_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked1_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked1_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked1_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked1_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked1_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked1_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked1_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked1_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked1_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨0,36,384,8⟩
def refs2 : Array ℕ := #[0x430042f042e042e042d042c042c042b042a042a042904280427042704260425,0x436043604350435043404330433043204310264026302620261026102600430,0x43f043f043f043e043e043d043d043d043c043c043b043b043a043904380437,0x274027402730273027302720271027102700270026f026e026e026d026c026c,0x44204420442044204420442044204420442044104410441044104410440002b,0x448044804470447044604460446044604440444044404440445044404430442,0x277027602750275044f044f044e044d044c044c044b044a044a044a04490449,0x4a0049004802810280027f027e027d027c027c027b027b027a027a02790278,0x57005600560055005400540053005200510050004f004e004d004c004c004b,0x6100600060005f005e005e005d005c005c005b005a005a0059005900580058,0x6d006c006c006b006b006a0069006900680067006600650065006400630062,0x7600760076007500740073007300730072045104500450006f006f006e006d,0x7f007f007f007e007e007d007d007d007c007b007b007a0079007900780077,0x86008600850085008500840084008300830083008200820082008100800080,0x8e008e029202910291029102900290028f028f028f028e028d028d028d0086,0x29302930452009300920092001f001f001f0091009100900090008f008e008e,0x9e029c029c029b029a029a0299029802970297029602960295029502940294,0x2a102a102a0029f029f029e029d0454045300a300a200a100a000a0009f009f,0x2a602a604560456045500b300b200b202a502a4000000000001000102a302a2,0x45702b102b002b002af02af02ae02ad02ac02ab02aa02aa02a902a902a802a7,0x45902b802b802b702b702b602b602b502b502b402b302b202b2045804580457,0x45b02bd02bd02be02bd02bc02bc02bc02bc02bb02ba02ba045a045a04590459,0x45d02c302c302c302c202c202c202c202c102c102c1045c045b045b045b045b,0x45f045f045f02ca02c902c802c802c802c702c602c6045e045e045d045d045d,0x468046704660465046402d202d102d102d102d002d004630462046204610460,0x46d046d046c046c046b046b046a02dc02db02da02d902d802d8046904690468,0x2eb02ea02e902e90472047204710470046f02e402e302e302e202e102e1046e,0x47702f202f202f102f002f0047604750475047504740473047302ed02ec02ec,0x480047f047e047d047d02f702f702f602f502f5047c047b047a047904780478,0x305048704870486048604850485048404840300030002ff02ff048304820481,0x12d030c030c030b030a030a048a048a048a0489048904890488030603050305,0x30e030e030e030e030e030e030e012b012b012c012c012c012c012c012c012d,0x48c031003100310031003100310048b048b048b048b030e030e030e030e030e,0x49304930492049204910491049003150315048f048e048e048d048c048c048c,0x4980321032004970497049604960495049504940494031b031b031a031a0493,0x4a404a404a304a204a204a104a0032b032a049f049e049d049c049b049a0499,0x4ab033803370336033604aa04a904a904a904a804a704a704a60332033104a5,0x4b504b404b404b304b204b204b1033f033e04b004af04af04ae04ae04ad04ac,0x4be04bd04bc034d034d04bb04bb04ba04b904b804b704b704b6034603450345,0x35c035b035b035a0359035803580357035603560355035504c104c004bf04be,0x4c304c304c304c204c20182018101800180017f017f035f035e035e035d035d,0x4ca04c904c904c804c804c704c704c704c604c604c604c504c404c404c404c3,0x4cf04cf04ce04ce04cd04cd04cd04cc04cc04cc04cc04cb04cb04cb04cb04ca,0x4da04d904d904d804d804d704d604d504d404d304d304d204d204d104d004cf,0x4e504e404e304e304e204e204e104e004df04de04dd04dd04dc04dc04db04da,0x4f104f004ef04ef04ee04ee04ed04ec04eb04eb04ea04e904e804e704e604e6,0x4fb04fb04fa04fa04f904f804f804f704f604f604f504f404f404f304f204f2,0x5060505050405040503050305020502050105010500050004ff04fe04fd04fc,0x50e050e050d050d050d050c050c050b050b050b050a05090508050805070507,0x516051605160515051405140513051305130512051105100510050f050e050e,0x51e051e051d051c051c051b051b051a051a051a051905190519051805180517,0x527052605250525052505240524052305220521052105210520051f051f051e,0x52f052e052d052d052c052c052b052b052a052a052a05290529052805280528,0x53a05390538053705370536053505340533053305320531053105300530052f,0x54505450544054305420542054105400540053f053e053e053d053c053c053b,0x553055205510550054f054e054d054c054b054a054905490548054705470546,0x55e055e055d055d055c055c055b055a05590558055805570556055505540554,0x56905690568056805680567056605650564056305620562056105610560055f,0x56e056e056d056d056d056d056d03ff056c056c056b056b056a056a056a056a,0x5710571057105700570057005700402056f056f056f056f056f056f056f056e,0x57a057905790578057705770576057505750574057305730573057205720572,0x586058605850585058405830582058105800580057f057e057d057c057c057b,0xc0590058f058f058e000f058d058c058c058b058b058a0589058905880587,0x425042505950595059404220421042100070008000800090593059305920591]
def localHeights2 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs2 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_0 : ∀ i : Fin 32, refOK localPhase2 refs2 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_32 : ∀ i : Fin 32, refOK localPhase2 refs2 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_64 : ∀ i : Fin 32, refOK localPhase2 refs2 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_96 : ∀ i : Fin 32, refOK localPhase2 refs2 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_128 : ∀ i : Fin 32, refOK localPhase2 refs2 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_160 : ∀ i : Fin 32, refOK localPhase2 refs2 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_192 : ∀ i : Fin 32, refOK localPhase2 refs2 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_224 : ∀ i : Fin 32, refOK localPhase2 refs2 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_256 : ∀ i : Fin 32, refOK localPhase2 refs2 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_288 : ∀ i : Fin 32, refOK localPhase2 refs2 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_320 : ∀ i : Fin 32, refOK localPhase2 refs2 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_352 : ∀ i : Fin 32, refOK localPhase2 refs2 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_384 : ∀ i : Fin 32, refOK localPhase2 refs2 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_416 : ∀ i : Fin 32, refOK localPhase2 refs2 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_448 : ∀ i : Fin 32, refOK localPhase2 refs2 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_480 : ∀ i : Fin 32, refOK localPhase2 refs2 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_512 : ∀ i : Fin 32, refOK localPhase2 refs2 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_544 : ∀ i : Fin 32, refOK localPhase2 refs2 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_576 : ∀ i : Fin 32, refOK localPhase2 refs2 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_608 : ∀ i : Fin 32, refOK localPhase2 refs2 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_640 : ∀ i : Fin 32, refOK localPhase2 refs2 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_672 : ∀ i : Fin 32, refOK localPhase2 refs2 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_704 : ∀ i : Fin 32, refOK localPhase2 refs2 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_736 : ∀ i : Fin 32, refOK localPhase2 refs2 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_768 : ∀ i : Fin 32, refOK localPhase2 refs2 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_800 : ∀ i : Fin 32, refOK localPhase2 refs2 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_832 : ∀ i : Fin 32, refOK localPhase2 refs2 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_864 : ∀ i : Fin 32, refOK localPhase2 refs2 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_896 : ∀ i : Fin 32, refOK localPhase2 refs2 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_928 : ∀ i : Fin 32, refOK localPhase2 refs2 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_960 : ∀ i : Fin 32, refOK localPhase2 refs2 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_992 : ∀ i : Fin 32, refOK localPhase2 refs2 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 1024) : refOK localPhase2 refs2 i := by
  by_cases h0 : i < 32
  · have hh := refChecked2_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked2_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked2_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked2_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked2_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked2_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked2_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked2_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked2_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked2_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked2_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked2_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked2_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked2_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked2_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked2_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked2_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked2_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked2_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked2_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked2_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked2_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked2_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked2_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked2_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked2_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked2_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked2_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked2_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked2_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked2_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨0,36,392,8⟩
def refs3 : Array ℕ := #[0x596042f042e042e042d042c042c042b042a042a042904280427042704260425,0x43604360435043504340433043304320431059b059a05990598059805970596,0x43f043f043f043e043e043d043d043d043c043c043b043b043a043904380437,0x59f059f059e059e059e059d059c027102700270026f026e026e026d026c026c,0x442044204420442044204420442044204420441044104410441044104400440,0x448044804470447044604460446044604440444044404440445044404430442,0x277027602750275044f044f044e044d044c044c044b044a044a044a04490449,0x4a0049004802810280027f027e027d027c027c027b027b027a027a02790278,0x57005600560055005400540053005200510050004f004e004d004c004c004b,0x6100600060005f005e005e005d005c005c005b005a005a0059005900580058,0x28a006c006c006b006b006a0069006900680067006600650065006400630062,0x760076007600750074007300730073007200720071007100700070028b028a,0x7f007f007f007e007e007d007d007d007c007b007b007a0079007900780077,0x28c028c05a105a105a105a005a0008300830083008200820082008100800080,0x8e008e029202910291029102900290028f028f028f028e028d028d028d028c,0x29302930452045205a405a405a305a305a305a205a200900090008f008e008e,0x5a5029c029c029b029a029a0299029802970297029602960295029502940294,0x2a102a102a0029f029f029e029d0454045305aa05a905a805a705a705a605a6,0x2a602a604560456045505b005af05af05ae05ad05ac05ac05ab000102a302a2,0x45705b605b505b505b405b405b305b205b102ab02aa02aa02a902a902a802a7,0x45905ba05ba05b905b905b805b805b705b702b402b302b202b2045804580457,0x45b05bc05bc05bd05bc05bb05bb05bb05bb02bb02ba02ba045a045a04590459,0x45d05c005c005c005bf05bf05bf05bf05be02c102c1045c045b045b045b045b,0x45f045f045f05c505c405c305c305c305c205c105c1045e045e045d045d045d,0x4680467046604650464046405c905c905c905c805c805c705c6046204610460,0x5cf046d046c046c046b046b046a046a05ce05cd05cc05cb05cb05ca05ca0468,0x5d705d605d505d505d4047204710470046f046f05d305d305d205d105d105d0,0x47705de05de05dd05dc05dc05db05da05da047504740473047305d905d805d8,0x5e5047f047e047d047d05e405e405e305e205e205e105e005df047904780478,0x5ed05ec05ec05eb05eb048504850484048405ea05ea05e905e905e805e705e6,0x12d012d012d05f005ef05ef05ee05ee05ee0489048904890488048805ed05ed,0x48b048b048b030e030e030e030e030e030e030f030f030f030f030f030f012d,0x48c05f205f205f205f205f205f205f105f1048b048b048b048b048b048b048b,0x5f905f905f8049204910491049005f705f705f605f505f505f405f305f3048c,0x498060005ff05fe05fe05fd05fd05fc05fc0494049405fb05fb05fa05fa05f9,0x60a060a06090608060804a104a004a006070606060506040603060206010499,0x4ab04ab061106100610060f060e060e060e04a804a704a704a6060d060c060b,0x61a061906190618061704b204b104b1061606150614061406130613061204ac,0x4be04bd04bc06220622062106210620061f061e061d04b704b6061c061b061b,0x35c035b035b035a0359035803580357035603560355035504c104c004bf04be,0x6260626062604c204c204c206250624062406230623017e017d035e035d035d,0x4ca04ca04ca062a062a062906290629062804c604c604c60627062706270626,0x62e062e062d04ce04cd04cd04cd062c062c062c062c062b062b062b062b04ca,0x4da0637063706360636063506340633063204d304d3063106310630062f062e,0x6410640063f063f063e04e204e1063d063c063b063a063a06390639063804da,0x4f10648064706470646064606450644064304eb04ea04e904e804e806420642,0x651065106500650064f04f804f8064e064d064d064c064b064b064a064904f2,0x5060659065806580657065706560656065505010500050004ff065406530652,0x6600660065f050d050d050c050c065e065e065e065d065c065b065b065a0507,0x665066506650664066306630662051305130512051105110511066106600660,0x51e051e051d051d051d06680668066706670667066605190519051805180518,0x66f066e066d05250525052405240524066c066b066b066b066a06690669051e,0x676067506740674067306730672052b052a052a052a06710671067006700670,0x53a053a067c067b067b067a0679067806770533053205310531053005300676,0x545054505440544068106810680067f067f067e067d053e053d053c053c053b,0x553055205510550054f054f0687068606850684068306830682054705470546,0x55e055e055d055d055c055c055b068e068d068c068c068b068a068906880554,0x5690569056805680568056705660566069306920691069106900690068f055f,0x56e056e056d056d056d056d056d056d0696069606950695069406940694056a,0x57105710571057005700570057005700697069706970697069706970697056e,0x57a05790579069d069c069c069b069a069a0699069805730573057205720572,0x6a206a206a106a106a0069f069e058105800580057f057e057d057c057c057b,0xc0590058f058f058e000f058d058c058c058b058b058a05890589058806a3,0x425042505950595059406a606a506a5042b042c042c042d06a4059305920591]
def localHeights3 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs3 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_0 : ∀ i : Fin 32, refOK localPhase3 refs3 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_32 : ∀ i : Fin 32, refOK localPhase3 refs3 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_64 : ∀ i : Fin 32, refOK localPhase3 refs3 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_96 : ∀ i : Fin 32, refOK localPhase3 refs3 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_128 : ∀ i : Fin 32, refOK localPhase3 refs3 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_160 : ∀ i : Fin 32, refOK localPhase3 refs3 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_192 : ∀ i : Fin 32, refOK localPhase3 refs3 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_224 : ∀ i : Fin 32, refOK localPhase3 refs3 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_256 : ∀ i : Fin 32, refOK localPhase3 refs3 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_288 : ∀ i : Fin 32, refOK localPhase3 refs3 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_320 : ∀ i : Fin 32, refOK localPhase3 refs3 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_352 : ∀ i : Fin 32, refOK localPhase3 refs3 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_384 : ∀ i : Fin 32, refOK localPhase3 refs3 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_416 : ∀ i : Fin 32, refOK localPhase3 refs3 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_448 : ∀ i : Fin 32, refOK localPhase3 refs3 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_480 : ∀ i : Fin 32, refOK localPhase3 refs3 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_512 : ∀ i : Fin 32, refOK localPhase3 refs3 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_544 : ∀ i : Fin 32, refOK localPhase3 refs3 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_576 : ∀ i : Fin 32, refOK localPhase3 refs3 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_608 : ∀ i : Fin 32, refOK localPhase3 refs3 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_640 : ∀ i : Fin 32, refOK localPhase3 refs3 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_672 : ∀ i : Fin 32, refOK localPhase3 refs3 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_704 : ∀ i : Fin 32, refOK localPhase3 refs3 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_736 : ∀ i : Fin 32, refOK localPhase3 refs3 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_768 : ∀ i : Fin 32, refOK localPhase3 refs3 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_800 : ∀ i : Fin 32, refOK localPhase3 refs3 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_832 : ∀ i : Fin 32, refOK localPhase3 refs3 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_864 : ∀ i : Fin 32, refOK localPhase3 refs3 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_896 : ∀ i : Fin 32, refOK localPhase3 refs3 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_928 : ∀ i : Fin 32, refOK localPhase3 refs3 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_960 : ∀ i : Fin 32, refOK localPhase3 refs3 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_992 : ∀ i : Fin 32, refOK localPhase3 refs3 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 1024) : refOK localPhase3 refs3 i := by
  by_cases h0 : i < 32
  · have hh := refChecked3_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked3_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked3_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked3_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked3_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked3_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked3_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked3_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked3_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked3_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked3_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked3_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked3_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked3_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked3_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked3_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked3_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked3_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked3_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked3_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked3_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked3_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked3_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked3_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked3_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked3_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked3_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked3_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked3_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked3_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked3_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨0,36,400,16⟩
def refs4 : Array ℕ := #[0x430042f042e042e042d042c042c042b042a042a042904280427042704260425,0x43604360435043504340433043304320431059b059a05990598059805970430,0x43f043f043f043e043e043d043d043d043c043c043b043b043a043904380437,0x274027402730273027302720271027102700270026f026e026e026d026c026c,0x44204420442002d002d002d002d002d002d002c002c002c002c002c002b002b,0x448044804470447044604460446044604440444044404440445044404430442,0x277027602750275044f044f044e044d044c044c044b044a044a044a04490449,0x4a0049004802810280027f027e027d027c027c027b027b027a027a02790278,0x6b106b006b006af06ae06ae06ad06ac06ab06aa06a906a806a7004c004c004b,0x6bb06ba06ba06b906b806b806b706b606b606b506b406b406b306b306b206b2,0x28a02890289028802880287028602860285028402830282028206be06bd06bc,0x6bf0076007600750074007300730073007200720071007100700070028b028a,0x6c806c806c806c706c706c606c606c606c506c406c406c306c206c206c106c0,0x6cd028c05a105a105a105a005a006cc06cc06cc06cb06cb06cb06ca06c906c9,0x6d406d406d306d206d206d206d106d106d006d006d006cf06ce06ce06ce06cd,0x6da06da06d906d906d806d806d705a305a305a205a206d606d606d506d406d4,0x6e406e306e306e206e106e106e006df06de06de06dd06dd06dc06dc06db06db,0x6f006f006ef06ee06ee06ed06ec06eb06ea06e906e806e706e606e606e506e5,0x6fb06fb06fa06fa06f906f806f706f706f606f506f406f406f305ab06f206f1,0x708070707060706070507050704070307020701070006ff06fe06fe06fd06fc,0x71107100710070f070f070e070e070d070d070c070b070a070a070907090708,0x719071707170718071707160716071607160715071407130712071207110711,0x71e071d071d071d071c071c071c071c071b071b071b071a0719071907190719,0x7250725072507240723072207220722072107200720071f071f071e071e071e,0x730072f072e072d072c072c072b072b072b072a072a07290728072807270726,0x73a073a07390739073807370736073607350734073307320732073107310730,0x74607450744074407430743074207410740073f073e073e073d073c073c073b,0x750074f074f074e074d074d074c074b074b074b074a07490749074807470747,0x75c075b075a0759075907580758075707560756075507540753075207510751,0x766076507650764076407630763076207620761076107600760075f075e075d,0x311031103110312031301300131013101310133013301330768076807670766,0x5f105f105f105f105f105f105f105f105f10310031003100310031003100311,0x76c076b076b076a076a076a076a0769076907690769076907690769076905f1,0x77407740773077307720772077107700770076f076e076e076d076c076c076c,0x77d077c077b077a077a07790779077807780777077707760776077507750774,0x78a078a078907880788078707860786078507840783078207810780077f077e,0x795079507940793079307920791079107910790078f078f078e078d078c078b,0x7a107a007a0079f079e079e079d079d079c079b079a07990798079807970796,0x4be04bd04bc06220622062106210620061f061e061d061d07a407a307a207a2,0x17b017a017a01790178035803580357035603560355035504c104c004bf04be,0x7a90626062607a807a807a807a707a607a607a507a5017e017d017d017c017c,0x7ad07ad07ad07ac07ac07ab07ab0629062806280628062807aa07aa07aa07a9,0x7b0062e062d062d07af07af07af07ae07ae07ae07ae062b062b062b062b07ad,0x7b907b807b807b707b707b607b50633063207b407b407b307b307b207b107b0,0x7c00640063f063f063e063e07bf07be07bd07bc07bb07bb07ba0639063807b9,0x7c907c807c707c707c607c607c506440643064307c407c307c207c207c107c1,0x7ce065106500650064f07cd07cd07cc07cb07cb07ca064b064b064a06490649,0x7d707d607d507d507d40657065606560655065507d307d307d207d107d007cf,0x6600660065f065f065f07da07da07d907d907d907d8065c065b065b065a065a,0x7df07df07df06640663066306620662066207de07dd07dd07dd07dc07db0660,0x7e307e307e207e207e207e107e106670667066706660666066607e007e007e0,0x66f066e066d066d066d07e607e607e607e507e407e4066b066a0669066907e3,0x7e9067506740674067306730672067207e807e807e807e707e7067006700670,0x7ee07ee07ed067b067b067a067906780677067707ec07eb07eb07ea07ea07e9,0x7f407f407f307f307f206810680067f067f067e067d067d07f107f007f007ef,0x7fb07fa07f907f807f7054f068706860685068406830683068207f607f607f5,0x7fe07fe07fd07fd07fc055c055b068e068d068c068c068b068a068906880688,0x8010801080008000800056705660566069306920691069106900690068f07ff,0x80308030802056d056d056d056d056d06960696069506950694069406940694,0x571057105710570057005700570057006970697069706970697069706970803,0x57a05790579069d069c069c069b069a069a0699069806980698080408040572,0x6a206a206a106a106a0069f069e080608050580057f057e057d057c057c057b,0xc0590058f058f058e000f058d058c058c058b058b058a05890589058806a3,0x425042505950595059406a606a506a5042b042c042c042d06a406a408070591]
def localHeights4 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs4 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_0 : ∀ i : Fin 32, refOK localPhase4 refs4 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_32 : ∀ i : Fin 32, refOK localPhase4 refs4 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_64 : ∀ i : Fin 32, refOK localPhase4 refs4 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_96 : ∀ i : Fin 32, refOK localPhase4 refs4 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_128 : ∀ i : Fin 32, refOK localPhase4 refs4 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_160 : ∀ i : Fin 32, refOK localPhase4 refs4 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_192 : ∀ i : Fin 32, refOK localPhase4 refs4 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_224 : ∀ i : Fin 32, refOK localPhase4 refs4 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_256 : ∀ i : Fin 32, refOK localPhase4 refs4 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_288 : ∀ i : Fin 32, refOK localPhase4 refs4 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_320 : ∀ i : Fin 32, refOK localPhase4 refs4 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_352 : ∀ i : Fin 32, refOK localPhase4 refs4 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_384 : ∀ i : Fin 32, refOK localPhase4 refs4 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_416 : ∀ i : Fin 32, refOK localPhase4 refs4 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_448 : ∀ i : Fin 32, refOK localPhase4 refs4 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_480 : ∀ i : Fin 32, refOK localPhase4 refs4 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_512 : ∀ i : Fin 32, refOK localPhase4 refs4 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_544 : ∀ i : Fin 32, refOK localPhase4 refs4 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_576 : ∀ i : Fin 32, refOK localPhase4 refs4 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_608 : ∀ i : Fin 32, refOK localPhase4 refs4 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_640 : ∀ i : Fin 32, refOK localPhase4 refs4 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_672 : ∀ i : Fin 32, refOK localPhase4 refs4 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_704 : ∀ i : Fin 32, refOK localPhase4 refs4 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_736 : ∀ i : Fin 32, refOK localPhase4 refs4 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_768 : ∀ i : Fin 32, refOK localPhase4 refs4 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_800 : ∀ i : Fin 32, refOK localPhase4 refs4 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_832 : ∀ i : Fin 32, refOK localPhase4 refs4 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_864 : ∀ i : Fin 32, refOK localPhase4 refs4 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_896 : ∀ i : Fin 32, refOK localPhase4 refs4 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_928 : ∀ i : Fin 32, refOK localPhase4 refs4 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_960 : ∀ i : Fin 32, refOK localPhase4 refs4 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_992 : ∀ i : Fin 32, refOK localPhase4 refs4 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 1024) : refOK localPhase4 refs4 i := by
  by_cases h0 : i < 32
  · have hh := refChecked4_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked4_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked4_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked4_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked4_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked4_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked4_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked4_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked4_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked4_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked4_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked4_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked4_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked4_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked4_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked4_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked4_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked4_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked4_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked4_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked4_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked4_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked4_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked4_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked4_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked4_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked4_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked4_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked4_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked4_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked4_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨0,36,416,16⟩
def refs5 : Array ℕ := #[0x596080f080e080e080d080c080c080b080a080a0809080806b106b106b20425,0x43604360435043504340433043304320431059b059a05990598059805970596,0x43f043f043f043e043e043d043d043d043c043c043b043b043a043904380437,0x59f059f059e0273027302720271027102700270026f026e026e026d026c026c,0x442044204420442044204420442044204420441044104410441044104400440,0x448044804470447044604460446044604440444044404440445044404430442,0x277027602750275044f044f044e044d044c044c044b044a044a044a04490449,0x812081108100047004600450044004300420042004100410040027a02790278,0x6b106b006b006af06ae06ae06ad06ac06ab06aa06a906a806a7081408140813,0x6bb06ba06ba06b906b806b806b706b606b606b506b406b406b306b306b206b2,0x81502890289028802880287028602860285028402830282028206be06bd06bc,0x6bf06bf06bf081c081b081a081a081a08190819081808180817081708160815,0x81d06c806c806c706c706c606c606c606c506c406c406c306c206c206c106c0,0x6cd06cd08230823082308220822082108210821082008200820081f081e081e,0x82708270826082508250825082406d106d006d006d006cf06ce06ce06ce06cd,0x82906da06d906d906d806d806d706d706d7057b057b057a057a082808270827,0x6e408320832083108300830082f082e082d082d082c082c082b082b082a082a,0x83d083d083c083b083b083a083908380837083608350834083306e606e506e5,0x847084708460846084508440843084308420841084006f406f306f3083f083e,0x85308520851085108500850084f084e084d084c084b0700084a084a08490848,0x85c085b085b085a085a08590859085808580857085608550855085408540853,0x86308610861086208610860086008600860085f085e0714085d085d085c085c,0x869086808680868086708670867086708660866086608650864086308630863,0x871087108710870086f086e086e086e086d086c086c086b086b086a086a0869,0x87c087b087a087908780877066e066e066e0876087608750874087408730872,0x885088508840884088308830882088208810880087f087e087e087d087d087c,0x890088f088e088e088d088d088c088b088a088a088908890888088708870886,0x89b089a089a0899089808970896089508950895089408930893089208910891,0x8a708a608a508a408a408a308a308a208a108a108a0089f089e089d089c089c,0x8b108b008b008af08af08ae08ae08ad08ad08ac08ac08ab08ab08aa08a908a8,0x48c048c048c048d048e048e048f048f048f08b308b308b308b208b208b108b1,0x8b408b408b4076907690769076907690769076a076a076a076a076a076a048c,0x8b708b608b608b608b608b608b608b508b508b408b408b408b408b408b408b4,0x8be08be08bd08bd04ce062d08bc07af07af08bb08ba08ba08b908b808b808b7,0x8c708c608c508c408c408c308c308c208c208c108c108c008c008bf08bf08be,0x8d408d408d308d208d208d108d008d008cf08ce08cd08cc08cb08ca08c908c8,0x8e008e008df08de08de08dd08dc08dc08dc08db08da08d908d808d708d608d5,0x7a107a007a0079f079e079e079d079d079c079b079a079a08e308e308e208e1,0x350034f034e034d034d062106210620061f061e061d061d07a407a307a207a2,0x8e708e608e608e508e401770177017601750175017403540353035203510350,0x8ef08ef08ef08ee08ee08ee08ed08ec08ec08eb08eb08ea08e908e908e808e8,0x8f608f508f508f408f408f308f308f308f208f208f208f108f008f008f008ef,0x8fb08fb08fa08fa08f908f908f908f808f808f808f808f708f708f708f708f6,0x9060905090509040904090309020901090008ff08ff08fe08fe08fd08fc08fb,0x9110910090f090f090e090e090d090c090b090a090909090908090809070906,0x91c091b091a091a091909190918091709160916091509140913091309120912,0x9260926092509250924092309230922092109210920091f091f091e091d091d,0x932093109300930092f092f092e092e092d092d092c092b092a092909280927,0x93c093c093b093a093a09390939093809380938093709360935093509340933,0x94409440944094309420942094109400940093f093e093e093e093d093c093c,0x94b094b094a094a094a09490949094809480948094709460946094509450945,0x952072b095109510951095009500950094f094e094e094e094d094c094c094b,0x95b095a09590958095709570956095609550955095509540954095309530953,0x9650965096409630963096209610960095f095f095e095d095d095c095c095b,0x96f096f096e096e096d07f2096c096b096b096a096909690968096709670966,0x97c097b097a0979097807f70977097609750974097309730972097109710970,0x987098709860986098507fc098409830982098109810980097f097e097d097d,0x9910991099008000800098f098e098e098d098c098b098b098a098a09890988,0x803080308020802080208020802080209940994099309930992099209920992,0x997099709970996099609960996099609950995099509950995099509950803,0x6d6099c099c099b099a099a0999099809980699069806980698080408040804,0x6a206a206a106a106a0069f069e08060805080509a0099f099e099d099d05a2,0x43009a909a809a809a7026209a609a509a509a409a409a309a209a209a106a3,0x425042505950595059406a606a506a5042b042c042c042d06a406a4080709aa]
def localHeights5 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs5 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_0 : ∀ i : Fin 32, refOK localPhase5 refs5 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_32 : ∀ i : Fin 32, refOK localPhase5 refs5 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_64 : ∀ i : Fin 32, refOK localPhase5 refs5 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_96 : ∀ i : Fin 32, refOK localPhase5 refs5 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_128 : ∀ i : Fin 32, refOK localPhase5 refs5 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_160 : ∀ i : Fin 32, refOK localPhase5 refs5 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_192 : ∀ i : Fin 32, refOK localPhase5 refs5 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_224 : ∀ i : Fin 32, refOK localPhase5 refs5 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_256 : ∀ i : Fin 32, refOK localPhase5 refs5 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_288 : ∀ i : Fin 32, refOK localPhase5 refs5 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_320 : ∀ i : Fin 32, refOK localPhase5 refs5 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_352 : ∀ i : Fin 32, refOK localPhase5 refs5 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_384 : ∀ i : Fin 32, refOK localPhase5 refs5 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_416 : ∀ i : Fin 32, refOK localPhase5 refs5 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_448 : ∀ i : Fin 32, refOK localPhase5 refs5 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_480 : ∀ i : Fin 32, refOK localPhase5 refs5 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_512 : ∀ i : Fin 32, refOK localPhase5 refs5 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_544 : ∀ i : Fin 32, refOK localPhase5 refs5 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_576 : ∀ i : Fin 32, refOK localPhase5 refs5 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_608 : ∀ i : Fin 32, refOK localPhase5 refs5 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_640 : ∀ i : Fin 32, refOK localPhase5 refs5 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_672 : ∀ i : Fin 32, refOK localPhase5 refs5 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_704 : ∀ i : Fin 32, refOK localPhase5 refs5 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_736 : ∀ i : Fin 32, refOK localPhase5 refs5 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_768 : ∀ i : Fin 32, refOK localPhase5 refs5 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_800 : ∀ i : Fin 32, refOK localPhase5 refs5 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_832 : ∀ i : Fin 32, refOK localPhase5 refs5 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_864 : ∀ i : Fin 32, refOK localPhase5 refs5 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_896 : ∀ i : Fin 32, refOK localPhase5 refs5 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_928 : ∀ i : Fin 32, refOK localPhase5 refs5 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_960 : ∀ i : Fin 32, refOK localPhase5 refs5 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_992 : ∀ i : Fin 32, refOK localPhase5 refs5 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 1024) : refOK localPhase5 refs5 i := by
  by_cases h0 : i < 32
  · have hh := refChecked5_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked5_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked5_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked5_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked5_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked5_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked5_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked5_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked5_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked5_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked5_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked5_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked5_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked5_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked5_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked5_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked5_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked5_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked5_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked5_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked5_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked5_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked5_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked5_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked5_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked5_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked5_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked5_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked5_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked5_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked5_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨0,36,432,16⟩
def refs6 : Array ℕ := #[0x596080f080e080e080d080c080c080b080a080a0809080806b106b106b206b3,0x43604360435043504340433043304320431059b059a05990598059805970596,0x9ab09ab09ab043e043e043d043d043d043c043c043b043b043a043904380437,0x59f059f059e059e059e059d059c059c09b009b009af09ae09ae09ad09ac09ac,0x442044204420442044204420442044204420441044104410441044104400440,0x448044804470447044604460446044604440444044404440445044404430442,0x3d003c003b003b003a003a0039003800370037003600350035044a04490449,0x8120811081000470046004500440043004200420041004100400040003f003e,0x6b106b006b006af06ae06ae06ad06ac06ab06aa06a906a806a7081408140813,0x9b106ba06ba06b906b806b806b706b606b606b506b406b406b306b306b206b2,0x81509bc09bc09bb09bb09ba09b909b909b809b709b609b509b509b409b309b2,0x9bd06bf06bf081c081b081a081a081a08190819081808180817081708160815,0x81d081d081d09c509c509c409c409c409c309c209c209c109c009c009bf09be,0x9c809c809c709c709c709c609c6082108210821082008200820081f081e081e,0x9cc082708260825082508250824082409cb09cb09cb09ca09c909c909c909c8,0x829082909d009d009cf09cf09ce09ce09ce040b040b040a040a09cd09cc09cc,0x9d909d809d809d709d609d609d509d409d309d309d209d209d1082b082a082a,0x9e109e109e009df09df09de09dd09dc097809db097908340833083309da09da,0x9ea09ea09e909e909e809e709e609e6096d09e5096e084009e409e409e309e2,0x9f609f509f409f409f309f309f209f109f009ef09ee084b09ed09ed09ec09eb,0x9ff09fe09fe09fd09fd09fc09fc09fb09fb09fa09f909f809f809f709f709f6,0x8640a050a050a060a050a040a040a040a040a030a020a020a010a0009ff09ff,0xa0d0a0c0a0c0a0b0a0a0a0a0a0a0a0a0a090a090a090a080a070a070a070864,0xa140a140a140a130a120a110a110a110a100a0f0a0f0a0e0a0e0a0d0a0d0a0d,0xa1e0a1d0a1c0a1b0a1a0a1a03c003c003c00a190a190a180a170a170a160a15,0xa280a270a260a260a250a250a240a240a230a220a210a200a200a1f0a1f0a1e,0xa340a330a320a320a310a300a2f0a2e0a2d0a2d0a2c0a2c0a2b0a2a0a2a0a29,0xa3e0a3d0a3d0a3c0a3b0a3b0a3a0a390a390a390a380a370a370a360a350a35,0xa4b0a4a0a490a480a480a470a470a460a450a450a440a430a420a410a400a3f,0xa550a540a540a530a530a520a520a510a510a500a500a4f0a4f0a4e0a4d0a4c,0x76c076c076c05f405f505f505f605f605f60490049004900a570a570a560a55,0x8b508b508b508b508b508b508b508b508b5076b076b076b076b076b076b076c,0xa5b0a5a0a5a0a5a0a5a0a590a590a580a580a580a580a580a580a580a5808b5,0xa630a630a620a620a610a610a600a5f0a5f0a5e0a5d0a5d0a5c0a5b0a5b0a5b,0xa6c0a6b0a6a0a690a690a680a680a670a670a660a660a650a650a640a640a63,0xa790a790a780a770a770a760a750a750a740a730a720a710a700a6f0a6e0a6d,0x8e008e008df08de08de08dd08dc08dc08dc08db08da08da0a7d0a7c0a7b0a7a,0x61a0619061906180617079e079d079d079c079b079a079a08e308e308e208e1,0x1700a800a7f0a7e0a7e034c034c034b034a0349034804b704b6061c061b061b,0xa8b0a8a0a8a0a890a880a870a870a860a850a850a840a840a830a820a810170,0xa940a930a930a920a920a920a910a900a900a8f0a8f0a8e0a8d0a8d0a8c0a8c,0xa9a0a9a0a9a0a990a990a980a980a970a960a960a960a960a950a950a950a94,0xa9e0a570491049105f705f705f70a9d0a9d0a9d0a9d0a9c0a9c0a9b0a9b0a9a,0xaa80aa70aa70aa60aa60aa50aa40aa30aa20aa10aa10aa00aa00a550a9f0a9e,0xab40ab30ab20ab20ab10ab10ab00aaf0aae0aad0aac0aab0aaa0aaa0aa90aa8,0xabf0abe0abd0abd0abc0a390abb0aba0ab90ab90ab80ab70ab60ab60ab50ab5,0xac90ac90ac80ac80ac70ac60ac60ac50ac40ac40ac30ac20ac20ac10ac00ac0,0xad50ad40ad30ad20ad10ad10ad00ad00acf0acf0ace0ace0acd0acc0acb0aca,0xadd0add0adc0adc0adc0adb0adb0ada0ada0ada0ad90ad80ad70ad70ad60ad6,0xae50ae50ae50ae40ae30ae30ae20ae20ae20ae10ae00adf0adf0ade0add0add,0xaec0aeb0aea0aea0aea0ae90ae90ae80ae80ae80ae70ae70ae70ae60ae60ae6,0xaf402d10af30af20af20af10af10af10af00aef0aef0aef0aee0aed0aed0aec,0xafd0afc0afb0afb0afa0af90af80af80af70af70af70af60af60af50af50af5,0xb070b070b060b050b050b040b030b020b010b010b000aff0aff0afe0afe0afd,0x9e409e4084008400842096d09e60b0c0b0c09e80b0b0b0b0b0a0b090b090b08,0x8330b10083408350837097809dd09de0b0f09df0b0e0b0e09e109e209e20b0d,0xb190b190b180986098509850b170b160b150b140b140b130b1209d90b110b11,0x99109910990099009900b210b200b200b1f0b1e0b1d0b1d0b1c0b1c0b1b0b1a,0xb260b260b250b250b250b250b250b250b240b240b230b230b220b220b220992,0xb290b290b290b280b280b280b280b280b270995099509950995099509950b26,0x6d6099c099c099b099a099a0999099809980b2c0b2b0b2b0b2b0b2a0b2a0b2a,0xb370b370b360b360b350b340b330b320b310b310b300b2f0b2e0b2d0b2d05a2,0x43009a909a809a809a7026209a609a509a509a409a409a309a209a209a10b38,0x6b306b30b3e0b3e0b3d0b3c0b3b0b3b080b080c080c080d0b3a0b3a0b3909aa]
def localHeights6 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs6 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_0 : ∀ i : Fin 32, refOK localPhase6 refs6 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_32 : ∀ i : Fin 32, refOK localPhase6 refs6 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_64 : ∀ i : Fin 32, refOK localPhase6 refs6 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_96 : ∀ i : Fin 32, refOK localPhase6 refs6 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_128 : ∀ i : Fin 32, refOK localPhase6 refs6 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_160 : ∀ i : Fin 32, refOK localPhase6 refs6 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_192 : ∀ i : Fin 32, refOK localPhase6 refs6 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_224 : ∀ i : Fin 32, refOK localPhase6 refs6 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_256 : ∀ i : Fin 32, refOK localPhase6 refs6 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_288 : ∀ i : Fin 32, refOK localPhase6 refs6 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_320 : ∀ i : Fin 32, refOK localPhase6 refs6 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_352 : ∀ i : Fin 32, refOK localPhase6 refs6 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_384 : ∀ i : Fin 32, refOK localPhase6 refs6 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_416 : ∀ i : Fin 32, refOK localPhase6 refs6 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_448 : ∀ i : Fin 32, refOK localPhase6 refs6 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_480 : ∀ i : Fin 32, refOK localPhase6 refs6 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_512 : ∀ i : Fin 32, refOK localPhase6 refs6 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_544 : ∀ i : Fin 32, refOK localPhase6 refs6 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_576 : ∀ i : Fin 32, refOK localPhase6 refs6 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_608 : ∀ i : Fin 32, refOK localPhase6 refs6 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_640 : ∀ i : Fin 32, refOK localPhase6 refs6 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_672 : ∀ i : Fin 32, refOK localPhase6 refs6 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_704 : ∀ i : Fin 32, refOK localPhase6 refs6 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_736 : ∀ i : Fin 32, refOK localPhase6 refs6 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_768 : ∀ i : Fin 32, refOK localPhase6 refs6 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_800 : ∀ i : Fin 32, refOK localPhase6 refs6 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_832 : ∀ i : Fin 32, refOK localPhase6 refs6 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_864 : ∀ i : Fin 32, refOK localPhase6 refs6 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_896 : ∀ i : Fin 32, refOK localPhase6 refs6 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_928 : ∀ i : Fin 32, refOK localPhase6 refs6 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_960 : ∀ i : Fin 32, refOK localPhase6 refs6 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_992 : ∀ i : Fin 32, refOK localPhase6 refs6 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 1024) : refOK localPhase6 refs6 i := by
  by_cases h0 : i < 32
  · have hh := refChecked6_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked6_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked6_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked6_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked6_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked6_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked6_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked6_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked6_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked6_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked6_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked6_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked6_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked6_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked6_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked6_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked6_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked6_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked6_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked6_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked6_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked6_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked6_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked6_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked6_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked6_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked6_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked6_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked6_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked6_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked6_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨0,36,448,16⟩
def refs7 : Array ℕ := #[0x596080f080e080e080d080c080c080b080a080a0809080806b106b106b206b3,0xb400b400b3f043504340433043304320431059b059a05990598059805970596,0x9ab09ab09ab0b480b480b470b470b470b460b460b450b450b440b430b420b41,0x59f059f059e059e059e059d059c059c09b009b009af09ae09ae09ad09ac09ac,0x442044204420442044204420442044204420441044104410441044104400440,0x330033003200320031003100310031002f002f002f002f0030044404430442,0x3d003c003b003b003a003a0039003800370037003600350035003500340034,0x8120811081000470046004500440043004200420041004100400040003f003e,0x42706b006b006af06ae06ae06ad06ac06ab06aa06a906a806a7081408140813,0x9b10b4f0b4f0b4e0b4d0b4d0b4c0b4b0b4b0b4a0b490b490425042504260426,0xb5009bc09bc09bb09bb09ba09b909b909b809b709b609b509b509b409b309b2,0x9bd09bd09bd0b570b560b550b550b550b540b540b530b530b520b520b510b50,0xb5a0b5a0b5a0b590b590b580b5809c409c309c209c209c109c009c009bf09be,0xb5f09c809c709c709c709c609c60b5e0b5e0b5e0b5d0b5d0b5d0b5c0b5b0b5b,0x9cc09cc0b650b640b640b640b630b630b620b620b620b610b600b600b600b5f,0xb690b690b680b680b670b670b660b660b66023a023a0239023909cd09cc09cc,0x97e0b710b710b700b6f0b6f0b6e0b6d0b6c0b6c0b6b09d209d109d10b6a0b6a,0x97209720b7509740974097609770b7407f70b7307f8097a097c097c0b720b72,0xb7a0b7a0b790b79096a0b78096c096c07f20b7707f3096e096f096f0b760971,0xb860b850b840b840b830b830b820b810b800b7f0b7e09ee0b7d0b7d0b7c0b7b,0xb8f0b8e0b8e0b8d0b8d0b8c0b8c0b8b0b8b0b8a0b890b880b880b870b870b86,0xb980b970b970b960b950b940b940b940b940b930b920b920b910b910b900b8f,0xb9e0b9d0b9d0b9d0b9c0b9b0b9b0b9b0b9a0b9a0b9a0b990b980b980b980b98,0xba50ba50ba50ba40ba30ba20ba20ba20ba10ba00ba00b9f0b9f0b9e0b9e0b9e,0xbb10bb00baf0bae0bad0bad0bac0bac0bac0bab0bab0baa0ba90ba80ba70ba6,0xbbb0bbb0bba0bba0bb90bb80bb70bb70bb60bb50bb40bb30bb30bb20bb20bb1,0xbc70bc60bc50bc50bc40bc40bc30bc20bc10bc10bc00bbf0bbe0bbd0bbd0bbc,0xbd10bd00bd00bcf0bce0bcd0bcc091909190919091a0bcb0bcb0bca0bc90bc8,0xbdd01410bdc0bdb0bdb0bda0bda0bd90bd80bd70bd60bd50bd40bd30bd20bd2,0x8fd0be50be50be40be40be30be30be20be20be10be10be00be00bdf0bde013f,0x8b708b708b70be90be80be80be70be70be70be60be60be608fb08fb08fd08fd,0xbea0bea0bea0bea0bea0a580a580a580a580a590a590a590a590a590a5908b7,0xbed0bec0bec0bec0bec0bec0bec0beb0beb0bea0bea0bea0bea0bea0bea0bea,0xbf40bf40bf30bf3018d03650bf2036403640bf10bf00bf00bef0bee0bee0bed,0xbfd0bfc0bfb0bfa0bfa0bf90bf90bf80bf80bf70bf70bf60bf60bf50bf50bf4,0xa790a790a780a770a770a760a750a750a740a730a720c020c010c000bff0bfe,0x795079507940793079308dd08dc08dc08dc08db08da08da0a7d0a7c0a7b0a7a,0x34304b404b404b304b204b204b104b106160615061407990798079807970796,0xc0b0c0a0c090c080c080c070c07016b016a0c060c050c050c040c0303440344,0xc170c160c160c150c140c130c130c120c110c110c100c0f0c0e0c0d0c0c0c0b,0xc1f0c1f0c1f0c1e0c1e0c1e0c1d0c1c0c1c0c1b0c1b0c1a0c190c190c180c18,0xc260c250c250c240c240c230c230c230c220c220c220c220c210c200c200c1f,0x8b208b2013501350c290c290c290c280c280c280c280c270c270c270c270c26,0xc330c320c320c310c310c300c2f0c2e0c2d0c2c0c2c0c2b0c2b08b10c2a08b2,0xc3f0c3e0c3d0c3d0c3c0c3b0c3a0c390c380c370c360c360c350c350c340c33,0xc480c4708940894089508950c460c450c440c440c430c420c410c410c400c40,0xc540c540c530c520c510c500c500c4f0c4e0c4e0c4d0c4c0c4c0c4b0c4a0c49,0xc600c5f0c5e0c5e0c5d0c5d0c5c0c5b0c5a0c5a0c590c590c580c570c560c55,0xc680c680c670c670c670c660c660c650c650c650c640c630c620c620c610c61,0xc700c6f0c6f0c6e0c6d0c6d0c6c0c6c0c6c0c6b0c6a0c6a0c6a0c690c680c68,0xc770c770c760c750c750c740c740c730c730c730c720c720c720c710c710c71,0xc7e00e50c7d0c7d0c7d0c7c0c7c0c7c0c7b0c7a0c7a0c7a0c790c780c780c77,0xc860c850c840c840c830afa0c820c820c810c810c810c800c800c7f0c7f0c7f,0xc900c900c8f0c8e0c8e0c8d0c8c0c8b0c8a0c8a0c890c880c880c870c870c86,0x6f306f306f406f406f6084208430c950c9508450c940c940c930c920c920c91,0x6e60c9906e70835083708370839083a0c98083b0c970c97083d083e083e0c96,0xb190b190b180b180ca10ca10ca00c9f0c9e0c9d0c9d0c9c0c9b06e40c9a0c9a,0xcaa0caa0ca90ca90ca90ca80ca70ca70ca60ca50ca40ca40ca30ca30ca20b1a,0xcad0cad0cac0cac0cac0cac0cac0cac0cab0b240b230b230b220b220b220b22,0xb290b290b290b280b280b280b280b280b270b270b270b270b270b270b270cad,0x900cb30cb30cb20cb10cb10cb00caf0caf00250cae0cae0cae002700270b2a,0xb370b370b360b360b350b340b330b320b310b310b300b2f0b2e0b2d0b2d0091,0x5960cbc0cbb0cbb0cba05990cb90cb80cb80cb70cb70cb60cb50cb50cb40b38,0x6b306b30b3e0b3e0b3d0b3c0b3b0b3b080b080c080c080d0b3a0b3a0b390cbd]
def localHeights7 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs7 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_0 : ∀ i : Fin 32, refOK localPhase7 refs7 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_32 : ∀ i : Fin 32, refOK localPhase7 refs7 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_64 : ∀ i : Fin 32, refOK localPhase7 refs7 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_96 : ∀ i : Fin 32, refOK localPhase7 refs7 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_128 : ∀ i : Fin 32, refOK localPhase7 refs7 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_160 : ∀ i : Fin 32, refOK localPhase7 refs7 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_192 : ∀ i : Fin 32, refOK localPhase7 refs7 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_224 : ∀ i : Fin 32, refOK localPhase7 refs7 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_256 : ∀ i : Fin 32, refOK localPhase7 refs7 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_288 : ∀ i : Fin 32, refOK localPhase7 refs7 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_320 : ∀ i : Fin 32, refOK localPhase7 refs7 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_352 : ∀ i : Fin 32, refOK localPhase7 refs7 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_384 : ∀ i : Fin 32, refOK localPhase7 refs7 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_416 : ∀ i : Fin 32, refOK localPhase7 refs7 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_448 : ∀ i : Fin 32, refOK localPhase7 refs7 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_480 : ∀ i : Fin 32, refOK localPhase7 refs7 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_512 : ∀ i : Fin 32, refOK localPhase7 refs7 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_544 : ∀ i : Fin 32, refOK localPhase7 refs7 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_576 : ∀ i : Fin 32, refOK localPhase7 refs7 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_608 : ∀ i : Fin 32, refOK localPhase7 refs7 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_640 : ∀ i : Fin 32, refOK localPhase7 refs7 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_672 : ∀ i : Fin 32, refOK localPhase7 refs7 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_704 : ∀ i : Fin 32, refOK localPhase7 refs7 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_736 : ∀ i : Fin 32, refOK localPhase7 refs7 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_768 : ∀ i : Fin 32, refOK localPhase7 refs7 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_800 : ∀ i : Fin 32, refOK localPhase7 refs7 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_832 : ∀ i : Fin 32, refOK localPhase7 refs7 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_864 : ∀ i : Fin 32, refOK localPhase7 refs7 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_896 : ∀ i : Fin 32, refOK localPhase7 refs7 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_928 : ∀ i : Fin 32, refOK localPhase7 refs7 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_960 : ∀ i : Fin 32, refOK localPhase7 refs7 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_992 : ∀ i : Fin 32, refOK localPhase7 refs7 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 1024) : refOK localPhase7 refs7 i := by
  by_cases h0 : i < 32
  · have hh := refChecked7_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked7_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked7_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked7_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked7_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked7_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked7_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked7_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked7_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked7_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked7_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked7_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked7_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked7_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked7_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked7_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked7_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked7_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked7_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked7_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked7_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked7_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked7_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked7_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked7_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked7_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked7_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked7_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked7_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked7_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked7_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨36,37,352,32⟩
def refs8 : Array ℕ := #[0xcc20cc10cc00cc00cbf0cbe0cbe025800050005000400030002000200010000,0xcce0cce0ccd0ccc0ccb0cca0cc90cc800130cc70cc600100cc50cc40cc30cc2,0xcd80cd80cd70cd60cd50cd40cd405a404520cd30cd20cd10cd00cd00ccf0ccf,0xcdd0cdd0cdd0029002900290cdc0cdc0cdc00260cdb0cdb00240cda0cda0cd9,0xce00ce00ce00ce00ce00ce00ce00ce00ce00cdf0cdf0cdf0cdf0cdf0cdf0cde,0xce40ce40ce30ce30ce20ce20ce20ce20ce10ce10ce10ce10ce10ce10ce00ce0,0x3d003d003b003b0ce6003a0039003900370037003700350035003500340ce5,0x81208120810081000460045004500430ce900420ce800410ce70ce7003f003f,0x6b106b006b006af06ae06ae0cec06ac06ac06aa06a906a906a70ceb08140cea,0xcf00cef0cef06b906b80cee06b706b60ced06b506b406b406b306b306b206b2,0xcf90cf80cf80cf70cf70cf60cf50cf50cf40cf40cf30cf20cf20cf106bc06bc,0xd030d020d020d010d000cff0cff0cff0cfe0cfd0cfc0cfc0cfb0cfb0cfa0cf9,0xd0d0d0c0d0c0d0b0d0a0d0a0d0a0d090d080d080d070d060d060d050d040d04,0xd0e0d0e0d0e028d028d028d028c028c028c05a105a105a105a005a00d0d0d0d,0x99b0cb20d140d130d130d130d120d120d120d110d110d110d100d0f0d0f0d0f,0xd170d170d160d160cd40cd40cd60cd50cd60d150d15099c099c099c099b099b,0x5a50d1d0d1d029b0d1c0d1c029802980d1b0d1b0d1a0d1a0d190d190d180d18,0x2a102a102a0029f0d1f029e029d0454045305a905a905a805a705a70d1e0d1e,0x2a602a604560456045505b005af05af05ae02a4000000000001000102a302a2,0x45705b605b505b505b402af02ae02ad02ac02ab02aa02aa02a902a902a802a7,0xd260d250d240d230d230d220d2202b50d2102b302b302b20d20045804580457,0xd2b0d2a0d2a0d2a0d2a0d290d290d290d290d280d280d280d270d270d260d26,0xda00da02c502c502c502c402c402c402c302c302c30d2d0d2c0d2c0d2c0d2b,0xd330d320d320d320d310d310d300d300d300d2f0d2f0d2f0d2e0d2e0d2e00da,0xd3c0d3b0d3a0d3a0d390d390d380d370d370d360d350d350d340d340d340d33,0xd450d450d440d430d420d420d410d410d400d3f0d3f0d3e0d3e0d3d0d3d0d3c,0x2eb02ea02e902e90d4e0d4d0d4c0d4b0d4a0d4a0d490d490d480d470d470d46,0x1fc0d5102f202f102f002f00d5002010201020102020203020302ed0d4f0d4f,0xd5702fb0d560d550d550d540d5402f60d5302f50d5201f901f901fa01fb01fb,0x3050d5f04870d5e0d5e0d5d0d5d0d5c0d5c0d5b0d5b0d5a0d5a0d590d5802fd,0x30c030c030c030b030a030a048a03080308030703070307030603060d600d60,0x12b012b012b012b012b012b012b012b012b012c012c030d030d030d030d030c,0x3110d61031003100310030f030f030e030e030e030e030e030e030e030e012b,0xd670d670d660d660d650d650d650d640d640c290d630d6303130d620d620311,0xd7103220d700d6f0d6f0d6e0d6e0d6d0d6d0d6c0d6c0d6b0d6b0d6a0d690d68,0xd790d79032e0d780d78032c0d770d770d760d7503290d7403270d730d720324,0x338033803370336033601ad01ac01ac01ac03350d7a03340333033203320330,0xd810d800d7f0d7e0d7d0d7d0d7c0d7c0d7b04b004af033c033b033b033a0339,0xd8d0d8c0d8b0d8a0d8a0d890d890d880d870d870d860d850d840d840d830d82,0xd980d970d970d970d960d960d950d940d930d930d920d910d900d8f0d8e0d8e,0x1850185018501850184018401840d9b0d9b0d9b0d9a0d9a0d990d990d980d98,0xd9e0d9e0d9e0d9e0d9e0d9d0d9d0d9c0d9c0d9c0d9c0d9c0186018601860186,0x18e0da30da20da2018c0da10da10da00da00da00da00d9f0d9f0d9f0d9f0d9e,0x1990198019801970197019601950194019301920192019101910190018f018e,0x1a401a301a201a201a10da50da4019f019e019d019c019c019b019b019a0199,0x1af01ae01ad01ad01ac01ac01ab01aa01a901a901a801a701a601a601a501a5,0xdaa0daa01b801b80da901b601b60da801b401b40da701b201b201b101b00da6,0xdb30db20db10db10db00db00daf0daf0dae0dae0dad0dac0dab01bb01bb01ba,0xdbc0dbc0dbb0dba0dba0db90db90db80db70db70db60db60db50db50db40db4,0x1d80dc20dc10dc10dc00dc00dc00dc00dbf0dbf0dbe0dbd0dbd0dbd0dbc0dbc,0xdc90dc80dc70dc70dc60dc50dc40dc40dc40dc40dc30dc301d901d901d901d8,0xdd20dd20dd10dd00dd00dcf0dcf0dce0dcd0dcc0dcc0dcb0dcb0dca0dc90dc9,0xdda0dd90dd80dd80dd70dd70dd60dd60dd50dd50dd50dd40dd40dd30dd30dd3,0xde00de001f70ddf0ddf02f701f302f80dde0dde0ddd0ddc0ddc0ddb0ddb0dda,0x2020202020102010200020001ff01fe0de30d5101fc0de201fb0de10de101f9,0xde8020e020d020c020b020b0de70209020902070de60de50de4020402040203,0xdee0dee021902190ded02180217021602150dec02140deb02120dea0de90de9,0xdf20df10df00df00df002220222022202210220021f021f021e021e021d0def,0x22d0df50df40df40df40df40df40df40227022702270227022602260df30df3,0xdf90df80df70df70df70df70df60df60df60df6022d022d022d022d022d022d,0xe000dff0dff0dfe0dfd0dfd0dfc0dfc0dfc02340dfb0dfb0dfa0dfa0dfa0231,0xe0c0e0b0e0a0e0a0e090e090e080e080e070e060e060e050e040e030e020e01,0x2530e160e150e150e140e140e130e120e120e110e100e0f0e0e0e0e0e0d0e0d,0x25c025c025b025a02590e1d0e1c0e1b0e1b0e1a0e190e190e180e17]
def localHeights8 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs8 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_0 : ∀ i : Fin 32, refOK localPhase8 refs8 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_32 : ∀ i : Fin 32, refOK localPhase8 refs8 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_64 : ∀ i : Fin 32, refOK localPhase8 refs8 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_96 : ∀ i : Fin 32, refOK localPhase8 refs8 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_128 : ∀ i : Fin 32, refOK localPhase8 refs8 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_160 : ∀ i : Fin 32, refOK localPhase8 refs8 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_192 : ∀ i : Fin 32, refOK localPhase8 refs8 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_224 : ∀ i : Fin 32, refOK localPhase8 refs8 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_256 : ∀ i : Fin 32, refOK localPhase8 refs8 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_288 : ∀ i : Fin 32, refOK localPhase8 refs8 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_320 : ∀ i : Fin 32, refOK localPhase8 refs8 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_352 : ∀ i : Fin 32, refOK localPhase8 refs8 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_384 : ∀ i : Fin 32, refOK localPhase8 refs8 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_416 : ∀ i : Fin 32, refOK localPhase8 refs8 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_448 : ∀ i : Fin 32, refOK localPhase8 refs8 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_480 : ∀ i : Fin 32, refOK localPhase8 refs8 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_512 : ∀ i : Fin 32, refOK localPhase8 refs8 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_544 : ∀ i : Fin 32, refOK localPhase8 refs8 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_576 : ∀ i : Fin 32, refOK localPhase8 refs8 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_608 : ∀ i : Fin 32, refOK localPhase8 refs8 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_640 : ∀ i : Fin 32, refOK localPhase8 refs8 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_672 : ∀ i : Fin 32, refOK localPhase8 refs8 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_704 : ∀ i : Fin 32, refOK localPhase8 refs8 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_736 : ∀ i : Fin 32, refOK localPhase8 refs8 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_768 : ∀ i : Fin 32, refOK localPhase8 refs8 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_800 : ∀ i : Fin 32, refOK localPhase8 refs8 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_832 : ∀ i : Fin 32, refOK localPhase8 refs8 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_864 : ∀ i : Fin 32, refOK localPhase8 refs8 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_896 : ∀ i : Fin 32, refOK localPhase8 refs8 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_928 : ∀ i : Fin 32, refOK localPhase8 refs8 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_960 : ∀ i : Fin 32, refOK localPhase8 refs8 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_992 : ∀ i : Fin 32, refOK localPhase8 refs8 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 1024) : refOK localPhase8 refs8 i := by
  by_cases h0 : i < 32
  · have hh := refChecked8_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked8_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked8_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked8_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked8_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked8_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked8_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked8_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked8_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked8_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked8_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked8_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked8_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked8_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked8_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked8_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked8_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked8_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked8_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked8_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked8_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked8_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked8_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked8_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked8_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked8_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked8_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked8_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked8_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked8_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked8_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 7 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨36,37,384,16⟩
def refs9 : Array ℕ := #[0xe210e20042e042e0e1f0e1e0e1e042b042a042a0429042804270427042600ae,0xe2c0e2c0e2b0e2a0e290e280e270e2602660e250e2402630e230e230e220e21,0xe390e390e380e370e360e350e350e340e330e320e310e300e2f0e2f0e2e0e2d,0xe3d0e3d0e3d0274027402740e3c0e3c0e3c02710e3b0e3b026f0e3a0e3a026d,0x2e002e002e002e002e002e002e002e002e002d002d002d002d002d002d002c,0x4480448044700320031003100310031003000300030003000300030002e002e,0x2770277027502750e3e044f044e044e044c044c044c044a044a044a04490449,0x4a004a004800480280027f027f027d0e41027c0e40027b0e3f0e3f02790279,0x57005600560055005400540e44005200520050004f004f004d0e43004c0e42,0xcf00cef0cef06b906b80cee06b706b60ced06b506b406b406b3005900580058,0xcf90cf80cf80cf70cf70cf60cf50cf50cf40cf40cf30cf20cf20cf106bc06bc,0xd020d020d020d010d000cff0cff0cff0cfe0cfd0cfc0cfc0cfb0cfb0cfa0cf9,0xd0d0e4d0e4d0e4c0e4b0e4b0e4b0e4a0e490e490e480e470e470e460e450e45,0xd0e0d0e0d0e028d028d028d028c028c028c05a105a105a105a005a00d0d0d0d,0x99b0cb20d140d130d130d130d120d120d120d110d110d110d100d0f0d0f0d0f,0xd170d170d160d160cd40cd40cd60cd50cd60d150d15099c099c099c099b099b,0x5a50d1d0d1d06e20e4e0e4e06df02980d1b0d1b0d1a0d1a0d190d190d180d18,0x6f002a102a0029f0d1f029e029d0454045305a905a905a805a705a70d1e0d1e,0x2a602a604560456045505b005af05af05ae05ad05ac05ac05ab05ab06f206f1,0x45705b605b505b505b405b405b305b205b10e4f06ff06ff06fe02a902a802a7,0xd260e550e540e530e530e520e5205b70e510e500e5002b20d20045804580457,0xd2c0e580e580e580e580e570e570e570e570e560e560d280d270d270d260d26,0x2c602c6045e045e045e045d045d045d05c005c005c00d2d0d2c0d2c0d2c0d2c,0xe5d0e5c0e5c0e5c0e5b0e5b0e5a0e5a0e5a0e590e590d2f0d2e0d2e0d2e02c6,0xd3c0e650e640e640e630e630e620e610e610e600e5f0e5f0e5e0d340d340e5d,0xe6d0e6d0e6c0d440e6b0e6b0e6a0e6a0e690e680e680e670e670e660e660d3c,0x5d705d605d505d50e750d4e0e740e730e720e720e710e710e700e6f0e6f0e6e,0x4770e7805de05dd05dc05dc0e7705da05da047504740473047305d90e760e76,0xe7f04800e7e0e7d0e7d0e7c0e7c05e30e7b05e20e7a05e005e004790e790e79,0x5ed0e8705ec0e860e860e850e850e840e840e830e830e820e820e810e8005e7,0x12d012d012d05f005ef05ef05ee05ee05ee0e890e890489048804880e880e88,0x48b048b048b048b048b030e030e030e030e030f030f030f030f030f030f012d,0x48c0e8a05f205f205f205f205f205f105f1048b048b048b048b048b048b048b,0xe900e900e8f0e8e0e8d0e8d0e8d0e8c0e8c05f70a9d0a9d05f50e8b0e8b048c,0xe9a04980e990e980e980e970e970e960e960e950e950e940e940e930e920e91,0xea20ea206090ea10ea104a10ea00ea00e9f0e9e06060e9d06040e9c0e9b049a,0x4ab04ab061106100610060f060e060e060e04a80ea304a704a6060d060d060b,0xeab0eaa0ea90ea80ea70ea60ea50ea50ea406150614061406130613061204ac,0xeb60eb50eb40eb30eb30eb20eb20eb10eb00eb00eaf0eae0ead0ead0eac0eac,0xd980d970d970d970d960d960d950d940d930d930d920d920eb90eb80eb70eb7,0x4c504c504c504c504c4018401840d9b0d9b0d9b0d9a0d9a0d990d990d980d98,0xebf0ebe0ebe0ebe0ebe0ebd0ebd0ebc0ebc0ebc0ebc0ebb0eba0eba0eba0eba,0x4cf0ec30ec20ec204cd0a5e0a5e0ec10ec10ec10ec10ec00ec00ec00ec00ebf,0x4da04d904d904d804d804d704d604d504d404d304d304d204d204d104d004cf,0x4e504e404e304e304e204e204e104e004df04de04dd04dd04dc04dc04db04da,0x4f104f004ef04ef04ee04ee04ed04ec04eb04eb04ea04e904e804e704e604e6,0xec80ec804fa04fa0ec704f804f80ec604f604f60ec504f404f404f304f20ec4,0xed10ed00ecf0ecf0ece0ece0ecd0ecd0ecc0ecc0ecb0eca0ec904fd04fd04fc,0xeda0eda0ed90ed80ed80ed70ed70ed60ed50ed50ed40ed40ed30ed30ed20ed2,0x3b503b503b403b40ede0ede0ede0ede0edd0edd0edc0edb0edb0edb0eda0eda,0xee40ee30ee20ee10ee00ee00edf0edf0edf0edf051c051c051b051b051b03b5,0xeea0eea0ee90a180a180a170a170ee80ee70ee70ee70ee60ee60ee50ee40ee4,0xef20ef10ef00ef00eef0eef0eee0eee0eed0eed0eed0eec0eec0eeb0eeb0eeb,0xefb0efa05380ef90ef90ef805340ef70ef60ef60ef50ef40ef40ef30ef30ef2,0x54505450544054305420542054105400efe053f053e0efd053d0efc0efc053b,0x553055205510550054f054e0f00054c054c054a0eff05490548054705470546,0x55e055e055d055d0f0403ef0f03055a05590f0205580f010556055605540554,0xf050f050568056805680565056505650564056305620562056105610560055f,0x40204020f080f080f080f070f070f07056b056b056b056b056a056a0f060f06,0xf0b0f0b0f0a0f090f090f090403040304030403040204020402040204020402,0xf1009cd09cd09cc0f0f0f0f0f0e0f0e0f0e05760f0d0f0d0f0c0f0c0f0c0573,0xf1c0f1b0f1a0f1a0f190f190f180f180f170f160f160f150f140f130f120f11,0x5910f260f250f250f240f240f230f220f220f210f200f1f0f1e0f1e0f1d0f1d,0xae00ae0424042404230422042104210f2c0f2b0f2b0f2a0f290f290f280f27]
def localHeights9 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs9 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_0 : ∀ i : Fin 32, refOK localPhase9 refs9 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_32 : ∀ i : Fin 32, refOK localPhase9 refs9 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_64 : ∀ i : Fin 32, refOK localPhase9 refs9 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_96 : ∀ i : Fin 32, refOK localPhase9 refs9 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_128 : ∀ i : Fin 32, refOK localPhase9 refs9 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_160 : ∀ i : Fin 32, refOK localPhase9 refs9 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_192 : ∀ i : Fin 32, refOK localPhase9 refs9 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_224 : ∀ i : Fin 32, refOK localPhase9 refs9 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_256 : ∀ i : Fin 32, refOK localPhase9 refs9 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_288 : ∀ i : Fin 32, refOK localPhase9 refs9 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_320 : ∀ i : Fin 32, refOK localPhase9 refs9 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_352 : ∀ i : Fin 32, refOK localPhase9 refs9 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_384 : ∀ i : Fin 32, refOK localPhase9 refs9 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_416 : ∀ i : Fin 32, refOK localPhase9 refs9 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_448 : ∀ i : Fin 32, refOK localPhase9 refs9 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_480 : ∀ i : Fin 32, refOK localPhase9 refs9 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_512 : ∀ i : Fin 32, refOK localPhase9 refs9 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_544 : ∀ i : Fin 32, refOK localPhase9 refs9 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_576 : ∀ i : Fin 32, refOK localPhase9 refs9 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_608 : ∀ i : Fin 32, refOK localPhase9 refs9 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_640 : ∀ i : Fin 32, refOK localPhase9 refs9 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_672 : ∀ i : Fin 32, refOK localPhase9 refs9 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_704 : ∀ i : Fin 32, refOK localPhase9 refs9 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_736 : ∀ i : Fin 32, refOK localPhase9 refs9 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_768 : ∀ i : Fin 32, refOK localPhase9 refs9 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_800 : ∀ i : Fin 32, refOK localPhase9 refs9 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_832 : ∀ i : Fin 32, refOK localPhase9 refs9 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_864 : ∀ i : Fin 32, refOK localPhase9 refs9 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_896 : ∀ i : Fin 32, refOK localPhase9 refs9 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_928 : ∀ i : Fin 32, refOK localPhase9 refs9 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_960 : ∀ i : Fin 32, refOK localPhase9 refs9 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_992 : ∀ i : Fin 32, refOK localPhase9 refs9 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked9 (i : ℕ) (hi : i < 1024) : refOK localPhase9 refs9 i := by
  by_cases h0 : i < 32
  · have hh := refChecked9_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked9_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked9_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked9_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked9_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked9_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked9_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked9_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked9_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked9_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked9_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked9_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked9_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked9_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked9_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked9_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked9_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked9_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked9_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked9_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked9_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked9_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked9_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked9_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked9_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked9_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked9_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked9_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked9_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked9_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked9_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked9_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 7 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

def localPhase10 : Phase := ⟨36,37,400,8⟩
def refs10 : Array ℕ := #[0xf300f2f080e080e0f2e0f2d0f2d080b080a042a042904280427042704260425,0xf3b0f3b0f3a0f390f380f370f360f3504320f340f33059a0f320f320f310f30,0xe390e390e380e370e360e350e350e340e330e320e310e300e2f0e2f0e2e0e2e,0xf3f0f3f0f3f059f059f059f0f3e0f3e0f3e059c0f3d0f3d09af0f3c0f3c026d,0x443044304430443044304430443044304430442044204420442044204420441,0x448044804470447044604460446044604450445044504450445044504430443,0x2770277027502750e3e044f044e044e044c044c044c044a044a044a04490449,0x4a004a004800480280027f027f027d0e41027c0e40027b0e3f0e3f02790279,0x57005600560055005400540e44005200520050004f004f004d0e43004c0e42,0xf430f420f42005f005e0f41005d005c0f40005b005a005a0059005900580058,0xcf90cf80cf80cf70cf70cf60cf50cf50cf40f470f460f450f450f4400620062,0xd020d020d020d010d000cff0cff0cff0cfe0cfd0cfc0cfc0cfb0cfb0cfa0cf9,0xf480e4d0e4d0e4c0e4b0e4b0e4b0e4a0e490e490e480e470e470e460e450e45,0xd0e0d0e0d0e028d028d028d028c028c028c05a105a105a105a005a00d0d0f48,0x99b099b0f490d130d130d130d120d120d120d110d110d110d100d0f0d0f0d0f,0xd170d170d160d160cd40cd40cd60cd50cd60d150d15099c099c099c099b099b,0x5a50d1d0d1d06e20e4e0e4e06df06df0f4a0d1b0d1a0d1a0d190d190d180d18,0x6f006f006ef06ee0f4b029e029d0454045305a905a905a805a705a70d1e0d1e,0x6fb02a604560456045505b005af05af05ae05ad05ac05ac05ab05ab06f206f1,0x70805b605b505b505b405b405b305b205b10e4f06ff06ff06fe06fe06fd06fc,0xf4d0e550e540e530e530e520e5205b70e510e500e50070a0f4c070907090708,0xf4f0e580e580e580e580e570e570e570e570e560e560e560f4e0f4e0f4d0f4d,0x5c105c10f51045e045e045d045d045d05c005c005c00f500f4f0f4f0f4f0f4f,0xf550f540f540f540f530e5b0e5a0e5a0e5a0e590e590e590f520f520f5205c1,0xf5a0f590f580f580f570f570f560e610e610e600e5f0e5f0e5e0e5e0e5e0f55,0xe6d0e6d0e6c0e6c0f5d0f5d0f5c0f5c0f5b0e680e680e670e670e660e660f5a,0x74605d605d505d50e750e750f620f610f600f600f5f0f5f0f5e0e6f0e6f0e6e,0xf670f66074f074e074d05dc0e7705da05da05da0f650f640f6407480f630f63,0xe7f05e50f6d0f6c0f6c0f6b0f6b07570f6a05e20e7a05e005e00f690f680f68,0x7660e8705ec0e860e860f710f710f700f700f6f0f6f0f6e0f6e0e810e8005e7,0x12e012e012e012f01300130013105ee05ee0e890e890e890f730f730f720f72,0x5f1048b048b048b048b048b048b048b048b03100310030f030f030f030f012e,0x5f30f74076a076a076a076a076a05f105f105f105f105f105f105f105f105f1,0xf780e900e8f0e8f0f770f770f770f760f7608f90f750a9d05f50e8b0e8b05f3,0xf820f810f800f7f0f7f0f7e0f7e0e960e960f7d0f7d0f7c0f7c0f7b0f7a0f79,0xf880ea206090ea10ea10f870f860f860f850f8407840f8307820e9c0e9b0601,0xf900f900f8f0f8e0f8e07920791060e060e0f8d0f8c0f8b0f8a0f890f89078b,0xf970f960f950ea80ea70ea70f940f940f930f92079907990798061306120f91,0xeb60eb50eb40eb30eb30eb20eb20eb10eb00eb00eaf0f9a0f990f990f980f98,0xf9d0f9c0f9c0f9c0f9b0d960d950d940d930d930d920d920eb90eb80eb70eb7,0x62804c604c604c60627062706270fa10fa10fa10fa00f9f0f9e0f9e0f9d0f9d,0xfa40fa40fa40fa40fa40fa30fa30fa20fa20fa20fa20fa20629062906290629,0x7b00fa608bc08bc07af08bb08bb08ba08ba08ba08ba0fa50fa50fa50fa50fa4,0x7b907b807b807b707b707b607b50633063207b407b407b307b307b207b107b0,0x7c00640063f063f063e063e07bf07be07bd07bc07bb07bb07ba0639063807b9,0x7c907c807c707c707c607c607c506440643064307c407c307c207c207c107c1,0xfad0fac065006500fab07cd07cd0faa07cb07cb0fa90fa80fa8064a06490fa7,0xfb50fb50fb40fb40fb30fb30fb20fb10fb00fb00faf0faf0fae07d007d007cf,0xfbf0fbf0fbe0fbd0fbd0fbc0fbc0fbb0fba0fba0fb90fb80fb70fb70fb60fb6,0x6670667066605190fc40fc40fc40fc40fc30fc30fc20fc10fc10fc10fc00fbf,0xfca0fc90fc80fc80fc70fc70fc60fc50fc50fc5051d051d0668066806680667,0xfd00fd00fcf08750875087408740fce0fcd0fcd0fcd0fcc0fcc0fcb0fca0fca,0xfd90fd80fd70fd70fd60fd60fd50fd50fd40fd40fd40fd30fd30fd20fd20fd1,0xfe10fe107ed0fe00fe00fdf06780fde0fdd0fdd0fdc0fdb0fdb0fda0fda0fd9,0x7f407f407f307f307f206810680067f0fe4067e067d0fe307f10fe20fe207ef,0x7fb07fa07f907f807f707f70b740686068606840fe50683068207f607f607f5,0x7fe07fe07fd07fd0fe807fc0984068e068d0fe7068c0fe6068a068a06880688,0xfe90fe9080008000800098e098e0566069306920691069106900690068f07ff,0x57005700feb0feb0feb0feb0feb0f080695069506950695069406940fea0fea,0xfed0fed0fec0f0a0f0a0f0a0571057105710571057005700570057005700570,0xff20828082808270ff10ff10ff00ff00ff0069b0fef0fef0fee0fee0fee0698,0xffd0ffc0ffb0ffb0ffa0ffa0ff90ff90ff80ff70ff70ff60ff50ff40ff30f12,0x9aa10051004100410030f240f230f220f221002100110000fff0fff0ffe0ffe,0x425042505950595059406a606a506a5100b100a100a10091008100810071006]
def localHeights10 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs10 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_0 : ∀ i : Fin 32, refOK localPhase10 refs10 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_32 : ∀ i : Fin 32, refOK localPhase10 refs10 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_64 : ∀ i : Fin 32, refOK localPhase10 refs10 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_96 : ∀ i : Fin 32, refOK localPhase10 refs10 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_128 : ∀ i : Fin 32, refOK localPhase10 refs10 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_160 : ∀ i : Fin 32, refOK localPhase10 refs10 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_192 : ∀ i : Fin 32, refOK localPhase10 refs10 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_224 : ∀ i : Fin 32, refOK localPhase10 refs10 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_256 : ∀ i : Fin 32, refOK localPhase10 refs10 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_288 : ∀ i : Fin 32, refOK localPhase10 refs10 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_320 : ∀ i : Fin 32, refOK localPhase10 refs10 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_352 : ∀ i : Fin 32, refOK localPhase10 refs10 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_384 : ∀ i : Fin 32, refOK localPhase10 refs10 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_416 : ∀ i : Fin 32, refOK localPhase10 refs10 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_448 : ∀ i : Fin 32, refOK localPhase10 refs10 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_480 : ∀ i : Fin 32, refOK localPhase10 refs10 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_512 : ∀ i : Fin 32, refOK localPhase10 refs10 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_544 : ∀ i : Fin 32, refOK localPhase10 refs10 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_576 : ∀ i : Fin 32, refOK localPhase10 refs10 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_608 : ∀ i : Fin 32, refOK localPhase10 refs10 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_640 : ∀ i : Fin 32, refOK localPhase10 refs10 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_672 : ∀ i : Fin 32, refOK localPhase10 refs10 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_704 : ∀ i : Fin 32, refOK localPhase10 refs10 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_736 : ∀ i : Fin 32, refOK localPhase10 refs10 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_768 : ∀ i : Fin 32, refOK localPhase10 refs10 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_800 : ∀ i : Fin 32, refOK localPhase10 refs10 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_832 : ∀ i : Fin 32, refOK localPhase10 refs10 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_864 : ∀ i : Fin 32, refOK localPhase10 refs10 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_896 : ∀ i : Fin 32, refOK localPhase10 refs10 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_928 : ∀ i : Fin 32, refOK localPhase10 refs10 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_960 : ∀ i : Fin 32, refOK localPhase10 refs10 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_992 : ∀ i : Fin 32, refOK localPhase10 refs10 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked10 (i : ℕ) (hi : i < 1024) : refOK localPhase10 refs10 i := by
  by_cases h0 : i < 32
  · have hh := refChecked10_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked10_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked10_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked10_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked10_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked10_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked10_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked10_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked10_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked10_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked10_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked10_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked10_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked10_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked10_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked10_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked10_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked10_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked10_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked10_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked10_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked10_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked10_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked10_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked10_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked10_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked10_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked10_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked10_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked10_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked10_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked10_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase10 localHeights10 i := by
  have ok := refChecked10 i hi
  have eq : localGrid.bin 7 1 localPhase10 i = packedBin (refAt refs10 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights10
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

def localPhase11 : Phase := ⟨36,37,408,8⟩
def refs11 : Array ℕ := #[0xf300f2f080e080e0f2e0f2d0f2d080b080a080a0809080806b106b106b206b3,0xf3b0f3b0f3a0f390f380f370f360f3504320f340f33059a0f320f320f310f30,0x10101010100f100e100d100c100c0e340e330e320e310e300e2f0e2f0e2e0e2e,0xf3f0f3f0f3f059f059f059f0f3e0f3e0f3e059c0f3d0f3d09af0f3c0f3c09ad,0x443044304430443044304430443044304430442044204420442044204420441,0x448044804470447044604460446044604450445044504450445044504430443,0x2770277027502750e3e044f044e044e044c044c044c044a044a044a04490449,0x4a004a004800480280027f027f027d0e41027c0e40027b0e3f0e3f02790279,0x57005600560055005400540e44005200520050004f004f004d0e43004c0e42,0xcf00f420f42005f005e0f41005d005c0f40005b005a005a0059005900580058,0xcf90cf80cf80cf70cf70cf60cf50cf50cf40cf40cf30cf20cf20cf106bc06bc,0xd020d020d020d010d000cff0cff0cff0cfe0cfd0cfc0cfc0cfb0cfb0cfa0cf9,0xd0d0d0c0d0c0d0b0d0a0d0a0d0a0e4a0e490e490e480e470e470e460e450e45,0xd0e0d0e0d0e028d028d028d028c028c028c05a105a105a105a005a00d0d0d0d,0x99b099b0f49101310131013101210121012101110110d110d100d0f0d0f0d0f,0x10140d170d160d160cd40cd40cd60cd50cd60d150d15099c099c099c099b099b,0x5a50d1d0d1d06e20e4e0e4e06df06df0f4a0f4a101710171016101610151015,0x6f006f006ef06ee0f4b06ed06ec06eb06ea06e806e806e706e605a70d1e0d1e,0x6fb06fb06fa06fa06f906f806f706f706f605ad05ac05ac05ab05ab06f206f1,0x708070707060706070507050704070307020e4f06ff06ff06fe06fe06fd06fc,0xf4d101c101b101a101a10191019070d10180e500e50070a0f4c070907090708,0xf4f101e101e101e101e101d101d101d101d0e560e560e560f4e0f4e0f4d0f4d,0x5c105c10f510f510f51071e071e071e071d071d071d0f500f4f0f4f0f4f0f4f,0xf550f540f540f540f530f53102110211021102010201020101f0f520f5205c1,0x10260f590f580f580f570f570f56102510251024102310231022102210220f55,0x102c102c102b102b102a0f5d0f5c0f5c0f5b1029102910281028102710271026,0x7460745074407441032103210311030102f0f600f5f0f5f0f5e102e102e102d,0x7500f66074f074e074d074d1033074b074b074b074a0749074907480f630f63,0x1038075c1037103610360f6b0f6b07570f6a0756103507540754075210341034,0x766103e0765103d103d103c103c103b103b0f6f0f6f0f6e0f6e103a1039075e,0x31103110311012f0130013001310131013101330133013307680768103f0f72,0x5f105f105f105f105f105f105f105f105f10310031003100310031003100311,0x76c1040076b076a076a076a076a0769076907690769076907690769076905f1,0xf780f78104410441043104310431042104208f90f750f75076e10411041076c,0x104c077d104b104a104a0f7e0f7e104910491048104810471047104610450f79,0xf880f88078910511051078710501050104f0f8407840f830782104e104d077f,0x7950795079407930793079207910791079107901052078f078e078d078d078b,0xf970f960f95105610551055105410541053079b079a07990798079807970796,0xeb60eb50eb40eb30eb30eb20eb20eb10eb00eb00eaf0f9a0f990f990f980f98,0x105b105a105a0f9c0f9b0f9b10591058105710570d910d910d900eb80eb70eb7,0x62806280628062807aa07aa07aa105d105d0fa10fa00fa0105c105c105b105b,0x105f105f105f0fa40fa40fa30fa3105e105e105e105e105e07ab07ab07ab0629,0x7b010610771077107700be70be70be80be808ba08ba1060106010601060105f,0x1066090509050904090407b607b510651064106310631062106208fd08fc07b0,0x7c0106b106a106a106910691068090c090b07bc07bb07bb07ba07ba10671066,0x106f091b091a091a091907c607c5106e106d106d106c091409130913091207c1,0xfad0fad107510751074092309231073092107cb0fa90fa80fa8107210711070,0x107a107a10790fb40fb30fb30fb20fb2107810781077107710760928092807cf,0xfc00fc0107f107e107e107d107d0fbb0fba0fba0fb90fb9107c107c107b107b,0x66706670666066610821082108210821081108110800fc10fc10fc10fc00fc0,0x1085108410830fc80fc70fc70fc60fc60fc60fc607e207e207e107e107e10667,0x10891089108807290729072807280fce0fcd0fcd0fcd10871087108610851085,0xfd9108e108d108d108c108c108b108b108a0fd40fd40fd30fd30fd20fd20fd2,0xfe10fe107ed1093109310920960109110901090108f0fdb0fdb0fda0fda0fd9,0x7f407f407f307f307f207f2096c096b0b78096a09690b7909680fe20fe207ef,0x7fb07fa07f907f807f707f70b740976097609740b75097309720971097107f5,0x7fe07fe07fd07fd0fe807fc098409830982109509811094097f097f097d0688,0xfe90fe9080008000800098e098e098e098d098c098b098b098a098a098907ff,0x57005700feb0feb0feb0feb0feb0feb09930993099309930992099210960fea,0xfed0fed0fec0fec0fec0fec0997099709970997099605700570057005700570,0x109806d506d506d4109710970f490ff00ff0069b0fef0fef0fee0fee0fee0698,0xffd0ffc0ffb0ffb0ffa0ffa0ff90ff90ff80ff70ff70ff60ff50ff40ff30ff3,0x9aa10051004100410031003109e109d109d109c109b109a10990fff0ffe0ffe,0x6b3042505950595059406a606a506a5100b100a100a10091008100810071006]
def localHeights11 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs11 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_0 : ∀ i : Fin 32, refOK localPhase11 refs11 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_32 : ∀ i : Fin 32, refOK localPhase11 refs11 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_64 : ∀ i : Fin 32, refOK localPhase11 refs11 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_96 : ∀ i : Fin 32, refOK localPhase11 refs11 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_128 : ∀ i : Fin 32, refOK localPhase11 refs11 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_160 : ∀ i : Fin 32, refOK localPhase11 refs11 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_192 : ∀ i : Fin 32, refOK localPhase11 refs11 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_224 : ∀ i : Fin 32, refOK localPhase11 refs11 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_256 : ∀ i : Fin 32, refOK localPhase11 refs11 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_288 : ∀ i : Fin 32, refOK localPhase11 refs11 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_320 : ∀ i : Fin 32, refOK localPhase11 refs11 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_352 : ∀ i : Fin 32, refOK localPhase11 refs11 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_384 : ∀ i : Fin 32, refOK localPhase11 refs11 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_416 : ∀ i : Fin 32, refOK localPhase11 refs11 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_448 : ∀ i : Fin 32, refOK localPhase11 refs11 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_480 : ∀ i : Fin 32, refOK localPhase11 refs11 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_512 : ∀ i : Fin 32, refOK localPhase11 refs11 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_544 : ∀ i : Fin 32, refOK localPhase11 refs11 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_576 : ∀ i : Fin 32, refOK localPhase11 refs11 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_608 : ∀ i : Fin 32, refOK localPhase11 refs11 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_640 : ∀ i : Fin 32, refOK localPhase11 refs11 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_672 : ∀ i : Fin 32, refOK localPhase11 refs11 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_704 : ∀ i : Fin 32, refOK localPhase11 refs11 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_736 : ∀ i : Fin 32, refOK localPhase11 refs11 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_768 : ∀ i : Fin 32, refOK localPhase11 refs11 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_800 : ∀ i : Fin 32, refOK localPhase11 refs11 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_832 : ∀ i : Fin 32, refOK localPhase11 refs11 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_864 : ∀ i : Fin 32, refOK localPhase11 refs11 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_896 : ∀ i : Fin 32, refOK localPhase11 refs11 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_928 : ∀ i : Fin 32, refOK localPhase11 refs11 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_960 : ∀ i : Fin 32, refOK localPhase11 refs11 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_992 : ∀ i : Fin 32, refOK localPhase11 refs11 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked11 (i : ℕ) (hi : i < 1024) : refOK localPhase11 refs11 i := by
  by_cases h0 : i < 32
  · have hh := refChecked11_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked11_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked11_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked11_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked11_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked11_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked11_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked11_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked11_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked11_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked11_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked11_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked11_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked11_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked11_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked11_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked11_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked11_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked11_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked11_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked11_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked11_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked11_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked11_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked11_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked11_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked11_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked11_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked11_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked11_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked11_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked11_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked11 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase11 localHeights11 i := by
  have ok := refChecked11 i hi
  have eq : localGrid.bin 7 1 localPhase11 i = packedBin (refAt refs11 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights11
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass11 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights11 i).1+(localHeights11 i).2) := by decide +kernel

def localPhase12 : Phase := ⟨36,37,416,16⟩
def refs12 : Array ℕ := #[0xf300f2f080e080e0f2e0f2d0f2d080b080a080a0809080806b106b106b20425,0xf3b0f3b0f3a0f390f380f370f360f3504320f340f33059a0f320f320f310f30,0xe390e390e380e370e360e350e350e340e330e320e310e300e2f0e2f0e2e0e2e,0xf3f0f3f0f3f0274027402740e3c0e3c0e3c02710e3b0e3b026f0e3a0e3a026d,0x443044304430443044304430443044304430442044204420442044204420441,0x448044804470447044604460446044604450445044504450445044504430443,0x2770277027502750e3e044f044e044e044c044c044c044a044a044a04490449,0x81208120810081000460045004500430ce900420ce800410ce70e3f02790279,0x6b106b006b006af06ae06ae0cec06ac06ac06aa06a906a906a70ceb08140cea,0xcf00cef0cef06b906b80cee06b706b60ced06b506b406b406b306b306b206b2,0x109f0cf80cf80cf70cf70cf60cf50cf50cf40cf40cf30cf20cf20cf106bc06bc,0xd030d030d0310a710a610a510a510a510a410a310a210a210a110a110a0109f,0x10a80d0c0d0c0d0b0d0a0d0a0d0a0d090d080d080d070d060d060d050d040d04,0x10a910a910a906ce06ce06ce06cd06cd06cd0823082308230822082210a810a8,0x69d069d0ff010ad10ad10ad10ac1012101210111011101110ab10aa10aa10aa,0x10b3101410b210b210b110b110af10b010af10ae10ae057905790579069d069d,0x6e40c9c0c9c083110b810b8082e082e10b710b710b610b610b510b510b410b4,0x83d083d083c083b10b9083a083908380837083508350834083306e60c9a0c9a,0x847084708460846084508440843084308420841084006f406f306f3083f083e,0x85308520851085108500850084f084e084d084c084b0700084a084a08490848,0x10c010bf10be10bd10bd10bc10bc085810bb08560856085510ba085408540853,0x10c610c510c510c510c510c410c410c410c410c310c310c210c110c110c010c0,0x7200720071f071f071f08690869086908680868086810c810c710c610c610c6,0xfcd10ce10ce10cd10cc10cc10cb10cb10cb10ca10ca10ca10c910c910c90720,0x10d810d710d610d610d510d410d310d210d210d110d010d010cf10cf10cf0fcd,0x10e010e010df10df10de10de10dd10dd10dc10db10db10da10da10d910d910d8,0x890088f088e088e10e810e810e710e610e510e510e410e410e310e210e210e1,0x89b0c42089a0899089808970c45089508950895089408930893089210e910e9,0x10f008a710ef10ee10ee10ed10ed08a210ec08a110eb089f089f089d10ea10ea,0x8b10c2b08b010f610f60c2e0c2e0c300c3010f510f510f410f410f310f210f1,0x48c048c048c048d048e048e048f048f048f08b308b308b308b208b20c2a0c2a,0x8b408b408b4076907690769076907690769076a076a076a076a076a076a048c,0x8b710f708b608b608b608b608b608b508b508b408b408b408b408b408b408b4,0x10fc10fc10fb10fb10fa10f910f910f810f807af07ae07ae08ba1060106008b7,0x110608c71105110411041103110311021102110111011100110010ff10fe10fd,0x110f110f08d3110e110e08d1110d110d110c110b08ce110a08cc110911081107,0x8e008e008df08de08de08dd08dc08dc08dc08db111008d908d808d708d708d5,0xf970f960f95105610551055105410541053079b079a079a08e308e308e208e1,0xd8d0d8c0d8b0d8a0d8a0eb20eb20eb10eb00eb00eaf0f9a0f990f990f980f98,0x1116105a105a105a11151115111411131112111211110d910d900d8f0d8e0d8e,0x8f108f108f108f108f008f008f0105d105d105d111811181117111711161116,0x111b105f105f105f105f111a111a1119111911191119105e07ab07ab07ab07ab,0x8fb111d0be60be608f9076f076f0be80be80be80be8111c111c111c111c111b,0x9060905090509040904090309020901090008ff08ff08fe08fe08fd08fc08fb,0x9110910090f090f090e090e090d090c090b090a090909090908090809070906,0x91c091b091a091a091909190918091709160916091509140913091309120912,0x1121112109250925112009230923107309210921111f091f091f091e091d111e,0x107a107a10791079112511251124112411231123112210771076092809280927,0x112c112c112b107e107e107d107d112a1129112911281128112711271126107b,0x112f112f09460946112e112e112e1082108110811080112d112d112d112c112c,0x1085108410831083113111311130113011301130094a07e207e107e107e1112f,0x1135108910880729072907280728113411331133113311321132108610851085,0x113a11391138108d108c108c108b108b108a108a108a11371137113611361136,0x113e113e0964113d113d10920960109110901090108f113c113c113b113b113a,0x96f096f096e096e096d07f2096c096b0b78096a09690b790968113f113f0966,0x97c097b097a0979097807f70b740976097609740b7509730972097109710970,0x987098709860986114007fc098409830982109509811094097f097f097d097d,0x11411141099008000800098e098e098e098d098c098b098b098a098a09890988,0x57005700feb0feb0feb0feb0feb0feb09930993099309930992099210961096,0xfed0fed0fec0fec0fec0fec0997099709970997099609960996099609960570,0x109806d506d506d4109710970f490f490f49069b0fef0fef0fee0fee0fee0698,0xffd0ffc0ffb0ffb0ffa0ffa0ff90ff90ff80ff70ff70ff60ff50ff40ff30ff3,0x9aa10051004100410031003109e109d109d109c109b109a1099109911420ffe,0x425042505950595059406a606a506a5100b100a100a10091008100810071006]
def localHeights12 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs12 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_0 : ∀ i : Fin 32, refOK localPhase12 refs12 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_32 : ∀ i : Fin 32, refOK localPhase12 refs12 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_64 : ∀ i : Fin 32, refOK localPhase12 refs12 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_96 : ∀ i : Fin 32, refOK localPhase12 refs12 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_128 : ∀ i : Fin 32, refOK localPhase12 refs12 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_160 : ∀ i : Fin 32, refOK localPhase12 refs12 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_192 : ∀ i : Fin 32, refOK localPhase12 refs12 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_224 : ∀ i : Fin 32, refOK localPhase12 refs12 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_256 : ∀ i : Fin 32, refOK localPhase12 refs12 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_288 : ∀ i : Fin 32, refOK localPhase12 refs12 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_320 : ∀ i : Fin 32, refOK localPhase12 refs12 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_352 : ∀ i : Fin 32, refOK localPhase12 refs12 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_384 : ∀ i : Fin 32, refOK localPhase12 refs12 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_416 : ∀ i : Fin 32, refOK localPhase12 refs12 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_448 : ∀ i : Fin 32, refOK localPhase12 refs12 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_480 : ∀ i : Fin 32, refOK localPhase12 refs12 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_512 : ∀ i : Fin 32, refOK localPhase12 refs12 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_544 : ∀ i : Fin 32, refOK localPhase12 refs12 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_576 : ∀ i : Fin 32, refOK localPhase12 refs12 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_608 : ∀ i : Fin 32, refOK localPhase12 refs12 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_640 : ∀ i : Fin 32, refOK localPhase12 refs12 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_672 : ∀ i : Fin 32, refOK localPhase12 refs12 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_704 : ∀ i : Fin 32, refOK localPhase12 refs12 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_736 : ∀ i : Fin 32, refOK localPhase12 refs12 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_768 : ∀ i : Fin 32, refOK localPhase12 refs12 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_800 : ∀ i : Fin 32, refOK localPhase12 refs12 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_832 : ∀ i : Fin 32, refOK localPhase12 refs12 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_864 : ∀ i : Fin 32, refOK localPhase12 refs12 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_896 : ∀ i : Fin 32, refOK localPhase12 refs12 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_928 : ∀ i : Fin 32, refOK localPhase12 refs12 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_960 : ∀ i : Fin 32, refOK localPhase12 refs12 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_992 : ∀ i : Fin 32, refOK localPhase12 refs12 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked12 (i : ℕ) (hi : i < 1024) : refOK localPhase12 refs12 i := by
  by_cases h0 : i < 32
  · have hh := refChecked12_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked12_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked12_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked12_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked12_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked12_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked12_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked12_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked12_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked12_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked12_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked12_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked12_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked12_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked12_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked12_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked12_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked12_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked12_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked12_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked12_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked12_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked12_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked12_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked12_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked12_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked12_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked12_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked12_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked12_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked12_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked12_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked12 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase12 localHeights12 i := by
  have ok := refChecked12 i hi
  have eq : localGrid.bin 7 1 localPhase12 i = packedBin (refAt refs12 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights12
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass12 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights12 i).1+(localHeights12 i).2) := by decide +kernel

def localPhase13 : Phase := ⟨36,37,432,16⟩
def refs13 : Array ℕ := #[0xf300f2f080e080e0f2e0f2d0f2d080b080a080a0809080806b106b106b206b3,0xf3b0f3b0f3a0f390f380f370f360f3504320f340f33059a0f320f320f310f30,0x10101010100f0e370e360e350e350e340e330e320e310e300e2f0e2f0e2e0e2e,0xf3f0f3f0f3f059f059f059f0f3e0f3e0f3e059c0f3d0f3d09af0f3c0f3c09ad,0x443044304430443044304430443044304430442044204420442044204420441,0x448044804470447044604460446044604450445044504450445044504430443,0x3d003d003b003b0ce6003a0039003900370037003700350035044a04490449,0x81208120810081000460045004500430ce900420ce800410ce70ce7003f003f,0x6b106b006b006af06ae06ae0cec06ac06ac06aa06a906a906a70ceb08140cea,0x11430cef0cef06b906b80cee06b706b60ced06b506b406b406b306b306b206b2,0x109f114b114b114a114a11491148114811471147114611451145114409b209b2,0x114c0d030d0310a710a610a510a510a510a410a310a210a210a110a110a0109f,0x10a81155115511541153115311531152115111511150114f114f114e114d114d,0x11561156115609c909c909c909c806cd06cd0823082308230822082210a810a8,0x578069d0ff010ad10ad10ad10ac10ac10ac1159115911591158115711571157,0x10b310b3115e115e115d115d115b115c115b115a115a04090409040905780578,0x9d90b130b1309d71162116209d409d41161116111601160115f10b510b410b4,0x9e109e109e009df116309de09dd09dc0978097909790834083308330b110b11,0x9ea09ea09e909e909e809e709e609e6096d09e5096e084009e409e409e309e2,0x9f609f509f409f409f309f309f209f109f009ef09ee084b09ed09ed09ec09eb,0x116a11691168116711671166116609fb116509f909f909f8116409f709f709f6,0x10c7116f116f116f116f116e116e116e116e116d116d116d116c116b116a116a,0xa0f0a0f0a0e086b086b086a086a086a0a0b0a0b0a0b117111701170117010c7,0x1178117711771177117611751174117411741173117311731172117211720a0f,0x11811180117f117f117e117e117d117c117c117b117a117a1179117911791178,0x118a118911881188118711871186118611851184118411831183118211821181,0xa340a330a320a321193119211911190118f118f118e118e118d118c118c118b,0xa3e0ab70a3d0a3c0a3b0a3b0aba0a390a390a390a380a370a370a3611941194,0x119c0a4b119b119a119a119911990a4611980a4511970a430a430a4111961195,0xa550aa00a540aa10aa10aa30aa311a111a111a011a0119f119f119e119d0a4d,0x76c076c076c05f405f505f505f605f605f60490049004900a570a5711a20a9f,0x8b508b508b508b508b508b508b508b508b5076b076b076b076b076b076b076c,0xa5b11a30a5a0a5a0a5a0a590a590a580a580a580a580a580a580a580a5808b5,0x11a711a711a611a611a511a511a511a411a404cd062c062c0a5d0fa50fa50a5b,0x11b10a6c11b011af11af11ae11ae11ad11ad11ac11ac11ab11ab11aa11a911a8,0x11b911b90a7811b811b80a7611b711b711b611b50a7311b40a7111b311b20a6e,0x8e008e008df08de08de08dd08dc08dc08dc08db111008da0a7d0a7c0a7c0a7a,0xeab0eaa0ea90ea80ea71055105410541053079b079a079a08e308e308e208e1,0x11bd11bc11bb11ba11ba0d890d890d880d870d870d860eae0ead0ead0eac0eac,0x11c711c611c611c611c511c511c411c311c211c211c111c111c011bf11be11be,0xa9608f208f208f211cc11cc11cc11cb11cb11cb11ca11c911c811c811c711c7,0x11cf11cf11cf11cf11cf11ce11ce11cd11cd11cd11cd11cd0a970a970a970a97,0xa9e11d00490049005f705f605f605f505f505f505f50e8b0e8b1041104111cf,0xaa80aa70aa70aa60aa60aa50aa40aa30aa20aa10aa10aa00aa00a550a9f0a9e,0xab40ab30ab20ab20ab10ab10ab00aaf0aae0aad0aac0aab0aaa0aaa0aa90aa8,0xabf0abe0abd0abd0abc0a390abb0aba0ab90ab90ab80ab70ab60ab60ab50ab5,0x11d411d40ac80ac811d30ac60ac611d20ac40ac411d10ac20ac20ac10ac01194,0x11dc11dc11db11da11d911d911d811d811d711d711d611d611d50acb0acb0aca,0x11e511e511e411e311e311e211e211e111e011e011df11df11de11de11dd11dd,0x94809480947094711e911e911e911e911e811e811e711e611e611e611e511e5,0x11ee11ed11ec11ec11eb11eb11ea11ea11ea11ea0aea0aea0ae9094909490948,0x11f311f311f205c705c705c605c611f10f550f550f5511f011f011ef11ee11ee,0x11fc11fb11fa11fa11f911f811f711f711f611f611f611f511f511f411f411f4,0x120412040b061203120312020b0212011200120011ff11fe11fe11fd11fd11fc,0x9e409e4084008400842096d09e60b0c09e709e80b0b09e90b0a120512050b08,0x8330b10083408350837097809dc09de09de09df09e00b0e09e109e209e20b0d,0xb190b190b180986114009850b170b160b1512070b1412060b120b120b110b11,0x114111410990099009900b200b200b200b1f0b1e0b1d0b1d0b1c0b1c0b1b0b1a,0x99609961209120912091209120912090b230b230b230b230b220b2212081096,0x120b120b120a120a120a120a0b290b290b290997099609960996099609960996,0x109806d506d506d4109710970f490f490f490999120d120d120c120c120c0b2b,0x1218121712161216121512151214121412131212121212111210120f120e0ff3,0x9aa10051004100410031003109e109d109d109c109b109a1099109911421142,0x6b306b30b3e0b3e0b3d0b3c0b3b0b3b121d121c121c121b121a121a12191006]
def localHeights13 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs13 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_0 : ∀ i : Fin 32, refOK localPhase13 refs13 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_32 : ∀ i : Fin 32, refOK localPhase13 refs13 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_64 : ∀ i : Fin 32, refOK localPhase13 refs13 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_96 : ∀ i : Fin 32, refOK localPhase13 refs13 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_128 : ∀ i : Fin 32, refOK localPhase13 refs13 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_160 : ∀ i : Fin 32, refOK localPhase13 refs13 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_192 : ∀ i : Fin 32, refOK localPhase13 refs13 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_224 : ∀ i : Fin 32, refOK localPhase13 refs13 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_256 : ∀ i : Fin 32, refOK localPhase13 refs13 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_288 : ∀ i : Fin 32, refOK localPhase13 refs13 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_320 : ∀ i : Fin 32, refOK localPhase13 refs13 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_352 : ∀ i : Fin 32, refOK localPhase13 refs13 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_384 : ∀ i : Fin 32, refOK localPhase13 refs13 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_416 : ∀ i : Fin 32, refOK localPhase13 refs13 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_448 : ∀ i : Fin 32, refOK localPhase13 refs13 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_480 : ∀ i : Fin 32, refOK localPhase13 refs13 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_512 : ∀ i : Fin 32, refOK localPhase13 refs13 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_544 : ∀ i : Fin 32, refOK localPhase13 refs13 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_576 : ∀ i : Fin 32, refOK localPhase13 refs13 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_608 : ∀ i : Fin 32, refOK localPhase13 refs13 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_640 : ∀ i : Fin 32, refOK localPhase13 refs13 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_672 : ∀ i : Fin 32, refOK localPhase13 refs13 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_704 : ∀ i : Fin 32, refOK localPhase13 refs13 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_736 : ∀ i : Fin 32, refOK localPhase13 refs13 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_768 : ∀ i : Fin 32, refOK localPhase13 refs13 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_800 : ∀ i : Fin 32, refOK localPhase13 refs13 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_832 : ∀ i : Fin 32, refOK localPhase13 refs13 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_864 : ∀ i : Fin 32, refOK localPhase13 refs13 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_896 : ∀ i : Fin 32, refOK localPhase13 refs13 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_928 : ∀ i : Fin 32, refOK localPhase13 refs13 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_960 : ∀ i : Fin 32, refOK localPhase13 refs13 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_992 : ∀ i : Fin 32, refOK localPhase13 refs13 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked13 (i : ℕ) (hi : i < 1024) : refOK localPhase13 refs13 i := by
  by_cases h0 : i < 32
  · have hh := refChecked13_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked13_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked13_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked13_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked13_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked13_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked13_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked13_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked13_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked13_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked13_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked13_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked13_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked13_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked13_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked13_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked13_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked13_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked13_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked13_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked13_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked13_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked13_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked13_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked13_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked13_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked13_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked13_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked13_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked13_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked13_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked13_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked13 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase13 localHeights13 i := by
  have ok := refChecked13 i hi
  have eq : localGrid.bin 7 1 localPhase13 i = packedBin (refAt refs13 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights13
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass13 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights13 i).1+(localHeights13 i).2) := by decide +kernel

def localPhase14 : Phase := ⟨36,37,448,16⟩
def refs14 : Array ℕ := #[0xf300f2f080e080e0f2e0f2d0f2d080b080a080a0809080806b106b106b206b3,0x121f121f121e0f390f380f370f360f3504320f340f33059a0f320f320f310f30,0x10101010100f100e100d100c100c122612251224122312221221122112201220,0xf3f0f3f0f3f059f059f059f0f3e0f3e0f3e059c0f3d0f3d09af0f3c0f3c09ad,0x443044304430443044304430443044304430442044204420442044204420441,0x33003300320032003100310031003100300030003000300030044504430443,0x3d003d003b003b0ce6003a0039003900370037003700350035003500340034,0x81208120810081000460045004500430ce900420ce800410ce70ce7003f003f,0x42706b006b006af06ae06ae0cec06ac06ac06aa06a906a906a70ceb08140cea,0x1143122912290b4e0b4d12280b4c0b4b12270b4a0b490b490425042504260426,0x122a114b114b114a114a11491148114811471147114611451145114409b209b2,0x114c114c114c12321231123012301230122f122e122d122d122c122c122b122a,0x12361235123512341233123312331152115111511150114f114f114e114d114d,0x12371156115609c909c909c909c809c809c809c709c709c709c609c612361236,0x57805780f0e123c123c123c123b123b123b123a123a123a1239123812381238,0x124212421241124112401240123e123f123e123d123d02380238040905780578,0x97e098009800b70124612460b6d0b6d1245124512441160115f115f12431243,0x97209720b7509741247097609770b7407f707f807f8097a097c097c097d097d,0xb7a0b7a0b790b79096a0b78096c096c07f20b7707f3096e096f096f0b760971,0xb860b850b840b840b830b830b820b810b800b7f0b7e09ee0b7d0b7d0b7c0b7b,0x124e124d124c124b124b124a124a0b8b12490b890b890b8812480b870b870b86,0x12551254125412531253125212521252125212511251125112501250124f124e,0xba00ba00b9f0b9f0b9f0a0d0a0d0a0d0a0c0a0c0a0c12561255125512551255,0xee7125b125b125b125a125a1259125912591258125812581257125712570ba0,0x126512641263126312621262126112601260125f125e125e125d125c125c0ee7,0x126e126e126d126d126c126b126a126a12691268126812671267126612661265,0xbc70bc60bc50bc512771277127612751274127412731272127112701270126f,0xbd109140bd00bcf0bce0bcd0917091909190919091a0bcb0bcb0bca1070111e,0x127e0bdd127d127c127c127b127b0bd9127a0bd712790bd50bd50bd312781278,0x8fd10620be508ff08ff0901090109030903128312831282128212811280127f,0x8b708b708b70be90be80be80be70be70be70be60be60be608fb08fb08fc08fc,0xbea0bea0bea0bea0bea0a580a580a580a580a590a590a590a590a590a5908b7,0xbed12840bec0bec0bec0bec0bec0beb0beb0bea0bea0bea0bea0bea0bea0bea,0x128a128a12891289128812871287128612860364036303630bf0128512850bed,0x12940bfd1293129212921291129112901290128f128f128e128e128d128c128b,0x11b911b90a7811b811b80a7611b711b711b611b50a7312970c02129612950bff,0x795079507940793079308dd08dc08dc08dc08db111008da0a7d0a7c0a7c0a7a,0xd81129a129912980ea60ea60ea50ea50ea40615061407990798079807970796,0x12a412a312a212a112a112a012a0129f129e129e129d129c129b129b0d820d82,0x12af12ae12ae12ae12ad12ad12ac12ab12aa12aa12a912a812a712a612a512a5,0x12b312b312b312b30c200c200c2012b212b212b212b112b112b012b012af12af,0x12b712b612b612b612b612b512b512b412b412b412b412b40c230a980a980a98,0x8b212b908b308b30c2903140314048e048e048e048e12b812b812b812b812b7,0xc330c320c320c310c310c300c2f0c2e0c2d0c2c0c2c0c2b0c2b08b10c2a08b2,0xc3f0c3e0c3d0c3d0c3c0c3b0c3a0c390c380c370c360c360c350c350c340c33,0xc480c4708940894089508950c460c450c440c440c430c420c410c410c400c40,0x12bd12bd0c530c5212bc0c500c5012bb0c4e0c4e12ba0c4c0c4c0c4b0c4a10e9,0x12c512c512c412c412c312c312c212c112c012c012bf12bf12be0c560c560c55,0x12cf12cf12ce12cd12cd12cc12cc12cb12ca12ca12c912c812c712c712c612c6,0xc730ae80ae70ae712d412d412d412d412d312d312d212d112d112d012cf12cf,0x12da12d912d812d712d612d612d512d512d512d50c750c750c740c740c740c73,0x12df12df12de02cf02cf0462046212dd0e5d0e5d0e5d12dc12dc12db12da12da,0x12e712e612e512e512e411f912e312e312e212e212e212e112e112e012e012e0,0x12ef12ef0c8f12ee12ee12ed0c8b12ec12eb12eb12ea12e912e912e812e812e7,0x6f306f306f406f406f6084208430c95084408450c9408460c9312f012f00c91,0x6e60c9906e70835083708370838083a083a083b083c0c97083d083e083e0c96,0xb190b190b180b1812f30ca10ca00c9f0c9e12f20c9d12f10c9b0c9b0c9a0c9a,0x12f412f40ca90ca90ca90ca70ca70ca70ca60ca50ca40ca40ca30ca30ca20b1a,0xb280b2812f612f612f612f612f612f612f50b230b230b230b220b2212081208,0x120b120b120a120a120a120a0b290b290b290b290b280b280b280b280b280b28,0x12fa008f008f008e12f912f90d140d140d140cb012f812f812f712f712f70b2b,0x1218121712161216121512151214121412131212121212111210120f120e120e,0xcbd1304130313031302130213011300130012ff12fe12fd12fc12fc12fb1142,0x6b306b30b3e0b3e0b3d0b3c0b3b0b3b121d121c121c121b121a121a12191305]
def localHeights14 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs14 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_0 : ∀ i : Fin 32, refOK localPhase14 refs14 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_32 : ∀ i : Fin 32, refOK localPhase14 refs14 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_64 : ∀ i : Fin 32, refOK localPhase14 refs14 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_96 : ∀ i : Fin 32, refOK localPhase14 refs14 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_128 : ∀ i : Fin 32, refOK localPhase14 refs14 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_160 : ∀ i : Fin 32, refOK localPhase14 refs14 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_192 : ∀ i : Fin 32, refOK localPhase14 refs14 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_224 : ∀ i : Fin 32, refOK localPhase14 refs14 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_256 : ∀ i : Fin 32, refOK localPhase14 refs14 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_288 : ∀ i : Fin 32, refOK localPhase14 refs14 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_320 : ∀ i : Fin 32, refOK localPhase14 refs14 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_352 : ∀ i : Fin 32, refOK localPhase14 refs14 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_384 : ∀ i : Fin 32, refOK localPhase14 refs14 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_416 : ∀ i : Fin 32, refOK localPhase14 refs14 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_448 : ∀ i : Fin 32, refOK localPhase14 refs14 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_480 : ∀ i : Fin 32, refOK localPhase14 refs14 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_512 : ∀ i : Fin 32, refOK localPhase14 refs14 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_544 : ∀ i : Fin 32, refOK localPhase14 refs14 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_576 : ∀ i : Fin 32, refOK localPhase14 refs14 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_608 : ∀ i : Fin 32, refOK localPhase14 refs14 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_640 : ∀ i : Fin 32, refOK localPhase14 refs14 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_672 : ∀ i : Fin 32, refOK localPhase14 refs14 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_704 : ∀ i : Fin 32, refOK localPhase14 refs14 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_736 : ∀ i : Fin 32, refOK localPhase14 refs14 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_768 : ∀ i : Fin 32, refOK localPhase14 refs14 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_800 : ∀ i : Fin 32, refOK localPhase14 refs14 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_832 : ∀ i : Fin 32, refOK localPhase14 refs14 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_864 : ∀ i : Fin 32, refOK localPhase14 refs14 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_896 : ∀ i : Fin 32, refOK localPhase14 refs14 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_928 : ∀ i : Fin 32, refOK localPhase14 refs14 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_960 : ∀ i : Fin 32, refOK localPhase14 refs14 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_992 : ∀ i : Fin 32, refOK localPhase14 refs14 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked14 (i : ℕ) (hi : i < 1024) : refOK localPhase14 refs14 i := by
  by_cases h0 : i < 32
  · have hh := refChecked14_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked14_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked14_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked14_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked14_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked14_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked14_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked14_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked14_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked14_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked14_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked14_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked14_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked14_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked14_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked14_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked14_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked14_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked14_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked14_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked14_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked14_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked14_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked14_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked14_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked14_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked14_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked14_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked14_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked14_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked14_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked14_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked14 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase14 localHeights14 i := by
  have ok := refChecked14 i hi
  have eq : localGrid.bin 7 1 localPhase14 i = packedBin (refAt refs14 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights14
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass14 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights14 i).1+(localHeights14 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 7 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 7 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · norm_num [localCaps] <;> linarith only [c2]
    · norm_num [localCaps] <;> linarith only [c3]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((470/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((500/1000:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : φ ≤ ((36:ℝ)*(Real.pi/1024))
  · have hL0 : φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((36:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((400:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((384:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((384:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((368:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((368:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
            244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((368:ℝ)*(Real.pi/1024)) ((384:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
            244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((392:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((392:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
            244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((392:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
            244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((432:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((416:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((416:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
            244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((416:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
            244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((448:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((448:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
            244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((448:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
            244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((36:ℝ)*(Real.pi/1024)) ((73:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((408:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((408:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((384:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((384:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase8 localHeights8
          244989 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((408:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((400:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase9 localHeights9
            244989 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((408:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase10 localHeights10
            244989 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((408:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((432:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((408:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((416:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((408:ℝ)*(Real.pi/1024)) ((416:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase11 localHeights11
            244989 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((416:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase12 localHeights12
            244989 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((448:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((448:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase13 localHeights13
            244989 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((448:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase14 localHeights14
            244989 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
