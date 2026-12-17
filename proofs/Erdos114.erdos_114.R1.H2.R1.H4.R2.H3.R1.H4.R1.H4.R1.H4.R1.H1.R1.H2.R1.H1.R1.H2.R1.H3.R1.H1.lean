import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
def localGrid : Grid := ⟨2048,64,64,48,2048⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 853/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f3a00,0x403a00,0xf000f403a01,0x1c001c403a02,0x270027403a03,0x320032403a04,0x3d003c403a05,0x470046403a06,0x50004f403a07,0x5a0058403a08,0x630061403a09,0x6c006a403a0a,0x80007d413a0b,0x880085413a0c,0x90008d413a0d,0x980094413a0e,0xa900a4423a0f,0xb000ab423a10,0xb800b2423a11,0xc000b9423a12,0xce00c7433a13,0xcd00c6433913,0xd500cd433a14,0xdd00d4433a15,0xea00e0443916,0xf100e6443917,0xf800ed443918,0xfd00f2453918,0x10500f8453919,0x10c00fe45391a,0x118010946391b,0x11f010f46391c,0x12a011a47391d,0x131012047391e,0x136012448391e,0x13d012a48391f,0x144012f483920,0x1480133493920,0x14f0139493921,0x15a01424a3922,0x16001484a3923,0x16b01514b3924,0x176015a4c3925,0x17c015f4c3926,0x18601664d3827,0x18701674d3927,0x19101704e3928,0x19701734e3829,0x19a01764f3829,0x1a1017b4f382a,0x1ab018350382b,0x1b1018850382c,0x1b5018b51382c,0x1bb018f51382d,0x1be019252382d,0x1c5019752382e,0x1c8019953382e,0x1cf019e53382f,0x1d201a054382f,0x1d801a5543830,0x1db01a7553830,0x1e201ab553831,0x1eb01b2563832,0x1ee01b4573832]
  | 1 => #[0x1f501b8573833,0x1fe01be583834,0x1fd01bc583734,0x20101c1593834,0x20801c4593835,0x20601c2593735,0x20901c45a3735,0x21001c85a3736,0x21201ca5b3736,0x21901cd5b3737,0x21b01cf5c3737,0x22201d25c3738,0x22401d45d3738,0x22d01d95e3739,0x23601de5f373a,0x23901e060373a,0x23f01e360373b,0x24201e461373b,0x24b01e962373c,0x24b01e763363c,0x25201e963363d,0x25401eb64363d,0x25601ec65363d,0x25d01ee65363e,0x25f01f066363e,0x26101f167363e,0x26801f367363f,0x26a01f468363f,0x26c01f569363f,0x26a01f169353f,0x26c01f26a353f,0x26f01f36b353f,0x26801f26b353e,0x26701ee6b343e,0x26001ec6b343d,0x25801e96a343c,0x25a01ea6b343c,0x25201e76a343b,0x24c01e56a343a,0x24a01e26a333a,0x24901e469343a,0x24201de693339,0x23901db683338,0x23301d8683337,0x23101d7673337,0x22b01d4673336,0x22501d2673335,0x22201d0663335,0x21c01ce663334,0x21801c9653234,0x21301c9653333,0x20901c2643232,0x20301bf643231,0x20101bd633231,0x1fb01ba633230,0x1f801b8623230,0x1f201b562322f,0x1e901af61322e,0x1e101aa60322d,0x1db01a660322c,0x1d801a45f322c,0x1d201a05f322b,0x1ce019c5e312b,0x1c801985e312a]
  | 2 => #[0x1bf01925d3129,0x1b6018c5c3128,0x1ad01855b3127,0x1a701825b3126,0x1a4017f5a3126,0x19e017b5a3125,0x1950174593124,0x18f0170593123,0x18c016d583123,0x1850167583022,0x1820165573122,0x17d0161573121,0x1720158563020,0x169015155301f,0x15f014954301e,0x156014153301d,0x150013c53301c,0x146013452301b,0x141013052301a,0x13c012c51301a,0x1320123503019,0x12d011e503018,0x12201154f3017,0x11d01104f3016,0x117010b4e2f16,0x11201064e2f15,0x10d01024d2f15,0x10700fd4d2f14,0xfc00f34c2f13,0xf100e94b2f12,0xec00e44b2f11,0xe600de4a2f11,0xe000da4a2f10,0xdb00d54a2f0f,0xd500cf492f0f,0xcf00ca492f0e,0xc800c3482f0e,0xc300be482f0d,0xb600b2472f0c,0xb000ad472e0b,0xa900a5462e0b,0xa300a0462e0a,0x950092452e09,0x8f008d452e08,0x80007e442e07,0x7b0079442e06,0x6f006e432e06,0x6a0069432e05,0x5d005c422e05,0x570056422e04,0x510051422e03,0x3f003f412e03,0x3a0039412e02,0xf000f402e01,0xf000f402d01,0x402d00,0x3f2d00,0x3e2d01,0x3e2d02,0x3d2d03,0x3d2d04,0x3c2d05,0x3c2d06,0x3b2d07]
  | 3 => #[0x3a2d08,0x3a2c08,0x3a2c09,0x392c0a,0x392c0b,0x392c0c,0x382c0d,0x382c0e,0x372c0f,0x372c10,0x362c11,0x362c12,0x2a0023362c13,0x270020362b13,0x420039362b14,0x410038352b15,0x55004b352b16,0x66005a352b17,0x67005b342b18,0x750068342b19,0x830075342b1a,0x900081342b1b,0x9c008b342b1c,0x9e008c332b1d,0x9c008b332a1d,0xa80095332a1e,0xb3009f332a1f,0xbd00a8332a20,0xc800b1332a21,0xd200b9332a22,0xdc00c2332a23,0xe500ca332a24,0xe400c8332924,0xef00d2332a25,0xf800d9332a26,0xf600d7332926,0xff00de332927,0x10800e6332928,0x11100ed332929,0x11a00f333292a,0x12800ff34292b,0x130010534292c,0x137010934282d,0x13f010f34282e,0x144011335282e,0x14c011935282f,0x154011e352830,0x1600128362831,0x168012d362832,0x166012a362732,0x1700132362833,0x1740136372833,0x1720132372733,0x17a0137372734,0x185013f382735,0x18d0144382736,0x1910147392736,0x198014b392737,0x19c014e3a2737,0x1a301523a2738,0x1a1014f3a2638,0x1a501513b2638,0x1ac01553b2639,0x1b001583c2639]
  | 4 => #[0x1b7015c3c263a,0x1ba015e3d263a,0x1c101623d263b,0x1c501643e263b,0x1c201603e253b,0x1c601623f253b,0x1cd01653f253c,0x1d0016740253c,0x1d7016a40253d,0x1da016c41253d,0x1dd016e42253d,0x1da016942243d,0x1e6017243253e,0x1e4016d43243e,0x1e7016f44243e,0x1e9017045243e,0x1f3017446243f,0x1f5017647243f,0x1f8017748243f,0x1f6017148233f,0x1f8017349233f,0x1fb01744a233f,0x1fd01754b233f,0x20001774c233f,0x20001724d223f,0x20301734e223f,0x1fc01724e223e,0x1ff01734f223e,0x202017450223e,0x1ff016e50213e,0x202016f51213e,0x1fc016e51213d,0x1fe016f52213d,0x1f8016e52213c,0x1fb016f53213c,0x1f2016753203b,0x1f5016854203b,0x1ef016754203a,0x1f2016855203a,0x1ec0167552039,0x1e60166552038,0x1e60161561f38,0x1e10160561f37,0x1db015f561f36,0x1d8015f571f35,0x1d3015f571f34,0x1d00158571e34,0x1cb0157571e33,0x1c50156571e32,0x1c00155571e31,0x1ba0154571e30,0x1b50153571e2f,0x1b3014d571d2f,0x1ad014c571d2e,0x1a8014b571d2d,0x1a2014a571d2c,0x19d0149571d2b,0x1940146561d2a,0x18f0144561d29,0x18d013f561c29,0x188013e561c28,0x183013c561c27,0x17a0138551c26,0x1750137551c25]
  | 5 => #[0x1700135551c24,0x16c0132541c24,0x1670130541c23,0x165012c541b23,0x160012a541b22,0x15b0129541b21,0x1570126531b21,0x1520124531b20,0x14d0121531b1f,0x144011c521b1e,0x13f0119521b1d,0x1360113511b1c,0x130010e511a1b,0x1260108501a1a,0x1210105501a19,0x11800fe4f1a18,0x10e00f74e1a17,0x10900f44e1a16,0x10400f14e1a15,0xfa00e94d1a14,0xfa00e74d1914,0xef00df4c1913,0xeb00dc4c1912,0xe500d64b1912,0xe000d34b1911,0xd500ca4a1910,0xd100c64a190f,0xc600bc49190e,0xc100b949190d,0xb500ae48190c,0xb500ae48180c,0xb000aa48180b,0xa4009f47180a,0x9c009746180a,0x970093461809,0x930090461808,0x8a0087451808,0x850083451807,0x770075441806,0x670065431805,0x620061431804,0x540053421704,0x50004f421703,0x380038411702,0x380038411701,0x401700,0x3f1700,0x3f1600,0x3e1701,0x3d1701,0x3d1602,0x3c1603,0x3b1604,0x3b1605,0x3a1605,0x3a1606,0x391607,0x391608,0x381508,0x381509,0x37150a,0x36150b,0x36150c,0x35150c]
  | 6 => #[0x35150d,0x34150d,0x34150e,0x33150f,0x331510,0x321410,0x321411,0x311412,0x301413,0x301414,0x2f1414,0x2f1415,0x2e1415,0x2e1416,0x2d1417,0x2c1318,0x2c1319,0x2b1319,0x2b131a,0x2a131b,0x2a131c,0x29131c,0x29121d,0x28131e,0x27121f,0x271220,0x261221,0x251221,0x251222,0x241223,0x241224,0x231124,0x231125,0x221126,0x221127,0x211127,0x211128,0x201129,0x20112a,0x1f102a,0x1f102b,0x1f102c,0x1e102c,0x1e102d,0x1d102e,0x1d0f2e,0x1d102f,0x1d0f30,0x1c0f31,0x3c00131c0f32,0x4200151b0f33,0x2900081b0e33,0x4900181b0e34,0x6000261b0e35,0x7200311b0e36,0x6400271a0e36,0x7600321a0e37,0x7900311a0d38,0x88003a1a0d39,0x9500421a0d3a,0x8800371a0c3a,0xa200491a0d3b,0x96003f1a0c3b,0xa000451b0c3b]
  | 7 => #[0xab004b1b0c3c,0xb600511b0c3d,0xaa00461b0b3d,0xb3004b1c0b3d,0xbd00501c0b3e,0xc500551d0b3e,0xc0004e1e0a3e,0xc900521e0a3f,0xd000561f0a3f,0xcb004e20093f,0xd7005a200a3f,0xd1005221093f,0xd8005522093f,0xdf005923093f,0xd1004d23083f,0xd8005024083f,0xde005325083f,0xd7005025083e,0xcf004726073e,0xdd005326083e,0xe3005627083e,0xd6004a27073e,0xdc004c28073e,0xd5004b28073d,0xdb004d29073d,0xe200502a073d,0xdb004e2a073c,0xcc00412a063c,0xd200442b063c,0xd900462c063c,0xd200452c063b,0xd900472d063b,0xdf00492e063b,0xd900482e063a,0xdf004a2f063a,0xcf003d2f053a,0xd0003d300539,0xd0003e310538,0xd1003f320537,0xbf0032320437,0xc60033330437,0xc10033330436,0xc70034340436,0xc20033340435,0xc80035350435,0xc30034350434,0xca0036360434,0xc50035360433,0xb80028370333,0xb40028370332,0xb60029380331,0xbc002a390331,0xb80029390330,0xb4002939032f,0xa3001c3a022f,0xba002a3a032f,0xb6002a3a032e,0x9f001c3a022e,0xa3001c3b022d,0x9f001c3b022c,0xa6001d3c022c,0xa2001c3c022b,0xa6001d3d022a,0x82000e3d0129]
  | 8 => #[0x89000e3e0129,0x87000e3e0128,0x84000e3e0127,0x8b000e3f0127,0x89000e3f0126,0x87000e3f0125,0x3f0025,0x8c000e400124,0x400023,0x400022,0x400021,0x380038410021,0x380038410020,0x38003841001f,0x38003841001e,0x4f004f42001e,0x4f004f42001d,0x4f004f42001c,0x4f004f42001b,0x4f004f42001a,0x4f004f420019,0x4f004f420018,0x4f004f420017,0x610061430017,0x610061430016,0x610061430015,0x610061430014,0x610061430013,0x610061430012,0x610061430011,0x610061430010,0x4f004f42000f,0x61006143000f,0x4f004f42000e,0x4f004f42000d,0x4f004f42000c,0x4f004f42000b,0x4f004f42000a,0x4f004f420009,0x4f004f420008,0x380038410007,0x380038410006,0x380038410005,0x380038410004,0x380038410003,0x400003,0x400002,0x400001,0x400000,0x3f0000,0x3f0001,0x3e0002,0x3e0003,0x3d0004,0x3d0005,0x3d0006,0x3c0007,0x3c0008,0x3b0008,0x3b0009,0x3a000a,0x3a000b,0x39000c,0x39000d]
  | 9 => #[0x38000e,0x38000f,0x37000f,0x370010,0x370011,0x360011,0x360012,0x350012,0x350113,0x350114,0x340015,0x340115,0x330116,0x330117,0x320117,0x320118,0x310119,0x31011a,0x30021a,0x30021b,0x2f021c,0x2e021c,0x2e021d,0x2d021e,0x2d021f,0x2c021f,0x2c0320,0x2b0320,0x2b0221,0x2a0321,0x2a0322,0x2a0323,0x290323,0x290324,0x280324,0x280325,0x270325,0x270426,0x260426,0x260427,0x250428,0x240429,0x23042a,0x22042b,0x21042c,0x21052c,0x21052d,0x20052d,0x20052e,0x1f052e,0x1f052f,0x1e052f,0x1d0630,0x1d0631,0x1c0631,0x1b0632,0x1b0633,0x1a0633,0x1a0634,0x190634,0x180735,0x180736,0x170736,0x170737]
  | 10 => #[0x160737,0x150838,0x140739,0x140839,0x13083a,0x13083b,0x12083b,0x12093b,0x12093c,0x11093c,0x11093d,0x110a3d,0x10093d,0x100a3d,0x100a3e,0x30000100b3e,0x3e000c100b3f,0x5b0019100c3f,0x700026100d3f,0x5b001b100d3e,0x6f0027100e3e,0x5a001c100e3d,0x690025110e3d,0x530019110e3c,0x630022120e3c,0x74002e120f3c,0x600022120f3b,0x6f002b130f3b,0x690028140f3a,0x640027141039,0x720031151039,0x640026150f39,0x6d002e161038,0x580021161037,0x68002c171037,0x760035181037,0x630029181036,0x700033181136,0x7c003d191136,0x6b0031191135,0x66002e1a1134,0x7400381b1134,0x61002b1b1133,0x6f00361c1133,0x5c00291c1132,0x5700261d1131,0x6300301d1231,0x71003b1e1231,0x5e002e1e1230,0x59002b1f122f,0x69003720122f,0x55002920122e,0x65003521122e,0x5b002f21132d,0x6a003c22132d,0x4c002422122c,0x57002d22132c,0x53002b23132b,0x4f002924132a,0x4b0027251329,0x480025261328,0x51002e261428,0x4e002c271427,0x340018271426]
  | 11 => #[0x4b002a281426,0x300016281425,0x490029291425,0x2d0014291424,0x4700282a1424,0x2a00122a1423,0x4500282b1423,0x2700112b1422,0x2b1421,0x31001a2c1521,0x2c1520,0x3000192d1520,0x2d151f,0x2f001a2e151f,0x2e151e,0x2f151d,0x2f151c,0x30151c,0x31151b,0x31151a,0x31161a,0x321619,0x321618,0x331617,0x341617,0x341616,0x341615,0x351615,0x351714,0x361713,0x361612,0x361712,0x371711,0x381710,0x38170f,0x39170e,0x39170d,0x39180d,0x3a180c,0x3a180b,0x3b180a,0x3b1809,0x3c1808,0x3c1807,0x3d1806,0x3d1805,0x3d1904,0x3e1904,0x3e1903,0x3e1902,0x3f1901,0x3f1900,0x401900,0xd000d401901,0x180018401a02,0x220022401a03,0x430042411a04,0x490048411a05,0x50004e411a06,0x570054411a07,0x5e005b411a08,0x650061411a09,0x770073421a0a,0x770073421b0a]
  | 12 => #[0x7e0079421b0b,0x84007f421b0c,0x8b0084421b0d,0x91008a421b0e,0x98008f421b0f,0x9f0095421b10,0xa5009b421b11,0xac00a0421b12,0xad00a1421c12,0xb300a7421c13,0xba00ac421c14,0xc100b1421c15,0xc700b7421c16,0xce00bc421c17,0xc800b6411c17,0xce00bb411c18,0xd500c0411c19,0xdd00c7411d1a,0xe400cc411d1b,0xeb00d1411d1c,0xe500cc401d1c,0xec00d1401d1d,0xf300d6401d1e,0xfa00db401d1f,0x10100e0401d20,0x10200e03f1d21,0x10300e23f1e21,0x10a00e73f1e22,0x11100ec3f1e23,0x10c00e73e1e23,0x11300ec3e1e24,0x11a00f03e1e25,0x11500ec3d1e25,0x11c00f03d1e26,0x12300f53d1e27,0x12700f83c1f28,0x12e00fd3c1f29,0x12900f93b1f29,0x13000fd3b1f2a,0x13801023b1f2b,0x13300fe3a1f2b,0x13a01023a1f2c,0x13d0103391f2d,0x141010738202e,0x149010b38202f,0x144010737202f,0x14c010c372030,0x1530111372031,0x14f010d362031,0x152010e352032,0x1590112352033,0x1570112342133,0x15f0117342134,0x15b0113332134,0x15e0114322135,0x1660119322136,0x1620115312136,0x1650116302137,0x16301172f2237,0x16c011c2f2238,0x16701182e2238,0x16f011d2e2239,0x16b01192d2239,0x173011e2d223a]
  | 13 => #[0x16f011b2c223a,0x173011c2b223b,0x17601202b233b,0x172011d2a233b,0x17a01222a233c,0x176011e29233c,0x171011b28233c,0x176011c27233d,0x175011d26243d,0x179011f25243e,0x175011c24243e,0x170011823243e,0x179011e23243f,0x175011a22243f,0x178011f22253f,0x174011b21253f,0x171011721243f,0x170011820253f,0x16b01141f253f,0x16701101e253f,0x16601111d263f,0x161010d1c263f,0x15801071c263e,0x15301031b263e,0x15601071b273e,0x15101031a273e,0x14700fc1a273d,0x14200f819273d,0x13800f119273c,0x13b00f519283c,0x13100ed19283b,0x12e00e919273b,0x12600e519283a,0x11b00dd192839,0x11000d5192838,0x10800d0192937,0xfc00c7192936,0xf700c31a2935,0xeb00ba1a2934,0xde00af1a2933,0xe800b91b2a33,0xdc00af1b2a32,0xd900ac1b2932,0xcf00a41b2a31,0xd600ab1c2a31,0xc900a01c2a30,0xbb00951c2a2f,0xb500901d2a2e,0xa700841d2a2d,0xa1007f1e2a2c,0xa400831e2b2c,0x9e007e1f2b2b,0x8d006f1f2b2a,0x7b005f1f2b29,0x87006a202b29,0x74005a202b28,0x6d0054212b27,0x66004e222b26,0x5f0048232b25,0x450030232b24,0x5c0046242c24,0x40002d242c23,0x370025252c22,0x252c21]
  | 14 => #[0x2c001b262c21,0x1e0010272c20,0x272c1f,0x282c1e,0x292c1d,0x292c1c,0x2a2c1c,0x2a2c1b,0x2b2c1a,0x2b2d1a,0x2b2d19,0x2c2d19,0x2c2d18,0x2d2d17,0x2e2d16,0x2e2d15,0x2f2d15,0x2f2d14,0x302d14,0x302d13,0x312d12,0x322d11,0x322d10,0x332e10,0x332e0f,0x342e0e,0x342e0d,0x352e0d,0x352e0c,0x362e0c,0x362e0b,0x372e0a,0x382e09,0x382e08,0x392e08,0x392e07,0x3a2e06,0x3a2e05,0x3b2f05,0x3b2f04,0x3c2f03,0x3d2f02,0x3d2f01,0x3e2f01,0x3f2f00,0x402f00,0x380038412f01,0x3a0039412f02,0x510051422f03,0x570056422f04,0x650064433004,0x6a0069433005,0x7b007a443006,0x80007f443007,0x90008e453008,0x980096463008,0x9e009b463009,0xa300a046300a,0xab00a847300a,0xb100ad47300b,0xbd00b948300c,0xca00c549300d,0xcf00ca49300e,0xd500cf49300f]
  | 15 => #[0xdb00d54a300f,0xe100db4a3110,0xec00e54b3111,0xec00e54b3011,0xf200ea4b3112,0xf800ef4c3112,0xfd00f44c3113,0x10300f94c3114,0x10800fe4d3114,0x10e01034d3115,0x119010d4e3116,0x11e01114e3117,0x12401164e3118,0x129011b4f3118,0x12f011f4f3119,0x139012850311a,0x13f012d50311b,0x145013350321c,0x14f013b51321d,0x155014051321e,0x15f014852321f,0x165014d523220,0x16b0152523221,0x16f0155533221,0x175015a533222,0x17b015e533223,0x1850166543224,0x18b016a543225,0x1920170543326,0x19b0176553227,0x1990174543327,0x1a2017c553328,0x1a80180553329,0x1af018455332a,0x1b5018855332b,0x1bb018c55332c,0x1c5019356332d,0x1c2019155332d,0x1cb019756332e,0x1d2019b56332f,0x1cf019955332f,0x1d901a1563430,0x1df01a3563331,0x1dd01a3553431,0x1e601a9563432,0x1ea01aa553433,0x1f101ae553434,0x1f801b2553435,0x1fe01b5553436,0x20201b7543437,0x20a01bd543538,0x20901ba543438,0x20801bb533538,0x20f01be533539,0x21601c253353a,0x21301c052353a,0x21a01c352353b,0x21701c151353b,0x21e01c551353c,0x21c01c350353c,0x22301c650353d,0x22001c44f353d,0x22201c84f363d,0x21f01c64e363d]
  | 16 => #[0x22601c94e363e,0x22401c74d363e,0x22101c54c363e,0x22901c94c363f,0x22601c74b363f,0x22401c54a363f,0x22101c349363f,0x21e01c148363f,0x21c01bf47363f,0x21e01c247373f,0x21b01c046373f,0x21901be45373f,0x21601bc44373f,0x21301ba43373f,0x20c01b643373e,0x20901b442373e,0x20601b241373e,0x20401b040373e,0x1fc01ab40373d,0x1f901a93f373d,0x1f601a63e373d,0x1f801a93e383d,0x1ed01a23d383c,0x1eb019f3d373c,0x1e9019f3c383c,0x1e2019a3c383b,0x1de01973b383b,0x1d3018f3a383a,0x1c80187393839,0x1bc017f383838,0x1b00176373837,0x1a80170373836,0x1a5016d363836,0x19c0167363835,0x1980164353835,0x19a0166353935,0x1920160353934,0x190015d353834,0x1890159353933,0x1850156343933,0x17d014f343932,0x1740149343931,0x167013e333930,0x15f013733392f,0x156013033392e,0x151012c32392e,0x148012532392d,0x140011e32392c,0x136011632392b,0x12d010f32392a,0x1240107323929,0x11500fa313928,0x11b00ff323928,0x11100f7323927,0x10800ef323926,0x10200e9313926,0x10300eb313a26,0xff00e8323a25,0xf400de323924,0xef00d9313a24,0xeb00d7323a23,0xe100ce323a22,0xd700c4323a21,0xcc00bb323a20]
  | 17 => #[0xc100b0323a1f,0xb500a6323a1e,0xa9009b323a1d,0x9d0090323a1c,0xa60099333a1c,0x9a008d333a1b,0x8d0081333a1a,0x7f0074333a19,0x6f0066333a18,0x6d0064343a17,0x5c0054343a16,0x480040343a15,0x5a0052353a15,0x46003f353a14,0x2b0025353a13,0x2b0025363a12,0xb0007363a11,0x40003363a10,0x373a0f,0x373a0e,0x373a0d,0x383b0d,0x383b0c,0x393a0b,0x393b0b,0x393b0a,0x3a3b09,0x3a3b08,0x3b3b07,0x3b3b06,0x3b3b05,0x3c3b05,0x3c3b04,0x3d3b03,0x3e3b02,0x3e3b01,0x3e3b00,0x3f3b00,0x403b00,0xf000f403b01,0x3a003a413b02,0x400040413b03,0x520052423b03,0x580057423b04,0x6b006a433b05,0x710070433b06,0x7c007b443b06,0x820081443b07,0x910090453b08,0x970095453b09,0xa0009e463b09,0xa600a3463b0a,0xb300b0473b0b,0xb900b6473b0c,0xc600c2483b0d,0xcc00c8483b0e,0xd300ce493b0e,0xd900d4493b0f,0xdf00da4a3b0f,0xe500df4a3b10,0xf000ea4b3b11,0xfc00f44c3b12,0x10200fa4c3b13,0x10700ff4d3b13]
  | 18 => #[0x10d01044d3b14,0x118010f4e3c15,0x12201184f3b16,0x12d0122503c17,0x1330127503c18,0x139012b503b19,0x13d0130513c19,0x1430135513c1a,0x1470139523c1a,0x14e013e523c1b,0x1510142533c1b,0x1580147533c1c,0x1610150543c1d,0x1680155543c1e,0x16b0158553c1e,0x171015d553c1f,0x1750161563c1f,0x17b0166563c20,0x185016e573c21,0x18e0176583c22,0x194017b583c23,0x198017e593c23,0x19e0182593c24,0x1a101855a3c24,0x1a7018a5a3c25,0x1b101925b3c26,0x1b701965b3c27,0x1ba01995c3c27,0x1c0019d5c3c28,0x1c301a05d3c28,0x1c901a55d3c29,0x1d301ac5e3c2a,0x1dc01b25f3c2b,0x1e501b9603c2c,0x1eb01bd603c2d,0x1f401c4613c2e,0x1fd01ca623c2f,0x20301ce623c30,0x20601d0633c30,0x20c01d4633c31,0x20f01d6643c31,0x21501da643c32,0x21e01e0653c33,0x22501e3653c34,0x22e01e9663c35,0x23601ee673c36,0x23d01f1673c37,0x23f01f3683c37,0x24601f6683c38,0x24c01f9683c39,0x24e01fb693c39,0x25501fe693c3a,0x25e02026a3c3b,0x26402056a3c3c,0x26b02076a3c3d,0x271020a6a3c3e,0x278020c6a3c3f,0x275020b693c3f,0x2730209683c3f,0x2710208673c3f,0x26f0207663c3f,0x2680204663c3e,0x2660202653c3e,0x2640201643c3e]
  | 19 => #[0x25b01fd633c3d,0x25901fb623c3d,0x25201f8623c3c,0x25001f6613c3c,0x24d01f5603c3c,0x24701f1603c3b,0x24401f05f3c3b,0x23b01ea5e3c3a,0x23901e95d3c3a,0x23201e55d3c39,0x22f01e35c3c39,0x22901df5c3c38,0x22601dd5b3c38,0x21d01d85a3c37,0x21401d2593c36,0x20a01cb583c35,0x20701c9573c35,0x20101c5573c34,0x1fe01c3563c34,0x1f701be563c33,0x1f401bc553c33,0x1ed01b8553c32,0x1eb01b5543c32,0x1e401b1543c31,0x1da01aa533c30,0x1d701a7523c30,0x1d001a2523c2f,0x1c7019b513c2e,0x1bd0193503c2d,0x1b3018b4f3c2c,0x1a801834e3c2b,0x1a2017e4e3c2a,0x19701764d3c29,0x19301714c3b29,0x18d016e4c3c28,0x18601684c3c27,0x18201644b3b27,0x17b015e4b3b26,0x17c015f4b3c26,0x17101564a3c25,0x16901504a3b24,0x165014c493b24,0x15e0146493b23,0x1570141493b22,0x153013d483b22,0x14c0137483b21,0x141012d473b20,0x13a0127473b1f,0x12f011d463b1e,0x1270117463b1d,0x11c010c453b1c,0x1140106453b1b,0x10800fb443b1a,0x10100f5443b19,0xf900ee443b18,0xf400e9433b18,0xec00e2433b17,0xe500db433b16,0xdd00d5433b15,0xd000c8423b14,0xc800c1423b13,0xc000ba423b12,0xb100ab413b11,0xa900a4413b10]
  | 20 => #[0xa1009c413b0f,0x990095413b0e,0x870084403b0d,0x7f007b403b0c,0x760073403b0b,0x6d006a403b0a,0x630061403b09,0x5a0058403b08,0x50004f403b07,0x470046403b06,0x3d003c403b05,0x3f3b04,0x3f3a03,0x3f3a02,0x3f3a01,0x670066413a08,0x70006e413a09,0x780075413a0a,0x990095423a0d,0xa1009d423a0e,0xb800b2433a10,0xbf00b9433a11,0xc600c0433a12,0xd400cd443a13,0xd400cc443913,0xdc00d3443a14,0xe300da443a15,0xef00e5453916,0xf600ec453917,0x10300f7463918,0x10a00fd463919,0x111010346391a,0x11c010e47391b,0x123011447391c,0x12f011e48391d,0x13a012849391e,0x141012e49391f,0x14c01374a3920,0x153013d4a3921,0x15d01464b3922,0x168014f4c3923,0x16f01544c3924,0x17201584d3924,0x179015d4d3925,0x18001624d3926,0x18301664e3926,0x18901694e3827,0x18e016e4f3927,0x19401734f3928,0x19d0179503829,0x1a7018151382a,0x1ae018651382b,0x1b8018d52382c,0x1c1019553382d,0x1c4019754382d,0x1cb019c54382e,0x1d501a355382f,0x1de01aa563830,0x1e801b0573831,0x1f101b7583832,0x1fa01bd593833,0x20201c05a3734,0x20401c35a3834,0x20d01c95b3835]
  | 21 => #[0x20c01c65b3735,0x21501cc5c3736,0x21701ce5d3736,0x21e01d15d3737,0x22701d65e3738,0x22901d85f3738,0x23001db5f3739,0x23201dd603739,0x23b01e261373a,0x24401e662373b,0x24601e863373b,0x24d01ea63373c,0x24f01ec64373c,0x24e01e864363c,0x25001ea65363c,0x25901ed66363d,0x26301f268363e,0x26e01f66a363f,0x26a01f36c353e,0x26301ed6c343d,0x25401e96b343b,0x21901cc653334,0x1ef01b361322f,0x1e701ad60322e,0x1cf019e5e322b,0x1c501965d312a,0x1bc01905c3129,0x19b0178593125,0x188016a573123,0x1820164573022,0x179015e563121,0x16f0155553020,0x165014d54301f,0x15c014553301e,0x14c013952301c,0x128011a4f3018,0x118010c4e3016,0x10200f84c2f14,0xf700ee4b2f13,0xbc00b7472f0d,0x860084442e08,0x3b2d08,0x3a2c0a,0x392c0d,0x382c0f,0x372c11,0x2d0026372c12,0x45003d372c13,0x55004b362b15,0x65005b362b16,0x730068362b17,0x740068352b18,0x820074352b19,0x8e0080352b1a,0x9a008a352b1b,0xa50094352b1c,0xa70095342b1d,0xae009c352a1d,0xb0009d342a1e,0xbb00a7342a1f,0xc500af342a20,0xcf00b8342a21,0xd900c0342a22,0xe200c8342a23]
  | 22 => #[0xec00d0342a24,0xea00ce342924,0xf500d8342a25,0xfe00df342a26,0xfc00dd342926,0x10200e3352926,0x10b00e9352927,0x11400f0352928,0x11c00f7352929,0x12400fd35292a,0x12d010435292b,0x132010836292b,0x13a010e36292c,0x140011236282d,0x148011736282e,0x14d011b37282e,0x155012137282f,0x15d0126372830,0x169012f382831,0x1700134382832,0x16e0131382732,0x17c013d392833,0x17a013a392733,0x182013e392734,0x18601413a2734,0x18d01463a2735,0x198014d3b2736,0x19c01503c2736,0x1a301543c2737,0x1ab01583c2738,0x1ac01573d2638,0x1b3015b3d2639,0x1b7015d3e2639,0x1c101633f263a,0x1cc016940263b,0x1cc016741253b,0x1d3016941253c,0x1d6016b42253c,0x1e0017043253d,0x1e2017244253d,0x1e5017345253d,0x1e3016e45243d,0x1ec017645253e,0x1ef017746253e,0x1ec017246243e,0x1ef017447243e,0x1f2017548243e,0x1fb017849243f,0x1fd017a4a243f,0x200017b4b243f,0x20301784d233f,0x20501794e233f,0x208017a4f233f,0x20501744f223f,0x208017550223f,0x20a017651223f,0x204017551223e,0x207017652223e,0x207017053213e,0x201017053213d,0x203017054213d,0x1fd017054213c,0x200017155213c,0x1fa016a56203b]
  | 23 => #[0x1f4016956203a,0x1f7016a57203a,0x1f10169572039,0x1ec0169572038,0x1ec0163581f38,0x1e60162581f37,0x1e10161581f36,0x1db0160581f35,0x1d50160581f34,0x1d6015a591e34,0x1d00159591e33,0x1cb0159591e32,0x1c60158591e31,0x1c00157591e30,0x1b80155581e2f,0x1b90150591d2f,0x1b6014e581d2f,0x1b0014e581d2e,0x1ab014d581d2d,0x1a6014c581d2c,0x1a0014a581d2b,0x1980148571d2a,0x1920146571d29,0x1910141571c29,0x18b013f571c28,0x186013e571c27,0x17e013b561c26,0x1780139561c25,0x1730137561c24,0x16a0133551c23,0x169012f551b23,0x164012d551b22,0x1560127541b20,0x148011f531b1e,0x13a0117521b1c,0x1340112521a1b,0x12b010c511a1a,0x11d0102501a18,0x11300fb4f1a17,0x10e00f84f1a16,0xf500e44d1913,0xe600d84c1911,0xdc00d04b1910,0x241124,0x231126,0x211129,0x20102a,0x20102b,0x1f102d,0x1e102e,0x1e0f2e,0x1d00051e102f,0x3600101d0f31,0x5100201d0f32,0x5600221c0f33,0x4400161c0e33,0x5c00241c0e34,0x6e002f1c0e35,0x7f00391c0e36,0x8d00421c0e37,0x8f00401c0d38,0x9c00481c0d39,0xa8004f1c0d3a,0x9d00441c0c3a]
  | 24 => #[0xb400551c0d3b,0xa9004b1c0c3b,0xb400511c0c3c,0xbc00561d0c3c,0xc6005b1d0c3d,0xbb00501d0b3d,0xc200551e0b3d,0xcc00591e0b3e,0xd3005d1f0b3e,0xc700521f0a3e,0xde005d210a3f,0xe40061220a3f,0xe5005c24093f,0xeb005e25093f,0xe5005526083f,0xea005827083f,0xea005928083e,0xef005b29083e,0xe2004f29073e,0xe800512a073e,0xe700522b073d,0xed00542c073d,0xe700522c073c,0xdf00482d063c,0xe5004a2e063c,0xe5004a2f063b,0xea004c30063b,0xe5004b30063a,0xea004d31063a,0xdb004031053a,0xdc0041320539,0xe10042330539,0xdc0041330538,0xe20043340538,0xdd0042340537,0xd20036350437,0xcd0035350436,0xd30036360436,0xcf0036360435,0xd50037370435,0xd00037370434,0xd60038380434,0xd10037380433,0xd70038390433,0xc5002a390333,0xc1002a390332,0xc7002b3a0332,0xc3002a3a0331,0xc9002b3b0331,0xc5002b3b0330,0xc1002b3b032f,0xb0001d3c022f,0xc7002b3c032f,0xc3002b3c032e,0xb3001d3d022e,0xb0001d3d022d,0xad001d3d022c,0xb3001d3e022c,0xb0001d3e022b,0xad001d3e022a,0xb3001d3f022a,0x90000e3f0129,0x8e000e3f0128,0x94000e400128]
  | 25 => #[0x92000e400127,0x90000e400126,0x940038410125,0x380038410025,0x920038410124,0x380038410023,0x4f004f420023,0x4f004f420022,0x4f004f420021,0x4f004f420020,0x4f004f42001f,0x61006143001f,0x61006143001e,0x61006143001d,0x61006143001c,0x61006143001b,0x61006143001a,0x610061430019,0x610061430018,0x61006143000e,0x61006143000d,0x61006143000c,0x61006143000b,0x4f004f420007,0x4f004f420006,0x3c0006,0x3b0007,0x3a0009,0x39000b,0x38000d,0x340113,0x340114,0x330015,0x330115,0x310117,0x310118,0x300119,0x30011a,0x2f021a,0x2f021b,0x2d021c,0x2d021d,0x2c021e,0x2a0221,0x290322,0x280323,0x270324,0x260325,0x250426,0x250427,0x240428,0x230429,0x22042a,0x21042b,0x20042c,0x20052c,0x1f052d,0x1e052e,0x1d052f,0x1c0630,0x1b0631,0x190633,0x180634,0x170735]
  | 26 => #[0x160736,0x150737,0x140838,0x130839,0x7c0034140f3b,0x770031150f3a,0x7f003a161039,0x72002f160f39,0x7a0037171038,0x710033191036,0x8800451a1136,0x78003a1a1135,0x8000421c1134,0x7c00401d1133,0x6b00341d1132,0x6700321e1131,0x7e00451f1231,0x6d00391f1230,0x7a0043201230,0x76004221122f,0x73004022122e,0x78004723132d,0x5e003223122c,0x75004524132c,0x63003824132b,0x72004425132b,0x60003725132a,0x5d0035261329,0x5b0034271328,0x62003c271428,0x60003a281427,0x5d003a291426,0x5b00392a1425,0x5900382b1424,0x5800382c1423,0x4300272c1422,0x4200272d1421,0x49002e2d1521,0x48002f2e1520,0x48002f2f151f,0x2f001a2f151e,0x30001c30151d,0x31001e31151c,0x32151a,0x19000b32161a,0x1e0010331619,0x331618,0x351616,0x361615,0x361714,0x371612,0x371712,0x381711,0x39170f,0x3a170d,0x3a180d,0x3b180b,0x3c1809,0x3d1807,0x2c002b401a04,0x6b0067411a0a,0x6c0068411b0a,0x73006e411b0b,0x7a0074411b0c]
  | 27 => #[0x81007b411b0d,0x880081411b0e,0x8f0087411b0f,0x96008d411b10,0x9d0093411b11,0xa40098411b12,0xa5009a411c12,0xac009f411c13,0xb300a5411c14,0xba00ab411c15,0xc100b0411c16,0xc100af401c17,0xc800b5401c18,0xcf00ba401c19,0xd700c2401d1a,0xde00c7401d1b,0xdf00c63f1d1c,0xe600cb3f1d1d,0xed00d13f1d1e,0xf400d63f1d1f,0xee00d03e1d1f,0xf500d53e1d20,0xfc00da3e1d21,0xfe00dd3e1e21,0x10500e23e1e22,0xff00dc3d1e22,0x10600e23d1e23,0x10d00e73d1e24,0x10f00e73c1e25,0x11100e73b1e26,0x11800ec3b1e27,0x11c00ef3a1f28,0x12400f43a1f29,0x11f00ef391f29,0x12600f4391f2a,0x12e00f9391f2b,0x12900f5381f2b,0x13000fa381f2c,0x13300fa371f2d,0x13d010337202e,0x13800ff36202e,0x13f010336202f,0x13b00ff35202f,0x1420104352030,0x1450105342031,0x1490106332032,0x14c0107322033,0x14e010b322133,0x152010c312134,0x155010d302135,0x159010e2f2136,0x15c010f2e2137,0x15b01102d2237,0x16301152d2238,0x15e01112c2238,0x16701162c2239,0x16201122b2239,0x16601142a223a,0x162011029223a,0x16a011529223b,0x169011628233b,0x16d011727233c,0x169011426233c,0x164011025233c]
  | 28 => #[0x16d011625233d,0x169011224233d,0x16c011624243d,0x16c011522243e,0x168011121243e,0x16c011320243f,0x16801101f243f,0x162010d1d253f,0x15e01091c253f,0x15901051b253f,0x15d01091b263f,0x15801051a263f,0x14e00ff1a263e,0x14900fb19263e,0x14d00ff19273e,0x13e00f418273d,0x13300ec18273c,0x13600f018283c,0x12c00e918283b,0x12300e017273b,0x12600e417283b,0x12100e118283a,0x11b00dc17283a,0x11600d8182839,0x11000d3172839,0x10a00d0182838,0x10200ca182937,0xf600c1182936,0xf100bd192935,0xe400b3192934,0xd700a9192933,0xe200b31a2a33,0xd500a81a2a32,0xd100a51a2932,0xc7009d1a2a31,0xc100991b2a30,0xad00881c2a2e,0x9700761d2a2c,0x9a00791d2b2c,0x9400741e2b2b,0xc300be48300d,0xe700e04a3111,0x11401084d3116,0x11a010d4d3117,0x12a011b4e3119,0x13501244f311a,0x13b01294f311b,0x14b013850321d,0x15c014551321f,0x1620149513220,0x1720156523222,0x178015b523223,0x1820163533224,0x1880167533225,0x18f016d533326,0x1940170533227,0x1950171533327,0x19f0179543328,0x1a5017d543329,0x1ac018154332a,0x1b2018654332b,0x1b8018a54332c,0x1bf018e54332d,0x1c5019254332e]
  | 29 => #[0x1cc019654332f,0x1d4019c543430,0x1d9019e543331,0x1da01a0543431,0x1e101a4543432,0x1e701a8543433,0x1ee01ac543434,0x1eb01a9533434,0x1f201ad533435,0x1f901b1533436,0x1fd01b2523437,0x20501b9523538,0x20101b4513438,0x20301b7513538,0x20901ba513539,0x20e01bc50353a,0x21201be4f353b,0x21701bf4e353c,0x21401bd4d353c,0x21b01c14d353d,0x21901bf4c353d,0x21a01c24c363d,0x21f01c34b363e,0x21c01c24a363e,0x21a01c049363e,0x21901bd46363f,0x21701bb45363f,0x21401b944363f,0x21101b842373f,0x20e01b641373f,0x20101ad3f373e,0x1fe01ab3e373e,0x1f301a43d373d,0x1f001a13c373d,0x1ec019e3b373d,0x1ee01a13b383d,0x1e6019c3b383c,0x1e101973a373c,0x1e3019a3a383c,0x1d8019239383b,0x1d4018f38383b,0x1cc018a38383a,0x1c9018737383a,0x1c10181373839,0x1bd017e363839,0x1b50178363838,0x1b10175353838,0x1a9016f353837,0x19d0166343836,0x191015c333835,0x192015f333935,0x18a0158333934,0x1880156333834,0x17d014e323933,0x1750148323932,0x16c0141323931,0x15f0136313930,0x156012f31392f,0x14d012831392e,0x144012031392d,0x13f011c30392d,0x136011430392c,0x12c010d30392b,0x123010530392a]
  | 30 => #[0x11900fd303929,0x11000f4303928,0x10600ec303927,0xfc00e3303926,0xfd00e5303a26,0xf300dc303a25,0xe700d1303924,0xe900d3303a24,0xde00ca303a23,0xd300c0303a22,0xcf00bd313a21,0xc400b3313a20,0xb900a9313a1f,0xad009e313a1e,0xa00092313a1d,0x930086313a1c,0x900083323a1b,0x820076323a1a,0x720068323a19,0x610057323a18,0x5e0055333a17,0x4a0042333a16,0x2c0026343a14,0x16000f343a13,0x11000b353a12,0xb0007353a11,0x363a0f,0x373b0d,0x383a0b,0x383b0b,0x393b09,0x3a3b07,0xc000bd483b0c,0xea00e54b3b10,0x13d0130513b19,0x15b014b543c1c,0x17f0169573c20,0x1cc01a75e3c29,0x1d501ae5f3c2a,0x1ee01c0613c2d,0x25b0200693c3b,0x2620203693c3c,0x2680206693c3d,0x26f0208693c3e,0x26d0205653c3f,0x26201ff633c3e,0x25f01fe623c3e,0x25601f9613c3d,0x25401f8603c3d,0x24b01f35f3c3c,0x24901f15e3c3c,0x24201ee5e3c3b,0x24001ec5d3c3b,0x23601e75c3c3a,0x23401e55b3c3a,0x22d01e15b3c39,0x22b01df5a3c39,0x22401db5a3c38,0x22101d9593c38,0x21801d3583c37,0x20e01cd573c36,0x20501c7563c35,0x1fb01c0553c34,0x1f901be543c34]
  | 31 => #[0x1f201ba543c33,0x1e801b3533c32,0x1e501b0523c32,0x1de01ac523c31,0x1d401a4513c30,0x1ca019d503c2f,0x1c001954f3c2e,0x1ba01904f3c2d,0x1b6018e4e3c2d,0x1af01884e3c2c,0x1ac01864d3c2c,0x1a501804d3c2b,0x1a2017d4c3c2b,0x19b01784c3c2a,0x19401734c3c29,0x19101704b3c29,0x190016e4b3b29,0x18a016a4b3c28,0x17f01624a3c27,0x17e01604a3b27,0x177015b4a3b26,0x1740159493c26,0x16d0153493c25,0x1620148483b24,0x15a0143483b23,0x14f0139473b22,0x1480133473b21,0x144012f463b21,0x13d0129463b20,0x131011f453b1f,0x12a0119453b1e,0x1230113453b1d,0x11e010e443b1d,0x1170108443b1c,0x10f0101443b1b,0x10300f6433b1a,0xfb00ef433b19,0xef00e3423b18,0xe700dd423b17,0xdf00d6423b16,0xd700cf423b15,0xc900c1413b14,0xc100ba413b13,0xb900b3413b12,0xa1009c403b10,0x990094403b0f,0x90008c403b0e,0x5300513f3b09,0x4800463f3b08,0x3c003a3f3b07,0x2d002d3f3b06,0x2d002c3f3a06,0x1b001b3f3b05,0x16a01504b3824,0x17501584c3825,0x17b015e4c3826,0x190016e4e3828,0x1da01a5553730,0x1ea01b0563732,0x1ed01b2573732,0x1f401b6573733,0x20001be593734,0x22c01d65e3639,0x23501db5f363a]
  | 32 => #[0x23701dd60363a,0x23e01e060363b,0x24001e161363b,0x24901e562363c,0x25b01ea65353e,0x25d01ec66353e,0x26001ed67353e,0x26601ef67353f,0x26801f068353f,0x26801ed69343f,0x26b01ee6a343f,0x26d01ef6b343f,0x26501e96b333e,0x25f01e86b333d,0x25601e56a333c,0x25901e66b333c,0x25001e36a333b,0x24801e069333a,0x24001da693239,0x23801d7683238,0x23201d5683237,0x22f01d3673237,0x22901d1673236,0x22301cf673235,0x22101cd663235,0x21b01cb663234,0x21701c6653134,0x21101c3653133,0x20801bf643132,0x20201bc643131,0x20001ba633131,0x1fa01b7633130,0x1f701b5623130,0x1f101b262312f,0x1e801ad61312e,0x1df01a760312d,0x1de01a560302d,0x1d901a460312c,0x1d701a25f312c,0x1d0019c5f302b,0x1cd019a5e302b,0x1c701965e302a,0x1be01905d3029,0x1b5018a5c3028,0x1ac01845b3027,0x1a601805b3026,0x1a3017d5a3026,0x19d01795a3025,0x1930171592f24,0x1940172593024,0x18e016e593023,0x18a016a582f23,0x1840166582f22,0x1810163572f22,0x17b015f572f21,0x1720157562f20,0x168014f552f1f,0x15f0148542f1e,0x1550140532f1d,0x14f013b532f1c,0x1460133522f1b,0x1450132522e1b,0x140012f522f1a,0x13c012b512f1a]
  | 33 => #[0x1310121502e19,0x12b011c502e18,0x12101144f2e17,0x11c010f4f2e16,0x117010a4e2e16,0x11101064e2e15,0x10c01014d2e15,0x10700fc4d2e14,0xfc00f24c2e13,0xf100e84b2e12,0xeb00e44b2e11,0xe500dd4a2d11,0xe000d94a2e10,0xda00d44a2e0f,0xd400ce492d0f,0xce00c9492d0e,0xc800c2482d0e,0xc200bd482d0d,0xb500b1472d0c,0xb000ac472d0b,0xa800a5462d0b,0xa300a0462d0a,0x950092452d09,0x8f008d452d08,0x80007e442d07,0x7a0079442d06,0x6f006e432c06,0x6a0069432c05,0x5c005b422c05,0x570056422c04,0x510051422c03,0x3f003f412c03,0x390039412c02,0xf000f402c01,0x402c00,0x3f2c00,0x3e2c01,0x3e2c02,0x3d2c03,0x3d2b03,0x3d2b04,0x3c2b05,0x3c2b06,0x3b2b07,0x3a2b08,0x3a2b09,0x392b0a,0x392b0b,0x392a0b,0x392b0c,0x382b0d,0x382a0d,0x382a0e,0x372a0f,0x372a10,0x362a11,0x362a12,0x24001d362a13,0x400037362a14,0x3f0036352a15,0x510047352916,0x620057352917,0x630057342918,0x720065342919]
  | 34 => #[0x80007134291a,0x8d007d34291b,0x99008834291c,0x9b008933291d,0x99008733281d,0xa6009333291e,0xb1009d33291f,0xaf009b33281f,0xba00a4332820,0xc400ad332821,0xce00b5332822,0xd800be332823,0xe200c6332824,0xeb00cd332825,0xf400d5332826,0xf300d3332726,0xfc00da332727,0x10500e1332728,0x10d00e8332729,0x11600ee33272a,0x12400fa34272b,0x12c010034272c,0x133010334262d,0x13b010934262e,0x140010d35262e,0x148011335262f,0x1500118352630,0x15c0122362631,0x1640127362632,0x1620123362532,0x16c012c362633,0x170012f372633,0x16e012c372533,0x1750130372534,0x1810138382535,0x188013d382536,0x18c0140392536,0x18a013c392436,0x1940144392537,0x19701473a2537,0x19c01473a2438,0x1a0014a3b2438,0x1a7014d3b2439,0x1ab01503c2439,0x1b201533c243a,0x1b601563d243a,0x1bd01593d243b,0x1c0015b3e243b,0x1be01573e233b,0x1c101593f233b,0x1c8015c3f233c,0x1cb015e40233c,0x1d2016040233d,0x1d5016241233d,0x1d8016442233d,0x1d5015f42223d,0x1df016343223e,0x1e1016444223e,0x1e4016645223e,0x1ed016946223f,0x1ed016447213f,0x1f0016648213f,0x1f3016749213f,0x1f501684a213f]
  | 35 => #[0x1f801694b213f,0x1f501634b203f,0x1f801644c203f,0x1fa01654d203f,0x1fd01664e203f,0x1f701654e203e,0x1fa01664f203e,0x1f7015f4f1f3e,0x1f90160501f3e,0x1fc0161511f3e,0x1f60160511f3d,0x1f90161521f3d,0x1f30160521f3c,0x1f00159521e3c,0x1f3015a531e3c,0x1ed0159531e3b,0x1f0015a541e3b,0x1ea0159541e3a,0x1ed015a551e3a,0x1e40152551d39,0x1df0152551d38,0x1e10152561d38,0x1dc0152561d37,0x1d60151561d36,0x1d1014a571c35,0x1cc014a571c34,0x1c60149571c33,0x1c10148571c32,0x1bb0148571c31,0x1b90140571b31,0x1b40140571b30,0x1af013f571b2f,0x1a9013f571b2e,0x1a4013e571b2d,0x19f013d571b2c,0x199013d571b2b,0x1970136571a2b,0x18f0134561a2a,0x18a0133561a29,0x1850132561a28,0x1800131561a27,0x17e012b561927,0x177012e551a26,0x1700127551925,0x16b0126551924,0x1670124541924,0x1620123541923,0x15d0121541922,0x1580120541921,0x155011d531921,0x14e0117531820,0x149011653181f,0x140011152181e,0x13b010f52181d,0x132010a51181c,0x12d010851181b,0x124010250181a,0x11f0100501819,0x11e00fd501719,0x11500f74f1718,0x10b00f04e1717,0x10700ee4e1716,0x10200eb4e1715,0xf800e44d1714]
  | 36 => #[0xee00dc4c1713,0xe900d94c1712,0xe400d34b1712,0xde00cf4b1611,0xd300c64a1610,0xcf00c34a160f,0xc400ba49160e,0xbf00b649160d,0xb400ac48160c,0xb300ab48150c,0xaf00a948160b,0xa3009e47160a,0x9b009546150a,0x960092461509,0x92008e461508,0x890085451508,0x850082451507,0x760074441506,0x660064431505,0x620061431504,0x530052421404,0x4f004f421403,0x380038411402,0x380038411401,0x401400,0x3f1400,0x3e1401,0x3d1401,0x3d1402,0x3c1303,0x3b1304,0x3b1305,0x3a1305,0x3a1306,0x391307,0x391308,0x381308,0x381309,0x37130a,0x36120b,0x36120c,0x35120c,0x35120d,0x34120d,0x34120e,0x33120f,0x331210,0x321110,0x321211,0x311212,0x311112,0x301113,0x301114,0x2f1114,0x2f1115,0x2e1115,0x2e1116,0x2d1117,0x2c1018,0x2c1019,0x2b1019,0x2b101a,0x2a101b,0x2a101c]
  | 37 => #[0x29101c,0x29101d,0x28101e,0x27101f,0x270f1f,0x270f20,0x260f21,0x250f21,0x250f22,0x240f23,0x240f24,0x230e24,0x230f25,0x220e26,0x220e27,0x210e27,0x210e28,0x200e29,0x200e2a,0x1f0d2a,0x1f0d2b,0x1f0d2c,0x1e0d2c,0x1e0d2d,0x1d0d2e,0x1d0d2f,0x1d0d30,0x1d0c30,0x1c0c31,0x1c0c32,0x1b0c33,0x1b0b33,0x1b0b34,0x1b0b35,0x3a000d1b0b36,0x1300011a0b36,0x3e000f1a0b37,0x3c000d1a0a38,0x5400171a0a39,0x6700201a0a3a,0x5000131a093a,0x7700281a0a3b,0x63001b1a093b,0x7100221b093b,0x7f00291b093c,0x8c002f1b093d,0x7800231b083d,0x8400281c083d,0x90002d1c083e,0x9900321d083e,0x90002a1e073e,0x9a002e1e073f,0xa300331f073f,0x98002a20063f,0xa0002d21063f,0xa9003122063f,0xb1003423063f,0x9b002723053f,0xa3002a24053f,0xab002d25053f,0xa3002b25053e,0x93002026043e,0x9b002327043e,0xa3002528043e]
  | 38 => #[0x9c002428043d,0xa4002629043d,0xab00282a043d,0xa500272a043c,0x8800192a033c,0x91001b2b033c,0x99001e2c033c,0x93001c2c033b,0x9a001e2d033b,0x7f00122e023b,0x9c001f2e033a,0x8200132f023a,0x840014300239,0x870015310238,0x8a0016320237,0x560007320137,0x600008330137,0x5b0008330136,0x650009340136,0x600009340135,0x6a000a350135,0x65000a350134,0x350034,0x6e000b360134,0x6a000a360133,0x360033,0x370033,0x370032,0x380031,0x390031,0x390030,0x39002f,0x3a002f,0x3a002e,0x3b002d,0x3b002c,0x3c002c,0x3c002b,0x3d002a,0x3d0029,0x3e0029,0x3e0028,0x3e0027,0x3f0027,0x3f0026,0x400024,0x820061430116,0x7f0061430115,0x7d0061430114,0x7b0061430113,0x790061430112,0x760061430111,0x740061430110,0x66004f42010f,0x7a006143020f,0x6b004f42020e,0x68004f42020d,0x65004f42020c,0x61004f42020b,0x5e004f42020a,0x5e004f420309,0x5a004f420308,0x440038410207,0x460038410307]
  | 39 => #[0x420038410306,0x3f0038410305,0x3b0038410304,0x380038410303,0x180015400303,0x110010400302,0xa0009400401,0x400400,0x3f0400,0x3f0401,0x3e0402,0x3e0403,0x3d0404,0x3d0505,0x3d0506,0x3c0507,0x3c0508,0x3b0508,0x3b0509,0x3a050a,0x3a060a,0x3a060b,0x39060c,0x39060d,0x38060e,0x38060f,0x37060f,0x370610,0x370611,0x360611,0x360612,0x350712,0x350713,0x350714,0x340715,0x330716,0x330717,0x320717,0x320817,0x320818,0x310819,0x31081a,0x30081a,0x30081b,0x2f081c,0x2e081c,0x2e081d,0x2d081e,0x2d081f,0x2c091f,0x2c0920,0x2b0920,0x2b0921,0x2a0921,0x2a0922,0x2a0923,0x290923,0x290924,0x280a24,0x280a25,0x270925,0x270a26,0x260a26,0x260a27]
  | 40 => #[0x250a28,0x240a29,0x230a2a,0x230b2a,0x220b2b,0x210b2c,0x210b2d,0x200b2d,0x200b2e,0x1f0b2e,0x1f0b2f,0x1e0b2f,0x1d0c31,0x1b0c32,0x1a0c33,0x1a0d33,0x1a0d34,0x190d34,0x180d35,0x1e0004180d36,0x170d36,0x290007170d37,0x160d37,0x2b0008160e37,0x34000c150e38,0x3d000f140e39,0x440012130e3a,0x59001f130f3a,0x4c0016120e3b,0x660025110f3c,0x87003b11103d,0x7b003310103d,0x8c003d10103e,0x98004710113e,0xa7005110113f,0xb1005a10123f,0xbb006310133f,0xad005a10133e,0xb6006310143e,0xa8005910143d,0xb1006011143d,0xa3005711143c,0xac005e12143c,0xb4006612153c,0xa6005c12153b,0xaf006313153b,0xaa006114153a,0xa3005e141639,0xad0066151639,0xa5005e151539,0xa80063161638,0x990059161637,0xa30061171637,0xac0068181637,0x9e005e181636,0xa50065181736,0xae006d191736,0xa00063191735,0x9b00601a1734,0xa500681b1734,0x96005d1b1733,0xa000661c1733,0x91005b1c1732,0x8d00581d1731]
  | 41 => #[0x93005f1d1831,0x9d00671e1831,0x8f005c1e1830,0x8a00591f182f,0x95006320182f,0x86005720182e,0x91006021182e,0x81005421182d,0x8d005e22182d,0x7d005222182c,0x83005822192c,0x7f005623192b,0x7b005324192a,0x770051251929,0x73004f261928,0x750052271a27,0x630043271a26,0x6c004b281926,0x600041281a25,0x6e004f291a25,0x5c003f291a24,0x6b004d2a1a24,0x59003d2a1a23,0x69004c2b1a23,0x56003c2b1a22,0x3f00282b1a21,0x5900402c1b21,0x43002d2c1b20,0x56003f2d1b20,0x40002b2d1b1f,0x54003e2e1b1f,0x3e002a2e1b1e,0x3d002a2f1b1d,0x19000b2f1b1c,0x3c002a301b1c,0x3b002a311b1b,0x19000c311b1a,0x220014311c1a,0x230016321c19,0x321c18,0x331c17,0x28001c341c17,0x341c16,0x341c15,0x351c15,0x351c14,0x361c13,0x361c12,0x361d12,0x371d11,0x381d10,0x381d0f,0x391d0e,0x391d0d,0x3a1d0c,0x3a1d0b,0x3b1d0a,0x3b1e0a,0x3b1e09,0x3c1e08,0x3c1e07,0x3d1e06,0x3d1e05,0x3d1e04]
  | 42 => #[0x3e1e04,0x3e1e03,0x3e1e02,0x3e1f02,0x3f1f01,0x3f1f00,0x401f00,0xe000e401f01,0x190019401f02,0x230023401f03,0x440043411f04,0x440043412004,0x4b004a412005,0x520050412006,0x590057412007,0x60005d412008,0x670064412009,0x7a007642200a,0x80007c42200b,0x87008242200c,0x8e008942210d,0x95008f42210e,0x9c009542210f,0xa3009b422110,0xaa00a1422111,0xb100a7422112,0xb800ad422113,0xbf00b2422114,0xc600b9422215,0xcd00bf422216,0xd400c5422217,0xce00be412217,0xd500c4412218,0xdc00ca412219,0xe300d041221a,0xea00d541221b,0xf100db41221c,0xed00d740231c,0xf400dd40231d,0xfb00e240231e,0x10200e840231f,0x10900ed402320,0x10b00ed3f2321,0x11200f33f2322,0x11900f83f2323,0x11500f53e2423,0x11d00fb3e2424,0x12401003e2425,0x11f00fb3d2425,0x12601003d2426,0x12d01063d2427,0x13001063c2428,0x137010b3c2429,0x13201073b2429,0x13a010c3b242a,0x13c010f3b252a,0x14301143b252b,0x13d010d3a242b,0x14601153a252c,0x149011639252d,0x14c011738252e,0x154011c38252f,0x14f011837252f,0x1590120372630]
  | 43 => #[0x1600125372631,0x15a011e362531,0x1600123352632,0x1670128352633,0x1630124342633,0x16b0129342634,0x1670126332634,0x16a0127322635,0x172012c322636,0x170012c312736,0x174012d302737,0x170012a2f2737,0x178012f2f2738,0x174012c2e2738,0x17c01312e2739,0x178012d2d2739,0x18101322d273a,0x17f01332c283a,0x18301342b283b,0x17f01312a283b,0x18801362a283c,0x184013329283c,0x180012f28283c,0x187013527293d,0x184013127283d,0x183013226293d,0x187013425293e,0x183013024293e,0x17f012d23293e,0x188013323293f,0x184012f22293f,0x1870133222a3f,0x1830130212a3f,0x17e012c202a3f,0x17a01291f2a3f,0x17601251e2a3f,0x17901291e2b3f,0x17501251d2b3f,0x17001211c2b3f,0x167011b1c2b3e,0x16201171b2b3e,0x165011b1b2c3e,0x16001171a2c3e,0x15601101a2c3d,0x152010b192c3d,0x1470104192c3c,0x13d00fc192c3b,0x1400100192d3b,0x13500f8192d3a,0x12a00f0192d39,0x11f00e7192d38,0x11400de192d37,0x11700e2192e37,0x10800d5192d36,0x10b00d8192e36,0x10500d41a2e35,0xf900cb1a2e34,0xed00c11a2e33,0xf400c71b2e33,0xe700bd1b2e32,0xdb00b21b2e31,0xdd00b51b2f31,0xe400bc1c2f31,0xd500ae1c2e30]
  | 44 => #[0xd700b11c2f30,0xca00a51c2f2f,0xc400a11d2f2e,0xb600941d2f2d,0xb000901e2f2c,0xaa008b1f2f2b,0x9a007d1f2f2a,0x8c00711f3029,0x96007b203029,0x820068202f28,0x85006b203028,0x7e0066213027,0x770060223026,0x71005b233025,0x5a0046233024,0x6a0055243024,0x52003f243023,0x4a0038253022,0x230015253021,0x450035263121,0x3d002d273120,0x27301f,0x8000527311f,0x5000328311e,0x1000129311d,0x29311c,0x2a311c,0x2a311b,0x2b311a,0x2b3119,0x2c3119,0x2c3118,0x2d3117,0x2e3116,0x2e3115,0x2f3215,0x2f3214,0x303214,0x303213,0x313212,0x323211,0x323210,0x333210,0x33320f,0x34320e,0x34320d,0x35320d,0x35320c,0x36320c,0x36320b,0x37330a,0x383309,0x383308,0x393308,0x393307,0x3a3306,0x3a3305,0x3b3305,0x3b3304,0x3c3303,0x3d3302,0x3d3301,0x3e3301,0x3f3300]
  | 45 => #[0x403300,0x380038413301,0x380038413401,0x3a003a413402,0x520051423403,0x570057423404,0x650065433404,0x6a006a433405,0x7b007a443406,0x810080443407,0x90008e453408,0x990097463408,0x9f009c463409,0xa400a246340a,0xac00a947340a,0xb200ae47340b,0xbe00bb48340c,0xcb00c749350d,0xd100cc49350e,0xd600d149340f,0xdd00d74a350f,0xe300dc4a3510,0xee00e74b3511,0xf400ec4b3512,0xf900f24c3512,0xff00f74c3513,0x10500fc4c3514,0x10a01014d3514,0x11001064d3515,0x11b010f4e3516,0x12101144e3517,0x12701194e3518,0x12b011e4f3518,0x13101234f3519,0x13c012d50361a,0x142013250361b,0x141013150351b,0x148013750361c,0x152013f51361d,0x158014451361e,0x162014d52361f,0x1680152523620,0x16f0156523621,0x172015a533621,0x178015f533622,0x17f0163533623,0x188016b543624,0x18f0170543625,0x1950175543626,0x19f017c553627,0x19c017b543727,0x1a60182553728,0x1ac0187553729,0x1b3018b55372a,0x1b9019055372b,0x1c0019455372c,0x1c9019b56372d,0x1c6019855372d,0x1d0019f56372e,0x1d601a356372f,0x1d401a155372f,0x1dd01a8563730,0x1e401ac563731,0x1e101a9553731]
  | 46 => #[0x1ef01b4553833,0x1f601b8553834,0x1fd01bc553835,0x20401c0553836,0x20801c1543837,0x20f01c5543838,0x20c01c3533838,0x21301c7533839,0x21a01cb53383a,0x21801c852383a,0x22001cf52393b,0x21e01cd51393b,0x22501d151393c,0x22201cf50393c,0x22901d250393d,0x22701d14f393d,0x22401cf4e393d,0x22b01d24e393e,0x22901d04d393e,0x22601ce4c393e,0x22e01d24c393f,0x22b01d04b393f,0x22d01d34b3a3f,0x22a01d14a3a3f,0x22901ce4a393f,0x22801cf493a3f,0x22501cd483a3f,0x22301cb473a3f,0x22001c9463a3f,0x21e01c7453a3f,0x21b01c5443a3f,0x21901c3433a3f,0x21101bf433a3e,0x20e01bd423a3e,0x20c01ba413a3e,0x20901b8403a3e,0x20101b4403a3d,0x1fe01b13f3a3d,0x20001b43f3b3d,0x1fb01af3e3a3d,0x1fd01b13e3b3d,0x1f201aa3d3b3c,0x1ef01a73c3b3c,0x1e701a23c3b3b,0x1e3019f3b3b3b,0x1d801973a3b3a,0x1cd018e393b39,0x1c10186383b38,0x1b5017d373b37,0x1ad0177373b36,0x1a90174363b36,0x1a1016d363b35,0x19d016a353b35,0x19f016c353c35,0x1960166353c34,0x1950164353b34,0x18e015f353c33,0x18a015c343c33,0x1810155343c32,0x179014f343c31,0x16c0144333c30,0x163013d333c2f,0x15a0136333c2e,0x1560132323c2e]
  | 47 => #[0x14d012a323c2d,0x1440123323c2c,0x13a011b323c2b,0x1310114323c2a,0x128010c323c29,0x11900ff313c28,0x11f0104323c28,0x11500fc323c27,0x10c00f3323c26,0x10600ee313c26,0x10200eb323c25,0xf800e2323c24,0xf200dc313c24,0xee00d9323c23,0xe300d0323c22,0xd900c7323c21,0xce00bd323c20,0xc300b3323c1f,0xc400b5323d1f,0xb900aa323d1e,0xac009e323c1d,0xa10094323d1c,0xaa009d333d1c,0x9c0090333c1b,0x900085333d1a,0x820078333d19,0x73006a333d18,0x710068343d17,0x600058343d16,0x4d0045343d15,0x5e0056353d15,0x4b0044353d14,0x31002b353d13,0x31002b363d12,0x1d0015363d11,0x170010363d10,0x11000c373d0f,0x90007373d0e,0x20001373d0d,0x20001383d0d,0x383d0c,0x393d0b,0x393d0a,0x3a3d09,0x3a3d08,0x3b3d07,0x3b3d06,0x3b3d05,0x3c3d05,0x3c3d04,0x3d3d03,0x3e3d02,0x3e3d01,0x3e3d00,0x3f3d00,0x403d00,0x100010403d01,0x3a003a413d02,0x410040413d03,0x520052423d03,0x580058423d04,0x6b006b433d05,0x710070433d06,0x7c007b443d06]
  | 48 => #[0x820081443d07,0x920090453d08,0x980096453d09,0xa0009e463d09,0xa600a4463d0a,0xb400b1473d0b,0xba00b7473d0c,0xc700c3483e0d,0xcd00c9483e0e,0xd300cf493d0e,0xd900d4493d0f,0xdf00db4a3e0f,0xe600e04a3e10,0xf100eb4b3d11,0xfd00f64c3e12,0x10300fb4c3e13,0x10701004d3d13,0x10e01064d3e14,0x11901104e3e15,0x12301194f3e16,0x12e0123503e17,0x1340128503e18,0x13a012e503e19,0x13e0132513e19,0x1440137513e1a,0x148013b523e1a,0x14f0140523e1b,0x1530144533e1b,0x1590149533e1c,0x1630152543e1d,0x1690157543e1e,0x16c015a553e1e,0x173015f553e1f,0x1760163563e1f,0x17c0168563e20,0x1860170573e21,0x1900178583e22,0x196017d583e23,0x1990180593e23,0x19f0185593e24,0x1a301885a3e24,0x1a9018c5a3e25,0x1b201945b3e26,0x1b801995b3e27,0x1bb019b5c3e27,0x1c201a05c3e28,0x1c501a35d3e28,0x1cb01a75d3e29,0x1d401ae5e3e2a,0x1dd01b55f3e2b,0x1e701bc603e2c,0x1ed01c0603e2d,0x1f601c7613e2e,0x1ff01ce623e2f,0x20501d2623e30,0x20801d4633e30,0x20f01d8633e31,0x21101da643e31,0x21701de643e32,0x22001e4653e33,0x22701e7653e34,0x23001ed663e35,0x23901f2673e36,0x23f01f6673e37]
  | 49 => #[0x24201f8683e37,0x24801fb683e38,0x24f01fe683e39,0x2510200693e39,0x2570203693e3a,0x26002086a3e3b,0x267020b6a3e3c,0x26d020d6a3e3d,0x27402106a3e3e,0x27b02136a3e3f,0x2780211693e3f,0x277020e693d3f,0x275020d683d3f,0x2760210683e3f,0x273020b673d3f,0x270020a663d3f,0x26a0207663d3e,0x2680206653d3e,0x2650204643d3e,0x25c01ff633d3d,0x25a01fe623d3d,0x25301fb623d3c,0x25101f9613d3c,0x24f01f7603d3c,0x24801f4603d3b,0x24601f25f3d3b,0x23c01ed5e3d3a,0x23a01eb5d3d3a,0x23301e85d3d39,0x23101e65c3d39,0x22a01e25c3d38,0x22801e05b3d38,0x21e01da5a3d37,0x21501d4593d36,0x20b01ce583d35,0x20901cb573d35,0x20201c7573d34,0x1ff01c5563d34,0x1f801c0563d33,0x1f601be553d33,0x1ef01ba553d32,0x1ec01b7543d32,0x1e501b3543d31,0x1db01ab533d30,0x1d801a9523d30,0x1d101a4523d2f,0x1c8019d513d2e,0x1be0195503d2d,0x18301654b3c27,0x16a01514a3c24,0x166014d493c24,0x15f0148493c23,0x1580142493c22,0x154013e483c22,0x14d0138483c21,0x142012e473c20,0x13b0128473c1f,0x12f011e463c1e,0x1280118463c1d,0x11c010d453c1c,0x1150107453c1b,0x10900fc443c1a,0x10100f5443c19,0xfa00ef443c18]
  | 50 => #[0xf500ea433c18,0xed00e3433c17,0xe600dc433c16,0xde00d5433c15,0xd000c8423c14,0x3f3b03,0x3f3b02,0x3f3b01,0x403900,0xf000f403901,0x1c001c403902,0x270027403903,0x320031403904,0x3c003c403905,0x460045403906,0x50004f403907,0x5a0058403908,0x630061403909,0x6c006a40390a,0x80007d41390b,0x88008541390c,0x90008c41390d,0x98009441390e,0xa800a342390f,0xb000aa423910,0xb700b1423811,0xbf00b8423812,0xcd00c5433813,0xd400cc433814,0xdc00d3433815,0xe900df443816,0xf000e5443817,0xf800ec443818,0xfd00f1453818,0x10400f7453819,0x10b00fd45381a,0x117010846381b,0x11e010e46381c,0x12a011947381d,0x131011f47381e,0x135012348381e,0x13c012848381f,0x143012e483820,0x1460131493720,0x14e0138493821,0x15801404a3722,0x15f01454a3723,0x169014e4b3724,0x17401574c3725,0x17b015c4c3726,0x18501654d3727,0x18f016d4e3728,0x19601724e3729,0x19901754f3729,0x1a0017a4f372a,0x1aa018150372b,0x1b0018650372c,0x1b4018951372c,0x1ba018d51372d,0x1bc018e52362d,0x1c3019352362e,0x1c6019553362e,0x1cc019a53362f,0x1cf019c54362f]
  | 51 => #[0x1d601a0543630,0x1d901a3553630,0x1e001a7553631,0x1e901ad563632,0x1ec01b0573632,0x1f201b4573633,0x1fc01ba583634,0x1fe01bc593634,0x20501bf593635,0x20601bf5a3535,0x20e01c55a3636,0x21101c75b3636,0x20f01c45b3536,0x21601c85b3537,0x21801ca5c3537,0x21f01cd5c3538,0x22101cf5d3538,0x22a01d35e3539,0x23301d85f353a,0x23601da60353a,0x23c01dc60353b,0x23f01de61353b,0x23d01da61343b,0x24701e262353c,0x24601de62343c,0x24801e063343c,0x24f01e263343d,0x25101e364343d,0x25301e565343d,0x25901e765343e,0x25c01e866343e,0x25e01e967343e,0x25c01e567333e,0x26201e767333f,0x26501e868333f,0x26701e969333f,0x26901ea6a333f,0x26701e56a323f,0x26901e66b323f,0x26301e56b323e,0x25d01e46b323d,0x25b01df6b313d,0x25301dd6a313c,0x25501de6b313c,0x24d01db6a313b,0x24701da6a313a,0x24501d869313a,0x23f01d7693139,0x23d01d2693039,0x23501cf683038,0x22f01ce683037,0x22c01cc673037,0x22601ca673036,0x22001c8673035,0x21e01c6663035,0x21801c4663034,0x21401bf652f34,0x20f01c0653033,0x20501b9642f32,0x20001b6642f31,0x1fd01b4632f31,0x1f701b2632f30,0x1f401b0622f30,0x1ee01ad622f2f]
  | 52 => #[0x1e601a8612f2e,0x1dd01a3602f2d,0x1dc01a0602e2d,0x1d7019f602f2c,0x1d4019d5f2f2c,0x1cd01985f2e2b,0x1ca01955e2e2b,0x1c501925e2e2a,0x1bc018c5d2e29,0x1b301865c2e28,0x1aa01805b2e27,0x1a4017c5b2e26,0x1a101795a2e26,0x19b01765a2e25,0x191016d592d24,0x192016f592e24,0x18c016b592e23,0x1880167582d23,0x1820163582d22,0x17f0160572d22,0x179015c572d21,0x1700154562d20,0x167014d552d1f,0x15d0145542d1e,0x154013d532d1d,0x14e0139532d1c,0x1440131522d1b,0x1440130522c1b,0x13e012c522c1a,0x13a0128512c1a,0x130011f502c19,0x12a011b502c18,0x12001124f2c17,0x11a010d4f2c16,0x11601094e2c16,0x11001044e2c15,0x10b00ff4d2c15,0x10600fb4d2c14,0xfb00f14c2c13,0xf000e74b2c12,0xea00e24b2c11,0xe400dc4a2b11,0xdf00d74a2b10,0xd900d34a2b0f,0xd300cd492b0f,0xcd00c8492b0e,0xc700c1482b0e,0xc100bc482b0d,0xb500b1472b0c,0xaf00ac472b0b,0xa800a4462b0b,0xa2009f462b0a,0x940092452b09,0x940091452a09,0x8f008c452b08,0x7f007e442b07,0x7a0079442a06,0x6f006e432a06,0x690068432a05,0x5c005b422a05,0x560056422a04,0x510051422a03,0x3f003f412a03,0x390039412a02]
  | 53 => #[0xf000f402a01,0x402a00,0x3f2a00,0x3f2900,0x3e2901,0x3e2902,0x3d2903,0x3d2904,0x3c2905,0x3c2906,0x3b2907,0x3a2908,0x3a2808,0x3a2909,0x39290a,0x39280b,0x39280c,0x38280d,0x38280e,0x37280f,0x372810,0x362811,0x362812,0x1d0015362813,0x180010362713,0x390030362714,0x37002e352715,0x4d0042352716,0x5f0053352717,0x5f0052342718,0x6e0061342719,0x7c006d34271a,0x87007734261b,0x94008234261c,0x95008333261d,0xa1008d33261e,0xac009733261f,0xb700a0332620,0xc100a9332621,0xcb00b1332622,0xc900af332522,0xd500b9332623,0xdc00bf332524,0xe600c6332525,0xef00ce332526,0xf800d5332527,0x10100dc332528,0x10800e0332429,0x10a00e3332529,0x11200e933252a,0x11000e633242a,0x11e00f234242b,0x12600f834242c,0x12f00fd34242d,0x137010334242e,0x13c010735242e,0x144010d35242f,0x14c0112352430,0x149010f352330,0x1560118362331,0x15d011d362332,0x1650121362333,0x1690125372333,0x1710129372334]
  | 54 => #[0x17c0131382335,0x17a012d382235,0x1810131382236,0x1850134392236,0x18d0138392237,0x190013b3a2237,0x198013e3a2238,0x19b01413b2238,0x1a201443b2239,0x1a301423c2139,0x1aa01453c213a,0x1ae01483d213a,0x1b5014a3d213b,0x1b8014d3e213b,0x1bc014f3f213b,0x1c301513f213c,0x1c3014e40203c,0x1ca015040203d,0x1cd015241203d,0x1d0015442203d,0x1d9015743203e,0x1d90152441f3e,0x1dc0154451f3e,0x1e50157461f3f,0x1e80158471f3f,0x1ea0159481f3f,0x1e70152481e3f,0x1ea0153491e3f,0x1ed01544a1e3f,0x1ef01554b1e3f,0x1f201564c1e3f,0x1f201504d1d3f,0x1f401504e1d3f,0x1ee01504e1d3e,0x1f101504f1d3e,0x1f40151501d3e,0x1f10149501c3e,0x1f3014a511c3e,0x1ed014a511c3d,0x1f0014a521c3d,0x1ea014a521c3c,0x1ed014a531c3c,0x1e50142531b3b,0x1e70142541b3b,0x1e20142541b3a,0x1e40142551b3a,0x1df0142551b39,0x1d90142551b38,0x1d9013a561a38,0x1d4013a561a37,0x1cf0139561a36,0x1c90131571935,0x1cc013a571a35,0x1c40131571934,0x1bf0130571933,0x1ba0130571932,0x1b50130571931,0x1b20127571831,0x1ad0127571830,0x1a8012757182f,0x1a3012757182e,0x19e012757182d,0x198012657182c,0x193012657182b]
  | 55 => #[0x191011d57172b,0x189011d56172a,0x184011c561729,0x17f011c561728,0x17a011c561727,0x172011a551726,0x16d011a551725,0x16b0112551625,0x1660111551624,0x1620110541624,0x15d0110541623,0x159010f541622,0x154010f541621,0x150010d531621,0x14a0105531520,0x14b010c531620,0x146010b53161f,0x13c010252151e,0x137010152151d,0x12e00fd51151c,0x12a00fc51151b,0x12100f850151a,0x11c00f6501519,0x11b00f2501419,0x11100ed4f1418,0x10800e74e1417,0x10300e54e1416,0xff00e34e1415,0xf500dd4d1414,0xeb00d64c1413,0xe700d34c1412,0xe100ce4b1412,0xdc00ca4b1311,0xd100c14a1310,0xcd00bf4a130f,0xc200b649130e,0xbe00b349130d,0xb200a948130c,0xae00a648130b,0xa2009c47130a,0x9a009446130a,0x950090461209,0x91008d461208,0x880084451208,0x840080451207,0x750073441206,0x650064431205,0x610061431204,0x530052421104,0x4f004f421203,0x380038411202,0x380038411101,0x401100,0x3f1100,0x3e1101,0x3d1101,0x3d1102,0x3c1003,0x3b1004,0x3b1005,0x3a1005,0x3a1006,0x391007,0x391008]
  | 56 => #[0x381008,0x381009,0x37100a,0x360f0b,0x360f0c,0x350f0c,0x350f0d,0x340f0d,0x340f0e,0x330f0f,0x330f10,0x320e10,0x320f11,0x310f12,0x310e12,0x300e13,0x300e14,0x2f0e14,0x2f0e15,0x2e0e15,0x2e0e16,0x2d0e17,0x2c0d18,0x2c0d19,0x2b0d19,0x2b0d1a,0x2a0d1b,0x2a0d1c,0x290d1c,0x290d1d,0x280d1e,0x270d1f,0x270c1f,0x270c20,0x260c21,0x250c21,0x250c22,0x240c23,0x240c24,0x230b24,0x230b25,0x220b26,0x220b27,0x210b27,0x210b28,0x200b29,0x200b2a,0x1f0a2a,0x1f0a2b,0x1f0a2c,0x1e0a2c,0x1e0a2d,0x1d0a2e,0x1d092e,0x1d0a2f,0x1d0930,0x1c0931,0x1c0932,0x1b0933,0x1b0833,0x1b0834,0x1b0835,0x1b0836,0x1a0836]
  | 57 => #[0x1a0837,0x1a0738,0x1a0739,0x1a073a,0x1a063a,0x1a063b,0x1b063b,0x1300001b063c,0x3900071b063d,0x1b053d,0x1c053d,0x3200051c053e,0x1d043e,0x1a00011e043e,0x3800051e043f,0x4c000a1f043f,0x20033f,0x31000321033f,0x46000722033f,0x22023f,0x56000b23033f,0x23023f,0x24023f,0x2e000225023f,0x15000025023e,0x26013e,0x27013e,0x28013e,0x28013d,0x29003d,0x29013d,0x2a013d,0x2a003c,0x2b003c,0x2c003c,0x2c003b,0x2d003b,0x2e003b,0x2e003a,0x2f003a,0x300039,0x310038,0x320037,0x330037,0x330036,0x340036,0x340035,0x350035,0x360034,0x89000e400123,0xa4001d400223,0xa1001d400222,0x9d001d400221,0xa40038410221,0xa10038410220,0x9e003841021f,0x9a003841021e,0xae004f42031e,0xaa004f42031d,0x9b004f42021c,0xa6004f42031c,0xa3004f42031b,0x9f004f42031a,0x9b004f420319]
  | 58 => #[0x97004f420318,0x93004f420317,0xa20061430417,0x9e0061430416,0x9a0061430415,0x960061430414,0x920061430413,0x8e0061430412,0x8a0061430411,0x860061430410,0x78004f42040f,0x85006143050f,0x77004f42050e,0x72004f42050d,0x6e004f42050c,0x6a004f42050b,0x65004f42050a,0x67005342060a,0x630052420609,0x5e0051420608,0x4b0043410607,0x460040410606,0x41003d410605,0x3d003a410604,0x390038410603,0x1b0019400603,0x130012400602,0xb000b400701,0x400700,0x3f0700,0x3f0701,0x3e0702,0x3e0802,0x3e0803,0x3d0804,0x3d0805,0x3d0806,0x3c0807,0x3c0808,0x3b0808,0x3b0809,0x3a080a,0x3a090a,0x3a090b,0x39090c,0x39090d,0x38090e,0x38090f,0x37090f,0x370910,0x370a11,0x360a11,0x360912,0x350a12,0x350a13,0x350a14,0x340a15,0x330a16,0x330a17,0x320a17,0x320b17,0x320b18,0x310b19,0x310b1a]
  | 59 => #[0x300b1a,0x300b1b,0x2f0b1c,0x2e0b1c,0x2e0b1d,0x2d0b1e,0x2d0b1f,0x2c0c1f,0x2c0c20,0x2b0c20,0x2b0c21,0x2a0c21,0x2a0c22,0x2a0c23,0x290c23,0x290d24,0x280d24,0x280d25,0x270d25,0x270d26,0x260d26,0x260d27,0x250d28,0x240d29,0x230d2a,0x230e2a,0x220e2b,0x210e2c,0x210e2d,0x200e2d,0x200e2e,0x1f0e2e,0x28000a1f0f2f,0x1e0f2f,0x1e0e2f,0x1800031b0f32,0x2400071a0f33,0x3e00141a1033,0x5800241a1034,0x450017191034,0x4b001b181035,0x52001e171036,0x67002c161137,0x6c002f151138,0x720032141139,0x78003513113a,0x84003f13123a,0x94004a13123b,0x7d003812113b,0x89004212123b,0x99004c12123c,0x8f004411123c,0xa8005811133d,0x9e005110133d,0xc4006c10143f,0xcc007410153f,0xd3007c10163f,0xc6007310163e,0xce007b10173e,0xc0007210173d,0xc8007811173d,0xbb006f11173c,0xc3007512173c,0xca007d12183c]
  | 60 => #[0xbd007312183b,0xc5007a13183b,0xc0007714183a,0xb2006d141839,0xba0074151839,0xc1007b151939,0xbc0078161938,0xae006e161937,0xb70076171937,0xbf007d181937,0xb20073181936,0xc00080191a36,0xb20076191a35,0xad0070191935,0xad00731a1a34,0xb6007b1b1a34,0xa800711b1a33,0xb100781c1a33,0xa4006e1c1a32,0x9f006b1d1a31,0xa400711d1b31,0xad00791e1b31,0x9f006e1e1b30,0x9b006b1f1b2f,0xa40074201b2f,0x960068201b2e,0xa00071211b2e,0x920066211b2d,0x9c006f221b2d,0x8d0063221b2c,0x920068221c2c,0x8e0066231c2b,0x8a0063241c2a,0x860061251c29,0x82005e261c28,0x7e005c271c27,0x6e004e271c26,0x7b005a281c26,0x6e0051281d25,0x7b005d291d25,0x6b004e291d24,0x78005b2a1d24,0x67004c2a1d23,0x7500592b1d23,0x64004b2b1d22,0x5100392b1d21,0x6100492c1d21,0x4e00372c1d20,0x5f00482d1d20,0x4b00362d1d1f,0x60004b2e1e1f,0x4d00392e1e1e,0x4b00382f1e1d,0x3100212f1e1c,0x4a0038301e1c,0x490038311e1b,0x2f0020311e1a,0x2f0021321e19,0x321e18,0x331e17,0x331f17,0x360029341f17,0xd0005341f16,0x341f15]
  | 61 => #[0x15000c351f15,0x351f14,0x361f13,0x361f12,0x371f11,0x381f10,0x38200f,0x39200e,0x39200d,0x3a200c,0x3a200b,0x3b200a,0x3b2009,0x3c2008,0x3c2107,0x3d2106,0x3d2105,0x3d2104,0x3e2104,0x3e2103,0x3e2102,0x3f2101,0x3f2100,0x3f2200,0x402200,0xe000e402201,0x1a0019402202,0x240024402203,0x450044412204,0x4b004a412205,0x520051412206,0x590057412207,0x5a0058412307,0x61005f412308,0x680066412309,0x7b007742230a,0x82007e42230b,0x89008442230c,0x8f008a42230d,0x96009042230e,0x9d009642230f,0x9e009742240f,0xa5009d422410,0xac00a3422411,0xb300aa422412,0xba00b0422413,0xc100b6422414,0xc800bb422415,0xcf00c1422416,0xd600c7422417,0xd000c1412417,0xd800c8412518,0xdf00ce412519,0xde00cd412419,0xe600d441251a,0xed00da41251b,0xf500e041251c,0xef00da40251c,0xf600e040251d,0xfe00e640251e,0x10500eb40251f,0x10600ed40261f,0x10d00f3402620,0x10e00f13f2521]
  | 62 => #[0x10f00f33f2621,0x11600f93f2622,0x11d00fe3f2623,0x11800f93e2623,0x12000ff3e2624,0x12701043e2625,0x12200ff3d2625,0x12901053d2626,0x131010a3d2627,0x135010e3c2728,0x13c01133c2729,0x137010f3b2729,0x13f01143b272a,0x14701193b272b,0x14201153a272b,0x14a011a3a272c,0x14d011c39272d,0x152012038282e,0x159012538282f,0x164012c372831,0x1640129352832,0x16c012e352833,0x167012b342833,0x169012e342933,0x1710133342934,0x16b012c332834,0x16d012f332934,0x1710131322935,0x1790136322936,0x1750133312936,0x1790134302937,0x17501312f2937,0x17d01362f2938,0x17901332e2938,0x184013b2e2a39,0x17f01382d2a39,0x188013d2d2a3a,0x184013a2c2a3a,0x188013c2b2a3b,0x18401382a2a3b,0x18d013e2a2a3c,0x189013a292a3c,0x18b013e292b3c,0x1850137282a3c,0x187013a282b3c,0x18c013d272b3d,0x1880139262b3d,0x18d013b252b3e,0x1890138242b3e,0x1870138232c3e,0x190013e232c3f,0x18c013b222c3f,0x1880137212c3f,0x1840134202c3f,0x18001301f2c3f,0x17e01301e2d3f,0x17a012d1d2d3f,0x17601291c2d3f,0x16c01221c2d3e,0x168011e1b2d3e,0x16a01221b2e3e,0x166011e1a2e3e,0x15c01171a2e3d,0x1570113192e3d]
  | 63 => #[0x14d010b192e3c,0x150010e192f3c,0x1450107192f3b,0x1420103192e3b,0x13a00ff192f3a,0x13000f6192f39,0x12500ee192f38,0x11900e5192f37,0x11c00e8193037,0x10e00dc192f36,0x11000df193036,0x10b00db1a3035,0xff00d11a3034,0xf300c71a3033,0xf900cd1b3033,0xed00c31b3032,0xe000b81b3031,0xe300bb1b3131,0xe900c21c3131,0xda00b41c3030,0xdd00b71c3130,0xcf00ab1c312f,0xc900a71d312e,0xbb009a1d312d,0xb500961e312c,0xaf00911f312b,0xa000831f312a,0x8f00741f3129,0x99007e203129,0x88006f203128,0x8b0072203228,0x84006c213227,0x7d0067223226,0x770061233225,0x61004d233224,0x70005b243224,0x5a0047243223,0x520040253222,0x310021253221,0x490039263221,0x410031273220,0x10000b27321f,0x19001027331f,0x15000e28331e,0x11000b29331d,0xe000929331c,0xe00092a331c,0xa00062a331b,0x600032b331a,0x100012b3319,0x100012c3319,0x2c3318,0x2d3317,0x2e3316,0x2e3315,0x2f3315,0x2f3314,0x303314,0x303313,0x313412,0x323411,0x323410,0x333410,0x33340f]
  | 64 => #[0x34340e,0x34340d,0x35340d,0x35340c,0x36340c,0x36340b,0x37340a,0x383409,0x383408,0x393408,0x393507,0x3a3506,0x3a3405,0x3b3505,0x3b3504,0x3c3503,0x3d3502,0x3d3501,0x3e3501,0x3f3500,0x403500,0x380038413501,0x3a003a413502,0x520051423503,0x570057423504,0x650065433504,0x6b006a433605,0x7c007b443606,0x7b007a443506,0x810080443607,0x91008f453608,0x990098463608,0x9f009d463609,0xa500a246360a,0xac00aa47360a,0xb200af47360b,0xbf00bb48360c,0xcb00c749360d,0xd100cc49360e,0xd700d249360f,0xdd00d84a360f,0xe300dd4a3610,0xee00e84b3611,0xf400ed4b3612,0xfa00f24c3612,0xff00f74c3613,0x10500fc4c3614,0x10b01024d3714,0x11101074d3715,0x11c01114e3716,0x12201164e3717,0x128011b4e3718,0x12c011f4f3718,0x13201244f3719,0x13c012e50371a,0x143013350371b,0x149013850371c,0x153014051371d,0x159014551371e,0x163014e52371f,0x1690153523720,0x16f0158523721,0x174015c533821,0x17a0161533822]
  | 65 => #[0x1800165533723,0x1800166533823,0x18a016e543824,0x1900173543825,0x1970177543826,0x1a0017f553827,0x19d017c543827,0x1a70184553828,0x1ad0188553829,0x1b4018d55382a,0x1ba019155382b,0x1c1019655382c,0x1ca019d56382d,0x1c7019a55382d,0x1d101a156382e,0x1d801a556382f,0x1d601a555392f,0x1df01ac563930,0x1e601b0563931,0x1e301ad553931,0x1ed01b4563932,0x1f101b6553933,0x1f701ba553934,0x1fe01be553935,0x20501c2553936,0x20901c4543937,0x21001c8543938,0x20e01c6533938,0x21601cc533a39,0x21501c9533939,0x21d01d0533a3a,0x21b01ce523a3a,0x22201d2523a3b,0x21f01d0513a3b,0x22601d3513a3c,0x22401d1503a3c,0x22b01d5503a3d,0x22801d34f3a3d,0x22601d14e3a3d,0x22d01d54e3a3e,0x22b01d34d3a3e,0x22801d14c3a3e,0x22f01d54c3a3f,0x22f01d64b3b3f,0x22c01d44a3b3f,0x22a01d2493b3f,0x22701d0483b3f,0x22501ce473b3f,0x22201cc463b3f,0x21f01ca453b3f,0x21d01c8443b3f,0x21a01c6433b3f,0x21301c2433b3e,0x21001bf423b3e,0x20d01bd413b3e,0x20b01bb403b3e,0x20301b6403b3d,0x20101b63f3c3d,0x1fe01b43e3c3d,0x1f301ac3d3c3c,0x1f001a93c3c3c,0x1e801a43c3c3b,0x1e501a13b3c3b,0x1da01993a3c3a]
  | 66 => #[0x1ce0191393c39,0x1c20188383c38,0x1b7017f373c37,0x1ae0179373c36,0x1ab0176363c36,0x1a20170363c35,0x16d0146333d30,0x164013f333d2f,0x1570133323d2e,0x14e012c323d2d,0x1450125323d2c,0x13c011d323d2b,0x1330115323d2a,0x129010d323d29,0x11a0100313d28,0x1200105323d28,0x11600fd323d27,0x10d00f5323d26,0x10700ef313d26,0x10300ec323d25,0xf900e4323d24,0xf300de313d24,0xef00db323d23,0xe500d2323d22,0xda00c8323d21,0xcf00bf323d20,0xad009f323d1d,0x9d0091333d1b,0x3b3e07,0x3c3e05,0x3c3e04,0x3e3e02,0x3e3e01,0x3f3e00,0x403e00,0x100010403e01,0x3a003a413e02,0x410040413e03,0x520052423e03,0x580058423e04,0x6b006b433e05,0x720071433e06,0x7d007c443e06,0x820081443e07,0x920090453e08,0x980096453e09,0xa0009e463e09,0xa600a4463e0a,0xb400b1473e0b,0xba00b7473e0c,0xd300cf493e0e,0xda00d5493e0f,0xf100eb4b3e11,0x10801004d3e13,0x25001fd693d39,0x2560200693d3a,0x25f02056a3d3b,0x26502086a3d3c,0x26c020a6a3d3d,0x273020d6a3d3e,0x279020f6a3d3f,0x17001554a3b25,0xe400db433a16,0xc700c0423a13]
  | 67 => #[0xb100ab413a11,0xa900a3413a10,0xa1009c413a0f,0x870083403a0d,0x7e007b403a0c,0x750073403a0b,0x3f3a04,0x3f3900,0x17201574d3824,0x178015c4d3825,0x17f01614d3826,0x18201644e3826,0x18d016c4f3827,0x19301714f3828,0x1f001b4583732,0x1f901bb593733,0x23101da603639,0x23a01de61363a,0x24301e362363b,0x24501e463363b,0x26201ee68353e,0x26901ef6c343e,0x26101e96c333d,0x25301e56b333b,0x1ee01b061312f,0x1e501ab60312e,0x1c401945d302a,0x1bb018e5c3029,0x19a0176593025,0x18b016b583023,0x1870167572f23,0x177015b562f21,0x16e0154552f20,0x165014c542f1f,0x15b0144532f1e,0x14b0137522f1c,0x12701184f2e18,0x10200f74c2e14,0xf700ed4b2e13,0xe600de4a2e11,0xd400ce492e0f,0xbb00b6472d0d,0x860084442d08,0x6f006e432d06,0x3b2b08,0x3a2b0a,0x392b0d,0x382a0f,0x372a11,0x280021372a12,0x410039372a13,0x53004a362a15,0x620057362916,0x700065362917,0x710064352918,0x7e0071352919,0x8b007c35291a,0x97008735291b,0xa2009135291c,0xa4009234291d,0xab009935281d,0xaf009c34291e,0xb900a534291f,0xb800a334281f]
  | 68 => #[0xc200ac342820,0xcc00b4342821,0xd600bc342822,0xdf00c4342823,0xe800cc342824,0xf200d3342825,0xfb00db342826,0xff00de352726,0x10800e5352727,0x11000ec352728,0x11900f2352729,0x12100f835272a,0x12900ff35272b,0x12e010336272b,0x136010936272c,0x13d010c36262d,0x144011236262e,0x149011637262e,0x151011b37262f,0x1650129382631,0x16c012e382632,0x16a012b382532,0x1780136392633,0x1760133392533,0x17d0137392534,0x181013b3a2534,0x189013f3a2535,0x19401463b2536,0x19601453c2436,0x19f014d3c2537,0x1a4014c3c2438,0x1a7014f3d2438,0x1af01523d2439,0x1b201553e2439,0x1bd015b3f243a,0x1c7016040243b,0x1c7015d41233b,0x1ce016041233c,0x1d1016242233c,0x1db016643233d,0x1dd016744233d,0x1e0016945233d,0x1de016445223d,0x1e7016746223e,0x1ea016947223e,0x1ec016a48223e,0x1f3016c48223f,0x1f6016d49223f,0x1fb016a4c213f,0x1fd016c4d213f,0x20001674f203f,0x202016850203f,0x205016951203f,0x1ff016851203e,0x1ff0162521f3e,0x2010162531f3e,0x1fb0162531f3d,0x1fe0162541f3d,0x1f80162541f3c,0x1f8015b551e3c,0x1f5015b561e3b,0x1ef015b561e3a,0x1f2015b571e3a,0x1ea0153571d39]
  | 69 => #[0x1e40153571d38,0x1e70154581d38,0x1e10153581d37,0x1dc0153581d36,0x1d4014b581c35,0x1cf014a581c34,0x1d1014b591c34,0x1cc014b591c33,0x1c7014a591c32,0x1c1014a591c31,0x1bf0142591b31,0x1ba0142591b30,0x1b20140581b2f,0x1b50141591b2f,0x1ac0140581b2e,0x1a7013f581b2d,0x1a2013f581b2c,0x19d013e581b2b,0x19b0137581a2b,0x1920135571a2a,0x18d0134571a29,0x1880134571a28,0x1830133571a27,0x181012c571927,0x17a0130561a26,0x1740129561925,0x16f0128561924,0x1660125551923,0x1610124551922,0x152011a541820,0x144011453181e,0x137010d52181c,0x132010c52181b,0x129010651181a,0x11a00fb501718,0x11000f44f1717,0x10b00f24f1716,0xf300e14d1713,0xe400d44c1611,0xda00cc4b1610,0xa3009d47150a,0x240e24,0x230e26,0x210e29,0x200d2a,0x200d2b,0x1f0d2d,0x1e0d2e,0x1e0d2f,0x1d0c32,0x1c0c33,0x1c0b33,0x1c0b34,0x35000b1c0b35,0x4f00171c0b36,0x6300221c0b37,0x62001f1c0a38,0x7200271c0a39,0x81002e1c0a3a,0x6e00221c093a,0x8e00351c0a3b,0x7d00291c093b,0x8a002f1c093c,0x9400351d093c]
  | 70 => #[0x9f003a1d093d,0x8e002e1d083d,0x9800331e083d,0xa300371e083e,0xab003b1f083e,0x99002f1f073e,0xac003620073f,0xb3003a21073f,0xb8003724063f,0xbf003a25063f,0xb3002f26053f,0xba003227053f,0xb3003027053e,0xba003328053e,0xaa002829043e,0xb2002a2a043e,0xb2002b2b043d,0xb9002d2c043d,0xb3002b2c043c,0xa0001f2d033c,0xa700212e033c,0xa900222f033b,0x8f001530023b,0xab002330033a,0xb1002431033a,0x91001631023a,0x940017320239,0x9b0018330239,0x970018330238,0x9e0019340238,0x990018340237,0x71000b350137,0x6e000a350136,0x75000b360136,0x72000b360135,0x79000c370135,0x76000c370134,0x370034,0x7d000d380134,0x7a000c380133,0x390033,0x390032,0x3a0032,0x3a0031,0x3b0031,0x3b0030,0x3b002f,0x3c002f,0x3c002e,0x3d002e,0x3d002d,0x3d002c,0x3e002c,0x3e002b,0x3e002a,0x3f002a,0x3f0029,0x3f0028,0x400028,0x400027,0x400026,0x380038410024,0x72006143010f,0x76006143020e]
  | 71 => #[0x73006143020d,0x70006143020c,0x6e006143020b,0x55004f420207,0x57004f420307,0x54004f420306,0x3c0506,0x3b0507,0x3a0509,0x39060b,0x38060d,0x350612,0x340713,0x340714,0x330715,0x310717,0x310817,0x310818,0x300819,0x2f081a,0x2f081b,0x2d081c,0x2d081d,0x2c081e,0x2c081f,0x290922,0x280923,0x280924,0x270a24,0x270a25,0x260925,0x250a26,0x250a27,0x240a28,0x230a29,0x220a2a,0x220b2a,0x210b2b,0x200b2c,0x1f0b2d,0x1e0b2e,0x1d0b2f,0x1c0c30,0x1b0c31,0x190c33,0x190d33,0x180d34,0x170d35,0x160d36,0x150d37,0x150e37,0x140e38,0x190003130e39,0xb8006a14153b,0xb3006815153a,0xb5006d161639,0xae0066161539,0xb1006b171638,0xa70066191636,0xb700741a1736,0xa9006a1a1735,0xae00701c1734,0xa9006d1d1733,0x9c00631d1732]
  | 72 => #[0x9700611e1731,0xa7006f1f1831,0x9900651f1830,0xa3006d201830,0x9f006b21182f,0x9b006922182e,0x97006723182d,0x89005c23182c,0x98006b24192c,0x8a006024192b,0x95006925192b,0x87005e25192a,0x83005c261929,0x80005a271928,0x81005d281a27,0x710050281a26,0x790057291926,0x7b005a2a1a25,0x7800592b1a24,0x7600582c1a23,0x66004b2c1a22,0x64004a2d1a21,0x68004e2d1b21,0x66004d2e1b20,0x65004d2f1b1f,0x53003d2f1b1e,0x52003d301b1d,0x51003e311b1c,0x3c002b321b1a,0x400030321c1a,0x410031331c19,0x250018331c18,0x2c0020351c16,0x300025361c15,0x361c14,0x371c12,0x371d12,0x381d11,0x391d0f,0x3a1d0d,0x3b1d0b,0x3c1e09,0x3d1e07,0x2d002c401f04,0x2d002d402004,0x6e006b41200a,0x76007141200b,0x7d007841200c,0x85007f41210d,0x8c008641210e,0x94008c41210f,0x9b0093412110,0xa20099412111,0xa9009f412112,0xb000a5412113,0xb800ab412114,0xc000b3412215,0xc700b9412216,0xc700b8402217,0xcf00be402218,0xd600c4402219,0xdd00ca40221a,0xe400d040221b,0xe500cf3f221c]
  | 73 => #[0xe600d13f231c,0xee00d73f231d,0xf500dd3f231e,0xfc00e23f231f,0xf600dd3e231f,0xfe00e23e2320,0x10500e83e2321,0x10d00ee3e2322,0x10700e83d2322,0x10e00ee3d2323,0x11000f03d2423,0x11700f63d2424,0x11900f63c2425,0x11c00f73b2426,0x12300fc3b2427,0x12600fd3a2428,0x12d01023a2429,0x12800fe392429,0x130010339242a,0x132010639252a,0x13a010b39252b,0x133010438242b,0x13c010c38252c,0x13f010e37252d,0x147011337252e,0x143010f36252e,0x14a011436252f,0x146011035252f,0x153011a342631,0x1510117342531,0x157011b332632,0x15a011d322633,0x15e011e312634,0x1620120302635,0x16601212f2636,0x16801252f2736,0x16c01262e2737,0x16801232d2737,0x17001282d2738,0x16c01242c2738,0x174012a2c2739,0x17001262b2739,0x17401282a273a,0x177012c2a283a,0x172012829283a,0x17b012e29283b,0x177012a28283b,0x17b012c27283c,0x177012826283c,0x173012525283c,0x17f012e25293d,0x178012724283d,0x17a012b24293d,0x17b012922293e,0x177012621293e,0x17c012820293f,0x17201211d2a3f,0x16d011e1c2a3f,0x169011a1b2a3f,0x16c011e1b2b3f,0x167011a1a2b3f,0x15e01131a2b3e,0x159010f192b3e,0x15c0113192c3e]
  | 74 => #[0x14d0107182c3d,0x1420100182c3c,0x13800f8182c3b,0x13300f3172c3b,0x13500f7172d3b,0x13b00fb182d3b,0x13000f3182d3a,0x12a00ee172d3a,0x12500eb182d39,0x11f00e6172d39,0x11a00e2182d38,0x10e00d9182d37,0x11100dc182e37,0x10200cf182d36,0x10500d3182e36,0xff00cf192e35,0xf300c5192e34,0xe600ba192e33,0xe100b61a2e32,0xd300ab1a2e31,0xcd00a71b2e30,0xd000aa1b2f30,0xbc00991c2f2e,0xa700871d2f2c,0xa000821e2f2b,0xc500c048350d,0xd700d149350f,0xe800e24a3511,0x116010b4d3516,0x11c01104d3517,0x12d011f4e3519,0x13801294f361a,0x13e012e4f361b,0x14e013c50361d,0x15e014951361f,0x165014e513620,0x175015b523622,0x17b0160523623,0x1850168533624,0x18b016d533625,0x1920171533626,0x1980176533627,0x1990177533727,0x1a3017f543728,0x1a90184543729,0x1b0018854372a,0x1b6018d54372b,0x1bd019154372c,0x1c3019654372d,0x1ca019a54372e,0x1d1019e54372f,0x1d701a3543730,0x1de01a7543731,0x1e601ad543832,0x1e501ab543732,0x1ed01b1543833,0x1f301b5543834,0x1f101b3533834,0x1f801b7533835,0x1fe01bb533836,0x20301bd523837,0x20a01c1523838,0x20701bf513838,0x20e01c3513839]
  | 75 => #[0x21201c450383a,0x21801c94f393b,0x21d01cb4e393c,0x21b01c94d393c,0x22201cd4d393d,0x21f01cb4c393d,0x22401cc4b393e,0x22101ca4a393e,0x21f01c849393e,0x22601cc49393f,0x22401ca48393f,0x22101c847393f,0x21601c1423a3f,0x21301bf413a3f,0x20601b63f3a3e,0x20301b33e3a3e,0x1f801ac3d3a3d,0x1fa01af3d3b3d,0x1f601ac3c3b3d,0x1f501a93c3a3d,0x1f301a93b3b3d,0x1eb01a43b3b3c,0x1e801a13a3b3c,0x1dd0199393b3b,0x1d90196383b3b,0x1d10191383b3a,0x1ce018e373b3a,0x1c60188373b39,0x1c20185363b39,0x1ba017f363b38,0x1b6017c353b38,0x1ae0176353b37,0x1a2016d343b36,0x1950163333b35,0x1970165333c35,0x18e015f333c34,0x18d015d333b34,0x1820154323c33,0x179014e323c32,0x1700147323c31,0x163013c313c30,0x15a0134313c2f,0x151012d313c2e,0x1480126313c2d,0x1430121303c2d,0x13a011a303c2c,0x1300112303c2b,0x127010a303c2a,0x11d0102303c29,0x11400f9303c28,0x10a00f1303c27,0x10000e8303c26,0xf600df303c25,0xeb00d6303c24,0xe100cd303c23,0xd600c3303c22,0xd200c0313c21,0xc700b6313c20,0xbb00ab313c1f,0xbc00ad313d1f,0xb000a2313d1e,0xa30095313c1d,0x97008a313d1c,0x920086323c1b]
  | 76 => #[0x85007a323d1a,0x76006c323d19,0x66005c323d18,0x63005a333d17,0x4f0047333d16,0x33002c343d14,0x28001d343d13,0x230019353d12,0x1d0015353d11,0x11000c363d0f,0x383d0b,0x393d09,0x3a3d07,0xc100bd483d0c,0xeb00e64b3e10,0x15c014d543e1c,0x180016b573e20,0x1ce01aa5e3e29,0x1d701b15f3e2a,0x1f001c3613e2d,0x25e0206693e3b,0x2650209693e3c,0x26b020c693e3d,0x272020f693e3e,0x274020e673e3f,0x272020d663e3f,0x26e0208653d3f,0x2630202633d3e,0x2610201623d3e,0x25801fc613d3d,0x25601fb603d3d,0x24c01f65f3d3c,0x24a01f45e3d3c,0x24301f05e3d3b,0x24101ef5d3d3b,0x23801e95c3d3a,0x23501e75b3d3a,0x22e01e45b3d39,0x22c01e25a3d39,0x22501de5a3d38,0x22301dc593d38,0x21901d6583d37,0x21001cf573d36,0x20601c9563d35,0x1fc01c2553d34,0x1fa01c0543d34,0x1f301bc543d33,0x1e901b5533d32,0x1e601b2523d32,0x1df01ad523d31,0x1d501a6513d30,0x1cc019f503d2f,0x1c201974f3d2e,0x1bb01924f3d2d,0x178015c4a3c26,0x162014a483c24,0x15b0144483c23,0x150013a473c22,0x1490134473c21,0x1450130463c21,0x13e012a463c20,0x1320120453c1f,0x12b011a453c1e,0x1240114453c1d]
  | 77 => #[0x11f010f443c1d,0x1180109443c1c,0x1100102443c1b,0x10400f7433c1a,0xfc00f0433c19,0xef00e4423c18,0xe700dd423c17,0xe000d6423c16,0xd800cf423c15,0xca00c2413c14,0x670065413908,0x6f006d413909,0x77007541390a,0x99009542390d,0xa0009c42390e,0xb700b2433910,0xbe00b8433811,0xc600bf433812,0xd300cc443813,0xdb00d2443814,0xe200d9443815,0xef00e5453816,0xf600eb453817,0x10200f6463818,0x10900fc463819,0x110010246381a,0x11c010d47381b,0x123011347381c,0x12e011d48381d,0x139012749381e,0x140012d49381f,0x1470132493820,0x14a01354a3720,0x152013c4a3821,0x15c01444b3722,0x166014d4c3723,0x16d01524c3724,0x17101554d3724,0x177015a4d3725,0x17e015f4d3726,0x18201634e3726,0x18801684e3727,0x18c016b4f3727,0x19201704f3728,0x19c0178503729,0x1a6018051372a,0x1ad018451372b,0x1b7018c52372c,0x1c0019353372d,0x1bf019153362d,0x1c2019454362d,0x1c9019854362e,0x1d2019f55362f,0x1dc01a5563630,0x1e501ac573631,0x1ef01b2583632,0x1f801b8593633,0x20101be5a3634,0x20a01c45b3635,0x20901c15b3535,0x21301c95c3636,0x21401c85d3536,0x21b01cc5d3537,0x22401d05e3538]
  | 78 => #[0x22601d25f3538,0x22d01d55f3539,0x22f01d7603539,0x23801db61353a,0x24101df62353b,0x24201dd63343b,0x24a01e363353c,0x24a01e164343c,0x24d01e365343c,0x25501e666343d,0x26001ea68343e,0x25e01e668333e,0x26b01eb6b333f,0x26501e66c323e,0x25f01e56c323d,0x24f01dc6b313b,0x21501c2653034,0x1ec01ab612f2f,0x1e301a6602f2e,0x1c2018f5d2e2a,0x1b9018a5c2e29,0x1980173592e25,0x1890168582e23,0x1850163572d23,0x1760158562d21,0x16c0151552d20,0x1630149542d1f,0x1590142532d1e,0x14a0135522d1c,0x12601164f2c18,0x10100f64c2c14,0xf600ec4b2c13,0xe500dd4a2c11,0xbb00b6472b0d,0x850083442b08,0x3b2908,0x3a290a,0x39280d,0x38280f,0x372811,0x22001b372812,0x3d0035372813,0x4e0044362715,0x5e0053362716,0x6d0061362717,0x6e0061352718,0x7b006d352719,0x88007935271a,0x92008135261b,0x9d008b35261c,0x9f008c34261d,0xa8009535261d,0xaa009634261e,0xb5009f34261f,0xbf00a8342620,0xc900b0342621,0xd200b8342622,0xd100b6342522,0xdc00c0342623,0xe300c5342524,0xec00cd342525,0xf500d4342526,0xfb00d9352526,0x10400e0352527]
  | 79 => #[0x10c00e7352528,0x11300ea352429,0x11500ed352529,0x11d00f335252a,0x11b00f035242a,0x12300f635242b,0x12900fb36242b,0x131010136242c,0x139010636242d,0x140010c36242e,0x145011037242e,0x14d011537242f,0x155011a372430,0x1530117372330,0x15f011f382331,0x1660124382332,0x172012c392333,0x1790130392334,0x17d01333a2334,0x18401373a2335,0x18201333a2235,0x18d013a3b2236,0x191013d3c2236,0x19801403c2237,0x19f01443c2238,0x1a301463d2238,0x1aa01493d2239,0x1ad014c3e2239,0x1ab01473e2139,0x1b5014c3f213a,0x1bf015140213b,0x1c2015341213b,0x1c9015541213c,0x1cc015742213c,0x1c9015242203c,0x1d3015543203d,0x1d5015744203d,0x1d8015845203d,0x1df015a45203e,0x1e1015b46203e,0x1df0155461f3e,0x1e10156471f3e,0x1e40158481f3e,0x1ed015a491f3f,0x1f0015b4a1f3f,0x1f2015c4b1f3f,0x1f501574d1e3f,0x1f701584e1e3f,0x1fa01594f1e3f,0x1f701514f1d3f,0x1f90152501d3f,0x1fc0152511d3f,0x1f60152511d3e,0x1f90152521d3e,0x1f8014b531c3e,0x1f3014b531c3d,0x1f5014b541c3d,0x1f0014b541c3c,0x1f2014b551c3c,0x1ec0143561b3b,0x1e70143561b3a,0x1ea0143571b3a,0x1e40143571b39,0x1df0143571b38]
  | 80 => #[0x1df013a581a38,0x1d9013a581a37,0x1d4013a581a36,0x1cc0131581935,0x1cf013a581a35,0x1c70131581934,0x1ca0131591934,0x1c50131591933,0x1c00131591932,0x1ba0131591931,0x1b80128591831,0x1b30128591830,0x1ab012758182f,0x1ae012759182f,0x1a6012758182e,0x1a1012758182d,0x19c012758182c,0x197012758182b,0x195011e58172b,0x18c011d57172a,0x187011d571729,0x182011d571728,0x17e011c571727,0x175011b561726,0x170011b561725,0x16e0113561625,0x16a0112561624,0x1610111551623,0x15c0111551622,0x14e0107541520,0x14f010e541620,0x140010453151e,0x133010052151c,0x12e00ff52151b,0x12500fb51151a,0x11600f0501418,0x10d00eb4f1417,0x10800e94f1416,0xf100db4d1413,0xe200cf4c1311,0xd700c74b1310,0x240b24,0x230b26,0x210b29,0x200a2a,0x200a2b,0x1f0a2d,0x1e0a2e,0x1e092e,0x1e0a2f,0x1d0931,0x1d0932,0x1c0933,0x1c0833,0x1c0834,0x1c0835,0x1c0836,0x1c0837,0x1c0738,0x1c0739,0x3400071c073a,0x1c063a,0x1100001c063b,0x3800071c063c]
  | 81 => #[0x4d000e1d063c,0x5e00131d063d,0x3200051d053d,0x48000b1e053d,0x59000f1e053e,0x3a00061f043e,0x5b000e20043f,0x69001221043f,0x63000e24033f,0x6f001125033f,0x42000526023f,0x52000827023f,0x47000627023e,0x55000928023e,0x29013e,0x2a013e,0x300002b013d,0x2b003d,0x2c00022c013d,0x2d003c,0x2e003c,0x2f003b,0x30003b,0x30003a,0x31003a,0x320039,0x330039,0x330038,0x340038,0x340037,0x350037,0x350036,0x360036,0x360035,0x370035,0x380034,0x380033,0x900038410123,0xb1004f420223,0xae004f420222,0xab004f420221,0xa8004f420220,0xa5004f42021f,0xab006143021f,0xa8006143021e,0xb5006143031e,0xb1006143031d,0xa2006143021c,0xae006143031c,0xaa006143031b,0xa6006143031a,0xa30061430319,0x9f0061430318,0x9b0061430317,0x82006143040f,0x81006143050e,0x7d006143050d,0x79006143050c,0x75006143050b,0x5a0050420607,0x57004f420606,0x3c0806,0x3b0807,0x3a0809]
  | 82 => #[0x39090b,0x38090d,0x350912,0x340a13,0x340a14,0x330a15,0x310a17,0x310b17,0x310b18,0x300b19,0x2f0b1a,0x2f0b1b,0x2d0b1c,0x2d0b1d,0x2c0b1e,0x2c0b1f,0x290c22,0x280c23,0x270d24,0x260d25,0x250d26,0x250d27,0x240d28,0x230d29,0x220d2a,0x220e2a,0x210e2b,0x200e2c,0x1f0e2d,0x1e0e2e,0x1d0f2f,0x1d0e2f,0x1c0f30,0x1b0f31,0x190f33,0x1d0004191033,0x290009181034,0x33000d171035,0x3c0011161036,0x440015151037,0x560021151137,0x5d0025141138,0x640028131139,0xcd008014183b,0xc8007e15183a,0xc3007b161839,0xc90082161939,0xc4007f171938,0xba007a191936,0xc800871a1a36,0xbb007e1a1a35,0xb500771a1935,0xbe00821c1a34,0xba00801d1a33,0xad00761d1a32,0xa800731e1a31,0xb600801f1b31,0xa900761f1b30,0xb2007e201b30,0xad007c211b2f,0xa9007a221b2e,0xa50077231b2d,0x98006d231b2c,0xa6007a241c2c]
  | 83 => #[0x98006f241c2b,0xa20078251c2b,0x94006d251c2a,0x91006b261c29,0x8d0069271c28,0x8a0067281c27,0x860065291c26,0x8700682a1d25,0x8400662b1d24,0x8100652c1d23,0x7200582c1d22,0x7000562d1d21,0x6e00552e1d20,0x5d00472e1d1f,0x6f00582f1e1f,0x5e004a2f1e1e,0x5d0049301e1d,0x5c0049311e1c,0x480038321e1a,0x480039331e19,0x300023331e18,0x320025341e17,0x38002c351f16,0x3a002f361f15,0x1d0014361f14,0x371f12,0x381f11,0x39200f,0x3a200d,0x3b200b,0x3c2009,0x3d2107,0x2e002d402204,0x70006c41230a,0x77007341230b,0x7f007a41230c,0x86008141230d,0x8d008741230e,0x95008e41230f,0x95008f41240f,0x9d0095412410,0xa4009c412411,0xac00a2412412,0xb300a8412413,0xba00af412414,0xc100b5412415,0xc900bb412416,0xc900bb402417,0xd200c2402518,0xd900c8402519,0xd800c7402419,0xe000ce40251a,0xe800d440251b,0xe900d43f251c,0xf000da3f251d,0xf800e03f251e,0xff00e63f251f,0xfa00e23e261f,0x10200e83e2620,0x10800ec3e2521,0x10900ee3e2621,0x11100f43e2622,0x10b00ee3d2622,0x11300f43d2623]
  | 84 => #[0x11a00fa3d2624,0x11c00fb3c2625,0x11f00fb3b2626,0x12701013b2627,0x12b01043a2728,0x132010a3a2729,0x12d0105392729,0x135010b39272a,0x13d011139272b,0x138010c38272b,0x140011238272c,0x143011337272d,0x150011d36282f,0x1570120342831,0x15b0121332832,0x15f0123322833,0x1610126322933,0x1650128312934,0x1620125312834,0x168012a302935,0x16c012b2f2936,0x171012d2e2937,0x16c01292d2937,0x175012f2d2938,0x171012b2c2938,0x17b01342c2a39,0x17701312b2a39,0x17c01332a2a3a,0x177012f292a3a,0x1800135292a3b,0x17c0131282a3b,0x1810133272a3c,0x1830137272b3c,0x17f0133262b3c,0x17c0130262a3c,0x17b0130252b3c,0x1840136252b3d,0x1800132242b3d,0x1850135232b3e,0x1800131222b3e,0x17c012e212b3e,0x17f0131212c3e,0x17c012d1e2c3f,0x17701291d2c3f,0x17301251c2c3f,0x17101251b2d3f,0x16d01211a2d3f,0x163011a1a2d3e,0x15f0116192d3e,0x161011a192e3e,0x152010e182e3d,0x1480107182e3c,0x14b010a182f3c,0x1400102182f3b,0x13800fa172e3b,0x13b00fe172f3b,0x13500fa182f3a,0x13000f5172f3a,0x12a00f1182f39,0x12500ec172f39,0x11f00e9182f38,0x11400e0182f37,0x11600e3183037,0x10800d6182f36]
  | 85 => #[0x10b00d9183036,0x10500d5193035,0xf900cb193034,0xec00c1193033,0xe600bc1a3032,0xd900b11a3031,0xd300ad1b3030,0xd500b01b3130,0xc1009f1c312e,0xac008d1d312c,0xa600881e312b,0xc500c148360d,0xe900e24a3611,0x10600fd4c3714,0x117010c4d3716,0x11d01114d3717,0x12e01204e3719,0x13801294f371a,0x13e012e4f371b,0x14f013d50371d,0x15f014a51371f,0x165014f513720,0x1700159523821,0x177015e523822,0x17c0161523723,0x17d0163523823,0x187016b533824,0x18d016f533825,0x1940174533826,0x19a0179533827,0x1a40181543828,0x1aa0185543829,0x1b1018a54382a,0x1b7018e54382b,0x1be019354382c,0x1d301a254392f,0x1da01a7543930,0x1e001ab543931,0x1e701af543932,0x1ee01b3543933,0x1f501b8543934,0x1f201b5533934,0x1f901b9533935,0x20001be533936,0x20401bf523937,0x20b01c3523938,0x20801c1513938,0x21101c8513a39,0x20f01c5513939,0x21501ca503a3a,0x21a01cc4f3a3b,0x21f01cd4e3a3c,0x21c01cb4d3a3c,0x22301cf4d3a3d,0x22101cd4c3a3d,0x22601cf4b3a3e,0x22301cd4a3a3e,0x22101cb493a3e,0x21801c4423b3f,0x21501c2413b3f,0x20801b83f3b3e,0x20501b63e3b3e,0x1fb01b13d3c3d,0x1f801ae3c3c3d]
  | 86 => #[0x1f501ac3b3c3d,0x1ed01a73b3c3c,0x1ea01a43a3c3c,0x1de019c393c3b,0x1db0199383c3b,0x1d30193383c3a,0x1cf0190373c3a,0x1c7018b373c39,0x1c40187363c39,0x1bb0182363c38,0x1b8017e353c38,0x1af0178353c37,0x1a3016f343c36,0x164013d313d30,0x15b0136313d2f,0x152012f313d2e,0x1490127313d2d,0x13b011b303d2c,0x1320113303d2b,0x128010b303d2a,0x11f0103303d29,0x11500fb303d28,0x10b00f2303d27,0x10100ea303d26,0xf700e1303d25,0xec00d7303d24,0xe200ce303d23,0xd700c4303d22,0xd300c1313d21,0xc800b7313d20,0xa40096313d1d,0x930087323d1b,0x3a3e07,0xc100be483e0c,0x24d01fc683d39,0x25d0203693d3b,0x2630206693d3c,0x26a0209693d3d,0x270020b693d3e,0x1730157493b26,0x16c0152493b25,0xdf00d5423a16,0xc100b9413a13,0xb900b2413a12,0xa1009b403a10,0x980093403a0f,0x90008b403a0e,0x5300513f3a09,0x4800463f3a08,0x3b003a3f3a07,0x1b001a3f3a05]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (2/5) (151/200) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 5555 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4864 : ∀ i : Fin 32, validPacked (4864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4896 : ∀ i : Fin 32, validPacked (4896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4928 : ∀ i : Fin 32, validPacked (4928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4960 : ∀ i : Fin 32, validPacked (4960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4992 : ∀ i : Fin 32, validPacked (4992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5024 : ∀ i : Fin 32, validPacked (5024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5056 : ∀ i : Fin 32, validPacked (5056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5088 : ∀ i : Fin 32, validPacked (5088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5120 : ∀ i : Fin 32, validPacked (5120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5152 : ∀ i : Fin 32, validPacked (5152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5184 : ∀ i : Fin 32, validPacked (5184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5216 : ∀ i : Fin 32, validPacked (5216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5248 : ∀ i : Fin 32, validPacked (5248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5280 : ∀ i : Fin 32, validPacked (5280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5312 : ∀ i : Fin 32, validPacked (5312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5344 : ∀ i : Fin 32, validPacked (5344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5376 : ∀ i : Fin 32, validPacked (5376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5408 : ∀ i : Fin 32, validPacked (5408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5440 : ∀ i : Fin 32, validPacked (5440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5472 : ∀ i : Fin 32, validPacked (5472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5504 : ∀ i : Fin 32, validPacked (5504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5536 : ∀ i : Fin 19, validPacked (5536+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5555) : validPacked i := by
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
  by_cases h4864 : i < 4896
  · have hh := validCert_4864 ⟨i-4864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4896 : i < 4928
  · have hh := validCert_4896 ⟨i-4896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4928 : i < 4960
  · have hh := validCert_4928 ⟨i-4928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4960 : i < 4992
  · have hh := validCert_4960 ⟨i-4960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4992 : i < 5024
  · have hh := validCert_4992 ⟨i-4992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5024 : i < 5056
  · have hh := validCert_5024 ⟨i-5024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5056 : i < 5088
  · have hh := validCert_5056 ⟨i-5056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5088 : i < 5120
  · have hh := validCert_5088 ⟨i-5088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5120 : i < 5152
  · have hh := validCert_5120 ⟨i-5120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5152 : i < 5184
  · have hh := validCert_5152 ⟨i-5152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5184 : i < 5216
  · have hh := validCert_5184 ⟨i-5184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5216 : i < 5248
  · have hh := validCert_5216 ⟨i-5216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5248 : i < 5280
  · have hh := validCert_5248 ⟨i-5248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5280 : i < 5312
  · have hh := validCert_5280 ⟨i-5280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5312 : i < 5344
  · have hh := validCert_5312 ⟨i-5312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5344 : i < 5376
  · have hh := validCert_5344 ⟨i-5344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5376 : i < 5408
  · have hh := validCert_5376 ⟨i-5376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5408 : i < 5440
  · have hh := validCert_5408 ⟨i-5408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5440 : i < 5472
  · have hh := validCert_5440 ⟨i-5440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5472 : i < 5504
  · have hh := validCert_5472 ⟨i-5472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5504 : i < 5536
  · have hh := validCert_5504 ⟨i-5504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_5536 ⟨i-5536,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,36,1152,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1600150014001300130012001100110010000f000f000e000d000c000c000b,0x22002100200020001f001e001e001d001c001c001b001a0019001800180017,0x2d002c002b002b002a00290029002900280027002700260026002500240023,0x3a003900380037003600360035003400330032003200310030002f002f002e,0x4700460045004400430042004100400040003f003e003e003d003c003b003b,0x50004f004e004e004e004d004d004d004c004c004b004b004a004900480048,0x57005700560056005500550055005400530053005200520052005100510051,0x5d005d005c005b005b005b005b005b005a0059005900590059005800580058,0x600060005f005f005f005e005e005e005e005e005e005e005e005d005d005d,0x64006400630062006200620062006200620061006100600060006100600060,0x6a006a006a0069006900690069006800660067006600650065006500650063,0x73007300730072007200710070006f006f006f006e006d006d006c006b006b,0x7f007e007d007c007b007a007a007900790078007800770076007600750074,0x8a00890088008700860086008500840083008200820081008100800080007f,0x950094009400930092009100910090008f008e008e008d008d008c008c008b,0xa400a300a200a100a0009f009e009d009c009c009b009a0099009800970096,0xb300b200b100b000af00ae00ad00ac00ab00aa00aa00a900a800a700a600a5,0xbf00be00bd00bd00bc00bb00bb00ba00b900b800b800b800b700b600b500b4,0xca00c900c900c800c800c700c600c600c500c400c400c300c200c100c000bf,0xd600d500d400d400d300d200d200d100d100d000cf00cf00ce00cd00cc00cb,0xe100e000df00de00de00dd00dd00dc00db00db00da00da00d900d800d700d6,0xea00ea00e900e900e800e800e700e700e600e600e500e500e400e300e300e2,0xf500f500f400f300f200f100f000ef00ef00ee00ee00ee00ed00ec00eb00eb,0xff00ff00fe00fe00fd00fc00fb00fa00f900f800f800f800f700f600f600f6,0x109010901080108010701070106010601050104010301020102010101000100,0x1110111011001100110010f010f010f010e010e010d010c010c010b010a010a,0x118011801170117011701160116011501150115011401140114011301120112,0x120011f011f011f011e011d011c011c011b011b011b011a0119011901180118,0x127012701260126012501250124012401240123012201220122012101210120,0x12e012e012d012c012c012c012b012b012a012a012a01290129012901280127,0x1360136013601350134013401330132013201310131013001300130012f012f,0x140013f013f013e013e013d013d013c013b013b013a01390138013801380137,0x14c014c014b014a014a01490149014801470147014601450144014301420141,0x1580158015701560155015401530152015101510150014f014f014e014e014d,0x1660166016501640163016201610160015f015e015d015c015b015a015a0159,0x1730173017201710170016f016e016e016d016c016c016b016a016901680167,0x18201810180017f017e017d017c017c017b017a017901780177017601750174,0x190018f018e018e018d018c018b018a01890188018701870186018501840183,0x19c019c019b019a019901980198019701970196019501940193019201920191,0x1a801a701a601a501a501a401a401a301a201a101a101a001a0019f019e019d,0x1b101b101b001b001b001af01af01ae01ae01ad01ac01ab01ab01aa01aa01a9,0x1b901b901b801b801b801b701b701b601b501b501b501b401b401b301b201b2,0x1c001c001c001c001bf01bf01be01bd01bb01bc01bb01bb01ba01ba01ba01b9,0x1c701c601c501c501c501c501c401c401c401c301c301c301c301c201c101c0,0x1cc01cc01cc01cb01cb01cb01c901ca01ca01c901c801c801c801c801c701c7,0x1d601d501d501d401d301d201d101d101d001cf01cf01cf01cf01ce01cd01cd,0x1e101e001df01df01de01dd01dc01dc01dc01db01da01d901d801d801d701d7,0x1eb01ea01e901e901e801e701e601e501e501e501e401e401e401e301e201e1,0x1f701f601f501f401f301f201f201f101f101f001ef01ef01ee01ed01ed01ec,0x203020202010201020001ff01fe01fe01fd01fd01fc01fb01fa01fa01f901f8,0x20f020e020d020d020c020b020a020902090208020802070205020602050204,0x21a021a02190219021802170216021502140214021302130212021102110210,0x226022502250224022302230222022102210220021f021e021d021c021c021b,0x231023102310230022f022f022e022d022c022b022b022a0229022802280227,0x23d023c023c023b023a02390238023802370236023502350234023302330232,0x24c024b024a0249024802470246024502440243024202410240023f023f023e,0x25a02590258025702560255025402540253025202510250024f024e024e024d,0x2690268026802670266026502640263026202610260025f025e025d025c025b,0x274027402730273027202710270026f026e026d026c026b026b026a026a0269,0x27f027e027e027d027c027c027b027b027a0279027902780277027602760275,0x287028702860285028402840284028302830283028202810281028002800280,0x28e028e028e028e028e028d028c028b028b028a028902890289028802880287,0x291029102900290029002900290029002900290029002900290028f028e028e,0x293029302930292029202920291029202920291029102910291029102910291,0x29a029902980297029702970296029602960295029502940294029402930293,0x2a202a202a102a002a0029e029f029e029d029c029c029c029b029b029b029a,0x2af02ae02ad02ac02ab02aa02aa02a902a802a802a702a702a602a502a402a3,0x2bb02ba02ba02b902b902b802b702b602b502b402b302b202b102b102b002b0,0x2ca02c902c802c702c602c502c402c302c202c102c002bf02be02bd02bc02bb,0x2d802d702d702d602d502d402d302d202d102d102d002cf02ce02cd02cc02cb,0x2e602e502e402e302e202e202e102e002e002df02de02dd02dc02db02da02d9,0x2f202f102f102f002ef02ee02ed02ec02eb02eb02ea02ea02e902e802e802e7,0x2fc02fb02fb02fa02f902f802f802f702f702f602f502f502f402f302f302f3,0x30903080307030603050304030403030303030203010301030002ff02fe02fd,0x3150314031303120311031103100310030f030e030d030c030b030b030a030a,0x3210320031f031f031e031d031c031b031b031a031903180317031703160316,0x32b032b032a032a032903290328032703260326032503240323032303220322,0x3360335033503340333033303320331033103300330032f032e032d032c032c,0x3400340033f033e033d033d033c033b033b033a033903390338033803370336,0x348034803470347034703460346034503450345034403430343034203410340,0x351034f0350034f034e034d034d034c034b034b034a034a034a034903490349,0x355035503540354035403540353035303530353035203520352035203510351,0x35c035b035a035a035a035a035a035903580358035703570357035703560355,0x3620361036103610360036003600360035e035e035f035e035d035c035c035c,0x368036703670366036603650365036503640364036403630363036303620362,0x3720372037103700370036f036f036e036e036d036d036c036b036b036a0369,0x37d037c037b037a037a03790379037803780377037703760375037403740373,0x38a038903880387038603850384038303830382038203810380037f037e037e,0x398039703960395039403940393039203910390038f038e038d038d038c038b,0x3a703a603a503a403a303a203a103a0039f039f039e039d039c039b039a0399,0x3b303b203b103b003af03ae03ae03ad03ac03ac03ac03ab03aa03a903a803a8,0x3c103c003bf03be03bd03bc03bc03bb03ba03b903b803b703b603b503b403b4,0x3cf03ce03ce03cd03cc03cb03ca03ca03c903c803c703c603c503c403c303c2,0x3da03d903d903d803d703d603d503d503d403d303d303d203d203d103d003d0,0x3e303e203e203e203e103e003e003e003df03de03dd03dc03dc03db03db03da,0x3ed03ed03ec03ec03ec03eb03ea03e903e903e803e703e703e603e503e403e4,0x3f503f403f303f203f203f103f103f103f003f003ef03ef03ef03ee03ee03ee,0x3fc03fb03fb03fb03fa03fa03f903f903f803f803f703f703f603f603f503f5,0x4040404040404030402040204010401040104010400040003ff03fe03fd03fd,0x40b040b040a040a040a04090408040704070407040604060406040604050405,0x413041304120411041004100410040f040f040f040e040d040d040c040c040b,0x41b041b041b041a041a041a0419041904180416041704160415041404140413,0x42304220421042004200420041f041e041e041d041d041d041c041c041c041c,0x42d042d042c042b042a042a042a042904290428042804270427042604250424,0x43804370436043504340433043204320431043104300430042f042f042e042e,0x44304420442044104400440043f043f043e043d043d043c043c043b043a0439,0x44f044e044e044d044c044b044a044904490448044804470446044604450444,0x45c045b045b045a045904580457045604550454045304520452045104510450,0x46804670467046604650465046404630462046104610460045f045e045d045c,0x4760475047404740473047204710470046f046e046d046c046c046b046a0469,0x48304820482048104810480047f047e047d047c047c047b047a047904780477,0x492049104910490048f048e048d048c048b048a048904880487048604850484,0x49f049e049e049d049c049b049a049904990498049704960495049404930493,0x4a804a704a604a604a504a404a404a304a304a204a204a104a104a004a0049f,0x4af04ae04ae04ad04ad04ac04ac04ac04ac04ab04ab04aa04aa04a904a904a9,0x4b504b404b404b404b404b304b304b304b304b204b204b204b104b004b004b0,0x4b704b704b704b704b704b704b704b604b604b604b604b604b604b504b504b5,0x4ba04ba04ba04b904b904b904b904b904b904b904b904b804b804b804b704b7,0x4bf04bf04be04be04be04be04bd04bc04bc04bc04bb04bb04bb04bb04ba04ba,0x4c604c604c504c404c304c304c304c204c104c104c104c004c004c004bf04bf,0x4ce04ce04cd04cd04cc04cc04cc04cb04ca04ca04c904c804c704c704c704c6,0x4d904d804d804d704d604d604d504d404d304d204d204d104d004cf04cf04ce,0x4e204e104e004e004df04de04de04dd04dd04dc04dc04dc04db04db04da04da,0x4ef04ee04ee04ed04ed04ec04eb04ea04e904e804e804e704e604e504e404e3,0x4fa04f904f904f804f704f604f504f504f404f304f304f204f104f104f004f0,0x505050405040503050205010501050004ff04ff04fe04fd04fd04fc04fc04fb,0x50e050e050d050c050c050b050a0007050905080507050705060505]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1024 : ∀ i : Fin 32, refOK localPhase0 refs0 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1056 : ∀ i : Fin 32, refOK localPhase0 refs0 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1088 : ∀ i : Fin 32, refOK localPhase0 refs0 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1120 : ∀ i : Fin 32, refOK localPhase0 refs0 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1152 : ∀ i : Fin 32, refOK localPhase0 refs0 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1184 : ∀ i : Fin 32, refOK localPhase0 refs0 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1216 : ∀ i : Fin 32, refOK localPhase0 refs0 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1248 : ∀ i : Fin 32, refOK localPhase0 refs0 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1280 : ∀ i : Fin 32, refOK localPhase0 refs0 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1312 : ∀ i : Fin 32, refOK localPhase0 refs0 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1344 : ∀ i : Fin 32, refOK localPhase0 refs0 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1376 : ∀ i : Fin 32, refOK localPhase0 refs0 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1408 : ∀ i : Fin 32, refOK localPhase0 refs0 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1440 : ∀ i : Fin 32, refOK localPhase0 refs0 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1472 : ∀ i : Fin 32, refOK localPhase0 refs0 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1504 : ∀ i : Fin 32, refOK localPhase0 refs0 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1536 : ∀ i : Fin 32, refOK localPhase0 refs0 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1568 : ∀ i : Fin 32, refOK localPhase0 refs0 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1600 : ∀ i : Fin 32, refOK localPhase0 refs0 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1632 : ∀ i : Fin 32, refOK localPhase0 refs0 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1664 : ∀ i : Fin 32, refOK localPhase0 refs0 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1696 : ∀ i : Fin 32, refOK localPhase0 refs0 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1728 : ∀ i : Fin 32, refOK localPhase0 refs0 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1760 : ∀ i : Fin 32, refOK localPhase0 refs0 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1792 : ∀ i : Fin 32, refOK localPhase0 refs0 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1824 : ∀ i : Fin 32, refOK localPhase0 refs0 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1856 : ∀ i : Fin 32, refOK localPhase0 refs0 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1888 : ∀ i : Fin 32, refOK localPhase0 refs0 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1920 : ∀ i : Fin 32, refOK localPhase0 refs0 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1952 : ∀ i : Fin 32, refOK localPhase0 refs0 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1984 : ∀ i : Fin 32, refOK localPhase0 refs0 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_2016 : ∀ i : Fin 32, refOK localPhase0 refs0 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 2048) : refOK localPhase0 refs0 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked0_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked0_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked0_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked0_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked0_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked0_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked0_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked0_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked0_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked0_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked0_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked0_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked0_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked0_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked0_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked0_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked0_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked0_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked0_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked0_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked0_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked0_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked0_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked0_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked0_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked0_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked0_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked0_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked0_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked0_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked0_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked0_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨36,37,1152,64⟩
def refs1 : Array ℕ := #[0x5110510050f0009000800070007000600050004000400030002000200010000,0x51905180517051605160515051400110010051305130512000d000c000c0511,0x523002205220522052105200520051f051e051e051d001b051c051b051b051a,0x52f052e052d052c052b052a0529052905280527052705260526052500250524,0x538053805370537053605350535053405340533053305320531053105310530,0x54105400540053f053e053d0043053c053c053b053b003f053a053905390539,0x549054805480548004f05470547054605450544054405440543054305420541,0x590058054f054f054f005600560056054e054d054c054b054b054a05490549,0x5e005e05510551005c005c005c005c005c0550055005500550005900590059,0x5520060005f005f005f005f005f005f005f005f005f005f005f005e005e005e,0x64006400640062006200620062006205530061006100600552006100600060,0x6a006a006a0069006900690069006600660067006600650065055400650064,0x73007300730072007200710555006f006f006f006e006d006d006c006b006b,0x7f007e0558007c007c007a007a055700790556055600770077007600750075,0x8a055d055c008800860086055b008400840082008200810081055a00800559,0x5630094009400930093009100910562008f0561008e0560008d055f008c055e,0xa400a400a200a200a0009f009f009d0566009c0565009a009a009805640096,0xb300b200b100b000af00ae00ae00ac056800aa00aa00a900a800a700a60567,0xbf00be00bd00bd00bc00bb00bb00ba00b900b800b800b800b700b600b500b4,0x56d00c900c9056c056c00c700c6056b00c500c400c4056a00c200c1056900bf,0x57705760575057505740573057300d1057205710570057000ce00cd056f056e,0x58205810580057f057f057e057e057d057c057c057b057b057a057905780577,0x58d058d058c058c058b058a0589058905880588058705870586058505840583,0x598059705960595059505940593059205920591059105910590058f058e058e,0x5a005a005a0059f059e059e059d059c059c059b059a059a059a059905990599,0x5a705a705a605a605a505a505a505a405a305a305a205a205a205a105a105a1,0x5b005af05af05af011205ae05ae05ad05ad05ac05ac05ab05aa05a905a805a7,0x5b505b505b405b305b305b305b205b205b20117011701160116011605b105b0,0x5bc05bc05bb05bb05ba05ba05b905b905b905b805b805b805b705b605b605b6,0x5c205c205c105c105c105c005bf05bf05bf05bf05be05be05be05be05bd05bc,0x5c905c905c805c705c705c705c605c605c505c505c505c405c405c405c305c2,0x5d205d205d205d105d005cf05ce05cd05cd05cc05cc05cb05cb05cb05ca05ca,0x5dc05db05db05da05da05d905d905d805d705d705d605d505d405d405d405d3,0x14c05e305e2014a014a05e105e1014805e005e00145014505df05de05dd0140,0x15805e90156015605e8015401530152015105e705e6014f05e5014e014e05e4,0x1660166016501640163016201600160015f015e015d015c015b015a015a05ea,0x1730173017201710170016f016e016e016d016c016c016b016a016901680167,0x18201810180017f017e017d017c017c017b017a017901780177017601750174,0x190018f018e018e018d018c018b018a01890188018701870186018501840183,0x19c019c019b019a019901980198019701970196019501940193019201920191,0x5ef05ee01a605ed05ed01a401a401a201a201a105ec01a001a005eb019e019d,0x5f505f505f405f405f401af01af05f305f305f205f105f005f001a901a901a9,0x5fc05fc05fb05fb05fb05fa05fa05fa05f905f905f905f805f805f705f605f6,0x603060306020602060106010601060005fe05ff05fe05fe05fd05fd05fd05fc,0x1ca060906080608060806080607060706070606060606050605060506040603,0x60d060c060c01cd01cd01cd01cd060b060b01cc060a060a060a060a01ca01ca,0x613061306120611061101d6061001d4060f060f060e060e060e01d0060d060d,0x61b061a061906190619061806180617061706170616061506150614061401d9,0x626062506250624062306230622062106200620061f061e061e061d061c061c,0x6340633063206310630062f062f062e062d062c062b062a0629062806280627,0x6400640063f063e063d063d063c063b063a063a063906380637063706360635,0x64c064c064b064a064906480648064706470646064506440642064306420641,0x21a021a0219021902180217021706520651065106500650064f064e064e064d,0x2260225022506560655065506540653065302200220021e021d021c021c021b,0x231023102310230022f022f022e022c022c022b022b022a0658065706570227,0x65c023c023c065b023a023a065a023806590236023502350234023302330232,0x24c06610660065f065e02470247024502450243024202420240065d065d023e,0x25b02590259066a06690668025502550667066606650664066306620662024e,0x67306720672067106700266066f0264066e0262066d0260066c025d066b025b,0x67b0274067a067a0273067906790678026f067706760675026b067406740673,0x28006800680027e067f027c067e067e027b067d067d02790277067c067c0276,0x287028702860285028402840284068302830283028206820281068106810280,0x28e028e028e028e028e028d028c028b028b028a028902890289028802880287,0x291029102900290029002900290029002900290029002900290028f028e028e,0x293029302930292029202920291029202920291029102910291029102910291,0x29b029902980298029802970296029602960295029502940294029402930293,0x2a302a302a206880688068606870686029e06850685029c06840684029b029b,0x69002af068f068e068d02ab02ab068c02a902a9068b068b068a02a6068902a3,0x69b069a069a0699069806970696069502b6069402b4069302b202b206920691,0x2cb06a506a406a306a202c606a102c406a002c2069f02c0069e069d069c069b,0x2d802d802d806ae06ad06ac06ab02d206aa02d102d106a906a806a702cd06a6,0x2e606b706b602e306b506b502e106b406b406b306b202dd06b106b002db06af,0x2f202f102f102f002ef02ef02ed02ec06ba02eb02ea02ea06b902e802e806b8,0x2fc02fb02fb02fa02f906bb06bb02f702f702f602f502f502f402f302f302f3,0x6c706c606c506c406c306c206c206c106c106c006bf06bf06be06bd06bc02fd,0x6d106d006d006cf06ce06ce06cd06cd06cc06cb06cb06ca06c906c906c806c8,0x6dd06dc06dc06dc06db06da06da06d906d806d706d606d506d406d306d206d2,0x6e806e706e606e606e506e506e406e306e206e206e106e006df06df06de06de,0x6f106f006f006f006ef06ef06ee06ed06ed06ec06ec06ec06eb06ea06ea06e9,0x6f906f906f906f806f806f706f606f506f506f406f306f306f206f206f206f1,0x702070207010700070006ff06fe06fe06fd06fd06fd06fc06fc06fc06fb06fa,0x3530352070603520351070507050705070407040704070307030703034b034b,0x70b070b070b070a070a070a0709070807080708070807070707070703530353,0x710070f070f070f070f070f070f070e070e070e070d070d070d070d070c070b,0x719071707180717071507160716071507120714071307120711071007100710,0x71f071e071e071d071d071c071c071c071b071b071b071a071a071a07190719,0x372072607250370037007240724036e036e07230723036b036b072207210720,0x37d037c037b037a037a03790379037803780377037703760375037403740727,0x38a038903880387038603850384038303830382038203810380037f037e037e,0x398039703960395039403940393039203910390038f038e038d038d038c038b,0x3a703a603a503a403a303a203a103a0039f039f039e039d039c039b039a0399,0x3b303b203b103b003af03ae03ae03ad03ac03ac03ac03ab03aa03a903a803a8,0x3c103bf03bf03be072803bc03bc03bb03ba03b903b803b603b603b503b403b4,0x72d03ce072c03cc03cc072b072a072a03c903c703c703c603c403c403c30729,0x73407330733073203d603d607310731073003d303d3072f072f03d103d0072e,0x73d073c073c073c073b073a073a073a07390738073707360736073507350734,0x74507450744074407440743074207410741074007400740073f073e073e073e,0x74e074d074c074b074b074a074a074a07490749074807480748074707470746,0x753075207510751075107510750075007500750074f074f074f074f074e074e,0x407040704070406075807570757075707560756075604020755075507540753,0x75c040d040d040d040c040c075b075a075a075a075907590408040804080407,0x76007600760075f075f075f075f075e075e04110411075d075d075d075d075c,0x76a076a07690768076707670767076707660766076507640763076207610761,0x772077107710770077007700770076f076f076e076e076d076c076c076c076b,0x77a077a077a0779077807780778077707770776077607750775077507740773,0x7840783078307820781078107800780077f077f077e077e077d077d077c077b,0x78f078e078e078d078c078c078b078b078a0789078907880788078707860785,0x798044e07970796044b044b0795079407940448079307920791079107900443,0x79f045b045b079e0459079d079c0456079b04540453079a079a045104510799,0x46804670467046604650465046404630462046104610460045f045e045d045c,0x47607a0047404740473047204710470046f046e046e046c046c046b046a0469,0x48304820482048104810480047f047f047d047c047c07a1047a047904780478,0x49207a4049104900490048e048e048c07a3048a048a04880488048607a20484,0x49f07a5049e049d049d049b049b049904990498049704970495049504930493,0x4a804a704a604a604a504a404a404a304a307a704a204a104a104a004a007a6,0x4ae04ae04ae04ad04ad04ac04ac04ac04ac04ab04ab04aa04aa04a904a904a9,0x7a907a807a807a807a804b304b304b304b304b104b104b104b104b004b004b0,0x7ab07ab07ab07ab07ab07ab07ab07aa07aa07aa07aa07aa07aa07a907a907a9,0x4bb04bb04bb04bb04bb04bb04ba04ba04ba04ba04ba04ba04b904b907ab07ab,0x7ad07ad07ad04bf04bf04bf04bf07ac07ac07ac07ac04bc04bc04bc04bc04bc,0x7b407b307b307b207b107b107b104c407b007b007af07af04c104c107ae07ae,0x7bc07bc07bb07bb07ba07ba07ba07b907b807b707b707b607b507b507b507b4,0x7c407c407c407c307c207c107c107c007c007bf07bf07be07bd07bd07bd07bc,0x7d107d007cf07ce07cd07cc07cb07ca07c907c807c807c707c607c607c507c5,0x7dd07dc07dc07db07da07d907d907d807d707d707d707d607d507d407d307d2,0x7e807e707e707e607e504f707e407e407e307e207e207e107e007df07de07de,0x505050405040503050207ee07ee07ed07ec07ec04fe07eb07eb07ea07ea07e9,0x50e050e050d050c050c050b07f407f307f207f107f007f007ef0505]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1024 : ∀ i : Fin 32, refOK localPhase1 refs1 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1056 : ∀ i : Fin 32, refOK localPhase1 refs1 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1088 : ∀ i : Fin 32, refOK localPhase1 refs1 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1120 : ∀ i : Fin 32, refOK localPhase1 refs1 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1152 : ∀ i : Fin 32, refOK localPhase1 refs1 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1184 : ∀ i : Fin 32, refOK localPhase1 refs1 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1216 : ∀ i : Fin 32, refOK localPhase1 refs1 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1248 : ∀ i : Fin 32, refOK localPhase1 refs1 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1280 : ∀ i : Fin 32, refOK localPhase1 refs1 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1312 : ∀ i : Fin 32, refOK localPhase1 refs1 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1344 : ∀ i : Fin 32, refOK localPhase1 refs1 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1376 : ∀ i : Fin 32, refOK localPhase1 refs1 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1408 : ∀ i : Fin 32, refOK localPhase1 refs1 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1440 : ∀ i : Fin 32, refOK localPhase1 refs1 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1472 : ∀ i : Fin 32, refOK localPhase1 refs1 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1504 : ∀ i : Fin 32, refOK localPhase1 refs1 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1536 : ∀ i : Fin 32, refOK localPhase1 refs1 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1568 : ∀ i : Fin 32, refOK localPhase1 refs1 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1600 : ∀ i : Fin 32, refOK localPhase1 refs1 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1632 : ∀ i : Fin 32, refOK localPhase1 refs1 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1664 : ∀ i : Fin 32, refOK localPhase1 refs1 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1696 : ∀ i : Fin 32, refOK localPhase1 refs1 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1728 : ∀ i : Fin 32, refOK localPhase1 refs1 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1760 : ∀ i : Fin 32, refOK localPhase1 refs1 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1792 : ∀ i : Fin 32, refOK localPhase1 refs1 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1824 : ∀ i : Fin 32, refOK localPhase1 refs1 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1856 : ∀ i : Fin 32, refOK localPhase1 refs1 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1888 : ∀ i : Fin 32, refOK localPhase1 refs1 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1920 : ∀ i : Fin 32, refOK localPhase1 refs1 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1952 : ∀ i : Fin 32, refOK localPhase1 refs1 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1984 : ∀ i : Fin 32, refOK localPhase1 refs1 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_2016 : ∀ i : Fin 32, refOK localPhase1 refs1 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 2048) : refOK localPhase1 refs1 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked1_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked1_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked1_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked1_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked1_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked1_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked1_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked1_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked1_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked1_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked1_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked1_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked1_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked1_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked1_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked1_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked1_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked1_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked1_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked1_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked1_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked1_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked1_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked1_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked1_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked1_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked1_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked1_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked1_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked1_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked1_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked1_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨0,36,1216,32⟩
def refs2 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010465,0x1600150014001300130012001100110010000f000f000e000d000c000c000b,0x22002100200020001f001e001e001d001c001c001b001a0019001800180017,0x2c002c07f707f707f607f50029002900280027002700260026002500240023,0x3a003900380037003600360035003400330032003200310030002f002f07f8,0x4700460045004507fd0042004207fc07fc07fb07fa003e003d07f9003b003b,0x801080007ff07ff07ff07fe004d004d004c004c004b004b004a004900480048,0x57080400560056005500550055005400530053080308030803080208020802,0x5d005d005d0808080808080808080808070806080608060806080508050058,0x610061080b080b080b080a080a080a080a080a080a005e005e0809005d005d,0x80f080f080e080d080d080d080d080d080d080c006100610061006100610061,0x81308130813081208120812006908110067006700670810081008100810080e,0x81c081c081c081b081b081a0819081808180818081708160816081508140814,0x82908280827082608250824082308220822082108210820081f081f081e081d,0x83508340833083208310830082f082e082d082c082c082b082b082a082a0829,0x84108400840083f083e083d083c083b083a0839083908380838083708370836,0x850084f084e084d084c084b084a084908480848084708460845084408430842,0x85f085e085d085c085b085a0859085808570856085608550854085308520851,0x86b086a08690869086808670866086508640863086308630862086108610860,0x877087608760875087508740873087208710870086f086e086d086c086c086b,0x882088108800880087f087e087e087d087d087c087b087b087a087908790878,0x88d088c088c088b088b088a088a088908880888088708860885088408830882,0x896089608950895089408940893089308920892089108910890088f088e088e,0x8a108a108a0089f089e089d089c089b089b089a089a089a0899089808970897,0x8ab08ab08aa08aa08a908a808a808a708a608a508a408a408a308a208a208a2,0x8b508b508b408b408b308b308b208b208b108b008af08ae08ae08ad08ac08ac,0x8bc08bc08bb08bb08bb08ba08ba08ba08b908b908b808b808b808b708b608b6,0x8c308c308c208c208c208c108c008bf08bf08bf08be08be08be08bd08bd08bd,0x8cb08ca08ca08ca08c908c808c808c808c708c708c608c508c408c408c308c3,0x8d308d308d208d208d108d108d008d008d008cf08ce08ce08ce08cd08cc08cb,0x8d908d908d908d808d808d808d708d708d608d608d608d508d508d508d408d3,0x8e108e108e108e008df08df08df08de08de08dd08dc08db08db08db08da08da,0x8ec08eb08eb08ea08ea08e908e808e708e608e608e608e508e408e408e308e2,0x8f708f708f608f508f508f408f408f308f208f208f108f008ef08ee08ee08ed,0x903090309020901090008ff08ff08fe08fd08fd08fc08fb08fb08fa08f908f8,0x91109110910090f090e090d090c090b090a0909090809070906090509050904,0x91d091d091c091b091a09190919091909180917091709160915091409130912,0x92c092b092a09290928092709260926092509240923092209210920091f091e,0x93b093a09390939093809370936093509340933093209310930092f092e092d,0x9480948094709460945094409430942094209410940093f093e093d093d093c,0x954095309520951095109500950094f094e094d094d094c094c094b094a0949,0x95d095d095c095c095c095b095a095909590958095809570957095609560955,0x965096509640964096409630963096209610961096109600960095f095e095e,0x96c096c096c096c096b096b096a096909670968096709670966096609660965,0x97309720971097109710971097009700970096f096f096f096f096e096d096c,0x977097709770976097609760975097509750975097409740974097409730973,0x97f097e097e097e097d097d097c097c097b097a097a097a097a097909780978,0x98a098909880988098709860985098509850984098309820981098109800980,0x9930992099109910990098f098e098d098d098d098c098c098c098b098b098a,0x9a009a0099f099e099d099c099c099b099b099a099909980997099609950994,0x9ab09aa09a909a909a809a709a609a609a509a509a409a309a209a209a109a1,0x20f020e020d020d020c020b020a020902090208020809ad02060206020609ac,0x9b009b0021909af09ae02170216021502140214021302130212021102110210,0x9bc09bb09bb09ba09b909b909b809b709b709b609b509b409b309b209b209b1,0x9c809c809c809c709c609c609c509c409c309c209c209c109c009bf09be09bd,0x9d509d409d309d209d109d009cf09cf09ce09cd09cc09cc09cb09ca09ca09c9,0x9e309e209e209e109e009df09de09dd09dc09db09da09d909d809d709d709d6,0x9f209f109f009ef09ee09ed09ec09ec09eb09ea09e909e809e709e609e509e4,0xa010a000a0009ff09fe09fd09fc09fb09fa09f909f809f709f609f509f409f3,0x95b095b0a0b0a0b0a0a0a090a080a070a060a050a050a040a040a030a020a01,0xa150a140a140a130a120a120a110a110a100a0f0a0e095e0a0d095c095c0a0c,0x29a029a0a1c029b0a1b0a1a0a1a0a190a190a190a190a180a180a170a160a16,0xa200a200a200a200a200a1f0a1f0a1e0a1e0a1e0a1d0a1d0a1d02990299029a,0xa230a230a220a230a230a220a220a220a220a220a220a220a220a210a200a20,0xa250a250a250a240a240a240a240a240a240a240a230a230a230a230a230a23,0xa2c0a2b0a2a0a290a290a290a280a280a280a270a270a260a260a260a250a25,0xa340a340a330a320a320a300a310a300a2f0a2e0a2e0a2e0a2d0a2d0a2d0a2c,0xa410a400a3f0a3e0a3d0a3c0a3c0a3b0a3a0a3a0a390a390a380a370a360a35,0xa4d0a4c0a4c0a4b0a4b0a4a0a490a480a470a460a450a440a430a430a420a42,0xa5b0a5a0a590a580a570a560a550a540a530a520a510a500a4f0a4e0a4e0a4d,0xa690a680a680a670a660a650a640a630a620a620a610a600a5f0a5e0a5d0a5c,0xa760a750a750a740a730a730a720a710a710a700a6f0a6e0a6d0a6c0a6b0a6a,0xa840a830a820a810a800a7f0a7e0a7d0a7c0a7c0a7b0a7b0a7a0a790a780a77,0xa8f0a8e0a8e0a8d0a8c0a8b0a8a0a890a890a880a870a870a860a850a850a85,0xa9a0a990a990a980a970a960a960a950a950a940a930a930a920a910a910a90,0xaa60aa50aa40aa30aa20aa20aa10aa10aa00a9f0a9e0a9d0a9c0a9c0a9b0a9b,0xab10ab00aaf0aaf0aae0aad0aac0aab0aab0aaa0aaa0aa90aa80aa80aa70aa7,0xabc0abc0abb0abb0aba0aba0ab90ab80ab70ab60ab50ab40ab30ab30ab20ab2,0xac70ac60ac60ac50ac40ac40ac30ac20ac2089b0ac10ac00abf0abe0abd0abd,0xad10ad10ad00acf0ace0ace0acd0acc0acc0acb0aca0aca0ac90ac90ac80ac7,0xad90ad90ad80ad70ad70ad60ad60ad50ad50ad50ad40ad30ad30ad20ad20ad1,0xae10ae00ae00ae00adf0adf0ade0add0adc0adc0adb0adb0adb0ada0ada0ada,0xae60ae60ae50ae50ae50ae50ae30ae40ae40ae30ae20ae20ae20ae20ae10ae1,0xaed0aec0aeb0aeb0aeb0aeb0aeb0aea0ae90ae90ae80ae80ae80ae80ae70ae6,0xaf20af10af10af10af00af00af00af00aef0aef0aee0aee0aed0aed0aed0aed,0xafa0af90af90af80af80af70af70af70af60af60af50af40af40af30af20af2,0xb040b040b040b030b030b020b020b010b010b000aff0afe0afd0afc0afb0afb,0xb100b0f0b0e0b0d0b0d0b0c0b0c0b0b0b0b0b0a0b090b080b070b060b060b05,0xb1d0b1c0b1c0b1b0b1a0b190b180b170b170b160b150b140b130b120b110b11,0xb2b0b2a0b290b280b270b270b260b250b240b230b220b210b200b200b1f0b1e,0xb3a0b390b380b370b360b350b340b330b320b320b310b300b2f0b2e0b2d0b2c,0xb470b460b450b440b430b420b410b400b3f0b3f0b3f0b3e0b3d0b3c0b3b0b3b,0xb550b540b530b520b510b500b500b4f0b4e0b4d0b4c0b4b0b4a0b490b480b48,0xb620b610b610b600b5f0b5e0b5d0b5d0b5c0b5b0b5a0b590b580b570b560b56,0xb6e0b6d0b6d0b6c0b6b0b6a0b690b690b680b670b670b660b660b650b640b63,0xb770b760b760b760b750b740b740b740b730b720b710b700b700b6f0b6f0b6e,0xb800b8007fa003e003e0b7f0b7e0b7d0b7d0b7c0b7b0b7b0b7a0b790b780b78,0xb870b860b850b850b850b840b840b840b830b830b820b820b820b810b810b81,0xb8e0b8d0b8d0b8d0b8c0b8c0b8b0b8b0b8a0b8a0b890b890b880b880b870b87,0xb960b950b950b940b930b930b920b920b920b920b910b910b900b8f0b8f0b8f,0xb9d0b9d0b9c0b9c0b9c0b9b0b9b0b9a0b9a0b9a0b990b990b990b990b980b97,0xba60ba50ba40ba30ba20ba20ba20ba10ba10ba10ba00b9f0b9f0b9e0b9e0b9d,0xbad0bad0bad0bac0bac0bac0bab0bab0baa0ba90ba90ba90ba80ba80ba70ba6,0xbb50bb40bb30bb20bb20bb20bb10bb00bb00baf0baf0baf0bae0bae0bae0bae,0xbbf0bbf0bbe0bbd0bbc0bbc0bbc0bbb0bbb0bba0bba0bb90bb90bb80bb70bb6,0xbc90bc90bc80bc70bc60bc50bc40bc40bc30bc30bc20bc20bc10bc10bc00bc0,0xbd50bd40bd40bd30bd20bd10bd00bd00bcf0bce0bce0bcd0bcd0bcc0bcb0bca,0xbe10be00be00bdf0bde0bdd0bdc0bdb0bdb0bda0bda0bd90bd80bd80bd70bd6,0xbed0bec0bec0beb0bea0be90be90be80be70be60be50be40be40be30be30be2,0xbf90bf80bf80bf70bf60bf60bf50bf40bf30bf20bf20bf10bf00bef0bee0bed,0xc070c060c050c050c040c030c020c010c000bff0bfe0bfd0bfd0bfc0bfb0bfa,0xc140c130c130c120c120c110c100c0f0c0e0c0d0c0d0c0c0c0b0c0a0c090c08,0xc230c220c220c210c200c1f0c1e0c1d0c1c0c1b0c1a0c190c180c170c160c15,0xc300c2f0c2f0c2e0c2d0c2c0c2b0c2a0c2a0c290c280c270c260c250c240c24,0xc390c380c370c370c360c350c350c340c340c330c330c320c320c310c310c30,0xc400c3f0c3f0c3e0c3e0c3d0c3d0c3d0c3d0c3c0c3c0c3b0c3b0c3a0c3a0c3a,0xc460c450c450c450c450c440c440c440c440c430c430c430c420c410c410c41,0xc480c480c480c480c480c480c480c470c470c470c470c470c470c460c460c46,0xc4d0c4c0c4c0c4a0c4a0c4b0c4b0c4a0c4a0c4b0c4a0c490c490c490c480c48,0xc520c520c510c510c510c510c500c4f0c4f0c4f0c4e0c4e0c4e0c4e0c4c0c4d,0xc590c590c580c570c560c560c560c550c540c540c540c530c530c530c520c52,0xc610c610c600c600c5f0c5f0c5f0c5e0c5d0c5d0c5c0c5b0c5a0c5a0c5a0c59,0xc6c04d80c6b0c6a0c690c690c680c670c660c650c650c640c630c620c620c61,0x4e207ce04e004e004df04de04de04dd04dd04dc04dc0c6f0c6e04db04da0c6d,0xc780c770c770c760c760c750c740c730c720c710c7104e704e604e60c7004e3,0xc8304f90c820c810c800c7f0c7e0c7e0c7d0c7c0c7c0c7b0c7a0c7a0c790c79,0x505050405040503050205010501050004ff04ff04fe04fd04fd04fc04fc0c84,0x46500000c870c870c860c850c85050b050a0509050905080507050705060505]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1024 : ∀ i : Fin 32, refOK localPhase2 refs2 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1056 : ∀ i : Fin 32, refOK localPhase2 refs2 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1088 : ∀ i : Fin 32, refOK localPhase2 refs2 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1120 : ∀ i : Fin 32, refOK localPhase2 refs2 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1152 : ∀ i : Fin 32, refOK localPhase2 refs2 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1184 : ∀ i : Fin 32, refOK localPhase2 refs2 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1216 : ∀ i : Fin 32, refOK localPhase2 refs2 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1248 : ∀ i : Fin 32, refOK localPhase2 refs2 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1280 : ∀ i : Fin 32, refOK localPhase2 refs2 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1312 : ∀ i : Fin 32, refOK localPhase2 refs2 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1344 : ∀ i : Fin 32, refOK localPhase2 refs2 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1376 : ∀ i : Fin 32, refOK localPhase2 refs2 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1408 : ∀ i : Fin 32, refOK localPhase2 refs2 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1440 : ∀ i : Fin 32, refOK localPhase2 refs2 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1472 : ∀ i : Fin 32, refOK localPhase2 refs2 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1504 : ∀ i : Fin 32, refOK localPhase2 refs2 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1536 : ∀ i : Fin 32, refOK localPhase2 refs2 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1568 : ∀ i : Fin 32, refOK localPhase2 refs2 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1600 : ∀ i : Fin 32, refOK localPhase2 refs2 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1632 : ∀ i : Fin 32, refOK localPhase2 refs2 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1664 : ∀ i : Fin 32, refOK localPhase2 refs2 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1696 : ∀ i : Fin 32, refOK localPhase2 refs2 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1728 : ∀ i : Fin 32, refOK localPhase2 refs2 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1760 : ∀ i : Fin 32, refOK localPhase2 refs2 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1792 : ∀ i : Fin 32, refOK localPhase2 refs2 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1824 : ∀ i : Fin 32, refOK localPhase2 refs2 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1856 : ∀ i : Fin 32, refOK localPhase2 refs2 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1888 : ∀ i : Fin 32, refOK localPhase2 refs2 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1920 : ∀ i : Fin 32, refOK localPhase2 refs2 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1952 : ∀ i : Fin 32, refOK localPhase2 refs2 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1984 : ∀ i : Fin 32, refOK localPhase2 refs2 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_2016 : ∀ i : Fin 32, refOK localPhase2 refs2 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 2048) : refOK localPhase2 refs2 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked2_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked2_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked2_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked2_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked2_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked2_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked2_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked2_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked2_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked2_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked2_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked2_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked2_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked2_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked2_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked2_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked2_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked2_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked2_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked2_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked2_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked2_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked2_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked2_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked2_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked2_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked2_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked2_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked2_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked2_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked2_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked2_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨0,36,1248,32⟩
def refs3 : Array ℕ := #[0xc920c910c900c900c8f0c8e0c8e0c8d0c8c0c8b0c8b0c8a0c890c890c880000,0xc9c0c9b0c9b0c9a0c9a0c990c980c980c970c960c960c950c940c930c930c92,0xca80ca70ca60ca60ca50ca40ca40ca30ca20ca20ca10ca00c9f0c9e0c9e0c9d,0xcb20cb20cb10cb10cb00caf0caf0caf0cae0cad0cad0cac0cac0cab0caa0ca9,0xcbf0cbe0cbd0cbc0cbb0cbb0cba0cb90cb80cb70cb70cb60cb50cb40cb40cb3,0xcca0cc90cc80cc80cc70cc60cc60cc50cc50cc40cc30cc30cc20cc10cc00cc0,0xcd40cd30cd20cd20cd20cd10cd10cd10cd00cd00ccf0ccf0cce0ccd0ccc0ccb,0xcdd0cdd0cdc0cdc0cdb0cdb0cdb0cda0cd90cd90cd80cd70cd70cd60cd50cd5,0xce30ce30ce30ce20ce20ce20ce20ce20ce10ce00cdf0cdf0cdf0cde0cde0cde,0xce70ce70ce60ce60ce60ce50ce40ce40ce40ce40ce40ce40ce40ce30ce30ce3,0xceb0ceb0cea0ce90ce90ce90ce80ce80ce80ce70ce70ce70ce70ce70ce70ce7,0xcf10cf10cf10cef0cef0cf00cef0cee0ced0ced0ced0cec0cec0cec0cec0cea,0xcfa0cfa0cfa0cf90cf90cf80cf70cf60cf60cf60cf50cf40cf40cf30cf20cf2,0xd070d060d050d040d030d020d010d000d000cff0cff0cfe0cfd0cfd0cfc0cfb,0xd130d120d110d100d0f0d0e0d0d0d0c0d0b0d0a0d0a0d090d090d080d080d07,0xd1f0d1e0d1e0d1d0d1c0d1b0d1a0d190d180d170d170d160d160d150d150d14,0xd2e0d2d0d2c0d2b0d2a0d290d280d270d260d260d250d240d230d220d210d20,0xd3e0d3d0d3c0d3b0d3a0d390d380d370d360d350d340d330d320d310d300d2f,0xd4a0d490d480d480d470d460d460d450d440d430d420d420d410d400d400d3f,0xd550d540d540d530d530d520d510d510d500d4f0d4f0d4e0d4d0d4c0d4b0d4a,0xd610d600d5f0d5f0d5e0d5d0d5d0d5c0d5c0d5b0d5a0d5a0d590d580d570d56,0xd6b0d6a0d6a0d690d690d680d670d660d650d650d640d640d630d620d620d61,0xd750d750d740d740d730d730d720d710d700d6f0d6e0d6e0d6d0d6c0d6c0d6c,0xd7f0d7f0d7e0d7e0d7d0d7c0d7c0d7b0d7b0d7a0d790d790d780d770d760d76,0xd890d890d880d880d870d860d860d850d840d830d830d830d820d810d800d80,0xd920d920d910d910d900d900d8f0d8f0d8e0d8d0d8d0d8c0d8c0d8b0d8a0d8a,0xd980d980d970d970d970d960d960d960d950d950d940d940d940d930d930d93,0xd9f0d9f0d9e0d9e0d9e0d9d0d9d0d9c0d9c0d9c0d9b0d9b0d9b0d9a0d990d99,0xda70da60da60da60da50da40da30da30da20da20da20da10da00da00d9f0d9f,0xdae0dae0dad0dad0dac0dac0dab0dab0dab0daa0da90da90da90da80da80da7,0xdb50db50db50db40db40db30db20db20db10db10db10db00db00db00daf0dae,0xdbd0dbd0dbd0dbc0dbb0dbb0dbb0dba0dba0db90db80db70db70db70db60db6,0xdc80dc70dc60dc50dc50dc40dc40dc30dc20dc20dc20dc10dc00dc00dbf0dbe,0xdd40dd40dd30dd20dd20dd10dd10dd00dcf0dce0dcd0dcc0dcb0dca0dca0dc9,0xde00de00ddf0dde0ddd0ddc0ddc0ddb0dda0dda0dd90dd80dd80dd70dd60dd5,0xded0ded0dec0deb0dea0de90de80de70de60de50de50de40de30de20de20de1,0xdf90df90df80df70df60df50df50df50df40df30df30df20df10df00def0dee,0xe080e070e060e050e040e030e020e020e010e000dff0dfe0dfd0dfc0dfb0dfa,0xe170e160e150e150e140e130e120e110e100e0f0e0e0e0d0e0c0e0b0e0a0e09,0xe240e240e230e220e210e200e1f0e1e0e1e0e1d0e1c0e1b0e1a0e190e190e18,0xe300e2f0e2e0e2d0e2d0e2c0e2c0e2b0e2a0e290e290e280e280e270e260e25,0xe390e390e380e380e380e370e370e360e360e350e340e330e330e320e320e31,0xe410e410e400e400e400e3f0e3f0e3e0e3d0e3d0e3d0e3c0e3c0e3b0e3a0e3a,0xe470e470e470e470e460e460e450e450e440e440e430e430e420e420e420e41,0xe4e0e4d0e4c0e4c0e4c0e4c0e4b0e4b0e4b0e4a0e4a0e4a0e4a0e490e480e47,0xe520e530e520e510e510e510e500e500e500e500e4f0e4f0e4f0e4f0e4e0e4e,0xe5b0e5a0e5a0e5a0e590e590e580e580e570e560e560e560e560e550e550e54,0xe660e650e640e640e630e620e610e610e610e600e600e5f0e5e0e5d0e5c0e5c,0xe6e0e6d0e6c0e6c0e6b0e6a0e6a0e690e690e690e680e680e680e670e670e66,0x9a009a0099f099e099d099c099c099b099b099a099909990e70099609960e6f,0x203020209a90201020009a709a609a609a509a509a409a309a209a209a109a1,0xe790e780e770e770e760e750e740e730e730e720e7102070205020502050204,0xe850e850e840e840e830e820e810e800e7f0e7f0e7e0e7e0e7d0e7c0e7b0e7a,0xe920e910e900e8f0e8e0e8e0e8d0e8c0e8c0e8b0e8a0e890e880e870e870e86,0xe9d0e9d0e9d0e9c0e9b0e9b0e9a0e990e980e970e970e960e950e940e940e93,0xeab0eaa0ea90ea80ea70ea60ea50ea50ea40ea30ea20ea20ea10ea00e9f0e9e,0xeb90eb80eb80eb70eb60eb50eb40eb30eb20eb10eb00eaf0eae0ead0ead0eac,0xec80ec70ec60ec50ec40ec30ec20ec20ec10ec00ebf0ebe0ebd0ebc0ebb0eba,0xed70ed60ed60ed50ed40ed30ed20ed10ed00ecf0ece0ecd0ecc0ecb0eca0ec9,0x1af01af0ee20ee10ee00edf0ede0edd0edc0edb0edb0eda0eda0ed90ed80ed7,0x2a20ee90ee902a40ee80ee80ee70ee70ee60ee50ee401b20ee301b001b005f4,0xef10ef10ef00eef0eee0eed0eed0eec0eec0eec0eec0eeb0eeb0eea02a102a1,0xa250a250a250a250a250ef50ef50ef40ef40ef40ef30ef30ef30ef20ef20ef1,0xef70ef70ef60ef60ef60ef60ef60ef60ef60ef60ef60ef60ef60a260a250a25,0xef90ef90ef90ef80ef80ef80ef70ef80ef80ef70ef70ef70ef70ef70ef70ef7,0xf000eff0efe0efd0efd0efd0efc0efc0efc0efb0efb0efa0efa0efa0ef90ef9,0xf080f080f070f060f060f050f040f040f030f020f020f020f010f010f010f00,0xf150f140f130f120f110f100f100f0f0f0e0f0e0f0d0f0c0f0b0f0a0f0a0f09,0xf210f200f200f1f0f1f0f1e0f1d0f1c0f1b0f1a0f190f180f170f170f160f16,0xf2f0f2e0f2d0f2c0f2b0f2a0f290f280f270f260f250f240f230f220f220f21,0xf3d0f3c0f3b0f3a0f390f380f380f370f360f360f350f340f330f320f310f30,0xf490f480f480f470f460f460f450f440f440f430f430f420f410f400f3f0f3e,0xf550f540f540f530f520f510f500f4f0f4e0f4e0f4d0f4d0f4c0f4b0f4b0f4a,0xf610f600f5f0f5e0f5d0f5c0f5c0f5b0f5b0f5a0f590f590f580f570f560f56,0xf6d0f6c0f6c0f6b0f6a0f690f680f670f670f660f650f650f640f630f630f62,0xf7a0f790f780f770f760f760f750f740f730f720f710f700f6f0f6f0f6e0f6e,0xf870f860f850f850f840f830f820f810f810f800f7f0f7e0f7d0f7c0f7b0f7b,0xf910f910f900f900f8f0f8f0f8e0f8d0f8c0f8c0f8b0f8a0f890f890f880f88,0xf9b0f9a0f990f980f970f960f950f940f9400ef00ef0f93059105900f920f92,0xfa50fa50fa40fa30fa20fa20fa10fa00fa00f9f0f9e0f9e0f9d0f9d0f9c0f9b,0xfae0fae0fad0fad0fad0fac0fab0faa0faa0fa90fa80fa70fa70fa60fa60fa5,0xfb50fb40fb40fb40fb30fb30fb30fb20fb10fb10fb00fb00fb00faf0faf0faf,0xfb90fb90fb80fb80fb80fb80fb70fb70fb70fb70fb60fb60fb60fb60fb50fb5,0xfc00fbf0fbe0fbe0fbe0fbe0fbe0fbd0fbc0fbc0fbb0fbc0fbc0fbb0fba0fb9,0xfc60fc50fc50fc50fc40fc40fc40fc40fc20fc20fc30fc20fc10fc00fc00fc0,0xfce0fcd0fcd0fcc0fcc0fcb0fcb0fcb0fca0fca0fc90fc80fc80fc70fc60fc6,0xfd80fd80fd80fd70fd70fd60fd60fd50fd50fd40fd30fd20fd10fd00fcf0fcf,0xfe40fe30fe20fe10fe10fe00fe00fdf0fdf0fde0fdd0fdc0fdb0fda0fda0fd9,0xff10ff00ff00fef0fee0fed0fec0feb0feb0fea0fe90fe80fe70fe60fe50fe5,0xfff0ffe0ffd0ffc0ffb0ffb0ffa0ff90ff80ff70ff60ff50ff40ff40ff30ff2,0x100e100d100c100b100a10091008100710061006100510041003100210011000,0x101a1019101810171016101510151014101310131013101210111010100f100f,0x10291028102710261025102410241023102210211020101f101e101d101c101b,0x103610351035103410331032103110311030102f102e102d102c102b102a102a,0x104210411040103f103e103d103c103c103b103a103a10391039103810371037,0x104b104a104a104a104910481048104810471046104510441044104310431042,0x1055105510541054105410531052105110511050104f104f104e104d104c104c,0x105c105b105a105a105a10591059105910581058105710571057105610561056,0x1064106310631063106210621061106110601060105f105f105e105e105d105c,0x106b0b960b96106a106910691068106810681068106710671066106510651065,0x10711071107010701070106f106f106e106e106e106d106d106d106d0b97106c,0x10790ba610781077107610761076107510751075107410731073107210721071,0x107f107f107f107e107e107e107d107d107c107b107b107b107a107a0ba81079,0xbb50bb510851084108410841083108210821081108110811080108010801080,0x10880bbf0bbe108710860bbc0bbc0bbb0bbb0bba0bba0bb90bb90bb80bb60bb6,0x1092109210911090108f108e108d108d108c108c108b108b108a108a0bc01089,0xbd5109a109a0bd30bd20bd21099109910981097109710961096109510941093,0xbe10be00be00bdf0bde0bdd0bdc0bdb0bdb0bda0bda0bd90bd80bd8109b0bd6,0x109c0bec0bec0beb0bea0be90be90be80be70be60be50be40be40be30be30be2,0x10a410a310a310a210a110a10bf510a0109f0bf20bf2109e109d0bef0bee109c,0xc0710b110b010b010af10ae10ad10ac10ab10aa10a910a810a810a710a610a5,0xc140c130c130c120c120c1110b50c0f0c0e10b410b40c0c0c0b10b310b20c08,0xc230c220c220c210c200c1f0c1e0c1d0c1c0c1b0c1a0c190c180c170c160c15,0xc300c2f0c2f0c2e0c2d0c2c0c2b0c2a0c2a0c290c280c270c260c250c240c24,0xc390c380c370c370c360c350c350c340c340c330c330c320c320c310c310c30,0xc400c3f0c3f0c3e0c3e0c3d0c3d0c3d0c3d0c3c0c3c0c3b0c3b0c3a0c3a0c3a,0xc4610b810b80c450c4510b710b70c440c4410b60c430c430c420c410c410c41,0x10bb10bb10bb10bb10bb10bb10bb10ba10ba10ba10ba10ba10ba10b910b90c46,0xc4c0c4c0c4c0c4b0c4b0c4b0c4b0c4b0c4b0c4b0c4b10bc10bc10bc10bb10bb,0xc520c520c510c510c510c510c500c4f0c4f0c4f0c4e0c4e0c4e0c4e0c4c0c4c,0xc5904c60c580c570c560c560c560c550c540c540c540c530c530c530c520c52,0x4ce04ce04cd04cd04cc04cc04cc04cb04ca04ca04c90c5b0c5a04c704c70c59,0x4d904d804d804d704d604d604d504d404d304d204d204d104d004cf04cf04ce,0x4e204e104e004e004df04de04de04dd04dd04dc04dc04dc04db04db04da04da,0x4ef04ee04ee04ed04ed04ec04eb04ea04e904e804e810bd04e504e504e404e3,0x4fa10be04f904f804f704f604f504f504f404f304f304f204f104f104f004f0,0xb10c510c510c410c3000f000f10c210c110c110c00013001310bf10bf04fb,0x10c7050e050e050d050c050c10c6000600070007000800090009000a000b]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1024 : ∀ i : Fin 32, refOK localPhase3 refs3 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1056 : ∀ i : Fin 32, refOK localPhase3 refs3 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1088 : ∀ i : Fin 32, refOK localPhase3 refs3 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1120 : ∀ i : Fin 32, refOK localPhase3 refs3 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1152 : ∀ i : Fin 32, refOK localPhase3 refs3 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1184 : ∀ i : Fin 32, refOK localPhase3 refs3 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1216 : ∀ i : Fin 32, refOK localPhase3 refs3 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1248 : ∀ i : Fin 32, refOK localPhase3 refs3 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1280 : ∀ i : Fin 32, refOK localPhase3 refs3 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1312 : ∀ i : Fin 32, refOK localPhase3 refs3 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1344 : ∀ i : Fin 32, refOK localPhase3 refs3 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1376 : ∀ i : Fin 32, refOK localPhase3 refs3 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1408 : ∀ i : Fin 32, refOK localPhase3 refs3 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1440 : ∀ i : Fin 32, refOK localPhase3 refs3 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1472 : ∀ i : Fin 32, refOK localPhase3 refs3 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1504 : ∀ i : Fin 32, refOK localPhase3 refs3 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1536 : ∀ i : Fin 32, refOK localPhase3 refs3 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1568 : ∀ i : Fin 32, refOK localPhase3 refs3 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1600 : ∀ i : Fin 32, refOK localPhase3 refs3 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1632 : ∀ i : Fin 32, refOK localPhase3 refs3 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1664 : ∀ i : Fin 32, refOK localPhase3 refs3 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1696 : ∀ i : Fin 32, refOK localPhase3 refs3 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1728 : ∀ i : Fin 32, refOK localPhase3 refs3 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1760 : ∀ i : Fin 32, refOK localPhase3 refs3 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1792 : ∀ i : Fin 32, refOK localPhase3 refs3 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1824 : ∀ i : Fin 32, refOK localPhase3 refs3 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1856 : ∀ i : Fin 32, refOK localPhase3 refs3 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1888 : ∀ i : Fin 32, refOK localPhase3 refs3 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1920 : ∀ i : Fin 32, refOK localPhase3 refs3 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1952 : ∀ i : Fin 32, refOK localPhase3 refs3 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1984 : ∀ i : Fin 32, refOK localPhase3 refs3 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_2016 : ∀ i : Fin 32, refOK localPhase3 refs3 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 2048) : refOK localPhase3 refs3 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked3_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked3_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked3_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked3_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked3_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked3_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked3_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked3_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked3_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked3_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked3_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked3_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked3_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked3_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked3_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked3_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked3_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked3_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked3_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked3_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked3_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked3_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked3_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked3_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked3_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked3_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked3_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked3_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked3_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked3_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked3_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked3_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨36,37,1216,32⟩
def refs4 : Array ℕ := #[0x5110510050f0009000800070007000600050004000400030002000200010465,0x51905180517051605160515051400110010051305130512000d000c000c0511,0x523002205220522052105200520051f051e051e051d001b051c051b051b051a,0x10cc052e10cb10ca10c910c80529052905280527052705260526052500250524,0x5380538053705370536053505350534053405330533053205310531053110cd,0x541054005400540053d053d07fd10cf10cf10ce10ce003f053a0b7d05390539,0x10d210d110d110d1080010d00547054605450544054405440543054305420541,0x590805054f054f054f005600560056054e054d054d0053005310d310d210d2,0x5e005e005e005e005d005d005d005d005d10d410d410d410d4080608060059,0x10d50061080b080b080b080b080b080b080b080b080b005f005f080a005e005e,0x80f080f080f080d080d080d080d080d10d6080c0061006110d5006100610061,0x81308130813081208120812006900670067006700670810081010d70810080f,0x81c081c081c081b081b081a0071081808180818081708160816081508140814,0x82908280828082608260824082310d9082210d810d808200820081f081e081e,0x835083510de10dd0831083010dc082e082e082c082c082b082b10db082a10da,0x10e408400840083f083f083d083c10e3083a10e2083910e1083810e0083710df,0x8500850084e10e8084c084b10e7084910e6084810e508460846084408440842,0x85f085e085d085c085b085a10eb085810ea08560856085508540853085210e9,0x86b086a08690869086808670866086508640863086308630862086108610860,0x10f00876087610ef10ef0874087310ee08710870086f10ed086d086c10ec086b,0x10fa10f910f810f810f710f610f6087d10f510f410f310f3087a087910f210f1,0x110511041104110311031102110211011100110010ff10fe10fd10fc10fb10fa,0x110f110f110e110e110d110c110b110b110a110a110911091108110711061106,0x1119111811171116111611151114111311130abf0abf0abf1112111111101110,0x1121112111211120111f111f111e111d111d111c111b111b111b111a111a111a,0x1128112811271127112611261126112511241124112311231123112211221122,0x8bf08be112f112f112e112d112d112c112c112b112b112b08ba112a11291128,0x11321132113208c408c408c41131113111311130113008c008c008c008c008bf,0x11391139113811381137113711361136113608c9113511351134113311331133,0x113f113f113e113e113e113d113c113c113c113c113b113b113b113b113a1139,0x114611461145114411441144114311431142114211421141114111411140113f,0x114f114f114f114e114c114d114c114b114b114a114911481148114811471147,0x115a115911591158115811571156115511541154115411531152115211511150,0x8f71160115f08f508f5115e115e08f3115d115d08f008f0115c115b115b08ec,0x903116609010901116508ff08ff08fe08fd1164116308fb116208fa08f91161,0x91109110910090f090e090d1168090b090a0909090809070906090509051167,0x91d091d091c091b091a09190919091909180917091709160915091409130912,0x92c092b092a09290928092709260926092509240923092209210920091f091e,0x93b093a09390939093809370936093509340933093209310930092f092e092d,0x9480948094709460945094409430942094209410940093f093e093d093d093c,0x116d116c0952116b116b09500950094e094e094d116a094c094c1169094a0949,0x117111710a0c0a0c0a0c095b095a11701170116f116f116e116e095509550955,0x1178117811771177117711761176117611751175117511741174117311721172,0x117f117f117e117e117d117d117d117c117a117b117a117a1179117911791178,0x118611851184118411841184118311831183118211821181118111811180117f,0x1189118811880978097809780978097709770977118711871187118711861186,0x118f118f118e118e118e097f118d118c118b118b118a118a118a097b11891189,0x1197119611951195119511941194119311931193119211911191119011900982,0x11a211a111a111a0119f119f119e119d119c119c119b119a119a119911991198,0x11af11af11ae11ad11ac11ab11ab11aa11a911a811a811a711a611a511a411a3,0x11bb11bb11ba11b911b811b811b711b611b511b511b411b311b211b211b111b0,0x64c064c064b064a064906480648064706470646064511bd06430643064311bc,0x9b009b0021909af09ae0217021706520651065106500650064f064e064e064d,0x9bc09bb09bb11c211c111c111c011bf11bf09b611be09b409b309b209b209b1,0x9c809c809c809c709c609c609c509c309c309c209c209c111c511c411c309bd,0x11c909d409d311c809d109d111c709cf11c609cd09cc09cc09cb09ca09ca09c9,0x9e311ce11ce11cd11cc09df11cb09dd09dd09db09da09da09d811ca11ca09d6,0x9f309f111d811d711d611d509ed09ed11d411d309ea11d211d111d011cf09e5,0x11e211e111e111e011df09fe11de11dd11dc11db11da09f811d909f509f509f3,0x11ea095b11e911e90a0b11e811e811e70a0711e611e611e50a0411e411e311e2,0xa1611f011f00a1411ef0a1211ee11ee0a1111ed11ec0a0e0a0d11eb11eb095c,0x29a029a0a1c029b0a1b0a1a0a1a11f40a190a190a1911f30a1811f211f10a16,0xa200a200a200a200a200a1f0a1f0a1e0a1e0a1e0a1d0a1d0a1d02990299029a,0xa230a230a220a230a230a220a220a220a220a220a220a220a220a210a200a20,0xa250a250a250a240a240a240a240a240a240a240a230a230a230a230a230a23,0xa2d0a2b0a2a0a2a0a2a0a290a280a280a280a270a270a260a260a260a250a25,0xa350a350a3411f911f911f711f811f70a3011f611f60a2e11f511f50a2d0a2d,0x12010a41120011ff11fe0a3d0a3d11fd0a3b0a3b11fc11fc11fb0a3811fa0a35,0x120c120b120b120a12091208120712060a4812050a4612040a440a4412031202,0xa5c12161215121412130a5712120a5512110a531210120f120e120d120d120c,0xa690a690a69121f121e121d121c0a63121b0a620a62121a121912180a5e1217,0xa76122712270a74122612260a7212251225122412230a6e122212210a6c1220,0xa840a830a820a810a800a800a7e0a7d122a0a7c0a7b0a7b12290a790a781228,0xa8f0a8e0a8e0a8d0a8c122c122b0a890a890a880a870a870a860a850a850a85,0x1236123512351234123312321232123112311230122f122f122e122d122d0a90,0x12411240123f123e123d123d123c123c123b123a123a12391238123812371237,0x124d124c124c124c124b124a1249124812471246124612451244124312421242,0x125912581257125712561256125512541253125212511250124f124f124e124e,0x1261126012601260125f125f125f125e125e125c125d125c089a125b125b125a,0x126b126b126a1269126912681267126612661265126412641263126312621261,0x12741274127312721272127112701270126f126f126f126e126e126e126d126c,0xae30ae20ae20ae20ae10ae1127712771276127612761275127512750adc0adc,0x127c127c127c127b127b127b127a0ae60ae6127912791278127812780ae30ae3,0x1281128012801280128012801280127f127f127f127e127e127e127e127d127c,0x128a128812891288128612871287128612851284128312821281128112811281,0xaf91291129112901290128f128f128f128e128e128d128c128c128b128a128a,0xb04129712970b030b03129612960b010b01129512940afd0afd129312921292,0xb100b0f0b0e0b0d0b0d0b0c0b0c0b0b0b0b0b0a0b090b080b070b060b061298,0xb1d0b1c0b1c0b1b0b1a0b190b180b170b170b160b150b140b130b120b110b11,0xb2b0b2a0b290b280b270b270b260b250b240b230b220b210b200b200b1f0b1e,0xb3a0b390b380b370b360b350b340b330b320b320b310b300b2f0b2e0b2d0b2c,0xb470b460b450b440b430b420b410b400b3f0b3f0b3f0b3e0b3d0b3c0b3b0b3b,0xb55129a0b530b5212990b500b500b4f0b4e0b4d0b4c0b4a0b4a0b490b480b48,0x129f0b61129e0b5f0b5f129d129c129c0b5c0b5a0b5a0b590b570b570b56129b,0x12a612a512a512a40b6a0b6a12a312a312a20b670b6712a112a10b650b6412a0,0x12af12ae12ae12ae12ad12ac12ac12ac12ab12aa12a912a812a812a712a712a6,0x12b712b712b612b512b512b412b412b312b312b212b212b212b112b012b012b0,0x12bf12be12be12bd12bd12bc12bc12bc12bb12bb12ba12ba12ba12b912b912b8,0x12c412c312c212c212c212c212c112c112c112c112c012c012c012c012bf12bf,0xb9a12ca12ca12c912c812c712c712c712c612c612c60b9312c512c512c512c4,0x12cc0b9f0b9f0b9f0b9e0b9e0b9e0b9d0b9d0b9d0b9c0b9c0b9b0b9b12cb0b9a,0x12d112d012d012cf12cf12cf12cf12ce12ce0ba30ba312cd12cd12cd12cd12cc,0x12da12da12d912d812d712d712d712d712d612d612d612d512d412d412d312d2,0x12e212e112e112e012e012e012e012df12df12de12de12dd12dc12dc12dc12db,0x12ea12ea12ea12e912e812e812e812e712e712e612e612e512e512e512e412e3,0x12f312f312f312f212f112f112f012f012ef12ef12ee12ee12ed12ed12ec12eb,0x12fe12fd12fd12fc12fb12fa12f912f912f812f712f712f612f612f512f512f4,0x13070be0130613050bdd0bdd1304130313030bda130213011300130012ff0bd5,0x130c0bec0bec130b0bea130a130a0be80be60be60be5130913090be30be31308,0xbf90bf80bf80bf70bf60bf60bf50bf40bf30bf20bf20bf10bf00bef0bee0bed,0xc07130d0c050c050c040c030c020c010c000bff0bff0bfd0bfd0bfc0bfb0bfa,0xc140c130c130c120c120c110c1010b50c0e0c0d0c0d130e0c0b0c0a0c0910b2,0xc2313100c220c210c210c1f0c1f0c1d130f0c1b0c1b0c190c190c170c170c15,0xc3013110c2f0c2e0c2e0c2c0c2c0c2a0c2a0c290c280c280c260c260c240c24,0xc390c380c370c370c360c350c350c340c3413130c330c320c320c310c311312,0xc3f0c3f0c3f0c3e0c3e0c3d0c3d0c3d0c3d0c3c0c3c0c3b0c3b0c3a0c3a0c3a,0x131513141314131413140c440c440c440c440c420c420c420c420c410c410c41,0x1317131713171317131713171317131613161316131613161316131513151315,0x13180c4e0c4e131813180c4e0c4c0c4d0c4d0c4c0c4d0c4d0c4a0c4a13171317,0x131b131b131b0c520c520c520c52131a131a131a131a0c4f0c4f0c4f0c4f1319,0x1322132113211320131f131f131f0c57131e131e131d131d0c540c54131c131c,0x132a132a13291329132813281328132713261325132513241323132313231322,0x133207c4133213311330132f132f132e132e132d132d132c132b132b132b132a,0x7d107cf07cf07ce07cd07cc07cb07ca07c907c807c81335133407c607c51333,0x133d133c133c133b133a13391339133813371337133707d607d5133607d207d2,0x134807e71347134613450c801344134413431342134213411340133f133e133e,0x505050405040503050207ee07ee07ed07ec07ec04fe07eb07eb07ea07ea1349,0x46500000c870c870c860c850c85050b07f407f207f207f107f007f007ef0505]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1024 : ∀ i : Fin 32, refOK localPhase4 refs4 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1056 : ∀ i : Fin 32, refOK localPhase4 refs4 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1088 : ∀ i : Fin 32, refOK localPhase4 refs4 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1120 : ∀ i : Fin 32, refOK localPhase4 refs4 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1152 : ∀ i : Fin 32, refOK localPhase4 refs4 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1184 : ∀ i : Fin 32, refOK localPhase4 refs4 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1216 : ∀ i : Fin 32, refOK localPhase4 refs4 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1248 : ∀ i : Fin 32, refOK localPhase4 refs4 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1280 : ∀ i : Fin 32, refOK localPhase4 refs4 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1312 : ∀ i : Fin 32, refOK localPhase4 refs4 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1344 : ∀ i : Fin 32, refOK localPhase4 refs4 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1376 : ∀ i : Fin 32, refOK localPhase4 refs4 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1408 : ∀ i : Fin 32, refOK localPhase4 refs4 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1440 : ∀ i : Fin 32, refOK localPhase4 refs4 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1472 : ∀ i : Fin 32, refOK localPhase4 refs4 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1504 : ∀ i : Fin 32, refOK localPhase4 refs4 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1536 : ∀ i : Fin 32, refOK localPhase4 refs4 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1568 : ∀ i : Fin 32, refOK localPhase4 refs4 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1600 : ∀ i : Fin 32, refOK localPhase4 refs4 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1632 : ∀ i : Fin 32, refOK localPhase4 refs4 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1664 : ∀ i : Fin 32, refOK localPhase4 refs4 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1696 : ∀ i : Fin 32, refOK localPhase4 refs4 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1728 : ∀ i : Fin 32, refOK localPhase4 refs4 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1760 : ∀ i : Fin 32, refOK localPhase4 refs4 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1792 : ∀ i : Fin 32, refOK localPhase4 refs4 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1824 : ∀ i : Fin 32, refOK localPhase4 refs4 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1856 : ∀ i : Fin 32, refOK localPhase4 refs4 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1888 : ∀ i : Fin 32, refOK localPhase4 refs4 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1920 : ∀ i : Fin 32, refOK localPhase4 refs4 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1952 : ∀ i : Fin 32, refOK localPhase4 refs4 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1984 : ∀ i : Fin 32, refOK localPhase4 refs4 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_2016 : ∀ i : Fin 32, refOK localPhase4 refs4 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 2048) : refOK localPhase4 refs4 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked4_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked4_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked4_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked4_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked4_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked4_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked4_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked4_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked4_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked4_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked4_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked4_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked4_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked4_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked4_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked4_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked4_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked4_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked4_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked4_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked4_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked4_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked4_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked4_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked4_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked4_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked4_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked4_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked4_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked4_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked4_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked4_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨36,37,1248,32⟩
def refs5 : Array ℕ := #[0x134c134b134a0c900c8f0c8e0c8e0c8d0c8c0c8b0c8b0c8a0c890c890c880000,0x135313521352135113511350134f0c980c97134e134e134d0c940c930c93134c,0x135d0ca8135c135c135b135a135a13591358135813570ca11356135513551354,0x136a1369136813671366136513641364136313621362136113611360135f135e,0x1374137413731373137213711370136f136f136e136e136d136c136c136c136b,0x137c137b137a137a137913790cc713781378137713770cc41376137513751375,0x13841383138313830cd31382138213811380137f137f137f137e137e137d137c,0xcdf0cde1389138913890cdc0cdc0cdc13881387138713861386138513841384,0xce40ce40ce40ce40ce30ce30ce30ce30ce3138b138a138a138a0cdf0cdf0cdf,0x138d0ce70ce60ce60ce60ce6138c138c138c138c138c138c138c0ce40ce40ce4,0xceb0ceb0ceb0ce90ce90ce90ce80ce8138e0ce70ce70ce7138d0ce70ce70ce7,0xcf10cf10cf10cef0cef0cf00cef0ced0ced0ced0ced0cec0cec138f0cec0ceb,0xcfa0cfa0cfa0cf90cf90cf813900cf60cf60cf60cf50cf40cf40cf30cf20cf2,0xd070d060d060d040d040d020d0113920d00139113910cfe0cfe0cfd0cfc0cfc,0xd130d13139713960d0f0d0e13950d0c0d0c0d0a0d0a0d090d0913940d081393,0x139d0d1e0d1e0d1d0d1d0d1b0d1a139c0d18139b0d17139a0d1613990d151398,0xd2e0d2e0d2c0d2c0d2a0d2913a00d27139f0d26139e0d240d240d220d220d20,0xd3e0d3d0d3c0d3b0d3a0d390d390d3713a20d350d340d330d320d310d3013a1,0xd4a0d490d480d480d470d460d460d450d440d430d420d420d410d400d400d3f,0x13a70d540d5413a613a60d520d5113a50d500d4f0d4f13a40d4d0d4c13a30d4a,0x13b113b013af13af13ae13ad13ad0d5c13ac13ab13aa13aa0d590d5813a913a8,0x13bc13bb13bb13ba13ba13b913b813b713b613b613b513b513b413b313b213b1,0x13c813c813c713c713c613c513c413c313c213c113c013c013bf13be13bd13bd,0x13d213d113d013d013d013cf13cf13ce13ce13cd13cc13cc13cb13ca13c913c9,0x13dc13dc13db13da13d913d913d813d713d713d613d513d513d513d413d313d3,0x13e413e413e313e313e213e213e113e013df13df13de13de13de13dd13dd13dd,0x13ec13eb13eb13eb0d9913ea13ea13e913e913e813e713e713e613e513e513e4,0x13f113f113f013ef13ef13ef13ee13ee13ee0d9e0d9e0d9d0d9d0d9d13ed13ec,0x13f813f813f713f713f613f613f513f513f513f413f413f413f313f213f213f2,0x13fe13fe13fd13fd13fd13fc13fb13fb13fb13fb13fa13fa13fa13fa13f913f8,0x1406140614051404140414031402140214011401140114001400140013ff13fe,0x140f140f140f140e140c140d140c140b140b140a140914081408140814071407,0x141a141914181417141714161416141514141414141414131412141214111410,0xdd4142114200dd20dd2141f141f0dd0141e141d0dcc0dcc141c141b141b0dc8,0xde014270dde0dde14260ddc0ddc0ddb0dda142514240dd814230dd70dd61422,0xded0ded0dec0deb0dea0de90de70de70de60de50de50de40de30de20de21428,0xdf90df90df80df70df60df50df50df50df40df30df30df20df10df00def0dee,0xe080e070e060e050e040e030e020e020e010e000dff0dfe0dfd0dfc0dfb0dfa,0xe170e160e150e150e140e130e120e110e100e0f0e0e0e0d0e0c0e0b0e0a0e09,0xe240e240e230e220e210e200e1f0e1e0e1e0e1d0e1c0e1b0e1a0e190e190e18,0x142d142c0e2e142b142b0e2c0e2c0e2a0e2a0e29142a0e280e2814290e260e25,0x143314331432143214320e370e37143114311430142f142e142e0e310e310e31,0x143a143a14391439143914381438143814371437143714361436143514341434,0x14401440143f143f143e143e143e143e143d143d143c143c143b143b143b143a,0x1446144514451445144514451444144414441443144314421442144214411440,0x14490e5614480e540e540e540e540e520e520e52144714471447144714461446,0x144f144f144e144e144e0e5b144d144c144b144b144a144a144a0e570e571449,0x14571456145514551455145414541453145314530e6214521452145114500e5f,0x146114601460145f145e145e145d145c145b145b145a14591459145814581458,0x11af11af11ae11ad11ac11ab11ab11aa11a911a811a81464146311a511a51462,0x640064011ba063e063d11b811b711b611b511b511b411b311b211b211b111b0,0x146d146c146b146a146914681468146714671466146506440642064206420641,0xe850e850e840e840e830e8214751474147314731472147214711470146f146e,0xe920e910e90147a147914791478147714770e8b14760e890e880e870e870e86,0xe9d0e9d0e9d0e9c0e9b0e9b0e9a0e980e980e970e970e96147c147b147b0e93,0x14800eaa0ea9147f0ea70ea7147e0ea5147d0ea30ea20ea20ea10ea00e9f0e9e,0xeb914851485148414830eb514820eb30eb30eb10eb00eb00eae148114810eac,0xec90ec7148f148e148d148c0ec30ec3148b148a0ec014891488148714860ebb,0x149714961496149514940ed414930ed214920ed014910ece14900ecb0ecb0ec9,0x14a001af149f149e0ee1149d149d149c0edd149b149b149a0eda149914981497,0x2a114a614a60ee914a50ee814a414a40ee714a314a20ee40ee314a114a101b0,0xef10ef10ef00eef0eee0eed0eed14aa0eec0eec0eec14a90eeb14a814a702a1,0xa250a250a250a250a250ef50ef50ef40ef40ef40ef30ef30ef30ef20ef20ef1,0xef70ef70ef60ef60ef60ef60ef60ef60ef60ef60ef60ef60ef60a260a250a25,0xef90ef90ef90ef80ef80ef80ef70ef80ef80ef70ef70ef70ef70ef70ef70ef7,0xf010eff0efe0efe0efe0efd0efc0efc0efc0efb0efb0efa0efa0efa0ef90ef9,0xf090f090f0814af14af14ae14ad14ad0f0414ac14ac0f0214ab14ab0f010f01,0x14b80f1514b714b614b50f110f1114b40f0f0f0f14b314b214b114b014b00f09,0x14c314c214c214c114c014bf14be14bd0f1c14bc0f1a14bb0f180f1814ba14b9,0xf3014cb14cb14ca14c90f2b14c80f2914c70f2714c60f2514c514c414c414c3,0xf3d0f3d14d514d414d314d214d20f3714d10f360f3614d014cf14ce14cd14cc,0xf4914dc14dc0f4714db14db0f4514da14da14d914d90f4214d814d70f4014d6,0xf550f540f540f530f520f520f500f4f14df0f4e0f4d0f4d14de0f4b0f4b14dd,0xf610f600f5f0f5e0f5d14e014e00f5b0f5b0f5a0f590f590f580f570f560f56,0x14eb14ea14ea14e914e814e714e614e514e514e414e314e314e214e114e10f62,0x14f614f514f514f414f314f314f214f114f014ef14ef14ee14ed14ed14ec14ec,0x1502150115011501150014ff14ff14fe14fd14fc14fb14fa14f914f814f714f7,0x58e058f150b150b150a150a1509150815071507150615051504150415031503,0x15131511151215111510150f150f150e150e150d150d150d00ee00ed00ed150c,0x151b151b151b151a151a15191518151715171516151515151514151415141513,0x152515251525152415241523152215211520151f151f151e151e151e151d151c,0x152a0fb60fb60fb60fb50fb50fb50fb515291529152815271527152715261526,0x152e152e152e152d152d152d152d0fb90fb90fb9152c152b152b152b152a152a,0x15331532153215321532153215321531153115311530153115311530152f152e,0x153c153a153b153a153815391539153815351537153615351534153315331533,0xfcd154315431542154215411541154115401540153f153e153e153d153c153c,0xfd8154915490fd70fd7154815480fd50fd5154715460fd10fd1154515441544,0xfe40fe30fe20fe10fe10fe00fe00fdf0fdf0fde0fdd0fdc0fdb0fda0fda154a,0xff10ff00ff00fef0fee0fed0fec0feb0feb0fea0fe90fe80fe70fe60fe50fe5,0xfff0ffe0ffd0ffc0ffb0ffb0ffa0ff90ff80ff70ff60ff50ff40ff40ff30ff2,0x100e100d100c100b100a10091008100710061006100510041003100210011000,0x101a1019101810171016101510151014101310131013101210111010100f100f,0x1029102710271026154b102410241023102210211020101e101e101d101c101b,0x15511035155010331033154f154e154e1030154d102e102d102b102b102a154c,0x155a1559155815571556103d155515551554103a103a15531553103810371552,0x15621561156115611560155f155f155f155e155d155d155c155c155b155b155a,0x1567156715661566156615651565156415641563003a003a0537053605360536,0x156f156e156e156d156d156c156c156c156b156b156a156a156a156915691568,0x157515741573157315731573157215721572157215711571157115711570156f,0x106e0b9a0b9a0b99157915781578157815771577157710691576157615761575,0x157a10731073107310721072107210711071107110701070106f106f0b9b106e,0x157e12d112d1157d157d157d157d157c157c10771077157b157b157b157b157a,0x1586158615851584158315831583158315821582158215811580158012d2157f,0x12e212e212e2158c158c158c158c158b158b158a158a15891588158815881587,0x158f12ea12ea158e158d12e812e812e712e712e612e612e512e512e512e312e3,0x1597159715971596159515951594159415931593159215921591159112ec1590,0x12fe159e159e12fc12fb12fb159d159d159c159b159b159a159a159915991598,0x13070be0130613050bdd0bdd1304130313030bda1302130113001300159f0bd5,0x15a00bec0bec130b0bea130a130a0be80be60be60be5130913090be30be31308,0x10a410a310a310a210a110a10bf510a0109f0bf20bf2109e109d0bef0bee109c,0xc0715a110b010b010af10ae10ad10ac10ab10aa10aa10a810a810a710a610a5,0xc140c130c130c120c120c1110b510b50c0e10b410b4130e0c0b10b310b210b2,0xc2313100c220c210c210c1f0c1f0c1d130f0c1b0c1b0c190c190c170c170c15,0xc3013110c2f0c2e0c2e0c2c0c2c0c2a0c2a0c290c280c280c260c260c240c24,0xc390c380c370c370c360c350c350c340c3413130c330c320c320c310c311312,0xc3f0c3f0c3f0c3e0c3e0c3d0c3d0c3d0c3d0c3c0c3c0c3b0c3b0c3a0c3a0c3a,0x131515a315a31314131410b710b70c440c4415a20c420c420c420c410c410c41,0x15a615a615a615a615a615a615a615a515a515a515a515a515a515a415a41315,0xc4e0c4e0c4e0c4e0c4e0c4e0c4c0c4c0c4c0c4c0c4c0c4c0c4b0c4b15a615a6,0x131b131b131b0c520c520c520c52131a131a131a131a0c4f0c4f0c4f0c4f0c4f,0x132207b313211320131f131f131f0c57131e131e131d131d0c540c54131c131c,0x7bc07bc07bb07bb07ba07ba07ba07b907b807b707b71324132307b507b51322,0x7c407c407c407c307c207c107c107c007c007bf07bf07be07bd07bd07bd07bc,0x7d107d007cf07ce07cd07cc07cb07ca07c907c807c807c707c607c607c507c5,0x7dd07dc07dc07db07da07d907d907d807d707d707d715a815a707d407d307d2,0x7e815a907e707e607e504f707e407e407e307e207e207e107e007df07de07de,0xb10c510c510c410c315ae15ae15ad15ac15ac10c015ab15ab15aa15aa07e9,0x10c7050e050e050d050c050c10c615b207f307f315b115b015b015af000b]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1024 : ∀ i : Fin 32, refOK localPhase5 refs5 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1056 : ∀ i : Fin 32, refOK localPhase5 refs5 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1088 : ∀ i : Fin 32, refOK localPhase5 refs5 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1120 : ∀ i : Fin 32, refOK localPhase5 refs5 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1152 : ∀ i : Fin 32, refOK localPhase5 refs5 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1184 : ∀ i : Fin 32, refOK localPhase5 refs5 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1216 : ∀ i : Fin 32, refOK localPhase5 refs5 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1248 : ∀ i : Fin 32, refOK localPhase5 refs5 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1280 : ∀ i : Fin 32, refOK localPhase5 refs5 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1312 : ∀ i : Fin 32, refOK localPhase5 refs5 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1344 : ∀ i : Fin 32, refOK localPhase5 refs5 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1376 : ∀ i : Fin 32, refOK localPhase5 refs5 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1408 : ∀ i : Fin 32, refOK localPhase5 refs5 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1440 : ∀ i : Fin 32, refOK localPhase5 refs5 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1472 : ∀ i : Fin 32, refOK localPhase5 refs5 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1504 : ∀ i : Fin 32, refOK localPhase5 refs5 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1536 : ∀ i : Fin 32, refOK localPhase5 refs5 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1568 : ∀ i : Fin 32, refOK localPhase5 refs5 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1600 : ∀ i : Fin 32, refOK localPhase5 refs5 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1632 : ∀ i : Fin 32, refOK localPhase5 refs5 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1664 : ∀ i : Fin 32, refOK localPhase5 refs5 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1696 : ∀ i : Fin 32, refOK localPhase5 refs5 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1728 : ∀ i : Fin 32, refOK localPhase5 refs5 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1760 : ∀ i : Fin 32, refOK localPhase5 refs5 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1792 : ∀ i : Fin 32, refOK localPhase5 refs5 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1824 : ∀ i : Fin 32, refOK localPhase5 refs5 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1856 : ∀ i : Fin 32, refOK localPhase5 refs5 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1888 : ∀ i : Fin 32, refOK localPhase5 refs5 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1920 : ∀ i : Fin 32, refOK localPhase5 refs5 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1952 : ∀ i : Fin 32, refOK localPhase5 refs5 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1984 : ∀ i : Fin 32, refOK localPhase5 refs5 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_2016 : ∀ i : Fin 32, refOK localPhase5 refs5 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 2048) : refOK localPhase5 refs5 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked5_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked5_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked5_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked5_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked5_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked5_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked5_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked5_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked5_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked5_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked5_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked5_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked5_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked5_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked5_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked5_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked5_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked5_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked5_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked5_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked5_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked5_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked5_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked5_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked5_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked5_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked5_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked5_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked5_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked5_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked5_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked5_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have hlin : ((2/5:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((151/200:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : γ ≤ ((1216:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((1152:ℝ)*(Real.pi/2048)) ((1216:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((36:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((36:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1_p hL0_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase0 localHeights0
        979956 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
    · have hR1_p : φ ∈ Icc ((36:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR1_p hL0_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase1 localHeights1
        979956 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
  · have hR0_g : γ ∈ Icc ((1216:ℝ)*(Real.pi/2048)) ((1280:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((36:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((36:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((1248:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((1216:ℝ)*(Real.pi/2048)) ((1248:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1_p hL2_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase2 localHeights2
          979956 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
      · have hR2_g : γ ∈ Icc ((1248:ℝ)*(Real.pi/2048)) ((1280:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL1_p hR2_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase3 localHeights3
          979956 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
    · have hR1_p : φ ∈ Icc ((36:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((1248:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((1216:ℝ)*(Real.pi/2048)) ((1248:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR1_p hL2_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase4 localHeights4
          979956 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
      · have hR2_g : γ ∈ Icc ((1248:ℝ)*(Real.pi/2048)) ((1280:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR1_p hR2_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase5 localHeights5
          979956 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
